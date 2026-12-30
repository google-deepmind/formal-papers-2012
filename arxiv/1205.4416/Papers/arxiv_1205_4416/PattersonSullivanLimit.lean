/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.CriticalExponent
public import Papers.arxiv_1205_4416.HyperbolicLaplacian
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite-Group Patterson–Sullivan Measure on $\partial \mathbb{H}^3$ via Banach–Alaoglu

Constructs the genuine infinite-group Patterson–Sullivan probability Radon functional on the
Riemann sphere $\partial \mathbb{H}^3 = \mathrm{OnePoint}\ \mathbb{C}$ for `apollonianSpinGroup`:
- `apollonianPoincareSeries`: convergent infinite Poincaré series
  $P(s) = \sum_{\gamma \in \Gamma} e^{-s \, d_{\mathbb{H}^3}(\gamma \cdot j, j)}$ for all
  $s > \delta = \mathrm{apollonianCriticalExponent}$,
- `h3OrbitBoundary`: boundary projection
  $\gamma \mapsto \gamma \cdot 0 \in \mathrm{OnePoint}\ \mathbb{C}$,
- `apollonianPSFunctional`: positive unit-mass Radon functional
  $\mu_s \in \mathrm{WeakDual}\ \mathbb{R}\ C(\mathrm{OnePoint}\ \mathbb{C}, \mathbb{R})$ for
  $s > \delta$,
- `exists_pattersonSullivan_limit`: Banach–Alaoglu extraction (`WeakDual.isCompact_closedBall`)
  of a weak-* cluster point $\mu_{\mathrm{PS}}$ as $s \to \delta^+$ that is a positive
  probability Radon functional ($\mu_{\mathrm{PS}}(1) = 1$,
  $f \ge 0 \implies \mu_{\mathrm{PS}}(f) \ge 0$, $|\mu_{\mathrm{PS}}(f)| \le \|f\|$),
- `h3NormPoissonSphere`: continuous extension of the normalized hyperbolic Poisson kernel
  $P_{\mathrm{norm}}(p, \xi)$ to $\partial \mathbb{H}^3 = \mathrm{OnePoint}\ \mathbb{C}$, and
- `pattersonEigenfunction`: the positive Patterson–Sullivan base function
  $\varphi_{\mu, s}(p) = \mu(P_{\mathrm{norm}}(p, \cdot)^s)$ on $\mathbb{H}^3$ with
  $\varphi_{\mu, s}(j) = 1$ and $\varphi_{\mu, s}(p) > 0$.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Filter Topology Matrix

/-! ### 1. Convergent Infinite Poincaré Series on `apollonianSpinGroup` -/

/-- The infinite Poincaré series of `apollonianSpinGroup` at exponent `s`:
$$P(s) = \sum_{\gamma \in \Gamma} e^{-s \, d_{\mathbb{H}^3}(\gamma \cdot j, j)}.$$ -/
@[expose] noncomputable def apollonianPoincareSeries (s : ℝ) : ℝ :=
  ∑' γ : apollonianSpinGroup, pattersonWeight s (sl2GaussianToComplex γ.val)

private lemma sl2GaussianToComplex_val_injective :
    Function.Injective (fun γ : apollonianSpinGroup ↦ sl2GaussianToComplex γ.val) := by
  intro γ₁ γ₂ h
  apply Subtype.ext
  apply SpecialLinearGroup.ext
  intro i j
  have hij : (sl2GaussianToComplex γ₁.val).val i j = (sl2GaussianToComplex γ₂.val).val i j :=
    congr_fun (congr_fun (congr_arg Subtype.val h) i) j
  have hre : ((γ₁.val.val i j).re : ℝ) = ((γ₂.val.val i j).re : ℝ) := by
    have := congr_arg Complex.re hij
    simpa [sl2GaussianToComplex, gaussianToComplex] using this
  have him : ((γ₁.val.val i j).im : ℝ) = ((γ₂.val.val i j).im : ℝ) := by
    have := congr_arg Complex.im hij
    simpa [sl2GaussianToComplex, gaussianToComplex] using this
  exact Zsqrtd.ext (Int.cast_injective hre) (Int.cast_injective him)

/-- For every `s > apollonianCriticalExponent`, the infinite Poincaré series of
`apollonianSpinGroup` is summable. -/
theorem apollonianPoincareSeries_summable {s : ℝ} (hs : apollonianCriticalExponent < s) :
    Summable (fun γ : apollonianSpinGroup ↦ pattersonWeight s (sl2GaussianToComplex γ.val)) := by
  obtain ⟨C, hC⟩ := apollonianPoincareBounded_of_gt hs
  have hC_nn : 0 ≤ C :=
    (poincarePartial_nonneg ((apollonianSpinBall 0).image sl2GaussianToComplex) s).trans
      (hC 0 le_rfl)
  refine summable_of_sum_le (c := C) (fun γ ↦ (Real.exp_pos _).le) fun F ↦ ?_
  classical
  by_cases hne : F.Nonempty
  · let R : ℝ := F.sup' hne
      (fun γ ↦ h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint)
    have hR_nn : 0 ≤ R := by
      obtain ⟨γ₀, hγ₀⟩ := hne
      exact (h3Dist_nonneg _ _).trans (Finset.le_sup'
        (fun γ : apollonianSpinGroup ↦
          h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint) hγ₀)
    have hsub : F.image (fun γ ↦ sl2GaussianToComplex γ.val) ⊆
        (apollonianSpinBall R).image sl2GaussianToComplex := by
      intro g hg
      obtain ⟨γ, hγF, rfl⟩ := Finset.mem_image.mp hg
      refine Finset.mem_image.mpr ⟨γ.val, ?_, rfl⟩
      rw [mem_apollonianSpinBall]
      refine ⟨Finset.le_sup' (fun γ : apollonianSpinGroup ↦
        h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint) hγF, γ.property⟩
    have hsum_img : ∑ γ ∈ F, pattersonWeight s (sl2GaussianToComplex γ.val) =
        ∑ g ∈ F.image (fun γ ↦ sl2GaussianToComplex γ.val), pattersonWeight s g :=
      (Finset.sum_image fun a _ b _ hab ↦ sl2GaussianToComplex_val_injective hab).symm
    rw [hsum_img]
    calc ∑ g ∈ F.image (fun γ ↦ sl2GaussianToComplex γ.val), pattersonWeight s g
        ≤ ∑ g ∈ (apollonianSpinBall R).image sl2GaussianToComplex, pattersonWeight s g :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (Real.exp_pos _).le
      _ = poincarePartial ((apollonianSpinBall R).image sl2GaussianToComplex) s := rfl
      _ ≤ C := hC R hR_nn
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact hC_nn

/-- For every `s > apollonianCriticalExponent`, `1 ≤ apollonianPoincareSeries s`
(and hence `0 < apollonianPoincareSeries s`). -/
theorem one_le_apollonianPoincareSeries {s : ℝ} (hs : apollonianCriticalExponent < s) :
    1 ≤ apollonianPoincareSeries s := by
  have hsum := apollonianPoincareSeries_summable hs
  have h1 := hsum.le_tsum (1 : apollonianSpinGroup) (fun γ _ ↦ (Real.exp_pos _).le)
  have h1_val : pattersonWeight s (sl2GaussianToComplex (1 : apollonianSpinGroup).val) = 1 := by
    simp [pattersonWeight, h3Act_one, h3Dist_self]
  rw [h1_val] at h1
  exact h1

theorem apollonianPoincareSeries_pos {s : ℝ} (hs : apollonianCriticalExponent < s) :
    0 < apollonianPoincareSeries s :=
  lt_of_lt_of_le one_pos (one_le_apollonianPoincareSeries hs)

/-! ### 2. Boundary Projection & Finite-Exponent Patterson–Sullivan Functionals -/

/-- Boundary projection $\gamma \mapsto \gamma \cdot 0 = b / d \in \mathrm{OnePoint}\ \mathbb{C}$
(sending matrices with $d = 0$ to $\infty = \mathrm{OnePoint.infty}$). -/
@[expose] noncomputable def h3OrbitBoundary (g : SpecialLinearGroup (Fin 2) ℂ) : OnePoint ℂ :=
  if g.val 1 1 = 0 then OnePoint.infty else ((g.val 0 1 / g.val 1 1 : ℂ) : OnePoint ℂ)

private lemma psWeighted_summable {s : ℝ} (hs : apollonianCriticalExponent < s)
    (f : C(OnePoint ℂ, ℝ)) :
    Summable (fun γ : apollonianSpinGroup ↦
      pattersonWeight s (sl2GaussianToComplex γ.val) *
        f (h3OrbitBoundary (sl2GaussianToComplex γ.val))) := by
  have hbase := (apollonianPoincareSeries_summable hs).mul_right ‖f‖
  refine Summable.of_norm_bounded hbase fun γ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  dsimp only [pattersonWeight]
  rw [abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _) (Real.exp_pos _).le

/-- The finite-exponent Patterson–Sullivan continuous linear functional on
$C(\mathrm{OnePoint}\ \mathbb{C}, \mathbb{R})$ for $s > \delta$:
$$\mu_s(f) = \frac{1}{P(s)} \sum_{\gamma \in \Gamma}
  e^{-s \, d_{\mathbb{H}^3}(\gamma \cdot j, j)}\, f(\gamma \cdot 0).$$ -/
@[expose] noncomputable def apollonianPSFunctional {s : ℝ} (hs : apollonianCriticalExponent < s) :
    StrongDual ℝ C(OnePoint ℂ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (∑' γ : apollonianSpinGroup,
          pattersonWeight s (sl2GaussianToComplex γ.val) *
            f (h3OrbitBoundary (sl2GaussianToComplex γ.val))) /
        apollonianPoincareSeries s
      map_add' := fun f g ↦ by
        simp only [add_apply, mul_add]
        rw [(psWeighted_summable hs f).tsum_add (psWeighted_summable hs g), add_div]
      map_smul' := fun c f ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        have hrew : (fun γ : apollonianSpinGroup ↦
            pattersonWeight s (sl2GaussianToComplex γ.val) *
              (c * f (h3OrbitBoundary (sl2GaussianToComplex γ.val)))) =
            fun γ ↦ c * (pattersonWeight s (sl2GaussianToComplex γ.val) *
              f (h3OrbitBoundary (sl2GaussianToComplex γ.val))) := by
          ext γ; ring
        rw [hrew, tsum_mul_left, mul_div_assoc] }
    1
    (fun f ↦ by
      have hP_pos : 0 < apollonianPoincareSeries s := apollonianPoincareSeries_pos hs
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Real.norm_eq_abs, abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos]
      have hsum_f := psWeighted_summable hs f
      have hsum_bd := (apollonianPoincareSeries_summable hs).mul_right ‖f‖
      have hle : ‖∑' γ : apollonianSpinGroup,
            pattersonWeight s (sl2GaussianToComplex γ.val) *
              f (h3OrbitBoundary (sl2GaussianToComplex γ.val))‖ ≤
          ∑' γ : apollonianSpinGroup,
            pattersonWeight s (sl2GaussianToComplex γ.val) * ‖f‖ := by
        calc ‖∑' γ : apollonianSpinGroup,
                pattersonWeight s (sl2GaussianToComplex γ.val) *
                  f (h3OrbitBoundary (sl2GaussianToComplex γ.val))‖
            ≤ ∑' γ : apollonianSpinGroup,
                ‖pattersonWeight s (sl2GaussianToComplex γ.val) *
                  f (h3OrbitBoundary (sl2GaussianToComplex γ.val))‖ :=
              norm_tsum_le_tsum_norm hsum_f.norm
          _ ≤ ∑' γ : apollonianSpinGroup,
                pattersonWeight s (sl2GaussianToComplex γ.val) * ‖f‖ :=
              hsum_f.norm.tsum_le_tsum (fun γ ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                dsimp only [pattersonWeight]
                rw [abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _)
                  (Real.exp_pos _).le) hsum_bd
      rw [tsum_mul_right] at hle
      simpa [Real.norm_eq_abs, mul_comm, apollonianPoincareSeries] using hle)

theorem apollonianPSFunctional_nonneg {s : ℝ} (hs : apollonianCriticalExponent < s)
    (f : C(OnePoint ℂ, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ apollonianPSFunctional hs f := by
  dsimp only [apollonianPSFunctional, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact div_nonneg (tsum_nonneg fun γ ↦ mul_nonneg (Real.exp_pos _).le (hf _))
    (apollonianPoincareSeries_pos hs).le

theorem apollonianPSFunctional_one {s : ℝ} (hs : apollonianCriticalExponent < s) :
    apollonianPSFunctional hs 1 = 1 := by
  dsimp only [apollonianPSFunctional, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [one_apply, mul_one]
  exact div_self (apollonianPoincareSeries_pos hs).ne'

theorem apollonianPSFunctional_norm_le_one {s : ℝ} (hs : apollonianCriticalExponent < s) :
    ‖apollonianPSFunctional hs‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ### 3. Banach–Alaoglu Extraction of the Patterson–Sullivan Weak-* Limit -/

/-- **Existence of an Infinite-Group Patterson–Sullivan Probability Radon Functional on
$\partial \mathbb{H}^3 = \mathrm{OnePoint}\ \mathbb{C}$ (via Banach–Alaoglu)**:
the sequence $\mu_{\delta + 1/(n+1)}$ has a weak-* cluster point
$\mu_{\mathrm{PS}} \in \mathrm{WeakDual}\ \mathbb{R}\ C(\mathrm{OnePoint}\ \mathbb{C}, \mathbb{R})$
which is positive, unit-mass ($\mu_{\mathrm{PS}}(1) = 1$), and bounded
($|\mu_{\mathrm{PS}}(f)| \le \|f\|$). -/
theorem exists_pattersonSullivan_limit :
    ∃ μ : WeakDual ℝ C(OnePoint ℂ, ℝ),
      (∀ f : C(OnePoint ℂ, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ μ f) ∧
      μ 1 = 1 ∧
      (∀ f : C(OnePoint ℂ, ℝ), |μ f| ≤ ‖f‖) := by
  let seq : ℕ → WeakDual ℝ C(OnePoint ℂ, ℝ) := fun n ↦
    StrongDual.toWeakDual (apollonianPSFunctional
      (lt_add_of_pos_right apollonianCriticalExponent
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
  have hcomp : IsCompact (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ C(OnePoint ℂ, ℝ)) 1) :=
    WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(OnePoint ℂ, ℝ)) 1
  have hmem : ∀ n : ℕ, seq n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ C(OnePoint ℂ, ℝ)) 1 := fun n ↦ by
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, seq]
    exact apollonianPSFunctional_norm_le_one
      (lt_add_of_pos_right apollonianCriticalExponent
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  obtain ⟨μ, _, hclust⟩ := hcomp.exists_mapClusterPt_of_frequently
    (l := (atTop : Filter ℕ)) (Filter.Frequently.of_forall hmem)
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro f hf
    have heval : Continuous (fun φ : WeakDual ℝ C(OnePoint ℂ, ℝ) ↦ φ f) :=
      WeakDual.continuous_eval continuous_id f
    have hcl : MapClusterPt (μ f) atTop (fun n ↦ seq n f) :=
      hclust.map heval.continuousAt tendsto_map
    have hclosed : IsClosed (Set.Ici (0 : ℝ)) := isClosed_Ici
    exact hclosed.mem_of_mapClusterPt hcl
      (Filter.Eventually.of_forall fun n ↦
        apollonianPSFunctional_nonneg
          (lt_add_of_pos_right apollonianCriticalExponent
            (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))) f hf)
  · have heval : Continuous (fun φ : WeakDual ℝ C(OnePoint ℂ, ℝ) ↦ φ 1) :=
      WeakDual.continuous_eval continuous_id 1
    have hcl : MapClusterPt (μ 1) atTop (fun n ↦ seq n 1) :=
      hclust.map heval.continuousAt tendsto_map
    have hclosed : IsClosed ({(1 : ℝ)} : Set ℝ) := isClosed_singleton
    exact Set.mem_singleton_iff.mp (hclosed.mem_of_mapClusterPt hcl
      (Filter.Eventually.of_forall fun n ↦
        apollonianPSFunctional_one
          (lt_add_of_pos_right apollonianCriticalExponent
            (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))))
  · intro f
    have heval : Continuous (fun φ : WeakDual ℝ C(OnePoint ℂ, ℝ) ↦ |φ f|) :=
      (WeakDual.continuous_eval continuous_id f).abs
    have hcl : MapClusterPt |μ f| atTop (fun n ↦ |seq n f|) :=
      hclust.map heval.continuousAt tendsto_map
    have hclosed : IsClosed (Set.Iic ‖f‖) := isClosed_Iic
    exact hclosed.mem_of_mapClusterPt hcl (Filter.Eventually.of_forall fun n ↦ by
      have h1 := (apollonianPSFunctional_norm_le_one
        (lt_add_of_pos_right apollonianCriticalExponent
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
      have h2 := ContinuousLinearMap.le_opNorm
        (apollonianPSFunctional (lt_add_of_pos_right apollonianCriticalExponent
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))) f
      rw [Real.norm_eq_abs] at h2
      exact h2.trans (mul_le_of_le_one_left (norm_nonneg f) h1))

/-! ### 4. Continuous Normalized Poisson Kernel on $\partial \mathbb{H}^3$ & Base Eigenfunction -/

private lemma h3NormPoissonKernel_tendsto_cocompact (p : H3Point) :
    Tendsto (fun ξ : ℂ ↦ h3NormPoissonKernel p ξ) (cocompact ℂ) (nhds p.r) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hr_pos : 0 < p.r := p.hr
  let M : ℝ := 2 * ‖p.z‖ + ‖p.z‖ ^ 2 + p.r ^ 2 + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let R : ℝ := max (2 * ‖p.z‖ + 1) (4 * p.r * M / ε + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * ‖p.z‖ + 1) (le_max_left _ _)
  have hmem : {ξ : ℂ | R ≤ ‖ξ‖} ∈ cocompact ℂ := by
    rw [Filter.mem_cocompact]
    refine ⟨Metric.closedBall (0 : ℂ) R, isCompact_closedBall 0 R, fun ξ hξ ↦ ?_⟩
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    exact hξ.le
  filter_upwards [hmem] with ξ hξ
  have hξ_ge : 2 * ‖p.z‖ + 1 ≤ ‖ξ‖ := le_trans (le_max_left _ _) hξ
  have hξ_ge1 : 1 ≤ ‖ξ‖ := by linarith [norm_nonneg p.z]
  have hξ_ge_eps : 4 * p.r * M / ε + 1 ≤ ‖ξ‖ := le_trans (le_max_right _ _) hξ
  have hdenom_pos : 0 < ‖p.z - ξ‖ ^ 2 + p.r ^ 2 := by positivity
  -- Explicit formula: h3NormPoissonKernel p ξ = p.r * (‖ξ‖^2 + 1) / (‖p.z - ξ‖^2 + p.r^2)
  have hformula : h3NormPoissonKernel p ξ = p.r * (‖ξ‖ ^ 2 + 1) / (‖p.z - ξ‖ ^ 2 + p.r ^ 2) := by
    dsimp only [h3NormPoissonKernel, h3PoissonKernel, h3Basepoint]
    simp only [zero_sub, norm_neg, one_pow]
    field_simp [hdenom_pos.ne', (show (0 : ℝ) < ‖ξ‖ ^ 2 + 1 by positivity).ne']
  rw [Real.dist_eq, hformula]
  have hsub_eq : p.r * (‖ξ‖ ^ 2 + 1) / (‖p.z - ξ‖ ^ 2 + p.r ^ 2) - p.r =
      p.r * ((‖ξ‖ ^ 2 + 1) - (‖p.z - ξ‖ ^ 2 + p.r ^ 2)) / (‖p.z - ξ‖ ^ 2 + p.r ^ 2) := by
    field_simp [hdenom_pos.ne']
  rw [hsub_eq, abs_div, abs_mul, abs_of_pos hr_pos, abs_of_pos hdenom_pos]
  -- Numerator bound: |‖ξ‖^2 + 1 - (‖p.z - ξ‖^2 + p.r^2)| ≤ M * ‖ξ‖
  have hnum_le : |(‖ξ‖ ^ 2 + 1) - (‖p.z - ξ‖ ^ 2 + p.r ^ 2)| ≤ M * ‖ξ‖ := by
    have htri_hi : ‖p.z - ξ‖ ≤ ‖p.z‖ + ‖ξ‖ := norm_sub_le p.z ξ
    have htri_lo : ‖ξ‖ - ‖p.z‖ ≤ ‖p.z - ξ‖ := by
      have := norm_sub_le (p.z - ξ) p.z
      have heq : ‖p.z - ξ - p.z‖ = ‖ξ‖ := by
        have : p.z - ξ - p.z = -ξ := by ring
        rw [this, norm_neg]
      linarith
    have hsq_hi : ‖p.z - ξ‖ ^ 2 ≤ (‖p.z‖ + ‖ξ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri_hi 2
    have hsq_lo : (‖ξ‖ - ‖p.z‖) ^ 2 ≤ ‖p.z - ξ‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) htri_lo 2
    rw [abs_le]
    dsimp only [M]
    constructor <;> nlinarith [norm_nonneg p.z, sq_nonneg p.r]
  -- Denominator lower bound: ‖ξ‖^2 / 4 ≤ ‖p.z - ξ‖^2 + p.r^2
  have hden_ge : ‖ξ‖ ^ 2 / 4 ≤ ‖p.z - ξ‖ ^ 2 + p.r ^ 2 := by
    have htri_lo : ‖ξ‖ / 2 ≤ ‖p.z - ξ‖ := by
      have := norm_sub_le (p.z - ξ) p.z
      have heq : ‖p.z - ξ - p.z‖ = ‖ξ‖ := by
        have : p.z - ξ - p.z = -ξ := by ring
        rw [this, norm_neg]
      linarith
    have hsq : (‖ξ‖ / 2) ^ 2 ≤ ‖p.z - ξ‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) htri_lo 2
    nlinarith [sq_nonneg p.r]
  have hξ_pos : 0 < ‖ξ‖ := by linarith
  calc p.r * |(‖ξ‖ ^ 2 + 1) - (‖p.z - ξ‖ ^ 2 + p.r ^ 2)| / (‖p.z - ξ‖ ^ 2 + p.r ^ 2)
      ≤ p.r * (M * ‖ξ‖) / (‖ξ‖ ^ 2 / 4) := by
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le hr_pos.le)
          (by positivity) hden_ge
    _ = 4 * p.r * M / ‖ξ‖ := by field_simp [hξ_pos.ne']
    _ < ε := by
        rw [div_lt_iff₀ hξ_pos]
        have h1 : 4 * p.r * M / ε < ‖ξ‖ := by linarith
        linarith [(div_lt_iff₀ hε).mp h1]

/-- Continuous extension of the normalized hyperbolic Poisson kernel $P_{\mathrm{norm}}(p, \cdot)$
to the Riemann sphere $\partial \mathbb{H}^3 = \mathrm{OnePoint}\ \mathbb{C}$, with value $p.r$
at $\infty$. -/
@[expose] noncomputable def h3NormPoissonSphere (p : H3Point) : C(OnePoint ℂ, ℝ) where
  toFun
    | none => p.r
    | some ξ => h3NormPoissonKernel p ξ
  continuous_toFun := by
    have hcont : Continuous (fun ξ : ℂ ↦ h3NormPoissonKernel p ξ) := by
      have heq : (fun ξ : ℂ ↦ h3NormPoissonKernel p ξ) =
          fun ξ ↦ p.r * (‖ξ‖ ^ 2 + 1) / (‖p.z - ξ‖ ^ 2 + p.r ^ 2) := by
        ext ξ
        dsimp only [h3NormPoissonKernel, h3PoissonKernel, h3Basepoint]
        simp only [zero_sub, norm_neg, one_pow]
        have hden_pos : 0 < ‖p.z - ξ‖ ^ 2 + p.r ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos p.hr)
        have hξ_pos : 0 < ‖ξ‖ ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos
        field_simp [hden_pos.ne', hξ_pos.ne']
      rw [heq]
      refine Continuous.div (continuous_const.mul ((continuous_norm.pow 2).add continuous_const))
        (((continuous_const.sub continuous_id).norm.pow 2).add continuous_const) fun ξ ↦ ?_
      exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos p.hr)).ne'
    rw [continuous_iff_continuousAt]
    intro x
    cases x with
    | infty =>
      rw [OnePoint.continuousAt_infty]
      intro s hs
      have hmem := Filter.mem_cocompact.mp (h3NormPoissonKernel_tendsto_cocompact p hs)
      rcases hmem with ⟨t, ht_comp, ht_sub⟩
      exact ⟨t, ht_comp.isClosed, ht_comp, ht_sub⟩
    | coe ξ =>
      rw [OnePoint.continuousAt_coe]
      exact hcont.continuousAt

theorem h3NormPoissonSphere_pos (p : H3Point) (x : OnePoint ℂ) :
    0 < h3NormPoissonSphere p x := by
  cases x with
  | infty => exact p.hr
  | coe ξ => exact h3NormPoissonKernel_pos p ξ

/-- The continuous function $\xi \mapsto P_{\mathrm{norm}}(p, \xi)^s$ on $\partial \mathbb{H}^3$. -/
@[expose] noncomputable def h3NormPoissonSphereRpow (p : H3Point) (s : ℝ) : C(OnePoint ℂ, ℝ) where
  toFun x := (h3NormPoissonSphere p x) ^ s
  continuous_toFun :=
    (h3NormPoissonSphere p).continuous.rpow continuous_const fun x ↦
      Or.inl (h3NormPoissonSphere_pos p x).ne'

/-- **Patterson–Sullivan Base Eigenfunction on $\mathbb{H}^3$**:
$$\varphi_{\mu, s}(p) = \mu\!\left(P_{\mathrm{norm}}(p, \cdot)^s\right).$$ -/
@[expose] noncomputable def pattersonEigenfunction (μ : WeakDual ℝ C(OnePoint ℂ, ℝ))
    (s : ℝ) (p : H3Point) : ℝ :=
  μ (h3NormPoissonSphereRpow p s)

theorem pattersonEigenfunction_basepoint (μ : WeakDual ℝ C(OnePoint ℂ, ℝ))
    (h1 : μ 1 = 1) (s : ℝ) :
    pattersonEigenfunction μ s h3Basepoint = 1 := by
  have heq : h3NormPoissonSphereRpow h3Basepoint s = 1 := by
    ext x
    cases x with
    | infty => simp [h3NormPoissonSphereRpow, h3NormPoissonSphere, h3Basepoint]
    | coe ξ =>
      simp [h3NormPoissonSphereRpow, h3NormPoissonSphere, h3NormPoissonKernel_basepoint]
  dsimp only [pattersonEigenfunction]
  rw [heq, h1]

/-- For every positive probability Radon functional $\mu$ on $\partial \mathbb{H}^3$, the
Patterson–Sullivan base eigenfunction $\varphi_{\mu, s}(p)$ is strictly positive everywhere on
$\mathbb{H}^3$. -/
theorem pattersonEigenfunction_pos (μ : WeakDual ℝ C(OnePoint ℂ, ℝ))
    (hnn : ∀ f : C(OnePoint ℂ, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ μ f)
    (h1 : μ 1 = 1) (s : ℝ) (p : H3Point) :
    0 < pattersonEigenfunction μ s p := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (h3NormPoissonSphereRpow p s).continuous.continuousOn
  let m : ℝ := h3NormPoissonSphereRpow p s x₀
  have hm_pos : 0 < m := by
    dsimp only [m, h3NormPoissonSphereRpow]
    exact Real.rpow_pos_of_pos (h3NormPoissonSphere_pos p x₀) s
  have hdiff_nn : ∀ x : OnePoint ℂ,
      0 ≤ (h3NormPoissonSphereRpow p s - m • (1 : C(OnePoint ℂ, ℝ))) x :=
    fun x ↦ by
      simp only [sub_apply, smul_apply, one_apply,
        smul_eq_mul, mul_one, sub_nonneg]
      exact hx₀ (Set.mem_univ x)
  have hμ_ge := hnn _ hdiff_nn
  rw [map_sub, map_smul, h1, smul_eq_mul, mul_one] at hμ_ge
  dsimp only [pattersonEigenfunction]
  linarith

end Papers.arxiv_1205_4416
