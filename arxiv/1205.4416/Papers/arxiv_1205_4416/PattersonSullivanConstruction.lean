/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.PattersonWeight
public import Papers.arxiv_1205_4416.HyperbolicBallCompact
public import Papers.arxiv_1205_4416.PattersonSullivanEigenfunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Patterson–Sullivan Conformal Density and Base Eigenfunction

Completes Patterson's 1976 construction unconditionally (with no divergence-type assumption) for the
Apollonian spin group `apollonianSpinGroupComplex = apollonianSpinGroup.map sl2GaussianToComplex`
at its critical exponent $\delta = \mathrm{apollonianCriticalExponent}$:
- `apollonianSpinGroupComplex`: the Apollonian spin subgroup inside $\mathrm{SL}_2(\mathbb{C})$,
- `exists_apollonian_conformalDensity`: constructs a positive unit-mass Radon functional
  $\mu \in \mathrm{WeakDual}\ \mathbb{R}\ C(\partial \mathbb{H}^3, \mathbb{R})$ satisfying the
  exact $\delta$-conformal density law `IsConformalDensity apollonianSpinGroupComplex δ μ`, and
- `exists_apollonian_pattersonSullivan_eigenfunction`: constructs the positive
  $\Gamma$-invariant Laplace–Beltrami base eigenfunction $\varphi_0 : \mathbb{H}^3 \to \mathbb{R}$
  with $\varphi_0(j) = 1$, $\varphi_0 > 0$, $\varphi_0(g \cdot p) = \varphi_0(p)$ for all
  $g \in \Gamma$, and $\Delta_{\mathbb{H}^3} \varphi_0(p) = \delta(2 - \delta)\,\varphi_0(p)$.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Filter Topology Matrix Finset

/-- The Apollonian spin group embedded as a subgroup of $\mathrm{SL}_2(\mathbb{C})$. -/
@[expose] noncomputable def apollonianSpinGroupComplex :
    Subgroup (SpecialLinearGroup (Fin 2) ℂ) :=
  apollonianSpinGroup.map sl2GaussianToComplex

/-! ### 1. $h$-Weighted Orbit Functionals on the Compact Ball `H3Ball` -/

private lemma ballWeighted_summable {s : ℝ} (hs : apollonianCriticalExponent < s)
    (F : C(H3Ball, ℝ)) :
    Summable (fun γ : apollonianSpinGroup ↦
      pattersonWeightedTerm s γ *
        F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))) := by
  have hbase := (apollonianWeightedPoincare_summable hs).mul_right ‖F‖
  refine Summable.of_norm_bounded hbase fun γ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pattersonWeightedTerm_pos s γ)]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm F _)
    (pattersonWeightedTerm_pos s γ).le

private noncomputable def apollonianBallFunctional {s : ℝ} (hs : apollonianCriticalExponent < s) :
    StrongDual ℝ C(H3Ball, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun F ↦
        (∑' γ : apollonianSpinGroup,
          pattersonWeightedTerm s γ *
            F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))) /
        apollonianWeightedPoincare s
      map_add' := fun F G ↦ by
        simp only [add_apply, mul_add]
        rw [(ballWeighted_summable hs F).tsum_add (ballWeighted_summable hs G), add_div]
      map_smul' := fun c F ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        have hrew : (fun γ : apollonianSpinGroup ↦
            pattersonWeightedTerm s γ *
              (c * F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint)))) =
            fun γ ↦ c * (pattersonWeightedTerm s γ *
              F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))) := by
          ext γ; ring
        rw [hrew, tsum_mul_left, mul_div_assoc] }
    1
    (fun F ↦ by
      have hP_pos : 0 < apollonianWeightedPoincare s := apollonianWeightedPoincare_pos hs
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Real.norm_eq_abs, abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos]
      have hsum_F := ballWeighted_summable hs F
      have hsum_bd := (apollonianWeightedPoincare_summable hs).mul_right ‖F‖
      have hle : ‖∑' γ : apollonianSpinGroup,
            pattersonWeightedTerm s γ *
              F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))‖ ≤
          ∑' γ : apollonianSpinGroup, pattersonWeightedTerm s γ * ‖F‖ := by
        calc ‖∑' γ : apollonianSpinGroup,
                pattersonWeightedTerm s γ *
                  F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))‖
            ≤ ∑' γ : apollonianSpinGroup,
                ‖pattersonWeightedTerm s γ *
                  F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))‖ :=
              norm_tsum_le_tsum_norm hsum_F.norm
          _ ≤ ∑' γ : apollonianSpinGroup, pattersonWeightedTerm s γ * ‖F‖ :=
              hsum_F.norm.tsum_le_tsum (fun γ ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pattersonWeightedTerm_pos s γ)]
                exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm F _)
                  (pattersonWeightedTerm_pos s γ).le) hsum_bd
      rw [tsum_mul_right] at hle
      simpa [Real.norm_eq_abs, mul_comm, apollonianWeightedPoincare] using hle)

private lemma apollonianBallFunctional_nonneg {s : ℝ} (hs : apollonianCriticalExponent < s)
    (F : C(H3Ball, ℝ)) (hF : ∀ w, 0 ≤ F w) :
    0 ≤ apollonianBallFunctional hs F := by
  dsimp only [apollonianBallFunctional, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact div_nonneg (tsum_nonneg fun γ ↦ mul_nonneg (pattersonWeightedTerm_pos s γ).le (hF _))
    (apollonianWeightedPoincare_pos hs).le

private lemma apollonianBallFunctional_one {s : ℝ} (hs : apollonianCriticalExponent < s) :
    apollonianBallFunctional hs 1 = 1 := by
  dsimp only [apollonianBallFunctional, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  simp only [one_apply, mul_one]
  exact div_self (apollonianWeightedPoincare_pos hs).ne'

private lemma apollonianBallFunctional_norm_le_one {s : ℝ} (hs : apollonianCriticalExponent < s) :
    ‖apollonianBallFunctional hs‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ### 2. Tail Support on $\partial \mathbb{H}^3$ -/

private lemma exists_boundary_collar {F : C(H3Ball, ℝ)}
    (hvan : ∀ x : OnePoint ℂ, F (sphereToBall x) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ w : H3Ball, 1 - h3BallNormSq w < η → |F w| ≤ ε := by
  by_contra h
  push Not at h
  have hseq : ∀ k : ℕ, ∃ w : H3Ball, 1 - h3BallNormSq w < 1 / ((k : ℝ) + 1) ∧ ε < |F w| :=
    fun k ↦ h (1 / ((k : ℝ) + 1)) (by positivity)
  choose w hw_norm hw_F using hseq
  obtain ⟨w₀, _, hclust⟩ := isCompact_univ.exists_mapClusterPt_of_frequently
    (l := (atTop : Filter ℕ)) (Filter.Frequently.of_forall fun k ↦ Set.mem_univ (w k))
  have hnorm_eq : h3BallNormSq w₀ = 1 := by
    have hcl : MapClusterPt (1 - h3BallNormSq w₀) atTop (fun k ↦ 1 - h3BallNormSq (w k)) :=
      hclust.map (continuous_const.sub continuous_h3BallNormSq).continuousAt tendsto_map
    have hle0 : 1 - h3BallNormSq w₀ ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hnhds : Set.Ioi ((1 - h3BallNormSq w₀) / 2) ∈ 𝓝 (1 - h3BallNormSq w₀) :=
        Ioi_mem_nhds (half_lt_self hgt)
      have hfreq : ∃ᶠ k in atTop, (1 - h3BallNormSq w₀) / 2 < 1 - h3BallNormSq (w k) := by
        rw [MapClusterPt] at hcl
        exact (clusterPt_iff_frequently.mp hcl) _ hnhds
      have hev : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) ≤ (1 - h3BallNormSq w₀) / 2 :=
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iic_mem_nhds (half_pos hgt))
      obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
      linarith [hw_norm k]
    linarith [h3BallNormSq_le_one w₀]
  obtain ⟨x, hx⟩ := exists_sphereToBall_of_normSq_eq_one w₀ hnorm_eq
  have hF0 : |F w₀| = 0 := by rw [← hx, hvan x, abs_zero]
  have hcl_F : MapClusterPt |F w₀| atTop (fun k ↦ |F (w k)|) :=
    hclust.map (F.continuous.abs).continuousAt tendsto_map
  have hge : ε ≤ |F w₀| := isClosed_Ici.mem_of_mapClusterPt hcl_F
    (Filter.Eventually.of_forall fun k ↦ (hw_F k).le)
  linarith

private lemma apollonianSpinBall_finset (R : ℝ) :
    ∃ B : Finset apollonianSpinGroup,
      ∀ γ : apollonianSpinGroup,
        h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint ≤ R ↔ γ ∈ B := by
  classical
  let emb : {g // g ∈ apollonianSpinBall R} ↪ apollonianSpinGroup :=
    ⟨fun g ↦ ⟨g.val, ((mem_apollonianSpinBall R g.val).mp g.property).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : apollonianSpinGroup ↦ x.val) h)⟩
  refine ⟨(apollonianSpinBall R).attach.map emb, fun γ ↦ ?_⟩
  constructor
  · intro hle
    have hmem : γ.val ∈ apollonianSpinBall R :=
      (mem_apollonianSpinBall R γ.val).mpr ⟨hle, γ.property⟩
    refine Finset.mem_map.mpr ⟨⟨γ.val, hmem⟩, Finset.mem_attach _ _, rfl⟩
  · intro hmem
    obtain ⟨⟨g, hg⟩, _, heq⟩ := Finset.mem_map.mp hmem
    have hg_eq : g = γ.val := congrArg (fun x : apollonianSpinGroup ↦ x.val) heq
    subst hg_eq
    exact ((mem_apollonianSpinBall R γ.val).mp hg).1

private lemma apollonianBallFunctional_vanish_boundary_tendsto (F : C(H3Ball, ℝ))
    (hvan : ∀ x : OnePoint ℂ, F (sphereToBall x) = 0) :
    Tendsto (fun n : ℕ ↦ apollonianBallFunctional
      (lt_add_of_pos_right apollonianCriticalExponent
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))) F) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hcollar⟩ := exists_boundary_collar hvan (half_pos hε)
  let R : ℝ := max (Real.log (4 / η) + 1) 0
  obtain ⟨B, hB⟩ := apollonianSpinBall_finset R
  -- Uniform upper bound on the finite ball `B` for all `n` (since `s_n > δ > 0`)
  let C_B : ℝ := ∑ γ ∈ B, pattersonSlowWeight R * ‖F‖
  have hP_large : ∀ᶠ n : ℕ in atTop,
      2 * (C_B + 1) / ε < apollonianWeightedPoincare
        (apollonianCriticalExponent + 1 / ((n : ℝ) + 1)) :=
    (Filter.tendsto_atTop.mp apollonianWeightedPoincare_tendsto_atTop
      (2 * (C_B + 1) / ε + 1)).mono fun n hn ↦ by linarith
  filter_upwards [hP_large] with n hn
  set s := apollonianCriticalExponent + 1 / ((n : ℝ) + 1)
  have hs : apollonianCriticalExponent < s := lt_add_of_pos_right _ (by positivity)
  have hs_pos : 0 < s := by
    have hδ_pos : 0 < apollonianCriticalExponent :=
      lt_of_lt_of_le apollonianCriticalExponent_bounds.1 apollonianCriticalExponent_bounds.2.1
    linarith
  have hP_pos : 0 < apollonianWeightedPoincare s := apollonianWeightedPoincare_pos hs
  rw [Real.dist_eq, sub_zero]
  dsimp only [apollonianBallFunctional, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [abs_div, abs_of_pos hP_pos]
  -- Split `|∑' γ, w_h(s, γ) * F(γ)|` into `γ ∈ B` and `γ ∉ B`
  have hsum_F := ballWeighted_summable hs F
  have hbound_term : ∀ γ : apollonianSpinGroup,
      ‖pattersonWeightedTerm s γ *
        F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))‖ ≤
      (if γ ∈ B then pattersonSlowWeight R * ‖F‖ else 0) +
        (ε / 2) * pattersonWeightedTerm s γ := by
    intro γ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pattersonWeightedTerm_pos s γ)]
    by_cases hγ : γ ∈ B
    · simp only [hγ, ↓reduceIte]
      have hd_le : h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint ≤ R :=
        (hB γ).mpr hγ
      have hd_nn : 0 ≤ h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint :=
        h3Dist_nonneg _ _
      have hw_le : pattersonWeightedTerm s γ ≤ pattersonSlowWeight R := by
        dsimp only [pattersonWeightedTerm, pattersonWeight]
        have h1 : pattersonSlowWeight
            (h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint) ≤
            pattersonSlowWeight R := pattersonSlowWeight_mono hd_le
        have h2 : Real.exp
            (-s * h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint)
            ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc pattersonSlowWeight _ * Real.exp _
            ≤ pattersonSlowWeight R * 1 :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (pattersonSlowWeight_pos R).le
          _ = pattersonSlowWeight R := mul_one _
      have hterm1 : pattersonWeightedTerm s γ *
            |F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))| ≤
          pattersonSlowWeight R * ‖F‖ :=
        mul_le_mul hw_le (ContinuousMap.norm_coe_le_norm F _) (abs_nonneg _)
          (pattersonSlowWeight_pos R).le
      have hterm2 : 0 ≤ (ε / 2) * pattersonWeightedTerm s γ :=
        mul_nonneg (by positivity) (pattersonWeightedTerm_pos s γ).le
      linarith
    · simp only [hγ, ↓reduceIte, zero_add]
      have hd_gt : R < h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint := by
        by_contra hle; push Not at hle; exact hγ ((hB γ).mp hle)
      have hdist_gt : Real.log (4 / η) <
          h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint := by
        have : Real.log (4 / η) + 1 ≤ R := le_max_left _ _
        linarith
      have hcollar_γ : 1 - h3BallNormSq
          (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint)) < η := by
        have h1 := one_sub_h3BallNormSq_h3ToBall_le
          (h3Act (sl2GaussianToComplex γ.val) h3Basepoint)
        have h2 : Real.exp (-h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint) <
            η / 4 := by
          rw [Real.exp_neg, ← one_div]
          have hexp_gt : 4 / η <
              Real.exp (h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint) := by
            rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 / η)]
            exact Real.exp_lt_exp.mpr hdist_gt
          rw [div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
          have := (div_lt_iff₀ hη).mp hexp_gt
          linarith
        linarith
      have hF_le : |F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))| ≤ ε / 2 :=
        hcollar _ hcollar_γ
      have hmul := mul_le_mul_of_nonneg_left hF_le (pattersonWeightedTerm_pos s γ).le
      linarith
  have hsum_fin : Summable (fun γ : apollonianSpinGroup ↦
      if γ ∈ B then pattersonSlowWeight R * ‖F‖ else 0) :=
    summable_of_ne_finset_zero (s := B) fun γ hγ ↦ by simp [hγ]
  have hsum_rhs : Summable (fun γ : apollonianSpinGroup ↦
      (if γ ∈ B then pattersonSlowWeight R * ‖F‖ else 0) +
        (ε / 2) * pattersonWeightedTerm s γ) :=
    hsum_fin.add ((apollonianWeightedPoincare_summable hs).mul_left (ε / 2))
  have htsum_le : |∑' γ : apollonianSpinGroup,
        pattersonWeightedTerm s γ *
          F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))| ≤
      C_B + (ε / 2) * apollonianWeightedPoincare s := by
    calc |∑' γ : apollonianSpinGroup,
            pattersonWeightedTerm s γ *
              F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))|
        = ‖∑' γ : apollonianSpinGroup,
            pattersonWeightedTerm s γ *
              F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' γ : apollonianSpinGroup,
            ‖pattersonWeightedTerm s γ *
              F (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))‖ :=
          norm_tsum_le_tsum_norm hsum_F.norm
      _ ≤ ∑' γ : apollonianSpinGroup,
            ((if γ ∈ B then pattersonSlowWeight R * ‖F‖ else 0) +
              (ε / 2) * pattersonWeightedTerm s γ) :=
          hsum_F.norm.tsum_le_tsum hbound_term hsum_rhs
      _ = (∑' γ : apollonianSpinGroup, if γ ∈ B then pattersonSlowWeight R * ‖F‖ else 0) +
            ∑' γ : apollonianSpinGroup, (ε / 2) * pattersonWeightedTerm s γ :=
          hsum_fin.tsum_add ((apollonianWeightedPoincare_summable hs).mul_left (ε / 2))
      _ = C_B + (ε / 2) * apollonianWeightedPoincare s := by
          rw [tsum_eq_sum (s := B) (fun γ hγ ↦ by simp [hγ]), tsum_mul_left]
          congr 1
          exact Finset.sum_congr rfl fun γ hγ ↦ by simp [hγ]
  have hCB_lt : C_B / apollonianWeightedPoincare s < ε / 2 := by
    rw [div_lt_iff₀ hP_pos]
    have hmul := (div_lt_iff₀ hε).mp hn
    have hCB_nn : 0 ≤ C_B := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pattersonSlowWeight_pos R).le (norm_nonneg F)
    linarith
  rw [div_lt_iff₀ hP_pos]
  have : C_B < (ε / 2) * apollonianWeightedPoincare s := (div_lt_iff₀ hP_pos).mp hCB_lt
  linarith

/-! ### 3. Asymptotic Conformal Invariance of $\nu_{s_n}$ -/

private lemma cosh_ratio_eq_exp_ratio (d₁ d₂ : ℝ) :
    Real.exp (-d₁) * (Real.cosh d₁ / Real.cosh d₂) =
      Real.exp (-d₂) * ((1 + Real.exp (-2 * d₁)) / (1 + Real.exp (-2 * d₂))) := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp d₁ + Real.exp (-d₁) = Real.exp d₁ * (1 + Real.exp (-2 * d₁)) := by
    rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
  have h2 : Real.exp d₂ + Real.exp (-d₂) = Real.exp d₂ * (1 + Real.exp (-2 * d₂)) := by
    rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
  have he1 : Real.exp d₁ ≠ 0 := (Real.exp_pos d₁).ne'
  have he2 : Real.exp d₂ ≠ 0 := (Real.exp_pos d₂).ne'
  have hden2 : 1 + Real.exp (-2 * d₂) ≠ 0 := (by positivity : (0 : ℝ) < 1 + Real.exp (-2 * d₂)).ne'
  have hprod1 : Real.exp (-d₁) * Real.exp d₁ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hprod2 : Real.exp (-d₂) * Real.exp d₂ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1, h2]
  field_simp [he1, he2, hden2]
  rw [hprod1, mul_comm, hprod2]

private lemma apollonianBallFunctional_conformal_tendsto (g : apollonianSpinGroup)
    (F : C(H3Ball, ℝ)) :
    let g_c := sl2GaussianToComplex g.val
    let G : C(H3Ball, ℝ) :=
      h3BallPoissonRatioRpow (h3Act g_c⁻¹ h3Basepoint) apollonianCriticalExponent *
        F.comp (h3BallAct g_c)
    Tendsto (fun n : ℕ ↦
      apollonianBallFunctional
        (lt_add_of_pos_right apollonianCriticalExponent
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))) G -
      apollonianBallFunctional
        (lt_add_of_pos_right apollonianCriticalExponent
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))) F) atTop (𝓝 0) := by
  intro g_c G
  set δ := apollonianCriticalExponent
  have hδ_pos : 0 < δ :=
    lt_of_lt_of_le apollonianCriticalExponent_bounds.1 apollonianCriticalExponent_bounds.2.1
  set B_g : ℝ := h3Dist (h3Act g_c⁻¹ h3Basepoint) h3Basepoint
  have hBg_nn : 0 ≤ B_g := h3Dist_nonneg _ _
  -- For any η ∈ Γ, let d₁(η) = d(g⁻¹ η j, j) and d₂(η) = d(η j, j); then |d₁ - d₂| ≤ B_g
  have hdist_diff : ∀ η : apollonianSpinGroup,
      |h3Dist (h3Act (sl2GaussianToComplex (g⁻¹ * η).val) h3Basepoint) h3Basepoint -
        h3Dist (h3Act (sl2GaussianToComplex η.val) h3Basepoint) h3Basepoint| ≤ B_g := by
    intro η
    have hact_eq : h3Act (sl2GaussianToComplex (g⁻¹ * η).val) h3Basepoint =
        h3Act g_c⁻¹ (h3Act (sl2GaussianToComplex η.val) h3Basepoint) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, h3Act_mul, g_c]
    rw [hact_eq]
    have hisom : h3Dist (h3Act g_c⁻¹ (h3Act (sl2GaussianToComplex η.val) h3Basepoint))
        (h3Act g_c⁻¹ h3Basepoint) =
        h3Dist (h3Act (sl2GaussianToComplex η.val) h3Basepoint) h3Basepoint :=
      h3Dist_h3Act g_c⁻¹ _ _
    have htri1 := h3Dist_triangle (h3Act g_c⁻¹ (h3Act (sl2GaussianToComplex η.val) h3Basepoint))
      (h3Act g_c⁻¹ h3Basepoint) h3Basepoint
    have htri2 := h3Dist_triangle (h3Act g_c⁻¹ (h3Act (sl2GaussianToComplex η.val) h3Basepoint))
      h3Basepoint (h3Act g_c⁻¹ h3Basepoint)
    rw [h3Dist_symm h3Basepoint (h3Act g_c⁻¹ h3Basepoint)] at htri2
    rw [hisom] at htri1 htri2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Pick small τ > 0 so that |exp(±3 τ) - 1| ≤ ε / (2 * (‖F‖ + 1))
  let θ : ℝ := min (1 / 2) (ε / (12 * (‖F‖ + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  have hexp_close : ∀ x : ℝ, |x| ≤ θ → |Real.exp x - 1| ≤ 2 * θ := by
    intro x hx
    rw [abs_le] at hx ⊢
    have hup : Real.exp x - 1 ≤ 2 * θ := by
      have h1 : Real.exp x ≤ Real.exp θ := Real.exp_le_exp.mpr hx.2
      have h2 : Real.exp θ ≤ 1 + 2 * θ := by
        have := Real.exp_bound (show |θ| ≤ 1 by rw [abs_of_pos hθ_pos]; linarith) (n := 1)
          (by norm_num)
        simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          pow_one, Nat.factorial_one] at this
        have habs := (abs_le.mp this).2
        have h3 : θ * (2 / 1) = 2 * θ := by ring
        nlinarith [abs_of_pos hθ_pos]
      linarith
    have hlo : -(2 * θ) ≤ Real.exp x - 1 := by
      have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      linarith
    exact ⟨hlo, hup⟩
  -- 1. Choose R_h for slowly varying h: |log(h(d₁)/h(d₂))| ≤ θ/3 for d₂ ≥ R_h
  let ε_h : ℝ := (θ / 3) / (B_g + 1)
  have hεh_pos : 0 < ε_h := by positivity
  obtain ⟨R_h, hRh_nn, hRh⟩ := pattersonSlowWeight_ratio_close hεh_pos hBg_nn
  -- 2. Choose R_c so that for d₂ ≥ R_c, δ * |log((1+e^{-2d₁})/(1+e^{-2d₂}))| ≤ θ/3
  let R_c : ℝ := max (R_h) (B_g + Real.log (3 * δ / θ + 1) / 2 + 1)
  have hRc_nn : 0 ≤ R_c := le_trans hRh_nn (le_max_left _ _)
  obtain ⟨B, hB⟩ := apollonianSpinBall_finset R_c
  -- Uniform bound on finite ball B for the difference of terms
  let C_G : ℝ := ‖G‖
  let C_F : ℝ := ‖F‖
  let C_B : ℝ := ∑ η ∈ B,
    (pattersonSlowWeight (R_c + B_g) * C_G + pattersonSlowWeight R_c * C_F)
  -- 3. For large n: (s_n - δ) * B_g ≤ θ/3 and P_h(s_n) > 2 * (C_B + 1) / ε
  have hsmall_s : ∀ᶠ n : ℕ in atTop, (1 / ((n : ℝ) + 1)) * B_g ≤ θ / 3 := by
    have htend : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * B_g) atTop (𝓝 (0 * B_g)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const B_g
    rw [zero_mul] at htend
    exact htend.eventually (Iic_mem_nhds (by positivity))
  have hP_large : ∀ᶠ n : ℕ in atTop,
      2 * (C_B + 1) / ε < apollonianWeightedPoincare (δ + 1 / ((n : ℝ) + 1)) :=
    (Filter.tendsto_atTop.mp apollonianWeightedPoincare_tendsto_atTop
      (2 * (C_B + 1) / ε + 1)).mono fun n hn ↦ by linarith
  filter_upwards [hsmall_s, hP_large] with n hsn hPn
  set s := δ + 1 / ((n : ℝ) + 1)
  have hs : δ < s := lt_add_of_pos_right _ (by positivity)
  have hP_pos : 0 < apollonianWeightedPoincare s := apollonianWeightedPoincare_pos hs
  -- Reindex the G-sum by `γ = g⁻¹ * η` via `Equiv.mulLeft g⁻¹`
  have hreindex : (∑' γ : apollonianSpinGroup,
        pattersonWeightedTerm s γ *
          G (h3ToBall (h3Act (sl2GaussianToComplex γ.val) h3Basepoint))) =
      ∑' η : apollonianSpinGroup,
        pattersonWeightedTerm s (g⁻¹ * η) *
          G (h3ToBall (h3Act (sl2GaussianToComplex (g⁻¹ * η).val) h3Basepoint)) :=
    (Equiv.mulLeft g⁻¹).tsum_eq _ |>.symm
  have hsum_G_re : Summable (fun η : apollonianSpinGroup ↦
      pattersonWeightedTerm s (g⁻¹ * η) *
        G (h3ToBall (h3Act (sl2GaussianToComplex (g⁻¹ * η).val) h3Basepoint))) :=
    (Equiv.mulLeft g⁻¹).summable_iff.mpr (ballWeighted_summable hs G)
  have hsum_F := ballWeighted_summable hs F
  rw [Real.dist_eq, sub_zero]
  dsimp only [apollonianBallFunctional, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [hreindex, ← sub_div, ← hsum_G_re.tsum_sub hsum_F, abs_div, abs_of_pos hP_pos]
  -- Bound each term `|w_h(s, g⁻¹ η) G(g⁻¹ η j) - w_h(s, η) F(η j)|`
  have hterm_bd : ∀ η : apollonianSpinGroup,
      ‖pattersonWeightedTerm s (g⁻¹ * η) *
          G (h3ToBall (h3Act (sl2GaussianToComplex (g⁻¹ * η).val) h3Basepoint)) -
        pattersonWeightedTerm s η *
          F (h3ToBall (h3Act (sl2GaussianToComplex η.val) h3Basepoint))‖ ≤
      (if η ∈ B then pattersonSlowWeight (R_c + B_g) * C_G + pattersonSlowWeight R_c * C_F
        else 0) + (ε / 2) * pattersonWeightedTerm s η := by
    intro η
    rw [Real.norm_eq_abs]
    set d₁ := h3Dist (h3Act (sl2GaussianToComplex (g⁻¹ * η).val) h3Basepoint) h3Basepoint
    set d₂ := h3Dist (h3Act (sl2GaussianToComplex η.val) h3Basepoint) h3Basepoint
    have hd1_nn : 0 ≤ d₁ := h3Dist_nonneg _ _
    have hd2_nn : 0 ≤ d₂ := h3Dist_nonneg _ _
    have hdiff := hdist_diff η
    by_cases hη : η ∈ B
    · simp only [hη, ↓reduceIte]
      have hd2_le : d₂ ≤ R_c := (hB η).mpr hη
      have hd1_le : d₁ ≤ R_c + B_g := by linarith [(abs_le.mp hdiff).2]
      have hw1_le : pattersonWeightedTerm s (g⁻¹ * η) ≤ pattersonSlowWeight (R_c + B_g) := by
        dsimp only [pattersonWeightedTerm, pattersonWeight]
        have h1 : pattersonSlowWeight d₁ ≤ pattersonSlowWeight (R_c + B_g) :=
          pattersonSlowWeight_mono hd1_le
        have h2 : Real.exp (-s * d₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc pattersonSlowWeight d₁ * Real.exp (-s * d₁)
            ≤ pattersonSlowWeight (R_c + B_g) * 1 :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (pattersonSlowWeight_pos _).le
          _ = pattersonSlowWeight (R_c + B_g) := mul_one _
      have hw2_le : pattersonWeightedTerm s η ≤ pattersonSlowWeight R_c := by
        dsimp only [pattersonWeightedTerm, pattersonWeight]
        have h1 : pattersonSlowWeight d₂ ≤ pattersonSlowWeight R_c :=
          pattersonSlowWeight_mono hd2_le
        have h2 : Real.exp (-s * d₂) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc pattersonSlowWeight d₂ * Real.exp (-s * d₂)
            ≤ pattersonSlowWeight R_c * 1 :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (pattersonSlowWeight_pos _).le
          _ = pattersonSlowWeight R_c := mul_one _
      have h1 : |pattersonWeightedTerm s (g⁻¹ * η) *
            G (h3ToBall (h3Act (sl2GaussianToComplex (g⁻¹ * η).val) h3Basepoint))| ≤
          pattersonSlowWeight (R_c + B_g) * C_G := by
        rw [abs_mul, abs_of_pos (pattersonWeightedTerm_pos s _)]
        exact mul_le_mul hw1_le (ContinuousMap.norm_coe_le_norm G _) (abs_nonneg _)
          (pattersonSlowWeight_pos _).le
      have h2 : |pattersonWeightedTerm s η *
            F (h3ToBall (h3Act (sl2GaussianToComplex η.val) h3Basepoint))| ≤
          pattersonSlowWeight R_c * C_F := by
        rw [abs_mul, abs_of_pos (pattersonWeightedTerm_pos s _)]
        exact mul_le_mul hw2_le (ContinuousMap.norm_coe_le_norm F _) (abs_nonneg _)
          (pattersonSlowWeight_pos _).le
      have htri := abs_sub
        (pattersonWeightedTerm s (g⁻¹ * η) *
          G (h3ToBall (h3Act (sl2GaussianToComplex (g⁻¹ * η).val) h3Basepoint)))
        (pattersonWeightedTerm s η *
          F (h3ToBall (h3Act (sl2GaussianToComplex η.val) h3Basepoint)))
      have hnn : 0 ≤ (ε / 2) * pattersonWeightedTerm s η :=
        mul_nonneg (by positivity) (pattersonWeightedTerm_pos s η).le
      linarith
    · -- Outside `B`: `d₂ > R_c`, use exact `cosh` ratio!
      simp only [hη, ↓reduceIte, zero_add]
      have hd2_gt : R_c < d₂ := by
        by_contra hle; push Not at hle; exact hη ((hB η).mp hle)
      have hd2_ge_Rh : R_h ≤ d₂ := le_trans (le_max_left _ _) hd2_gt.le
      have hd1_ge_log : Real.log (3 * δ / θ + 1) / 2 + 1 ≤ d₁ := by
        have h1 : B_g + Real.log (3 * δ / θ + 1) / 2 + 1 ≤ R_c := le_max_right _ _
        linarith [(abs_le.mp hdiff).1]
      have hd2_ge_log : Real.log (3 * δ / θ + 1) / 2 + 1 ≤ d₂ := by
        have h1 : B_g + Real.log (3 * δ / θ + 1) / 2 + 1 ≤ R_c := le_max_right _ _
        linarith
      -- Rewrite `G(Φ(g⁻¹ η j))` via `h3BallAct_h3ToBall` and `h3BallPoissonRatio_h3ToBall`
      have hact_cancel : h3BallAct g_c
          (h3ToBall (h3Act (sl2GaussianToComplex (g⁻¹ * η).val) h3Basepoint)) =
          h3ToBall (h3Act (sl2GaussianToComplex η.val) h3Basepoint) := by
        rw [h3BallAct_h3ToBall]
        congr 1
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, g_c,
          ← h3Act_mul, mul_inv_cancel_left]
      have hpoiss_eq : h3BallPoissonRatio (h3Act g_c⁻¹ h3Basepoint)
          (h3ToBall (h3Act (sl2GaussianToComplex (g⁻¹ * η).val) h3Basepoint)) =
          Real.cosh d₁ / Real.cosh d₂ := by
        rw [h3BallPoissonRatio_h3ToBall]
        congr 1
        have hact_eq : h3Act (sl2GaussianToComplex (g⁻¹ * η).val) h3Basepoint =
            h3Act g_c⁻¹ (h3Act (sl2GaussianToComplex η.val) h3Basepoint) := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, h3Act_mul, g_c]
        rw [hact_eq, h3Dist_h3Act g_c⁻¹]
      have hG_eq : G (h3ToBall (h3Act (sl2GaussianToComplex (g⁻¹ * η).val) h3Basepoint)) =
          (Real.cosh d₁ / Real.cosh d₂) ^ δ *
            F (h3ToBall (h3Act (sl2GaussianToComplex η.val) h3Basepoint)) := by
        simp only [G, h3BallPoissonRatioRpow, mul_apply, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk]
        rw [hpoiss_eq, hact_cancel]
      rw [hG_eq, ← mul_assoc, ← sub_mul, abs_mul]
      -- Compute the ratio `w_h(s, g⁻¹ η) * (cosh d₁ / cosh d₂)^δ / w_h(s, η)`
      set R_ratio : ℝ :=
        (pattersonSlowWeight d₁ / pattersonSlowWeight d₂) *
          Real.exp ((s - δ) * (d₂ - d₁)) *
          ((1 + Real.exp (-2 * d₁)) / (1 + Real.exp (-2 * d₂))) ^ δ
      have hfactor : pattersonWeightedTerm s (g⁻¹ * η) * (Real.cosh d₁ / Real.cosh d₂) ^ δ =
          R_ratio * pattersonWeightedTerm s η := by
        dsimp only [pattersonWeightedTerm, pattersonWeight, R_ratio]
        have hexp_d1 : Real.exp (-s * d₁) =
            Real.exp (-(s - δ) * d₁) * (Real.exp (-d₁)) ^ δ := by
          rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
        have hexp_d2 : Real.exp (-s * d₂) =
            Real.exp (-(s - δ) * d₂) * (Real.exp (-d₂)) ^ δ := by
          rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
        have hcosh_rpow : (Real.exp (-d₁)) ^ δ * (Real.cosh d₁ / Real.cosh d₂) ^ δ =
            (Real.exp (-d₂)) ^ δ *
              ((1 + Real.exp (-2 * d₁)) / (1 + Real.exp (-2 * d₂))) ^ δ := by
          rw [← Real.mul_rpow (Real.exp_pos _).le
                (div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le),
              ← Real.mul_rpow (Real.exp_pos _).le (by positivity),
              cosh_ratio_eq_exp_ratio]
        have hhh : pattersonSlowWeight d₁ / pattersonSlowWeight d₂ * pattersonSlowWeight d₂ =
            pattersonSlowWeight d₁ := div_mul_cancel₀ _ (pattersonSlowWeight_pos d₂).ne'
        have hexp_diff : Real.exp ((s - δ) * (d₂ - d₁)) * Real.exp (-(s - δ) * d₂) =
            Real.exp (-(s - δ) * d₁) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_d1, hexp_d2]
        calc pattersonSlowWeight d₁ * (Real.exp (-(s - δ) * d₁) * Real.exp (-d₁) ^ δ) *
              (Real.cosh d₁ / Real.cosh d₂) ^ δ
            = pattersonSlowWeight d₁ * Real.exp (-(s - δ) * d₁) *
                (Real.exp (-d₁) ^ δ * (Real.cosh d₁ / Real.cosh d₂) ^ δ) := by ring
          _ = pattersonSlowWeight d₁ * Real.exp (-(s - δ) * d₁) *
                (Real.exp (-d₂) ^ δ *
                  ((1 + Real.exp (-2 * d₁)) / (1 + Real.exp (-2 * d₂))) ^ δ) := by
                rw [hcosh_rpow]
          _ = (pattersonSlowWeight d₁ / pattersonSlowWeight d₂ * pattersonSlowWeight d₂) *
                (Real.exp ((s - δ) * (d₂ - d₁)) * Real.exp (-(s - δ) * d₂)) *
                (Real.exp (-d₂) ^ δ *
                  ((1 + Real.exp (-2 * d₁)) / (1 + Real.exp (-2 * d₂))) ^ δ) := by
                rw [hhh, hexp_diff]
          _ = (pattersonSlowWeight d₁ / pattersonSlowWeight d₂ * Real.exp ((s - δ) * (d₂ - d₁)) *
                ((1 + Real.exp (-2 * d₁)) / (1 + Real.exp (-2 * d₂))) ^ δ) *
                (pattersonSlowWeight d₂ * (Real.exp (-(s - δ) * d₂) * Real.exp (-d₂) ^ δ)) := by
                ring
      -- Show `Real.exp (-θ) ≤ R_ratio ≤ Real.exp θ`
      have h1_ratio : Real.exp (-(θ / 3)) ≤ pattersonSlowWeight d₁ / pattersonSlowWeight d₂ ∧
          pattersonSlowWeight d₁ / pattersonSlowWeight d₂ ≤ Real.exp (θ / 3) := by
        obtain ⟨hlo, hhi⟩ := hRh d₂ d₁ hd2_ge_Rh hdiff
        have hεB : ε_h * B_g ≤ θ / 3 := by
          dsimp only [ε_h]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        have hp2 := pattersonSlowWeight_pos d₂
        constructor
        · rw [le_div_iff₀ hp2]
          exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hp2.le).trans hlo
        · rw [div_le_iff₀ hp2]
          exact hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hεB) hp2.le)
      have h2_ratio : Real.exp (-(θ / 3)) ≤ Real.exp ((s - δ) * (d₂ - d₁)) ∧
          Real.exp ((s - δ) * (d₂ - d₁)) ≤ Real.exp (θ / 3) := by
        have hsd : s - δ = 1 / ((n : ℝ) + 1) := by dsimp only [s]; ring
        have habs : |(s - δ) * (d₂ - d₁)| ≤ θ / 3 := by
          rw [abs_mul, hsd, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)),
            abs_sub_comm]
          exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans hsn
        rw [abs_le] at habs
        exact ⟨Real.exp_le_exp.mpr habs.1, Real.exp_le_exp.mpr habs.2⟩
      have h3_ratio : Real.exp (-(θ / 3)) ≤
            ((1 + Real.exp (-2 * d₁)) / (1 + Real.exp (-2 * d₂))) ^ δ ∧
          ((1 + Real.exp (-2 * d₁)) / (1 + Real.exp (-2 * d₂))) ^ δ ≤ Real.exp (θ / 3) := by
        have hexp_small : ∀ d : ℝ, Real.log (3 * δ / θ + 1) / 2 + 1 ≤ d →
            Real.exp (-2 * d) ≤ θ / (3 * δ) := by
          intro d hd
          have h2d : Real.log (3 * δ / θ + 1) ≤ 2 * d := by linarith
          have hpos : 0 < 3 * δ / θ + 1 := by positivity
          have he : 3 * δ / θ + 1 ≤ Real.exp (2 * d) := by
            rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr h2d
          rw [show -2 * d = -(2 * d) by ring, Real.exp_neg, inv_eq_one_div,
            div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          have : 3 * δ / θ ≤ Real.exp (2 * d) := by linarith
          have := (div_le_iff₀ hθ_pos).mp this
          linarith
        have he1 := hexp_small d₁ hd1_ge_log
        have he2 := hexp_small d₂ hd2_ge_log
        have hup1 : 1 + Real.exp (-2 * d₁) ≤ Real.exp (θ / (3 * δ)) :=
          (by linarith : 1 + Real.exp (-2 * d₁) ≤ 1 + θ / (3 * δ)).trans
            (by linarith [Real.add_one_le_exp (θ / (3 * δ))])
        have hup2 : 1 + Real.exp (-2 * d₂) ≤ Real.exp (θ / (3 * δ)) :=
          (by linarith : 1 + Real.exp (-2 * d₂) ≤ 1 + θ / (3 * δ)).trans
            (by linarith [Real.add_one_le_exp (θ / (3 * δ))])
        have hge1 : 1 ≤ 1 + Real.exp (-2 * d₁) := by linarith [Real.exp_pos (-2 * d₁)]
        have hge2 : 1 ≤ 1 + Real.exp (-2 * d₂) := by linarith [Real.exp_pos (-2 * d₂)]
        have hlo_base : Real.exp (-(θ / (3 * δ))) ≤
            (1 + Real.exp (-2 * d₁)) / (1 + Real.exp (-2 * d₂)) := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact div_le_div₀ (by positivity) hge1 (by positivity) hup2
        have hhi_base : (1 + Real.exp (-2 * d₁)) / (1 + Real.exp (-2 * d₂)) ≤
            Real.exp (θ / (3 * δ)) := by
          calc (1 + Real.exp (-2 * d₁)) / (1 + Real.exp (-2 * d₂))
              ≤ (1 + Real.exp (-2 * d₁)) / 1 :=
                div_le_div_of_nonneg_left (by positivity) one_pos hge2
            _ = 1 + Real.exp (-2 * d₁) := div_one _
            _ ≤ Real.exp (θ / (3 * δ)) := hup1
        have hpow_lo : (Real.exp (-(θ / (3 * δ)))) ^ δ = Real.exp (-(θ / 3)) := by
          rw [← Real.exp_mul]; congr 1; field_simp [hδ_pos.ne']
        have hpow_hi : (Real.exp (θ / (3 * δ))) ^ δ = Real.exp (θ / 3) := by
          rw [← Real.exp_mul]; congr 1; field_simp [hδ_pos.ne']
        exact ⟨hpow_lo ▸ Real.rpow_le_rpow (Real.exp_pos _).le hlo_base hδ_pos.le,
          (Real.rpow_le_rpow (by positivity) hhi_base hδ_pos.le).trans_eq hpow_hi⟩
      have hR1_nn : 0 ≤ pattersonSlowWeight d₁ / pattersonSlowWeight d₂ :=
        div_nonneg (pattersonSlowWeight_pos _).le (pattersonSlowWeight_pos _).le
      have hR_lo : Real.exp (-θ) ≤ R_ratio := by
        have hsum : Real.exp (-(θ / 3)) * Real.exp (-(θ / 3)) * Real.exp (-(θ / 3)) =
            Real.exp (-θ) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [← hsum]
        dsimp only [R_ratio]
        exact mul_le_mul (mul_le_mul h1_ratio.1 h2_ratio.1 (Real.exp_pos _).le hR1_nn)
          h3_ratio.1 (Real.exp_pos _).le (mul_nonneg hR1_nn (Real.exp_pos _).le)
      have hR_hi : R_ratio ≤ Real.exp θ := by
        have hsum : Real.exp (θ / 3) * Real.exp (θ / 3) * Real.exp (θ / 3) = Real.exp θ := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [← hsum]
        dsimp only [R_ratio]
        exact mul_le_mul (mul_le_mul h1_ratio.2 h2_ratio.2 (Real.exp_pos _).le (Real.exp_pos _).le)
          h3_ratio.2 (by positivity) (by positivity)
      have hR_close : |R_ratio - 1| ≤ 2 * θ := by
        have h1 := (abs_le.mp (hexp_close θ (by rw [abs_of_pos hθ_pos]))).2
        have h2 := (abs_le.mp (hexp_close (-θ) (by rw [abs_neg, abs_of_pos hθ_pos]))).1
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      rw [hfactor, show R_ratio * pattersonWeightedTerm s η - pattersonWeightedTerm s η =
          (R_ratio - 1) * pattersonWeightedTerm s η by ring, abs_mul,
        abs_of_pos (pattersonWeightedTerm_pos s η)]
      have hθ_F : 2 * θ * ‖F‖ ≤ ε / 2 := by
        have h1 : θ ≤ ε / (12 * (‖F‖ + 1)) := min_le_right _ _
        have h2 : 2 * θ * (‖F‖ + 1) ≤ ε / 6 := by
          have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * (‖F‖ + 1) by positivity)
          have heq : ε / (12 * (‖F‖ + 1)) * (2 * (‖F‖ + 1)) = ε / 6 := by
            field_simp [(show (0 : ℝ) < ‖F‖ + 1 by positivity).ne']; ring
          linarith
        nlinarith [norm_nonneg F]
      calc |R_ratio - 1| * pattersonWeightedTerm s η *
            |F (h3ToBall (h3Act (sl2GaussianToComplex η.val) h3Basepoint))|
          ≤ (2 * θ) * pattersonWeightedTerm s η * ‖F‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hR_close (pattersonWeightedTerm_pos s η).le)
              (ContinuousMap.norm_coe_le_norm F _) (abs_nonneg _)
              (mul_nonneg (by positivity) (pattersonWeightedTerm_pos s η).le)
        _ = (2 * θ * ‖F‖) * pattersonWeightedTerm s η := by ring
        _ ≤ (ε / 2) * pattersonWeightedTerm s η :=
            mul_le_mul_of_nonneg_right hθ_F (pattersonWeightedTerm_pos s η).le
  have hsum_fin : Summable (fun η : apollonianSpinGroup ↦
      if η ∈ B then pattersonSlowWeight (R_c + B_g) * C_G + pattersonSlowWeight R_c * C_F
      else 0) :=
    summable_of_ne_finset_zero (s := B) fun η hη ↦ by simp [hη]
  have hsum_rhs := hsum_fin.add ((apollonianWeightedPoincare_summable hs).mul_left (ε / 2))
  have htsum_le : |∑' η : apollonianSpinGroup,
        (pattersonWeightedTerm s (g⁻¹ * η) *
          G (h3ToBall (h3Act (sl2GaussianToComplex (g⁻¹ * η).val) h3Basepoint)) -
        pattersonWeightedTerm s η *
          F (h3ToBall (h3Act (sl2GaussianToComplex η.val) h3Basepoint)))| ≤
      C_B + (ε / 2) * apollonianWeightedPoincare s := by
    calc |∑' η : apollonianSpinGroup, _|
        = ‖∑' η : apollonianSpinGroup, _‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' η : apollonianSpinGroup, ‖_‖ := norm_tsum_le_tsum_norm (hsum_G_re.sub hsum_F).norm
      _ ≤ ∑' η : apollonianSpinGroup,
            ((if η ∈ B then pattersonSlowWeight (R_c + B_g) * C_G + pattersonSlowWeight R_c * C_F
              else 0) + (ε / 2) * pattersonWeightedTerm s η) :=
          (hsum_G_re.sub hsum_F).norm.tsum_le_tsum hterm_bd hsum_rhs
      _ = C_B + (ε / 2) * apollonianWeightedPoincare s := by
          rw [hsum_fin.tsum_add ((apollonianWeightedPoincare_summable hs).mul_left (ε / 2)),
            tsum_eq_sum (s := B) (fun η hη ↦ by simp [hη]), tsum_mul_left]
          congr 1
          exact Finset.sum_congr rfl fun η hη ↦ by simp [hη]
  have hCB_lt : C_B / apollonianWeightedPoincare s < ε / 2 := by
    rw [div_lt_iff₀ hP_pos]
    have hmul := (div_lt_iff₀ hε).mp hPn
    have hCB_nn : 0 ≤ C_B := Finset.sum_nonneg fun _ _ ↦ by
      have := pattersonSlowWeight_pos (R_c + B_g)
      have := pattersonSlowWeight_pos R_c
      positivity
    linarith
  rw [div_lt_iff₀ hP_pos]
  have : C_B < (ε / 2) * apollonianWeightedPoincare s := (div_lt_iff₀ hP_pos).mp hCB_lt
  linarith

/-! ### 4. Unconditional Conformal Density & $\Gamma$-Invariant Base Eigenfunction -/

private lemma eq_zero_of_mapClusterPt_of_tendsto_zero {a : ℝ} {u : ℕ → ℝ}
    (hcl : MapClusterPt a atTop u) (htend : Tendsto u atTop (𝓝 0)) : a = 0 := by
  by_contra hne
  have hd : 0 < |a| := abs_pos.mpr hne
  have hfreq : ∃ᶠ n in atTop, |u n - a| < |a| / 2 := by
    have hnhds : Metric.ball a (|a| / 2) ∈ 𝓝 a := Metric.ball_mem_nhds a (half_pos hd)
    exact ((mapClusterPt_iff_frequently.mp hcl) _ hnhds).mono fun n hn ↦ by
      simpa [Metric.mem_ball, Real.dist_eq] using hn
  have hev : ∀ᶠ n in atTop, |u n| < |a| / 2 :=
    (Metric.tendsto_nhds.mp htend (|a| / 2) (half_pos hd)).mono fun n hn ↦ by
      simpa [Real.dist_eq] using hn
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hev).exists
  have htri : |a| ≤ |u n - a| + |u n| := by
    have h1 := abs_add_le (a - u n) (u n)
    rw [sub_add_cancel, abs_sub_comm] at h1
    exact h1
  linarith

/-- **Unconditional Existence of the Patterson–Sullivan Conformal Density for
`apollonianSpinGroupComplex`**:
there exists a positive probability Radon functional
`μ : WeakDual ℝ C(OnePoint ℂ, ℝ)` satisfying `IsConformalDensity apollonianSpinGroupComplex
apollonianCriticalExponent μ`. -/
theorem exists_apollonian_conformalDensity :
    ∃ μ : WeakDual ℝ C(OnePoint ℂ, ℝ),
      (∀ f : C(OnePoint ℂ, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ μ f) ∧
      μ 1 = 1 ∧
      (∀ f : C(OnePoint ℂ, ℝ), |μ f| ≤ ‖f‖) ∧
      IsConformalDensity apollonianSpinGroupComplex apollonianCriticalExponent μ := by
  let seq : ℕ → WeakDual ℝ C(H3Ball, ℝ) := fun n ↦
    StrongDual.toWeakDual (apollonianBallFunctional
      (lt_add_of_pos_right apollonianCriticalExponent
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
  have hcomp : IsCompact (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ C(H3Ball, ℝ)) 1) :=
    WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(H3Ball, ℝ)) 1
  have hmem : ∀ n : ℕ, seq n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ C(H3Ball, ℝ)) 1 := fun n ↦ by
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, seq]
    exact apollonianBallFunctional_norm_le_one
      (lt_add_of_pos_right apollonianCriticalExponent
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  obtain ⟨ν, _, hclust⟩ := hcomp.exists_mapClusterPt_of_frequently
    (l := (atTop : Filter ℕ)) (Filter.Frequently.of_forall hmem)
  -- Basic properties of the weak-* cluster point `ν` on `H3Ball`
  have hν_nonneg : ∀ F : C(H3Ball, ℝ), (∀ w, 0 ≤ F w) → 0 ≤ ν F := fun F hF ↦ by
    have hcl : MapClusterPt (ν F) atTop (fun n ↦ seq n F) :=
      hclust.map (WeakDual.continuous_eval continuous_id F).continuousAt tendsto_map
    exact isClosed_Ici.mem_of_mapClusterPt hcl
      (Filter.Eventually.of_forall fun n ↦ apollonianBallFunctional_nonneg
        (lt_add_of_pos_right apollonianCriticalExponent
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))) F hF)
  have hν_one : ν 1 = 1 := by
    have hcl : MapClusterPt (ν 1) atTop (fun n ↦ seq n 1) :=
      hclust.map (WeakDual.continuous_eval continuous_id 1).continuousAt tendsto_map
    exact Set.mem_singleton_iff.mp (isClosed_singleton.mem_of_mapClusterPt hcl
      (Filter.Eventually.of_forall fun n ↦ apollonianBallFunctional_one
        (lt_add_of_pos_right apollonianCriticalExponent
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))))
  have hν_norm : ∀ F : C(H3Ball, ℝ), |ν F| ≤ ‖F‖ := fun F ↦ by
    have hcl : MapClusterPt |ν F| atTop (fun n ↦ |seq n F|) :=
      hclust.map (WeakDual.continuous_eval continuous_id F).abs.continuousAt tendsto_map
    exact isClosed_Iic.mem_of_mapClusterPt hcl (Filter.Eventually.of_forall fun n ↦ by
      have h1 := apollonianBallFunctional_norm_le_one
        (lt_add_of_pos_right apollonianCriticalExponent
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      have h2 := ContinuousLinearMap.le_opNorm
        (apollonianBallFunctional (lt_add_of_pos_right apollonianCriticalExponent
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))) F
      rw [Real.norm_eq_abs] at h2
      exact h2.trans (mul_le_of_le_one_left (norm_nonneg F) h1))
  have hν_vanish : ∀ F : C(H3Ball, ℝ),
      (∀ x : OnePoint ℂ, F (sphereToBall x) = 0) → ν F = 0 := fun F hvan ↦ by
    have hcl : MapClusterPt (ν F) atTop (fun n ↦ seq n F) :=
      hclust.map (WeakDual.continuous_eval continuous_id F).continuousAt tendsto_map
    exact eq_zero_of_mapClusterPt_of_tendsto_zero hcl
      (apollonianBallFunctional_vanish_boundary_tendsto F hvan)
  have hν_conf : ∀ (g : apollonianSpinGroup) (F : C(H3Ball, ℝ)),
      ν (h3BallPoissonRatioRpow (h3Act (sl2GaussianToComplex g.val)⁻¹ h3Basepoint)
          apollonianCriticalExponent * F.comp (h3BallAct (sl2GaussianToComplex g.val))) =
        ν F := fun g F ↦ by
    let G : C(H3Ball, ℝ) :=
      h3BallPoissonRatioRpow (h3Act (sl2GaussianToComplex g.val)⁻¹ h3Basepoint)
        apollonianCriticalExponent * F.comp (h3BallAct (sl2GaussianToComplex g.val))
    have hcl : MapClusterPt (ν G - ν F) atTop (fun n ↦ seq n G - seq n F) :=
      hclust.map
        ((WeakDual.continuous_eval continuous_id G).sub
          (WeakDual.continuous_eval continuous_id F)).continuousAt
        tendsto_map
    have hzero : ν G - ν F = 0 :=
      eq_zero_of_mapClusterPt_of_tendsto_zero hcl (apollonianBallFunctional_conformal_tendsto g F)
    linarith
  -- Pull back `ν` along `h3BallExtend` to define `μ : WeakDual ℝ C(OnePoint ℂ, ℝ)`
  let μ_strong : StrongDual ℝ C(OnePoint ℂ, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ν (h3BallExtend f)
        map_add' := fun f g ↦ by rw [h3BallExtend_add, map_add]
        map_smul' := fun c f ↦ by
          simp only [RingHom.id_apply, h3BallExtend_smul, map_smul] }
      1
      (fun f ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, Real.norm_eq_abs]
        exact (hν_norm (h3BallExtend f)).trans (h3BallExtend_norm_le f))
  let μ : WeakDual ℝ C(OnePoint ℂ, ℝ) := StrongDual.toWeakDual μ_strong
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact hν_nonneg (h3BallExtend f) (h3BallExtend_nonneg f hf)
  · change ν (h3BallExtend 1) = 1
    rw [h3BallExtend_one, hν_one]
  · intro f
    change |ν (h3BallExtend f)| ≤ ‖f‖
    exact (hν_norm (h3BallExtend f)).trans (h3BallExtend_norm_le f)
  · intro g_c hg_c f
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hg_c
    change ν (h3BallExtend (h3NormPoissonSphereRpow (h3Act (sl2GaussianToComplex g)⁻¹ h3Basepoint)
        apollonianCriticalExponent * f.comp (mobiusSphereMap (sl2GaussianToComplex g)))) =
      ν (h3BallExtend f)
    let G : C(H3Ball, ℝ) :=
      h3BallPoissonRatioRpow (h3Act (sl2GaussianToComplex g)⁻¹ h3Basepoint)
        apollonianCriticalExponent * (h3BallExtend f).comp (h3BallAct (sl2GaussianToComplex g))
    have hdiff_van : ∀ x : OnePoint ℂ,
        (h3BallExtend (h3NormPoissonSphereRpow (h3Act (sl2GaussianToComplex g)⁻¹ h3Basepoint)
            apollonianCriticalExponent * f.comp (mobiusSphereMap (sl2GaussianToComplex g))) - G)
          (sphereToBall x) = 0 := by
      intro x
      simp only [sub_apply, h3BallExtend_sphereToBall, mul_apply,
        ContinuousMap.comp_apply, G, h3BallPoissonRatioRpow, h3NormPoissonSphereRpow,
        mobiusSphereMap, ContinuousMap.coe_mk, h3BallPoissonRatio_sphereToBall,
        h3BallAct_sphereToBall, sub_self]
    have h1 := hν_vanish _ hdiff_van
    rw [map_sub] at h1
    have h2 := hν_conf ⟨g, hg⟩ (h3BallExtend f)
    linarith

/-- **Unconditional Existence of the Positive $\Gamma$-Invariant Patterson–Sullivan Base
Eigenfunction on $\Gamma \backslash \mathbb{H}^3$**:
there exists $\varphi_0 : \mathbb{H}^3 \to \mathbb{R}$ such that:
1. $\varphi_0(j) = 1$,
2. $\forall p \in \mathbb{H}^3,\; 0 < \varphi_0(p)$,
3. $\forall g \in \mathrm{apollonianSpinGroupComplex},\; \forall p \in \mathbb{H}^3,\;
   \varphi_0(g \cdot p) = \varphi_0(p)$, and
4. $\forall p \in \mathbb{H}^3,\; \Delta_{\mathbb{H}^3}\varphi_0(p) =
   \delta(2 - \delta)\,\varphi_0(p)$ with $\delta = \mathrm{apollonianCriticalExponent}$. -/
theorem exists_apollonian_pattersonSullivan_eigenfunction :
    ∃ φ : H3Point → ℝ,
      φ h3Basepoint = 1 ∧
      (∀ p : H3Point, 0 < φ p) ∧
      (∀ g ∈ apollonianSpinGroupComplex, ∀ p : H3Point, φ (h3Act g p) = φ p) ∧
      (∀ p : H3Point, h3Laplacian φ p =
        apollonianCriticalExponent * (2 - apollonianCriticalExponent) * φ p) := by
  obtain ⟨μ, hnn, h1, _, hconf⟩ := exists_apollonian_conformalDensity
  refine ⟨pattersonEigenfunction μ apollonianCriticalExponent,
    pattersonEigenfunction_basepoint μ h1 apollonianCriticalExponent,
    pattersonEigenfunction_pos μ hnn h1 apollonianCriticalExponent,
    fun g hg p ↦ pattersonEigenfunction_invariant apollonianSpinGroupComplex
      apollonianCriticalExponent μ hconf hg p,
    fun p ↦ h3Laplacian_pattersonEigenfunction μ apollonianCriticalExponent p⟩

end Papers.arxiv_1205_4416
