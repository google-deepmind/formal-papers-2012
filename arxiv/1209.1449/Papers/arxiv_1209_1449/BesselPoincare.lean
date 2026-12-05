module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisong Yang, Ruifeng Zhang, "Existence of
   Optical Vortices", arXiv:1209.1449 (v1), https://arxiv.org/abs/1209.1449. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Papers.arxiv_1209_1449.RadialCompactness

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bessel $J_0$ Poincaré Inequality on $[0, R]$

Proof of the sharp radial Bessel Poincaré inequality
$\int_0^R r u(r)^2 \, dr \le (R / r_0)^2 \int_0^R r (u'(r))^2 \, dr$
for elements $u \in \mathrm{VortexSpace}(R)$ and admissible functions `IsAdmissible R u`, where
$r_0 = \mathrm{Real.besselJZero}\ 1 \approx 2.404825$ is the first positive zero of $J_0$.

## Main declarations

- `besselJ_zero_pos_of_mem_Ico`: strict positivity $J_0(x) > 0$ on $[0, r_0)$.
- `integral_mul_sq_le_besselPoincare_compact`: Picone-identity proof of the Bessel Poincaré
  inequality for compactly supported $C^1$ functions on $(0, R)$.
- `integral_mul_sq_le_besselPoincare`, `besselPoincare_weighted`: Bessel Poincaré inequality
  `(4.4)` and weighted form `(4.5)` on `VortexSpace R`.
- `integral_mul_sq_le_besselPoincare_ofAdmissible`, `besselPoincare_weighted_ofAdmissible`:
  corollaries for admissible profiles `IsAdmissible R u`.

## Source correspondence

Formalizes the Poincaré inequality `(4.4)` and its weighted rearrangement used in `(4.5)` of
`arXiv:1209.1449v1` (`main.tex`), Section 4, proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_1209_1449

/-! ### Positivity of $J_0$ up to its first positive zero -/

/-- Positivity of $J_0$ on $[0, r_0)$, where $r_0 = \mathrm{Real.besselJZero}\ 1$ is the first
positive zero of $J_0$. -/
theorem besselJ_zero_pos_of_mem_Ico {x : ℝ} (hx : x ∈ Ico 0 (Real.besselJZero 1)) :
    0 < Real.besselJ 0 x := by
  by_contra! hle
  have hcont : Continuous (Real.besselJ 0) := by
    simpa using Real.continuous_besselJ_natCast 0
  have h0_mem : (0 : ℝ) ∈ Icc (Real.besselJ 0 x) (Real.besselJ 0 0) := by
    rw [Real.besselJ_zero_zero]
    exact ⟨hle, zero_le_one⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1 hcont.continuousOn h0_mem
  have hc_pos : 0 < c := lt_of_le_of_ne hc.1 fun hzero ↦ by
    rw [← hzero, Real.besselJ_zero_zero] at hc0
    exact one_ne_zero hc0
  obtain ⟨k, hk, rfl⟩ := (Real.besselJ_zero_eq_zero_iff_exists_besselJZero hc_pos).mp hc0
  have hmono : Real.besselJZero 1 ≤ Real.besselJZero k :=
    Real.strictMono_besselJZero.monotone hk
  linarith [hc.2, hx.2]

/-! ### Picone identity for compactly supported $C^1$ functions -/

private lemma exists_subinterval_tsupport_subset' {R : ℝ} (hR : 0 < R) {ψ : ℝ → ℝ}
    (hsupp : tsupport ψ ⊆ Ioo 0 R) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < R ∧ tsupport ψ ⊆ Ioo a b := by
  obtain ⟨ε₀, hε₀, hball0⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h ↦ (hsupp h).1.ne rfl)
  obtain ⟨ε₁, hε₁, hballR⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h ↦ (hsupp h).2.ne rfl)
  refine ⟨min (ε₀ / 2) (R / 4), max (R - ε₁ / 2) (3 * R / 4),
    lt_min (half_pos hε₀) (by linarith),
    lt_of_le_of_lt (min_le_right _ _)
      (lt_of_lt_of_le (by linarith : R / 4 < 3 * R / 4) (le_max_right _ _)),
    max_lt (by linarith) (by linarith), fun x hx ↦ ?_⟩
  have hx0 := hsupp hx
  have hx_ge : ε₀ ≤ x := by_contra fun _ ↦ hball0 (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0.1]; linarith) hx
  have hx_le : x ≤ R - ε₁ := by_contra fun _ ↦ hballR (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hx0.2]) hx
  exact ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith),
    lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩

private lemma intervalIntegral_eq_subinterval {R a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ R) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ r ∉ Ioo a b, g r = 0) :
    ∫ r in (0 : ℝ)..R, g r = ∫ r in a..b, g r := by
  have hint0a : IntervalIntegrable g volume 0 a := hg.intervalIntegrable 0 a
  have hintab : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
  have hintbR : IntervalIntegrable g volume b R := hg.intervalIntegrable b R
  have h0a : ∫ r in (0 : ℝ)..a, g r = 0 := by
    calc ∫ r in (0 : ℝ)..a, g r
        = ∫ _ in (0 : ℝ)..a, (0 : ℝ) := intervalIntegral.integral_congr fun r hr ↦ by
            rw [uIcc_of_le ha] at hr
            exact hg0 r fun h ↦ h.1.not_ge hr.2
      _ = 0 := by simp
  have hbR : ∫ r in b..R, g r = 0 := by
    calc ∫ r in b..R, g r
        = ∫ _ in b..R, (0 : ℝ) := intervalIntegral.integral_congr fun r hr ↦ by
            rw [uIcc_of_le hb] at hr
            exact hg0 r fun h ↦ h.2.not_ge hr.1
      _ = 0 := by simp
  have h1 := intervalIntegral.integral_add_adjacent_intervals hint0a hintab
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hint0a.trans hintab) hintbR
  linarith

/-- Bessel $J_0$ Poincaré inequality for compactly supported $C^1$ functions on $(0, R)$, proved
via the Picone identity with the positive ground state $r \mapsto J_0(r_0 r / R)$. -/
theorem integral_mul_sq_le_besselPoincare_compact {R : ℝ} (hR : 0 < R) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ Ioo 0 R) :
    ∫ r in (0 : ℝ)..R, r * (ψ r) ^ 2 ≤
      (R / Real.besselJZero 1) ^ 2 * ∫ r in (0 : ℝ)..R, r * (deriv ψ r) ^ 2 := by
  obtain ⟨a, b, ha, hab, hb, hab_supp⟩ := exists_subinterval_tsupport_subset' hR hsupp
  set r₀ : ℝ := Real.besselJZero 1
  have hr₀ : 0 < r₀ := Real.besselJZero_pos le_rfl
  set k : ℝ := r₀ / R
  have hk : 0 < k := div_pos hr₀ hR
  let φ : ℝ → ℝ := fun r ↦ Real.besselJ 0 (k * r)
  let φ' : ℝ → ℝ := fun r ↦ k * deriv (Real.besselJ 0) (k * r)
  let φ'' : ℝ → ℝ := fun r ↦ k ^ 2 * deriv (deriv (Real.besselJ 0)) (k * r)
  have hφ_pos : ∀ r ∈ Icc a b, 0 < φ r := fun r hr ↦ by
    refine besselJ_zero_pos_of_mem_Ico ⟨mul_nonneg hk.le (ha.le.trans hr.1), ?_⟩
    have hr_lt : r < R := hr.2.trans_lt hb
    calc k * r = r₀ * (r / R) := by dsimp only [k]; ring
      _ < r₀ * 1 := mul_lt_mul_of_pos_left ((div_lt_one hR).mpr hr_lt) hr₀
      _ = r₀ := mul_one r₀
  have hcont0 : Continuous (Real.besselJ 0) := by
    simpa using Real.continuous_besselJ_natCast 0
  have hφ_cont : Continuous φ :=
    hcont0.comp (continuous_const.mul continuous_id)
  have hφ'_cont : Continuous φ' := by
    have hcont1 : Continuous (Real.besselJ 1) := by
      simpa using Real.continuous_besselJ_natCast 1
    have hdcont : Continuous (deriv (Real.besselJ 0)) := by
      rw [funext Real.deriv_besselJ_zero]
      exact hcont1.neg
    exact continuous_const.mul (hdcont.comp (continuous_const.mul continuous_id))
  have hφ_deriv : ∀ r : ℝ, HasDerivAt φ (φ' r) r := fun r ↦ by
    have hdiff0 : DifferentiableAt ℝ (Real.besselJ 0) (k * r) := by
      simpa using (Real.analyticAt_besselJ_natCast 0 (k * r)).differentiableAt
    have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k r := by
      simpa using (hasDerivAt_id' r).const_mul k
    exact (hdiff0.hasDerivAt.comp r hlin).congr_deriv (mul_comm _ _)
  have hφ'_deriv : ∀ r : ℝ, HasDerivAt φ' (φ'' r) r := fun r ↦ by
    have hd_b1 : DifferentiableAt ℝ (Real.besselJ 1) (k * r) := by
      simpa using (Real.analyticAt_besselJ_natCast 1 (k * r)).differentiableAt
    have hd_d : DifferentiableAt ℝ (deriv (Real.besselJ 0)) (k * r) := by
      rw [funext Real.deriv_besselJ_zero]
      exact hd_b1.neg
    have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k r := by
      simpa using (hasDerivAt_id' r).const_mul k
    have hcomp := (hd_d.hasDerivAt.comp r hlin).const_mul k
    refine hcomp.congr_deriv ?_
    dsimp only [φ'']
    ring
  have hφ_ode : ∀ r : ℝ, r * φ'' r + φ' r + k ^ 2 * r * φ r = 0 := fun r ↦ by
    have ho := Real.besselJ_zero_ode (k * r)
    dsimp only [φ, φ', φ'']
    linear_combination k * ho
  let w : ℝ → ℝ := fun r ↦ (r * φ' r / φ r) * (ψ r) ^ 2
  let w' : ℝ → ℝ := fun r ↦
    r * (deriv ψ r) ^ 2 - k ^ 2 * r * (ψ r) ^ 2 - r * (deriv ψ r - (φ' r / φ r) * ψ r) ^ 2
  have hw_deriv : ∀ r ∈ uIcc a b, HasDerivAt w (w' r) r := fun r hr ↦ by
    rw [uIcc_of_le hab.le] at hr
    have hφr : φ r ≠ 0 := (hφ_pos r hr).ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ t * φ' t) (-(k ^ 2 * r * φ r)) r := by
      refine ((hasDerivAt_id' r).mul (hφ'_deriv r)).congr_deriv ?_
      linarith [hφ_ode r]
    have hquot : HasDerivAt (fun t : ℝ ↦ (t * φ' t) / φ t)
        (-k ^ 2 * r - r * (φ' r / φ r) ^ 2) r := by
      refine (hnum.div (hφ_deriv r) hφr).congr_deriv ?_
      field_simp [hφr]
    have hψ_deriv : HasDerivAt ψ (deriv ψ r) r :=
      (hψ.differentiable (by simp) r).hasDerivAt
    have hψ_sq : HasDerivAt (fun t : ℝ ↦ (ψ t) ^ 2) (2 * ψ r * deriv ψ r) r := by
      convert hψ_deriv.pow 2 using 1
      ring
    refine (hquot.mul hψ_sq).congr_deriv ?_
    dsimp only [w']
    field_simp [hφr]
    ring
  have hw'_cont : ContinuousOn w' (Icc a b) := by
    have hq_cont : ContinuousOn (fun r ↦ φ' r / φ r) (Icc a b) :=
      hφ'_cont.continuousOn.div hφ_cont.continuousOn fun r hr ↦ (hφ_pos r hr).ne'
    have hψ_cont : Continuous ψ := hψ.continuous
    have hdψ_cont : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    refine ((continuousOn_id.mul (hdψ_cont.pow 2).continuousOn).sub
      ((continuousOn_const.mul continuousOn_id).mul (hψ_cont.pow 2).continuousOn)).sub ?_
    exact continuousOn_id.mul
      ((hdψ_cont.continuousOn.sub (hq_cont.mul hψ_cont.continuousOn)).pow 2)
  have hw'_int : IntervalIntegrable w' volume a b :=
    hw'_cont.intervalIntegrable_of_Icc hab.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hw_deriv hw'_int
  have hψa : ψ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hab_supp h).1.ne rfl
  have hψb : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hab_supp h).2.ne rfl
  have hwa : w a = 0 := by dsimp only [w]; rw [hψa]; ring
  have hwb : w b = 0 := by dsimp only [w]; rw [hψb]; ring
  rw [hwa, hwb, sub_zero] at hftc
  have hrhs_cont : Continuous (fun r ↦ r * (deriv ψ r) ^ 2 - k ^ 2 * r * (ψ r) ^ 2) :=
    (continuous_id.mul ((hψ.continuous_deriv (by simp)).pow 2)).sub
      ((continuous_const.mul continuous_id).mul (hψ.continuous.pow 2))
  have hrhs_int : IntervalIntegrable (fun r ↦ r * (deriv ψ r) ^ 2 - k ^ 2 * r * (ψ r) ^ 2)
      volume a b := hrhs_cont.intervalIntegrable a b
  have hmono : ∫ r in a..b, w' r ≤
      ∫ r in a..b, (r * (deriv ψ r) ^ 2 - k ^ 2 * r * (ψ r) ^ 2) := by
    refine intervalIntegral.integral_mono_on hab.le hw'_int hrhs_int fun r hr ↦ ?_
    dsimp only [w']
    have hsq : 0 ≤ r * (deriv ψ r - (φ' r / φ r) * ψ r) ^ 2 :=
      mul_nonneg (ha.le.trans hr.1) (sq_nonneg _)
    linarith
  rw [hftc] at hmono
  have hi1 : IntervalIntegrable (fun r ↦ r * (deriv ψ r) ^ 2) volume a b :=
    (continuous_id.mul ((hψ.continuous_deriv (by simp)).pow 2)).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun r ↦ k ^ 2 * (r * (ψ r) ^ 2)) volume a b :=
    (continuous_const.mul (continuous_id.mul (hψ.continuous.pow 2))).intervalIntegrable a b
  have hsub_eq : (fun r ↦ r * (deriv ψ r) ^ 2 - k ^ 2 * r * (ψ r) ^ 2) =
      fun r ↦ r * (deriv ψ r) ^ 2 - k ^ 2 * (r * (ψ r) ^ 2) := funext fun _ ↦ by ring
  rw [hsub_eq, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul] at hmono
  have hext1 : ∫ r in (0 : ℝ)..R, r * (ψ r) ^ 2 = ∫ r in a..b, r * (ψ r) ^ 2 :=
    intervalIntegral_eq_subinterval ha.le hb.le
      (continuous_id.mul (hψ.continuous.pow 2)) fun r hr ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hr (hab_supp h)]
        ring
  have hext2 : ∫ r in (0 : ℝ)..R, r * (deriv ψ r) ^ 2 = ∫ r in a..b, r * (deriv ψ r) ^ 2 :=
    intervalIntegral_eq_subinterval ha.le hb.le
      (continuous_id.mul ((hψ.continuous_deriv (by simp)).pow 2)) fun r hr ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hr (hab_supp (tsupport_deriv_subset h))]
        ring
  rw [← hext1, ← hext2] at hmono
  have hscaled : k ^ 2 * ∫ r in (0 : ℝ)..R, r * (ψ r) ^ 2 ≤
      ∫ r in (0 : ℝ)..R, r * (deriv ψ r) ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hscaled (sq_nonneg (R / r₀))
  refine hmul.trans_eq' ?_
  dsimp only [k]
  field_simp [hR.ne', hr₀.ne']

/-! ### Bessel $J_0$ Poincaré inequality on `VortexSpace R` and `IsAdmissible R u` -/

private lemma tendsto_integral_mul_sq_of_tendsto {R : ℝ} (hR : 0 < R)
    {v : ℕ → VortexSpace R} {u : VortexSpace R} (hlim : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun m ↦ ∫ r in (0 : ℝ)..R, r * (v m r) ^ 2) atTop
      (𝓝 (∫ r in (0 : ℝ)..R, r * (u r) ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Tendsto (fun m ↦ (R * (‖v m‖ + ‖u‖) * ‖v m - u‖) * |R - 0|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ R * (‖v m‖ + ‖u‖)) atTop (𝓝 (R * (‖u‖ + ‖u‖))) :=
      tendsto_const_nhds.mul (hlim.norm.add tendsto_const_nhds)
    have h2 : Tendsto (fun m ↦ ‖v m - u‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hlim
    simpa using (h1.mul h2).mul_const |R - 0|
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hbound
  have hi_vm : IntervalIntegrable (fun r ↦ r * (v m r) ^ 2) volume 0 R :=
    (continuousOn_id.mul (((v m).continuousOn_Icc hR).pow 2)).intervalIntegrable_of_Icc hR.le
  have hi_u : IntervalIntegrable (fun r ↦ r * (u r) ^ 2) volume 0 R :=
    (continuousOn_id.mul ((u.continuousOn_Icc hR).pow 2)).intervalIntegrable_of_Icc hR.le
  rw [← intervalIntegral.integral_sub hi_vm hi_u]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
  rw [uIoc_of_le hR.le] at hr
  have hrIcc : r ∈ Icc 0 R := Ioc_subset_Icc_self hr
  have hdiff : |v m r - u r| ≤ ‖v m - u‖ := by
    simpa only [VortexSpace.sub_apply] using (v m - u).abs_apply_le_norm hR hrIcc
  have hsum : |v m r + u r| ≤ ‖v m‖ + ‖u‖ :=
    (abs_add_le (v m r) (u r)).trans
      (add_le_add ((v m).abs_apply_le_norm hR hrIcc) (u.abs_apply_le_norm hR hrIcc))
  calc ‖r * (v m r) ^ 2 - r * (u r) ^ 2‖
      = r * |v m r + u r| * |v m r - u r| := by
          rw [Real.norm_eq_abs,
            show r * (v m r) ^ 2 - r * (u r) ^ 2 = r * (v m r + u r) * (v m r - u r) by ring,
            abs_mul, abs_mul, abs_of_nonneg hr.1.le]
    _ ≤ R * (‖v m‖ + ‖u‖) * ‖v m - u‖ := by
          have hm1 : r * |v m r + u r| ≤ R * (‖v m‖ + ‖u‖) :=
            mul_le_mul hr.2 hsum (abs_nonneg _) hR.le
          exact mul_le_mul hm1 hdiff (abs_nonneg _) (mul_nonneg hR.le (by positivity))

private lemma tendsto_integral_mul_deriv_sq_of_tendsto {R : ℝ} (hR : 0 < R)
    {v : ℕ → VortexSpace R} {u : VortexSpace R} (hlim : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun m ↦ ∫ r in (0 : ℝ)..R, r * (deriv (v m) r) ^ 2) atTop
      (𝓝 (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2)) := by
  have hcont : Continuous (fun w : VortexSpace R ↦ ‖weightedDerivCLM R w‖ ^ 2) :=
    (weightedDerivCLM R).continuous.norm.pow 2
  have ht := (hcont.tendsto u).comp hlim
  simpa only [Function.comp_def, weightedDerivCLM_apply, VortexSpace.norm_weightedDeriv_sq hR]
    using ht

/-- Bessel $J_0$ Poincaré inequality on `VortexSpace R` for $R > 0$:
$\int_0^R r u(r)^2 \, dr \le (R / r_0)^2 \int_0^R r (u'(r))^2 \, dr$. -/
theorem integral_mul_sq_le_besselPoincare {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 ≤
      (R / Real.besselJZero 1) ^ 2 * ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 := by
  obtain ⟨φ, hφ, hlim⟩ := u.exists_seq_smoothCompact_tendsto hR
  let v : ℕ → VortexSpace R := fun m ↦
    VortexSpace.ofCompactC1 hR ((hφ m).1.of_le (by simp)) (hφ m).2
  have hle : ∀ m : ℕ, ∫ r in (0 : ℝ)..R, r * (v m r) ^ 2 ≤
      (R / Real.besselJZero 1) ^ 2 * ∫ r in (0 : ℝ)..R, r * (deriv (v m) r) ^ 2 := by
    intro m
    have h1 := integral_mul_sq_le_besselPoincare_compact hR ((hφ m).1.of_le (by simp)) (hφ m).2
    have heq1 : ∫ r in (0 : ℝ)..R, r * (v m r) ^ 2 = ∫ r in (0 : ℝ)..R, r * (φ m r) ^ 2 :=
      intervalIntegral.integral_congr fun r _ ↦ by simp [v, VortexSpace.ofCompactC1_apply]
    have heq2 : ∫ r in (0 : ℝ)..R, r * (deriv (v m) r) ^ 2 =
        ∫ r in (0 : ℝ)..R, r * (deriv (φ m) r) ^ 2 :=
      intervalIntegral.integral_congr fun r _ ↦ by simp [v, VortexSpace.deriv_ofCompactC1]
    rw [heq1, heq2]
    exact h1
  have hlim_lhs : Tendsto (fun m ↦ ∫ r in (0 : ℝ)..R, r * (v m r) ^ 2) atTop
      (𝓝 (∫ r in (0 : ℝ)..R, r * (u r) ^ 2)) :=
    tendsto_integral_mul_sq_of_tendsto hR hlim
  have hlim_rhs : Tendsto (fun m ↦ (R / Real.besselJZero 1) ^ 2 *
      ∫ r in (0 : ℝ)..R, r * (deriv (v m) r) ^ 2) atTop
      (𝓝 ((R / Real.besselJZero 1) ^ 2 * ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2)) :=
    (tendsto_integral_mul_deriv_sq_of_tendsto hR hlim).const_mul _
  exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hle

/-- Weighted Bessel $J_0$ Poincaré inequality on `VortexSpace R`:
$(r_0 / R)^2 \int_0^R r u(r)^2 \, dr \le \int_0^R r (u'(r))^2 \, dr$. -/
theorem besselPoincare_weighted {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    (Real.besselJZero 1 / R) ^ 2 * ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 ≤
      ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 := by
  have hr₀ : 0 < Real.besselJZero 1 := Real.besselJZero_pos le_rfl
  have h1 := integral_mul_sq_le_besselPoincare hR u
  have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Real.besselJZero 1 / R))
  refine hmul.trans_eq ?_
  field_simp [hR.ne', hr₀.ne']

/-- Bessel $J_0$ Poincaré inequality for admissible functions on $[0, R]$. -/
theorem integral_mul_sq_le_besselPoincare_ofAdmissible {R : ℝ} (hR : 0 < R) {u : ℝ → ℝ}
    (hu : IsAdmissible R u) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 ≤
      (R / Real.besselJZero 1) ^ 2 * ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 := by
  have h := integral_mul_sq_le_besselPoincare hR (VortexSpace.ofAdmissible hR hu)
  have heq1 : ∫ r in (0 : ℝ)..R, r * (VortexSpace.ofAdmissible hR hu r) ^ 2 =
      ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 := by
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [VortexSpace.ofAdmissible_apply hR hu (Ioo_subset_Icc_self hr)]
  have heq2 : ∫ r in (0 : ℝ)..R, r * (deriv (VortexSpace.ofAdmissible hR hu) r) ^ 2 =
      ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 := by
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [VortexSpace.deriv_ofAdmissible hR hu hr]
  rwa [heq1, heq2] at h

/-- Weighted Bessel $J_0$ Poincaré inequality for admissible functions on $[0, R]$. -/
theorem besselPoincare_weighted_ofAdmissible {R : ℝ} (hR : 0 < R) {u : ℝ → ℝ}
    (hu : IsAdmissible R u) :
    (Real.besselJZero 1 / R) ^ 2 * ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 ≤
      ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 := by
  have hr₀ : 0 < Real.besselJZero 1 := Real.besselJZero_pos le_rfl
  have h1 := integral_mul_sq_le_besselPoincare_ofAdmissible hR hu
  have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Real.besselJZero 1 / R))
  refine hmul.trans_eq ?_
  field_simp [hR.ne', hr₀.ne']

end Papers.arxiv_1209_1449

end
