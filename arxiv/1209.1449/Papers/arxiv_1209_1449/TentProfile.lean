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

public import Papers.arxiv_1209_1449.VortexSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous

/-!
# Tent Profile and Smoothings for Optical Vortex Action Estimates

Piecewise linear tent test profile $u_0$ on $[0, 2a]$ and its $C^1$ quadratic smoothings
$u_\varepsilon$, exact weighted integrals, action upper bounds, and convergence
$u_\varepsilon \to u_0$ in `VortexSpace (2 * a)` under standard Lean axioms.

## Main declarations

- `tentProfile`, `isAdmissible_tentProfile`, `tentVortex`: tent profile `u_0` `(2.28)`.
- `beamPower_tentProfile`, `integral_mul_deriv_sq_tentProfile`, `integral_sq_div_tentProfile`,
  `integral_mul_pow_four_tentProfile`, `norm_sq_tentVortex`: integrals `(2.28a)`--`(2.28d)`
  and `(3.20)`.
- `actionFunctional_tentProfile_le`, `saddleAction_tentProfile_le`,
  `exists_tentProfile_beamPower_eq`, `exists_tentVortex_norm_gt_and_saddleAction_neg`: bounds
  `(2.33)` and `(3.21)` and test constructors for Theorem 2.1(ii) and Lemma 3.3.
- `tentQuad`, `tentSmooth`, `contDiffOn_tentSmooth`, `tentSmooth_bounds`, `tentSmoothVortex`,
  `tendsto_tentSmoothVortex`: $C^1$ smoothings `(3.15)`--`(3.18)` and convergence in $H$.

## Source correspondence

Formalizes `arXiv:1209.1449v1` (`main.tex`), Section 2
(`(2.34)`--`(2.39)`) and Section 3 (`(3.15)`--`(3.18)`, `(3.20)`,
`(3.21)`, Lemma 3.3).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace Papers.arxiv_1209_1449

private lemma ae_ne_volume (c : ℝ) : ∀ᵐ r : ℝ ∂volume, r ≠ c := ae_iff.mpr (by simp)

private lemma intervalIntegral_split_mid {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * a)) :
    ∫ r in (0 : ℝ)..(2 * a), f r = (∫ r in (0 : ℝ)..a, f r) + ∫ r in a..(2 * a), f r :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_of_le ha ▸ uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * a) ▸
      Icc_subset_Icc_right (by linarith))) (hf.mono_set (uIcc_of_le (by linarith : a ≤ 2 * a) ▸
      uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * a) ▸ Icc_subset_Icc_left ha))).symm

private lemma continuousOn_Icc_union2 {f : ℝ → ℝ} {a : ℝ} (b : ℝ) {c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (h1 : ContinuousOn f (Icc a b)) (h2 : ContinuousOn f (Icc b c)) :
    ContinuousOn f (Icc a c) :=
  Icc_union_Icc_eq_Icc hab hbc ▸ h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

private lemma continuousOn_Icc_union3 {f : ℝ → ℝ} {a : ℝ} (b c : ℝ) {d : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (h1 : ContinuousOn f (Icc a b))
    (h2 : ContinuousOn f (Icc b c)) (h3 : ContinuousOn f (Icc c d)) : ContinuousOn f (Icc a d) :=
  continuousOn_Icc_union2 c (hab.trans hbc) hcd (continuousOn_Icc_union2 b hab hbc h1 h2) h3

/-! ### Piecewise linear tent profile `(2.28)` -/

/-- Piecewise linear tent profile `u_0` on `[0, 2 * a]` peaking at `r = a` with value `b`. -/
def tentProfile (a b r : ℝ) : ℝ :=
  if r ∈ Icc 0 (2 * a) then (if r ≤ a then (b / a) * r else (b / a) * (2 * a - r)) else 0

/-- Definitional unfolding of `tentProfile`. -/
theorem tentProfile_def (a b r : ℝ) :
    tentProfile a b r = if r ∈ Icc 0 (2 * a) then
      (if r ≤ a then (b / a) * r else (b / a) * (2 * a - r)) else 0 := by unfold tentProfile; rfl

/-- Boundary value of `tentProfile` at `r = 0`. -/
@[simp] theorem tentProfile_zero (a b : ℝ) : tentProfile a b 0 = 0 := by
  rw [tentProfile_def]; split_ifs with h1 h2 <;> [simp; linarith [h1.2]; rfl]

/-- Boundary value of `tentProfile` at `r = 2 * a`. -/
@[simp] theorem tentProfile_two_mul (a b : ℝ) : tentProfile a b (2 * a) = 0 := by
  rw [tentProfile_def]; split_ifs with h1 h2 <;>
    [(rw [show a = 0 by linarith [h1.1, h2] ]; simp); ring; rfl]

/-- Formula for `tentProfile` on the left half `[0, a]`. -/
theorem tentProfile_eq_left {a b r : ℝ} (h0 : 0 ≤ r) (hra : r ≤ a) :
    tentProfile a b r = (b / a) * r := by
  rw [tentProfile_def]; simp [h0, show r ≤ 2 * a by linarith, hra]

/-- Formula for `tentProfile` on the right half `[a, 2 * a]`. -/
theorem tentProfile_eq_right {a b r : ℝ} (har : a ≤ r) (hr2a : r ≤ 2 * a) :
    tentProfile a b r = (b / a) * (2 * a - r) := by
  rw [tentProfile_def]; simp only [mem_Icc, show 0 ≤ r by linarith, hr2a, and_self, ↓reduceIte]
  split_ifs with hle <;> [skip; rfl]; rw [le_antisymm hle har]; ring

/-- `tentProfile` vanishes outside `[0, 2 * a]`. -/
theorem tentProfile_of_notMem {a b r : ℝ} (hr : r ∉ Icc 0 (2 * a)) : tentProfile a b r = 0 := by
  rw [tentProfile_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hr

/-- Uniform pointwise bound `|tentProfile a b r| ≤ |b|` when `0 < a`. -/
theorem abs_tentProfile_le {a b r : ℝ} (ha : 0 < a) : |tentProfile a b r| ≤ |b| := by
  rw [tentProfile_def]; split_ifs with hr hle
  · rw [abs_mul, abs_div, abs_of_pos ha, abs_of_nonneg hr.1]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (div_mul_cancel₀ _ ha.ne')
  · rw [abs_mul, abs_div, abs_of_pos ha, abs_of_nonneg (sub_nonneg.mpr hr.2)]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq
      (div_mul_cancel₀ _ ha.ne')
  · simp

/-- Continuity of `tentProfile a b` on `[0, 2 * a]`. -/
theorem continuousOn_tentProfile {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (tentProfile a b) (Icc 0 (2 * a)) :=
  continuousOn_Icc_union2 a ha.le (by linarith)
    ((by fun_prop : Continuous fun r ↦ (b / a) * r).continuousOn.congr
      fun _ hr ↦ tentProfile_eq_left hr.1 hr.2)
    ((by fun_prop : Continuous fun r ↦ (b / a) * (2 * a - r)).continuousOn.congr
      fun _ hr ↦ tentProfile_eq_right hr.1 hr.2)

/-- Derivative of `tentProfile` on `(0, a)`. -/
theorem hasDerivAt_tentProfile_left {a b r : ℝ} (hr : r ∈ Ioo 0 a) :
    HasDerivAt (tentProfile a b) (b / a) r :=
  (by simpa using (hasDerivAt_id r).const_mul (b / a) :
      HasDerivAt (fun x ↦ (b / a) * x) (b / a) r).congr_of_eventuallyEq <|
    Eventually.mono (isOpen_Ioo.mem_nhds hr) fun _ hx ↦ tentProfile_eq_left hx.1.le hx.2.le

/-- Derivative of `tentProfile` on `(a, 2 * a)`. -/
theorem hasDerivAt_tentProfile_right {a b r : ℝ} (hr : r ∈ Ioo a (2 * a)) :
    HasDerivAt (tentProfile a b) (-(b / a)) r :=
  (by simpa [mul_neg, mul_one] using ((hasDerivAt_id r).const_sub (2 * a)).const_mul (b / a) :
      HasDerivAt (fun x ↦ (b / a) * (2 * a - x)) (-(b / a)) r).congr_of_eventuallyEq <|
    Eventually.mono (isOpen_Ioo.mem_nhds hr) fun _ hx ↦ tentProfile_eq_right hx.1.le hx.2.le

/-- Pointwise `deriv` of `tentProfile` on `(0, a)`. -/
theorem deriv_tentProfile_left {a b r : ℝ} (hr : r ∈ Ioo 0 a) :
    deriv (tentProfile a b) r = b / a := (hasDerivAt_tentProfile_left hr).deriv

/-- Pointwise `deriv` of `tentProfile` on `(a, 2 * a)`. -/
theorem deriv_tentProfile_right {a b r : ℝ} (hr : r ∈ Ioo a (2 * a)) :
    deriv (tentProfile a b) r = -(b / a) := (hasDerivAt_tentProfile_right hr).deriv

private lemma isPiecewiseC1On_tentProfile {a b : ℝ} (ha : 0 < a) :
    TauCeti.IsPiecewiseC1On (tentProfile a b) 0 (2 * a) := by
  refine ((TauCeti.IsPiecewiseC1On.of_contDiffOn (a := 0) (b := a)
      (contDiffOn_const.mul contDiffOn_id : ContDiffOn ℝ 1 (fun r ↦ (b / a) * r) _)).if_le
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (a := a) (b := 2 * a)
      (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id) :
        ContDiffOn ℝ 1 (fun r ↦ (b / a) * (2 * a - r)) _))
    ha.le (by linarith) (by ring)).congr fun r hr ↦ ?_
  rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * a)] at hr; simp [tentProfile_def, hr]

private lemma integrableOn_mul_deriv_sq_tentProfile (a b : ℝ) :
    IntegrableOn (fun r ↦ r * (deriv (tentProfile a b) r) ^ 2) (Ioc 0 (2 * a)) := by
  refine ((by fun_prop : Continuous fun r ↦ r * (b / a) ^ 2).integrableOn_Ioc).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (ae_ne_volume a),
    ae_restrict_of_ae (ae_ne_volume (2 * a))] with r hr hra hr2a
  rcases lt_or_gt_of_ne hra with hlt | hgt
  · rw [deriv_tentProfile_left ⟨hr.1, hlt⟩]
  · rw [deriv_tentProfile_right ⟨hgt, lt_of_le_of_ne hr.2 hr2a⟩, neg_sq]

private lemma integrableOn_sq_div_tentProfile {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r ↦ (tentProfile a b r) ^ 2 / r) (Ioc 0 (2 * a)) := by
  rw [← Ioc_union_Ioc_eq_Ioc ha.le (by linarith : a ≤ 2 * a)]
  refine IntegrableOn.union ?_ ?_
  · refine ((by fun_prop : Continuous fun r ↦ (b / a) ^ 2 * r).integrableOn_Ioc).congr_fun ?_
      measurableSet_Ioc
    intro r hr; dsimp only; rw [tentProfile_eq_left hr.1.le hr.2]; field_simp [hr.1.ne']
  · exact ((((continuousOn_tentProfile ha).mono (Icc_subset_Icc_left ha.le)).pow 2).div
      continuousOn_id fun _ hr ↦ (ha.trans_le hr.1).ne').integrableOn_Icc.mono_set
        Ioc_subset_Icc_self

/-- The tent profile `tentProfile a b` is admissible (`IsAdmissible (2 * a)`) for `0 < a`. -/
theorem isAdmissible_tentProfile {a b : ℝ} (ha : 0 < a) :
    IsAdmissible (2 * a) (tentProfile a b) :=
  isAdmissible_iff.mpr ⟨(isPiecewiseC1On_tentProfile ha).absolutelyContinuousOnInterval,
    tentProfile_zero a b, tentProfile_two_mul a b, hasFiniteEnergy_iff.mpr
      ⟨integrableOn_mul_deriv_sq_tentProfile a b, integrableOn_sq_div_tentProfile ha,
        (continuousOn_id.mul ((continuousOn_tentProfile ha).pow 4)).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self⟩⟩

/-- Canonical embedding of the tent profile `tentProfile a b` into `VortexSpace (2 * a)`. -/
def tentVortex {a : ℝ} (ha : 0 < a) (b : ℝ) : VortexSpace (2 * a) :=
  VortexSpace.ofAdmissible (by positivity) (isAdmissible_tentProfile (b := b) ha)

/-- Pointwise agreement of `tentVortex ha b` with `tentProfile a b` on `[0, 2 * a]`. -/
theorem tentVortex_apply {a : ℝ} (ha : 0 < a) (b : ℝ) {r : ℝ} (hr : r ∈ Icc 0 (2 * a)) :
    tentVortex ha b r = tentProfile a b r :=
  VortexSpace.ofAdmissible_apply (by positivity) (isAdmissible_tentProfile (b := b) ha) hr

/-- Derivative agreement of `tentVortex ha b` with `tentProfile a b` on `(0, 2 * a)`. -/
theorem deriv_tentVortex {a : ℝ} (ha : 0 < a) (b : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 (2 * a)) :
    deriv (tentVortex ha b) r = deriv (tentProfile a b) r :=
  VortexSpace.deriv_ofAdmissible (by positivity) (isAdmissible_tentProfile (b := b) ha) hr

/-! ### Exact integrals `(2.28a)`--`(2.28d)` and `(3.20)` -/

private lemma integral_mul_pow_tentProfile {a : ℝ} (ha : 0 < a) (b : ℝ) (k : ℕ) :
    ∫ r in (0 : ℝ)..(2 * a), r * (tentProfile a b r) ^ k =
      (2 / ((k : ℝ) + 1)) * a ^ 2 * b ^ k := by
  have hint : IntervalIntegrable (fun r ↦ r * (tentProfile a b r) ^ k) volume 0 (2 * a) :=
    (continuousOn_id.mul
      ((continuousOn_tentProfile (b := b) ha).pow k)).intervalIntegrable_of_Icc (by linarith)
  have hpow : ∀ m : ℕ, ∫ x in (0 : ℝ)..a, x ^ m = a ^ (m + 1) / ((m : ℝ) + 1) := fun m ↦ by
    rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  have hL : ∫ r in (0 : ℝ)..a, r * (tentProfile a b r) ^ k =
      (b / a) ^ k * (a ^ (k + 2) / ((k : ℝ) + 2)) := by
    rw [intervalIntegral.integral_congr (fun r hr ↦ by
        rw [uIcc_of_le ha.le] at hr; rw [tentProfile_eq_left hr.1 hr.2, mul_pow]; ring
        : EqOn _ (fun r ↦ (b / a) ^ k * r ^ (k + 1)) _),
      intervalIntegral.integral_const_mul, hpow (k + 1)]; push_cast; ring_nf
  have hR : ∫ r in a..(2 * a), r * (tentProfile a b r) ^ k =
      (b / a) ^ k * (2 * a * (a ^ (k + 1) / ((k : ℝ) + 1)) - a ^ (k + 2) / ((k : ℝ) + 2)) := by
    have hsub := intervalIntegral.mul_integral_comp_sub_mul (c := (1 : ℝ)) (d := 2 * a)
      (a := (0 : ℝ)) (b := a) (f := fun r ↦ r * (2 * a - r) ^ k)
    simp only [one_mul, sub_zero, show 2 * a - a = a by ring] at hsub
    rw [intervalIntegral.integral_congr (fun r hr ↦ by
        rw [uIcc_of_le (by linarith : a ≤ 2 * a)] at hr
        rw [tentProfile_eq_right hr.1 hr.2, mul_pow]; ring
        : EqOn _ (fun r ↦ (b / a) ^ k * (r * (2 * a - r) ^ k)) _),
      intervalIntegral.integral_const_mul, ← hsub, show (fun x : ℝ ↦
        (2 * a - x) * (2 * a - (2 * a - x)) ^ k) = fun x ↦ 2 * a * x ^ k - x ^ (k + 1) from
        funext fun x ↦ by ring,
      intervalIntegral.integral_sub ((by fun_prop : Continuous fun x : ℝ ↦
        2 * a * x ^ k).intervalIntegrable 0 a) ((continuous_pow (k + 1)).intervalIntegrable 0 a),
      intervalIntegral.integral_const_mul, hpow k, hpow (k + 1)]; push_cast; ring_nf
  rw [intervalIntegral_split_mid ha.le hint, hL, hR, div_pow, pow_add a k 2, pow_succ a k]
  field_simp [ha.ne', pow_ne_zero k ha.ne', show (k : ℝ) + 1 ≠ 0 by positivity,
    show (k : ℝ) + 2 ≠ 0 by positivity]; ring

/-- Weighted quadratic integral $\int_0^{2a} r u_0(r)^2 \, dr = \frac{2}{3} a^2 b^2$ for the
tent profile. -/
theorem integral_mul_sq_tentProfile {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ r in (0 : ℝ)..(2 * a), r * (tentProfile a b r) ^ 2 = (2 / 3 : ℝ) * a ^ 2 * b ^ 2 := by
  convert integral_mul_pow_tentProfile ha b 2 using 2; norm_num

/-- Beam power of `tentProfile`: $P(u_0) = \frac{4\pi}{3} a^2 b^2$. -/
theorem beamPower_tentProfile {a : ℝ} (ha : 0 < a) (b : ℝ) :
    beamPower (2 * a) (tentProfile a b) = (4 * Real.pi / 3) * a ^ 2 * b ^ 2 := by
  rw [beamPower_def, integral_mul_sq_tentProfile ha b]; ring

/-- Weighted derivative integral $\int_0^{2a} r (u_0'(r))^2 \, dr = 2 b^2$. -/
theorem integral_mul_deriv_sq_tentProfile {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ r in (0 : ℝ)..(2 * a), r * (deriv (tentProfile a b) r) ^ 2 = 2 * b ^ 2 := by
  rw [show ∫ r in (0 : ℝ)..(2 * a), r * (deriv (tentProfile a b) r) ^ 2 =
      ∫ r in (0 : ℝ)..(2 * a), (b / a) ^ 2 * r from intervalIntegral.integral_congr_ae (by
        filter_upwards [ae_ne_volume a, ae_ne_volume (2 * a)] with r hra hr2a hm
        rw [uIoc_of_le (by linarith : (0 : ℝ) ≤ 2 * a)] at hm
        rcases lt_or_gt_of_ne hra with h | h
        · rw [deriv_tentProfile_left ⟨hm.1, h⟩]; ring
        · rw [deriv_tentProfile_right ⟨h, lt_of_le_of_ne hm.2 hr2a⟩]; ring),
    intervalIntegral.integral_const_mul, integral_id]; field_simp [ha.ne']; ring

/-- Weighted reciprocal integral $\int_0^{2a} \frac{u_0(r)^2}{r} \, dr =
2 b^2 (2 \ln 2 - 1)$. -/
theorem integral_sq_div_tentProfile {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ r in (0 : ℝ)..(2 * a), (tentProfile a b r) ^ 2 / r =
      2 * b ^ 2 * (2 * Real.log 2 - 1) := by
  have hsplit := intervalIntegral_split_mid ha.le
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (integrableOn_sq_div_tentProfile (b := b) ha))
  have hL : ∫ r in (0 : ℝ)..a, (tentProfile a b r) ^ 2 / r = b ^ 2 / 2 := by
    rw [show ∫ r in (0 : ℝ)..a, (tentProfile a b r) ^ 2 / r = ∫ r in (0 : ℝ)..a, (b / a) ^ 2 * r
        from intervalIntegral.integral_congr_ae (by
          filter_upwards [ae_ne_volume (0 : ℝ)] with r hr0 hm
          rw [uIoc_of_le ha.le] at hm; rw [tentProfile_eq_left hm.1.le hm.2]
          field_simp [hr0]), intervalIntegral.integral_const_mul, integral_id]
    field_simp [ha.ne']; ring
  have hR : ∫ r in a..(2 * a), (tentProfile a b r) ^ 2 / r =
      b ^ 2 * (4 * Real.log 2 - 5 / 2) := by
    have hinv : IntervalIntegrable (fun r : ℝ ↦ 4 * a ^ 2 * (1 / r)) volume a (2 * a) :=
      (continuousOn_const.mul (continuousOn_const.div continuousOn_id
        fun _ (hr : _ ∈ Icc a (2 * a)) ↦ (ha.trans_le hr.1).ne')).intervalIntegrable_of_Icc
        (by linarith)
    rw [intervalIntegral.integral_congr (fun r hr ↦ by
        rw [uIcc_of_le (by linarith : a ≤ 2 * a)] at hr; rw [tentProfile_eq_right hr.1 hr.2]
        field_simp [(ha.trans_le hr.1).ne']; ring
        : EqOn _ (fun r ↦ (b / a) ^ 2 * (4 * a ^ 2 * (1 / r) - 4 * a + r)) _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (hinv.sub (continuous_const.intervalIntegrable a (2 * a)))
        ((by fun_prop : Continuous fun r : ℝ ↦ r).intervalIntegrable a (2 * a)),
      intervalIntegral.integral_sub hinv (continuous_const.intervalIntegrable a (2 * a)),
      intervalIntegral.integral_const_mul, integral_one_div_of_pos ha (by linarith),
      intervalIntegral.integral_const, integral_id, mul_div_cancel_right₀ (2 : ℝ) ha.ne']
    simp only [smul_eq_mul]; field_simp [ha.ne']; ring
  rw [hsplit, hL, hR]; ring

/-- Quartic weighted integral $\int_0^{2a} r u_0(r)^4 \, dr = \frac{2}{5} a^2 b^4$. -/
theorem integral_mul_pow_four_tentProfile {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ r in (0 : ℝ)..(2 * a), r * (tentProfile a b r) ^ 4 = (2 / 5 : ℝ) * a ^ 2 * b ^ 4 := by
  convert integral_mul_pow_tentProfile ha b 4 using 2; norm_num

private lemma integral_tentVortex_eq {a : ℝ} (ha : 0 < a) (b : ℝ) (F : ℝ → ℝ → ℝ) :
    ∫ r in (0 : ℝ)..(2 * a), F r (tentVortex ha b r) =
      ∫ r in (0 : ℝ)..(2 * a), F r (tentProfile a b r) :=
  intervalIntegral.integral_congr fun r hr ↦ by
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * a)] at hr; rw [tentVortex_apply ha b hr]

/-- Beam power identity for `tentVortex ha b`. -/
theorem beamPower_tentVortex {a : ℝ} (ha : 0 < a) (b : ℝ) :
    beamPower (2 * a) (tentVortex ha b) = (4 * Real.pi / 3) * a ^ 2 * b ^ 2 := by
  rw [tentVortex, VortexSpace.beamPower_ofAdmissible, beamPower_tentProfile ha b]

/-- Weighted derivative integral for `tentVortex ha b`. -/
theorem integral_mul_deriv_sq_tentVortex {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ r in (0 : ℝ)..(2 * a), r * (deriv (tentVortex ha b) r) ^ 2 = 2 * b ^ 2 := by
  rw [← integral_mul_deriv_sq_tentProfile ha b]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_volume (2 * a)] with r hr2a hm
  rw [uIoc_of_le (by linarith : (0 : ℝ) ≤ 2 * a)] at hm
  rw [deriv_tentVortex ha b ⟨hm.1, lt_of_le_of_ne hm.2 hr2a⟩]

/-- Weighted reciprocal integral for `tentVortex ha b`. -/
theorem integral_sq_div_tentVortex {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ r in (0 : ℝ)..(2 * a), (tentVortex ha b r) ^ 2 / r = 2 * b ^ 2 * (2 * Real.log 2 - 1) := by
  rw [integral_tentVortex_eq ha b (fun _ u ↦ u ^ 2 / _), integral_sq_div_tentProfile ha b]

/-- Quartic weighted integral for `tentVortex ha b`. -/
theorem integral_mul_pow_four_tentVortex {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ r in (0 : ℝ)..(2 * a), r * (tentVortex ha b r) ^ 4 = (2 / 5 : ℝ) * a ^ 2 * b ^ 4 := by
  rw [integral_tentVortex_eq ha b (fun r u ↦ r * u ^ 4), integral_mul_pow_four_tentProfile ha b]

/-- Squared Hilbert norm of `tentVortex ha b`: $\|u_0\|_H^2 = 4 b^2 \ln 2$. -/
theorem norm_sq_tentVortex {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ‖tentVortex ha b‖ ^ 2 = 4 * b ^ 2 * Real.log 2 := by
  rw [(tentVortex ha b).norm_sq_eq_add_integrals (by positivity),
    integral_mul_deriv_sq_tentVortex ha b, integral_sq_div_tentVortex ha b]; ring

/-! ### Action upper bounds `(2.33)`, `(3.21)`, and helpers for Theorem 2.1(ii) & Lemma 3.3 -/

private lemma tentProfile_action_le_gen {a : ℝ} (ha : 0 < a) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 (2 * a))) (c b : ℝ) :
    (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..(2 * a),
      (r * (deriv (tentProfile a b) r) ^ 2 + ((n : ℝ) ^ 2 / r) * (tentProfile a b r) ^ 2 +
        (c - V r) * r * (tentProfile a b r) ^ 2 - (r / 2) * (tentProfile a b r) ^ 4) ≤
      b ^ 2 * (1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1) +
        (1 / 3 : ℝ) * a ^ 2 * (c + potNegMax V (2 * a)) - (1 / 10 : ℝ) * a ^ 2 * b ^ 2) := by
  have ha2 : (0 : ℝ) ≤ 2 * a := by linarith
  have hc := continuousOn_tentProfile (b := b) ha
  have h1 : IntervalIntegrable (fun r ↦ r * (deriv (tentProfile a b) r) ^ 2) volume 0 (2 * a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha2).mpr
      (integrableOn_mul_deriv_sq_tentProfile a b)
  have h2 : IntervalIntegrable (fun r ↦ ((n : ℝ) ^ 2 / r) * (tentProfile a b r) ^ 2) volume 0
      (2 * a) := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha2).mpr
    (((integrableOn_sq_div_tentProfile ha).const_mul ((n : ℝ) ^ 2)).congr
      (Eventually.of_forall fun _ ↦ by ring))
  have h3 : IntervalIntegrable (fun r ↦ (c - V r) * r * (tentProfile a b r) ^ 2) volume 0
      (2 * a) := (((continuousOn_const.sub hV).mul continuousOn_id).mul
    (hc.pow 2)).intervalIntegrable_of_Icc ha2
  have h3p : IntervalIntegrable
      (fun r ↦ (c + potNegMax V (2 * a)) * (r * (tentProfile a b r) ^ 2)) volume 0 (2 * a) :=
    ((continuousOn_id.mul (hc.pow 2)).const_smul
      (c + potNegMax V (2 * a))).intervalIntegrable_of_Icc ha2
  have h4 : IntervalIntegrable (fun r ↦ (r / 2) * (tentProfile a b r) ^ 4) volume 0 (2 * a) :=
    ((continuousOn_id.div_const 2).mul (hc.pow 4)).intervalIntegrable_of_Icc ha2
  have hmono := intervalIntegral.integral_mono_on ha2 (((h1.add h2).add h3).sub h4)
    (((h1.add h2).add h3p).sub h4) fun r hr ↦ by
      have hi := mul_le_mul_of_nonneg_right (by linarith [neg_potNegMax_le hV hr] :
        c - V r ≤ c + potNegMax V (2 * a)) (mul_nonneg hr.1 (sq_nonneg (tentProfile a b r)))
      linarith [mul_assoc (c - V r) r ((tentProfile a b r) ^ 2)]
  rw [intervalIntegral.integral_sub ((h1.add h2).add h3p) h4,
    intervalIntegral.integral_add (h1.add h2) h3p, intervalIntegral.integral_add h1 h2,
    integral_mul_deriv_sq_tentProfile ha b, show (fun r ↦ ((n : ℝ) ^ 2 / r) *
      (tentProfile a b r) ^ 2) = fun r ↦ (n : ℝ) ^ 2 * ((tentProfile a b r) ^ 2 / r) from
      funext fun _ ↦ by ring, intervalIntegral.integral_const_mul,
    integral_sq_div_tentProfile ha b, intervalIntegral.integral_const_mul,
    integral_mul_sq_tentProfile ha b, show (fun r ↦ (r / 2) * (tentProfile a b r) ^ 4) =
      fun r ↦ (1 / 2 : ℝ) * (r * (tentProfile a b r) ^ 4) from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, integral_mul_pow_four_tentProfile ha b] at hmono
  linarith

/-- Focusing action upper bound for `tentProfile a b`. -/
theorem actionFunctional_tentProfile_le {a : ℝ} (ha : 0 < a) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 (2 * a))) (b : ℝ) :
    actionFunctional (2 * a) n V 1 (tentProfile a b) ≤
      b ^ 2 * (1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1) +
        (1 / 3 : ℝ) * potNegMax V (2 * a) * a ^ 2 - (1 / 10 : ℝ) * a ^ 2 * b ^ 2) := by
  rw [actionFunctional_def, intervalIntegral.integral_congr (fun _ _ ↦ by ring : EqOn _
    (fun r ↦ r * (deriv (tentProfile a b) r) ^ 2 + ((n : ℝ) ^ 2 / r) * (tentProfile a b r) ^ 2 +
      (0 - V r) * r * (tentProfile a b r) ^ 2 - (r / 2) * (tentProfile a b r) ^ 4) _)]
  linarith [tentProfile_action_le_gen ha n hV 0 b]

/-- Focusing action upper bound for `tentVortex ha b`. -/
theorem actionFunctional_tentVortex_le {a : ℝ} (ha : 0 < a) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 (2 * a))) (b : ℝ) :
    actionFunctional (2 * a) n V 1 (tentVortex ha b) ≤
      b ^ 2 * (1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1) +
        (1 / 3 : ℝ) * potNegMax V (2 * a) * a ^ 2 - (1 / 10 : ℝ) * a ^ 2 * b ^ 2) := by
  rw [tentVortex, VortexSpace.actionFunctional_ofAdmissible]
  exact actionFunctional_tentProfile_le ha n hV b

/-- Saddle-point action upper bound for `tentProfile a b`. -/
theorem saddleAction_tentProfile_le {a : ℝ} (ha : 0 < a) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 (2 * a))) (β b : ℝ) :
    saddleAction (2 * a) n V β (tentProfile a b) ≤
      b ^ 2 * (1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1) +
        (1 / 3 : ℝ) * a ^ 2 * (β + potNegMax V (2 * a)) - (1 / 10 : ℝ) * a ^ 2 * b ^ 2) := by
  rw [saddleAction_def]; exact tentProfile_action_le_gen ha n hV β b

/-- Saddle-point action upper bound for `tentVortex ha b`. -/
theorem saddleAction_tentVortex_le {a : ℝ} (ha : 0 < a) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 (2 * a))) (β b : ℝ) :
    saddleAction (2 * a) n V β (tentVortex ha b) ≤
      b ^ 2 * (1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1) +
        (1 / 3 : ℝ) * a ^ 2 * (β + potNegMax V (2 * a)) - (1 / 10 : ℝ) * a ^ 2 * b ^ 2) := by
  rw [tentVortex, VortexSpace.saddleAction_ofAdmissible]
  exact saddleAction_tentProfile_le ha n hV β b

/-- Existence of a test element in `VortexSpace R` with arbitrarily large squared norm and
strictly negative saddle action. -/
theorem exists_tentVortex_norm_gt_and_saddleAction_neg {R : ℝ} (hR : 0 < R) (n : ℤ)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 R)) (β K : ℝ) :
    ∃ v : VortexSpace R, K < ‖v‖ ^ 2 ∧ saddleAction R n V β v < 0 := by
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ R = 2 * a := ⟨R / 2, half_pos hR, by ring⟩
  let M : ℝ := 1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1) +
    (1 / 3 : ℝ) * a ^ 2 * (β + potNegMax V (2 * a))
  let B : ℝ := max 1 (max (K / (4 * Real.log 2) + 1) (10 * M / a ^ 2 + 1))
  let b : ℝ := Real.sqrt B
  have hb_sq : b ^ 2 = B := Real.sq_sqrt ((le_max_left _ _).trans' zero_le_one)
  refine ⟨tentVortex ha b, ?_, ?_⟩
  · have hK : K / (4 * Real.log 2) < b ^ 2 := hb_sq ▸ lt_of_lt_of_le (lt_add_one _)
      ((le_max_left _ _).trans (le_max_right _ _))
    have hmul := mul_lt_mul_of_pos_right hK (by positivity : 0 < 4 * Real.log 2)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul; rw [norm_sq_tentVortex ha b]; linarith
  · have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have hM : 10 * M / a ^ 2 < b ^ 2 := hb_sq ▸ lt_of_lt_of_le (lt_add_one _)
      ((le_max_right _ _).trans (le_max_right _ _))
    have hdiv : a ^ 2 * (10 * M / a ^ 2) = 10 * M := by field_simp [ha2.ne']
    have hneg : b ^ 2 * (M - (1 / 10 : ℝ) * a ^ 2 * b ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (hb_sq.symm ▸ (le_max_left _ _).trans_lt' zero_lt_one)
        (by linarith [mul_lt_mul_of_pos_left hM ha2])
    dsimp only [M] at hneg; linarith [saddleAction_tentVortex_le ha n hV β b, hneg]

/-- Existence of a positive amplitude `b` such that `tentProfile (R / 2) b` is admissible on
`[0, R]` with prescribed beam power `P₀` and `(R / 2) ^ 2 * b ^ 2 = 3 * P₀ / (4 * π)`. -/
theorem exists_tentProfile_beamPower_eq {R P₀ : ℝ} (hR : 0 < R) (hP0 : 0 < P₀) :
    ∃ b : ℝ, 0 < b ∧ IsAdmissible R (tentProfile (R / 2) b) ∧
      beamPower R (tentProfile (R / 2) b) = P₀ ∧
      (R / 2) ^ 2 * b ^ 2 = 3 * P₀ / (4 * Real.pi) := by
  have ha : 0 < R / 2 := half_pos hR; have hpi : 0 < Real.pi := Real.pi_pos
  let b : ℝ := Real.sqrt (3 * P₀ / (4 * Real.pi * (R / 2) ^ 2))
  have hab : (R / 2) ^ 2 * b ^ 2 = 3 * P₀ / (4 * Real.pi) := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [ha.ne', hpi.ne']
  have hR_eq : 2 * (R / 2) = R := by ring
  refine ⟨b, Real.sqrt_pos.mpr (by positivity), ?_, ?_, hab⟩
  · nth_rw 1 [← hR_eq]; exact isAdmissible_tentProfile (b := b) ha
  · nth_rw 1 [← hR_eq]; rw [beamPower_tentProfile ha b, mul_assoc, hab]; field_simp [hpi.ne']

/-! ### $C^1$ quadratic smoothings `(3.15)`--`(3.18)` -/

/-- Quadratic smoothing cap $Q_\varepsilon(r) = -\frac{b}{2a\varepsilon}(r^2 - 2ar +
(a - \varepsilon)^2)$ on $[a - \varepsilon, a + \varepsilon]$. -/
def tentQuad (a b ε r : ℝ) : ℝ := -(b / (2 * a * ε)) * (r ^ 2 - 2 * a * r + (a - ε) ^ 2)

/-- Definitional unfolding of `tentQuad`. -/
theorem tentQuad_def (a b ε r : ℝ) :
    tentQuad a b ε r = -(b / (2 * a * ε)) * (r ^ 2 - 2 * a * r + (a - ε) ^ 2) := by
  unfold tentQuad; rfl

/-- $C^1$ smoothed tent profile `u_ε` agreeing with `tentQuad` on `[a - ε, a + ε]` and
`tentProfile` outside. -/
def tentSmooth (a b ε r : ℝ) : ℝ :=
  if r ∈ Icc (a - ε) (a + ε) then tentQuad a b ε r else tentProfile a b r

/-- Definitional unfolding of `tentSmooth`. -/
theorem tentSmooth_def (a b ε r : ℝ) :
    tentSmooth a b ε r = if r ∈ Icc (a - ε) (a + ε) then
      tentQuad a b ε r else tentProfile a b r := by unfold tentSmooth; rfl

private def tentSmoothDeriv (a b ε r : ℝ) : ℝ :=
  if r < a - ε then b / a else if r ≤ a + ε then (b / (a * ε)) * (a - r) else -(b / a)

/-- Boundary value of `tentSmooth` at `r = 0` when `ε < a`. -/
theorem tentSmooth_zero {a : ℝ} (b : ℝ) {ε : ℝ} (hεa : ε < a) : tentSmooth a b ε 0 = 0 := by
  rw [tentSmooth_def, ite_eq_right (by rintro ⟨h1, _⟩; linarith), tentProfile_zero]

/-- Boundary value of `tentSmooth` at `r = 2 * a` when `ε < a`. -/
theorem tentSmooth_two_mul {a : ℝ} (b : ℝ) {ε : ℝ} (hεa : ε < a) :
    tentSmooth a b ε (2 * a) = 0 := by
  rw [tentSmooth_def, ite_eq_right (by rintro ⟨_, h2⟩; linarith), tentProfile_two_mul]

private lemma tentQuad_endpoints {a b ε : ℝ} (hε0 : 0 < ε) (hεa : ε < a) :
    tentQuad a b ε (a - ε) = (b / a) * (a - ε) ∧
      tentQuad a b ε (a + ε) = (b / a) * (a - ε) := by
  refine ⟨?_, ?_⟩ <;> · rw [tentQuad_def]; field_simp [(hε0.trans hεa).ne', hε0.ne']; ring

private lemma hasDerivAt_tentQuad {a b ε r : ℝ} (hε0 : 0 < ε) (hεa : ε < a) :
    HasDerivAt (tentQuad a b ε) ((b / (a * ε)) * (a - r)) r := by
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 2 * a * x + (a - ε) ^ 2) (2 * r - 2 * a) r := by
    simpa using ((hasDerivAt_pow 2 r).fun_sub ((hasDerivAt_id r).const_mul (2 * a))).fun_add
      (hasDerivAt_const r ((a - ε) ^ 2))
  have hq : HasDerivAt (tentQuad a b ε) (-(b / (2 * a * ε)) * (2 * r - 2 * a)) r :=
    (hp.const_mul _).congr_of_eventuallyEq <| Eventually.of_forall fun x ↦ by rw [tentQuad_def]
  convert hq using 1; field_simp [(hε0.trans hεa).ne', hε0.ne']; ring

private lemma tentSmooth_eq_left {a b ε r : ℝ} (hε0 : 0 < ε) (hεa : ε < a)
    (h0 : 0 ≤ r) (hr : r ≤ a - ε) : tentSmooth a b ε r = (b / a) * r := by
  rw [tentSmooth_def]; split_ifs with h
  · rw [le_antisymm hr h.1, (tentQuad_endpoints hε0 hεa).1]
  · exact tentProfile_eq_left h0 (hr.trans (by linarith))

private lemma tentSmooth_eq_right {a b ε r : ℝ} (hε0 : 0 < ε) (hεa : ε < a)
    (hr : a + ε ≤ r) (hr2a : r ≤ 2 * a) : tentSmooth a b ε r = (b / a) * (2 * a - r) := by
  rw [tentSmooth_def]; split_ifs with h
  · rw [le_antisymm h.2 hr, (tentQuad_endpoints hε0 hεa).2]; ring
  · exact tentProfile_eq_right (by linarith) hr2a

private lemma hasDerivAt_glue {f gL gR : ℝ → ℝ} {c d : ℝ}
    (hdL : HasDerivAt gL d c) (hdR : HasDerivAt gR d c)
    (hfL : f =ᶠ[𝓝[≤] c] gL) (hfR : f =ᶠ[𝓝[≥] c] gR)
    (hcL : f c = gL c) (hcR : f c = gR c) : HasDerivAt f d c := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := c)]
  exact (hdL.hasDerivWithinAt.congr_of_eventuallyEq hfL hcL).union
    (hdR.hasDerivWithinAt.congr_of_eventuallyEq hfR hcR)

/-- Global derivative of `tentSmooth a b ε` on `(0, 2 * a)`. -/
theorem hasDerivAt_tentSmooth {a : ℝ} (b : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hεa : ε < a)
    {r : ℝ} (hr : r ∈ Ioo 0 (2 * a)) :
    HasDerivAt (tentSmooth a b ε)
      (if r < a - ε then b / a
        else if r ≤ a + ε then (b / (a * ε)) * (a - r) else -(b / a)) r := by
  have ha : 0 < a := hε0.trans hεa
  have hQ : ∀ {x}, x ∈ Icc (a - ε) (a + ε) → tentSmooth a b ε x = tentQuad a b ε x :=
    fun hx ↦ by rw [tentSmooth_def, ite_eq_left hx]
  have hlin_L : ∀ x, HasDerivAt (fun t ↦ (b / a) * t) (b / a) x := fun x ↦ by
    simpa using (hasDerivAt_id x).const_mul (b / a)
  have hlin_R : ∀ x, HasDerivAt (fun t ↦ (b / a) * (2 * a - t)) (-(b / a)) x := fun x ↦ by
    simpa [mul_neg, mul_one] using ((hasDerivAt_id x).const_sub (2 * a)).const_mul (b / a)
  by_cases h1 : r < a - ε
  · rw [ite_eq_left h1]; exact (hlin_L r).congr_of_eventuallyEq <| Eventually.mono
      (isOpen_Ioo.mem_nhds ⟨hr.1, h1⟩) fun _ hx ↦ tentSmooth_eq_left hε0 hεa hx.1.le hx.2.le
  · push Not at h1; rcases eq_or_lt_of_le h1 with rfl | h1lt
    · have hv : (b / (a * ε)) * (a - (a - ε)) = b / a := by field_simp; ring
      rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith), hv]
      exact hasDerivAt_glue (hlin_L (a - ε)) (hv ▸ hasDerivAt_tentQuad hε0 hεa)
        (Eventually.mono (Icc_mem_nhdsLE (by linarith : (0 : ℝ) < a - ε)) fun _ hx ↦
          tentSmooth_eq_left hε0 hεa hx.1 hx.2)
        (Eventually.mono (Icc_mem_nhdsGE (by linarith : a - ε < a + ε)) fun _ ↦ hQ)
        (tentSmooth_eq_left hε0 hεa (by linarith) le_rfl) (hQ ⟨le_rfl, by linarith⟩)
    · by_cases h2 : r < a + ε
      · rw [ite_eq_right (not_lt.mpr h1lt.le), ite_eq_left h2.le]
        exact (hasDerivAt_tentQuad hε0 hεa).congr_of_eventuallyEq <| Eventually.mono
          (isOpen_Ioo.mem_nhds ⟨h1lt, h2⟩) fun _ hx ↦ hQ ⟨hx.1.le, hx.2.le⟩
      · push Not at h2; rcases eq_or_lt_of_le h2 with rfl | h2lt
        · have hv : (b / (a * ε)) * (a - (a + ε)) = -(b / a) := by field_simp; ring
          rw [ite_eq_right (by linarith), ite_eq_left le_rfl, hv]
          exact hasDerivAt_glue (hv ▸ hasDerivAt_tentQuad hε0 hεa) (hlin_R (a + ε))
            (Eventually.mono (Icc_mem_nhdsLE (by linarith : a - ε < a + ε)) fun _ ↦ hQ)
            (Eventually.mono (Icc_mem_nhdsGE (by linarith : a + ε < 2 * a)) fun _ hx ↦
              tentSmooth_eq_right hε0 hεa hx.1 hx.2)
            (hQ ⟨by linarith, le_rfl⟩) (tentSmooth_eq_right hε0 hεa le_rfl (by linarith))
        · rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr h2lt)]
          exact (hlin_R r).congr_of_eventuallyEq <| Eventually.mono (isOpen_Ioo.mem_nhds
            ⟨h2lt, hr.2⟩) fun _ hx ↦ tentSmooth_eq_right hε0 hεa hx.1.le hx.2.le

private lemma continuousOn_tentSmooth {a : ℝ} (b : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hεa : ε < a) :
    ContinuousOn (tentSmooth a b ε) (Icc 0 (2 * a)) :=
  continuousOn_Icc_union3 (a - ε) (a + ε) (by linarith) (by linarith) (by linarith)
    ((by fun_prop : Continuous fun r ↦ (b / a) * r).continuousOn.congr
      fun _ hr ↦ tentSmooth_eq_left hε0 hεa hr.1 hr.2)
    ((by unfold tentQuad; fun_prop : Continuous (tentQuad a b ε)).continuousOn.congr
      fun _ hr ↦ by rw [tentSmooth_def, ite_eq_left hr])
    ((by fun_prop : Continuous fun r ↦ (b / a) * (2 * a - r)).continuousOn.congr
      fun _ hr ↦ tentSmooth_eq_right hε0 hεa hr.1 hr.2)

private lemma continuousOn_tentSmoothDeriv {a : ℝ} (b : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hεa : ε < a) :
    ContinuousOn (tentSmoothDeriv a b ε) (Icc 0 (2 * a)) := by
  have ha : 0 < a := hε0.trans hεa
  refine continuousOn_Icc_union3 (a - ε) (a + ε) (by linarith) (by linarith) (by linarith)
    ((continuousOn_const (c := b / a)).congr fun r hr ↦ ?_)
    ((by fun_prop : Continuous fun r ↦ (b / (a * ε)) * (a - r)).continuousOn.congr fun r hr ↦ by
      dsimp only [tentSmoothDeriv]; rw [ite_eq_right (not_lt.mpr hr.1), ite_eq_left hr.2])
    ((continuousOn_const (c := -(b / a))).congr fun r hr ↦ ?_)
  · dsimp only [tentSmoothDeriv]; split_ifs with hlt hle <;> [rfl; skip; linarith [hr.2] ]
    rw [le_antisymm hr.2 (not_lt.mp hlt)]; field_simp; ring
  · dsimp only [tentSmoothDeriv]; split_ifs with hlt hle <;> [linarith [hr.1]; skip; rfl]
    rw [le_antisymm hle hr.1]; field_simp; ring

/-- Smoothness $u_\varepsilon \in C^1([0, 2a])$ of `tentSmooth a b ε`. -/
theorem contDiffOn_tentSmooth {a : ℝ} (b : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hεa : ε < a) :
    ContDiffOn ℝ 1 (tentSmooth a b ε) (Icc 0 (2 * a)) :=
  TauCeti.contDiffOn_Icc_of_continuous_jet (n := 1)
    (J := fun j ↦ match j with | 0 => tentSmooth a b ε | _ => tentSmoothDeriv a b ε)
    (fun _ _ ↦ rfl)
    (fun j hj ↦ by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;>
      [exact continuousOn_tentSmooth b hε0 hεa; exact continuousOn_tentSmoothDeriv b hε0 hεa])
    (fun j hj _ hr ↦ by
      rcases Nat.lt_one_iff.mp hj with rfl; exact hasDerivAt_tentSmooth b hε0 hεa hr)

/-- Pointwise derivative bound $|u_\varepsilon'(r)| \le |b| / a$ for `tentSmooth` on
`[a - ε, a + ε]`. -/
theorem abs_deriv_tentSmooth_le {a b ε r : ℝ} (hε0 : 0 < ε) (hεa : ε < a)
    (hr : r ∈ Icc (a - ε) (a + ε)) : |deriv (tentSmooth a b ε) r| ≤ |b| / a := by
  have ha : 0 < a := hε0.trans hεa
  rw [(hasDerivAt_tentSmooth b hε0 hεa ⟨by linarith [hr.1], by linarith [hr.2]⟩).deriv,
    ite_eq_right (not_lt.mpr hr.1), ite_eq_left hr.2, abs_mul, abs_div,
    abs_of_pos (mul_pos ha hε0)]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩ :
    |a - r| ≤ ε) (by positivity)).trans_eq (by field_simp)

private lemma tentSmooth_quad_diff {a b ε r : ℝ} (hε0 : 0 < ε) (hr : r ∈ Icc (a - ε) (a + ε)) :
    tentSmooth a b ε r = (b / (2 * a * ε)) * (ε * (2 * a - ε) - (r - a) ^ 2) ∧
      (r - a) ^ 2 ≤ ε ^ 2 := by
  refine ⟨by rw [tentSmooth_def, ite_eq_left hr, tentQuad_def]; ring, ?_⟩
  simpa [sq_abs, abs_of_pos hε0] using sq_le_sq.mpr
    (by rw [abs_of_pos hε0]; exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩)

/-- Pointwise upper, lower, and derivative bounds on `tentSmooth` over `[a - ε, a + ε]`. -/
theorem tentSmooth_bounds {a b ε r : ℝ} (hε0 : 0 < ε) (hεa : ε < a) (hb : 0 ≤ b)
    (hr : r ∈ Icc (a - ε) (a + ε)) :
    (b / a) * (a - ε) ≤ tentSmooth a b ε r ∧
      tentSmooth a b ε r ≤ (b / a) * (a - ε / 2) ∧ |deriv (tentSmooth a b ε) r| ≤ |b| / a := by
  have ha : 0 < a := hε0.trans hεa; obtain ⟨h_id, hsq_le⟩ := tentSmooth_quad_diff hε0 hr
  have hc : 0 ≤ b / (2 * a * ε) := div_nonneg hb (by positivity)
  refine ⟨?_, ?_, abs_deriv_tentSmooth_le hε0 hεa hr⟩
  · exact (le_of_eq (by field_simp; ring)).trans ((mul_le_mul_of_nonneg_left (by linarith :
      ε * (2 * a - ε) - ε ^ 2 ≤ ε * (2 * a - ε) - (r - a) ^ 2) hc).trans_eq h_id.symm)
  · exact h_id.trans_le ((mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (r - a)] :
      ε * (2 * a - ε) - (r - a) ^ 2 ≤ ε * (2 * a - ε)) hc).trans_eq (by field_simp))

/-- Uniform pointwise bound `|tentSmooth a b ε r| ≤ |b|` for `0 < ε < a`. -/
theorem abs_tentSmooth_le {a b ε r : ℝ} (hε0 : 0 < ε) (hεa : ε < a) :
    |tentSmooth a b ε r| ≤ |b| := by
  have ha : 0 < a := hε0.trans hεa
  by_cases hr : r ∈ Icc (a - ε) (a + ε)
  · obtain ⟨h_id, hsq_le⟩ := tentSmooth_quad_diff (b := b) hε0 hr
    rw [h_id, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * a * ε),
      abs_of_nonneg (by nlinarith [sq_nonneg (r - a)] : 0 ≤ ε * (2 * a - ε) - (r - a) ^ 2)]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (r - a)] :
      ε * (2 * a - ε) - (r - a) ^ 2 ≤ 2 * a * ε) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  · rw [tentSmooth_def, ite_eq_right hr]; exact abs_tentProfile_le ha

/-- The smoothed profile `tentSmooth a b ε` is admissible (`IsAdmissible (2 * a)`). -/
theorem isAdmissible_tentSmooth {a : ℝ} (b : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hεa : ε < a) :
    IsAdmissible (2 * a) (tentSmooth a b ε) := by
  refine isAdmissible_iff.mpr
    ⟨(TauCeti.IsPiecewiseC1On.of_contDiffOn (uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * a) ▸
        contDiffOn_tentSmooth b hε0 hεa)).absolutelyContinuousOnInterval,
      tentSmooth_zero b hεa, tentSmooth_two_mul b hεa, hasFiniteEnergy_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · refine ((continuousOn_id.mul ((continuousOn_tentSmoothDeriv b hε0 hεa).pow 2)
      ).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (ae_ne_volume (2 * a))]
      with r hr hr2a
    rw [(hasDerivAt_tentSmooth b hε0 hεa ⟨hr.1, lt_of_le_of_ne hr.2 hr2a⟩).deriv]; rfl
  · rw [← Ioc_union_Ioc_eq_Ioc (by linarith : (0 : ℝ) ≤ a - ε) (by linarith : a - ε ≤ 2 * a)]
    refine IntegrableOn.union ?_ ?_
    · refine ((by fun_prop : Continuous fun r ↦ (b / a) ^ 2 * r).integrableOn_Ioc).congr_fun ?_
        measurableSet_Ioc
      intro r hr; dsimp only; rw [tentSmooth_eq_left hε0 hεa hr.1.le hr.2]; field_simp [hr.1.ne']
    · exact ((((continuousOn_tentSmooth b hε0 hεa).mono (Icc_subset_Icc_left (by linarith))).pow
        2).div continuousOn_id fun r hr ↦ (by linarith [hr.1] : r ≠ 0)).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
  · exact (continuousOn_id.mul ((continuousOn_tentSmooth b hε0 hεa).pow
      4)).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Canonical embedding of the $C^1$ smoothing `tentSmooth a b ε` into `VortexSpace (2 * a)`. -/
def tentSmoothVortex {a : ℝ} (ha : 0 < a) (b ε : ℝ) (hε0 : 0 < ε) (hεa : ε < a) :
    VortexSpace (2 * a) :=
  VortexSpace.ofAdmissible (by positivity) (isAdmissible_tentSmooth b hε0 hεa)

/-- Pointwise agreement of `tentSmoothVortex` with `tentSmooth` on `[0, 2 * a]`. -/
theorem tentSmoothVortex_apply {a : ℝ} (ha : 0 < a) (b ε : ℝ) (hε0 : 0 < ε) (hεa : ε < a)
    {r : ℝ} (hr : r ∈ Icc 0 (2 * a)) :
    tentSmoothVortex ha b ε hε0 hεa r = tentSmooth a b ε r :=
  VortexSpace.ofAdmissible_apply (by positivity) (isAdmissible_tentSmooth b hε0 hεa) hr

/-- Quantitative $H$-norm error bound $\|u_\varepsilon - u_0\|_H^2 \le \frac{32 b^2}{a}
\varepsilon$ for `0 < ε ≤ a / 2`. -/
theorem norm_sq_tentSmoothVortex_sub_tentVortex_le {a : ℝ} (ha : 0 < a) (b ε : ℝ)
    (hε0 : 0 < ε) (hε_half : ε ≤ a / 2) :
    ‖tentSmoothVortex ha b ε hε0 (hε_half.trans_lt (half_lt_self ha)) -
        tentVortex ha b‖ ^ 2 ≤ (32 * b ^ 2 / a) * ε := by
  have hεa : ε < a := hε_half.trans_lt (half_lt_self ha)
  let uε := tentSmoothVortex ha b ε hε0 hεa; let u0 := tentVortex ha b
  change ‖uε - u0‖ ^ 2 ≤ (32 * b ^ 2 / a) * ε
  rw [(uε - u0).norm_sq_eq_add_integrals (by positivity)]
  have ha2 : (0 : ℝ) ≤ 2 * a := by linarith
  have h_diff : ∀ r ∈ Ioo 0 (2 * a), (uε - u0) r = tentSmooth a b ε r - tentProfile a b r :=
    fun r hr ↦ by rw [VortexSpace.sub_apply, tentSmoothVortex_apply ha b ε hε0 hεa
      (Ioo_subset_Icc_self hr), tentVortex_apply ha b (Ioo_subset_Icc_self hr)]
  have h_out : ∀ r ∈ Ioo 0 (2 * a), r ∉ Icc (a - ε) (a + ε) → deriv (uε - u0) r = 0 :=
    fun r hr hnot ↦ by
      have hev : (fun x ↦ (uε - u0) x) =ᶠ[𝓝 r] fun _ ↦ 0 := Eventually.mono
        ((isOpen_Ioo.sdiff isClosed_Icc).mem_nhds ⟨hr, hnot⟩) fun x hx ↦ by
          dsimp only; rw [h_diff x hx.1, tentSmooth_def, ite_eq_right hx.2, sub_self]
      change deriv (fun x ↦ (uε - u0) x) r = 0; rw [hev.deriv_eq, deriv_const']
  have h_bnd : ∀ r ∈ Ioo (a - ε) (a + ε), r ≠ a → |deriv (uε - u0) r| ≤ 2 * |b| / a :=
    fun r hr hra ↦ by
      have hr0 : r ∈ Ioo 0 (2 * a) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hd2 : DifferentiableAt ℝ (tentProfile a b) r ∧ |deriv (tentProfile a b) r| = |b| / a :=
        (lt_or_gt_of_ne hra).elim (fun h ↦ ⟨(hasDerivAt_tentProfile_left
          ⟨hr0.1, h⟩).differentiableAt, by rw [deriv_tentProfile_left ⟨hr0.1, h⟩, abs_div,
          abs_of_pos ha]⟩) (fun h ↦ ⟨(hasDerivAt_tentProfile_right ⟨h, hr0.2⟩).differentiableAt,
          by rw [deriv_tentProfile_right ⟨h, hr0.2⟩, abs_neg, abs_div, abs_of_pos ha]⟩)
      have hder : deriv (uε - u0) r = deriv (tentSmooth a b ε) r - deriv (tentProfile a b) r := by
        change deriv (fun x ↦ (uε - u0) x) r = _
        rw [Filter.EventuallyEq.deriv_eq (Eventually.mono (isOpen_Ioo.mem_nhds hr0) h_diff),
          deriv_fun_sub (hasDerivAt_tentSmooth b hε0 hεa hr0).differentiableAt hd2.1]
      rw [hder]; linarith [abs_sub (deriv (tentSmooth a b ε) r) (deriv (tentProfile a b) r),
        abs_deriv_tentSmooth_le (b := b) hε0 hεa (Ioo_subset_Icc_self hr), hd2.2,
        show |b| / a + |b| / a = 2 * |b| / a by ring]
  let G : ℝ → ℝ := (Icc (a - ε) (a + ε)).indicator (fun _ ↦ 8 * b ^ 2 / a)
  have hG_int : IntervalIntegrable G volume 0 (2 * a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha2).mpr ((integrableOn_const
      (C := 8 * b ^ 2 / a) (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc)
  have hG_eval : ∫ r in (0 : ℝ)..(2 * a), G r = (16 * b ^ 2 / a) * ε := by
    rw [intervalIntegral.integral_of_le ha2, setIntegral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul,
      inter_eq_right.mpr (Icc_subset_Ioc (by linarith) (by linarith)),
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hI1 : ∫ r in (0 : ℝ)..(2 * a), r * (deriv (uε - u0) r) ^ 2 ≤ (16 * b ^ 2 / a) * ε := by
    rw [← hG_eval]; refine intervalIntegral.integral_mono_ae_restrict ha2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha2).mpr
        ((uε - u0).integrableOn_mul_deriv_sq (by positivity))) hG_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (ae_ne_volume (0 : ℝ)),
      ae_restrict_of_ae (ae_ne_volume (a - ε)), ae_restrict_of_ae (ae_ne_volume a),
      ae_restrict_of_ae (ae_ne_volume (a + ε)), ae_restrict_of_ae (ae_ne_volume (2 * a))] with
      r hr hr0 hrl hra hrr hr2a
    by_cases hmem : r ∈ Icc (a - ε) (a + ε)
    · have h2 := pow_le_pow_left₀ (abs_nonneg _)
        (h_bnd r ⟨lt_of_le_of_ne hmem.1 hrl.symm, lt_of_le_of_ne hmem.2 hrr⟩ hra) 2
      rw [sq_abs, div_pow, mul_pow, sq_abs] at h2; simp only [G, indicator_of_mem hmem]
      exact (mul_le_mul hr.2 (by linarith : (deriv (uε - u0) r) ^ 2 ≤ 4 * b ^ 2 / a ^ 2)
        (sq_nonneg _) (by positivity)).trans_eq (by field_simp [ha.ne']; ring)
    · simp [G, hmem, h_out r ⟨lt_of_le_of_ne hr.1 hr0.symm, lt_of_le_of_ne hr.2 hr2a⟩ hmem]
  have hI2 : ∫ r in (0 : ℝ)..(2 * a), ((uε - u0) r) ^ 2 / r ≤ (16 * b ^ 2 / a) * ε := by
    rw [← hG_eval]; refine intervalIntegral.integral_mono_on ha2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha2).mpr (uε - u0).integrableOn_sq_div)
      hG_int fun r hr ↦ ?_
    by_cases hmem : r ∈ Icc (a - ε) (a + ε)
    · simp only [G, indicator_of_mem hmem]; rw [VortexSpace.sub_apply,
        tentSmoothVortex_apply ha b ε hε0 hεa hr, tentVortex_apply ha b hr]
      have hle := pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by
        linarith [abs_tentSmooth_le (b := b) (r := r) hε0 hεa, abs_tentProfile_le (b := b)
          (r := r) ha] : |tentSmooth a b ε r| + |tentProfile a b r| ≤ 2 * |b|)) 2
      rw [sq_abs, mul_pow, sq_abs] at hle; exact (div_le_div₀ (by positivity)
        (by linarith : (tentSmooth a b ε r - tentProfile a b r) ^ 2 ≤ 4 * b ^ 2) (half_pos ha)
        (by linarith [hmem.1, hε_half])).trans_eq (by field_simp [ha.ne']; ring)
    · simp only [G, indicator_of_notMem hmem]
      exact (eq_or_lt_of_le hr.1).elim (fun h ↦ by simp [← h]) fun h1 ↦
        (eq_or_lt_of_le hr.2).elim (fun h ↦ by simp [h]) fun h2 ↦ by
          rw [h_diff r ⟨h1, h2⟩, tentSmooth_def, ite_eq_right hmem, sub_self]; simp
  exact (add_le_add hI1 hI2).trans_eq (by ring)

/-- Sequence convergence of the $C^1$ smoothings $u_{a / (k + 2)}$ to `tentVortex ha b` in
`VortexSpace (2 * a)` as `k → ∞`. -/
theorem tendsto_tentSmoothVortex {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun k : ℕ ↦ tentSmoothVortex ha b (a / ((k : ℝ) + 2)) (by positivity)
        (div_lt_self ha (lt_add_of_nonneg_of_lt (Nat.cast_nonneg k) one_lt_two)))
      atTop (𝓝 (tentVortex ha b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun k : ℕ ↦ (32 * b ^ 2 / a * a) * ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 32 * b ^ 2 / a * a)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (2 : ℝ)))))
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp (squeeze_zero (fun _ ↦ sq_nonneg _) (fun k : ℕ ↦
      norm_sq_tentSmoothVortex_sub_tentVortex_le ha b (a / ((k : ℝ) + 2)) (by positivity)
        (div_le_div_of_nonneg_left ha.le two_pos (le_add_of_nonneg_left (Nat.cast_nonneg k))))
      (h0.congr fun k ↦ by ring))

/-- Filter convergence $u_\varepsilon \to u_0$ in `VortexSpace (2 * a)` as $\varepsilon \to 0^+$.
-/
theorem tendsto_tentSmoothVortex_within {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun ε : ℝ ↦ if h : 0 < ε ∧ ε < a then tentSmoothVortex ha b ε h.1 h.2 else 0)
      (𝓝[>] 0) (𝓝 (tentVortex ha b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(if h : 0 < ε ∧ ε < a then tentSmoothVortex ha b ε h.1 h.2 else 0) -
        tentVortex ha b‖ ^ 2 ≤ (32 * b ^ 2 / a) * ε := by
    filter_upwards [Ioc_mem_nhdsGT (half_pos ha)] with ε hε
    simp only [show 0 < ε ∧ ε < a from ⟨hε.1, hε.2.trans_lt (half_lt_self ha)⟩]
    exact norm_sq_tentSmoothVortex_sub_tentVortex_le ha b ε hε.1 hε.2
  have h0 : Tendsto (fun ε : ℝ ↦ (32 * b ^ 2 / a) * ε) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 32 * b ^ 2 / a)).mul
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp (squeeze_zero'
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hbound (h0.mono_left nhdsWithin_le_nhds))

end Papers.arxiv_1209_1449

end
