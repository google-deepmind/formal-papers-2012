module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, Ernie G. Kalnins,
   "Fundamental solution of the Laplacian in the hyperboloid model of hyperbolic geometry",
   arXiv:1201.4406 (v1), https://arxiv.org/abs/1201.4406. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Data.Nat.DoubleFactorial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Integral $\mathcal{I}_d(\rho)$, Recurrences, Finite Sums, and Near-Origin Asymptotics

One-dimensional analytic and combinatorial core of Section 3 of Howard S. Cohl and Ernie G.
Kalnins, *"Fundamental solution of the Laplacian in the hyperboloid model of hyperbolic
geometry"* (`arXiv:1201.4406v1`), proved under standard Lean axioms.

## Main declarations

- `radialIntegral`, `integrableOn_inv_sinh_pow`, `not_integrableOn_inv_sinh_pow_one`,
  `radialIntegral_eq_of_hasDerivAt_of_tendsto`, `radialIntegral_pos`,
  `hasDerivAt_radialIntegral`, `deriv_radialIntegral`, `tendsto_radialIntegral_atTop`,
  `contDiffOn_radialIntegral`: convergence, positivity, derivative, decay, and $C^\infty$
  regularity of $\mathcal{I}_d(\rho)$ on $(0, \infty)$ for $d \ge 2$.
- `radialHarmonicODE_radialIntegral`, `firstOrderRadialODE_iff`: radial harmonic ODE for
  $\mathcal{I}_d$ and general solution of $g' + (d - 1)\coth\rho\, g = 0$.
- `hasDerivAt_inv_sinh_pow_recurrence`, `radialIntegral_recurrence`, `oddSinhAntideriv`,
  `evenSinhAntiderivSinh`, `evenSinhAntiderivCoth`, `radialIntegral_even_eq`,
  `radialIntegral_odd_sinh_sum_eq`, `radialIntegral_odd_coth_sum_eq`: recurrence and finite
  sums for even and odd $d \ge 2$, plus closed forms `radialIntegral_two`..`radialIntegral_seven`
  (with `radialIntegral_two_eq_half_log`, `radialIntegral_three_eq_exp_div_sinh`).
- `tendsto_radialIntegral_two_sub_log_two_div`, `tendsto_radialIntegral_two_div_neg_log`,
  `tendsto_mul_pow_radialIntegral`, `tendsto_pow_mul_radialIntegral`,
  `tendsto_sinh_pow_mul_radialIntegral_nhdsGT_zero`,
  `integrableOn_sinh_pow_mul_radialIntegral_Ioc`: near-origin asymptotics and integrability.

## Source correspondence

Formalizes Section 3.2 (`arXiv:1201.4406v1`, `FunSolLapHd`): $\mathcal{I}_d(\rho)$ (`\label{In}`),
the radial ODE (`\label{dfdr}`), antiderivative recurrence (`\label{antiderivreccurence}`),
odd/even antiderivatives (`\label{antiderodd}`, `\label{antidereven}`), finite-sum formulas and
closed forms (`\label{sumgradryzhikIn}`), and asymptotics (`\label{thmh1d}`).
-/

public section

namespace Papers.arxiv_1201_4406

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

/-! ### Hyperbolic cotangent, half-angle, and double-factorial identities -/

/-- Binomial expansion of `(1 - coth x ^ 2) ^ n` over `ℝ`. -/
theorem one_sub_coth_sq_pow (n : ℕ) (x : ℝ) :
    (1 - Real.coth x ^ 2) ^ n = (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * Real.coth x ^ (2 * k) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  rw [show (1 - Real.coth x ^ 2) ^ n = (-(Real.coth x ^ 2) + 1) ^ n by ring,
    add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (n.factorial : ℝ) =
      (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    simpa [mul_assoc] using
      congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial hle).symm
  have hden : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)))
  rw [one_pow, mul_one, show -(Real.coth x ^ 2) = (-1 : ℝ) * Real.coth x ^ 2 by ring, mul_pow,
    ← pow_mul, mul_div_assoc', hchoose, mul_right_comm (n.choose k : ℝ),
    mul_div_cancel_right₀ _ hden]
  ring

/-- Half-angle identity `(1 / 2) * log ((cosh ρ + 1) / (cosh ρ - 1)) = log (coth (ρ / 2))`. -/
theorem half_log_cosh_add_div_sub_eq_log_coth_half {ρ : ℝ} (hρ : 0 < ρ) :
    (1 / 2 : ℝ) * Real.log ((Real.cosh ρ + 1) / (Real.cosh ρ - 1)) =
      Real.log (Real.coth (ρ / 2)) := by
  have hsh : Real.sinh (ρ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hρ)).ne'
  have hcosh : Real.cosh ρ = Real.cosh (ρ / 2) ^ 2 + Real.sinh (ρ / 2) ^ 2 := by
    have h := Real.cosh_add (ρ / 2) (ρ / 2); rw [add_halves] at h
    linarith [sq (Real.cosh (ρ / 2)), sq (Real.sinh (ρ / 2))]
  have hpyth := Real.cosh_sq_sub_sinh_sq (ρ / 2)
  have hquot : (Real.cosh ρ + 1) / (Real.cosh ρ - 1) = Real.coth (ρ / 2) ^ 2 := by
    rw [show Real.cosh ρ + 1 = 2 * Real.cosh (ρ / 2) ^ 2 by linarith,
      show Real.cosh ρ - 1 = 2 * Real.sinh (ρ / 2) ^ 2 by linarith, Real.coth_def]
    field_simp [hsh]
  rw [hquot, Real.log_pow, Nat.cast_ofNat]; ring

/-- Derivative of `t ↦ log (coth (t / 2))` on `(0, ∞)` equals `-(sinh x)⁻¹`. -/
theorem hasDerivAt_log_coth_half {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (Real.coth (t / 2))) (-(Real.sinh x)⁻¹) x := by
  have hhalf : 0 < x / 2 := half_pos hx
  have hsh_half : Real.sinh (x / 2) ≠ 0 := (Real.sinh_pos_iff.mpr hhalf).ne'
  have hch_half : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos (x / 2)).ne'
  have hd := ((Real.hasDerivAt_coth hhalf.ne').comp x
    ((hasDerivAt_id x).div_const (2 : ℝ))).log
      (show (Real.coth ∘ fun t : ℝ ↦ id t / 2) x ≠ 0 from (Real.coth_pos_of_pos hhalf).ne')
  refine hd.congr_deriv ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [Real.coth_def, show Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.sinh_two_mul]]
  field_simp [hsh_half, hch_half]

/-- Even integer-indexed double factorial identity `(2 * n)!! = 2 ^ n * n!`. -/
theorem intDoubleFactorial_two_mul_eq (n : ℕ) :
    Int.doubleFactorial (2 * (n : ℤ)) = 2 ^ n * n.factorial := by
  rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; rfl,
    Int.doubleFactorial_natCast, Nat.doubleFactorial_two_mul]

/-! ### Improper radial integral $\mathcal{I}_d(\rho)$ and radial harmonic ODE -/

/-- The improper radial integral
$\mathcal{I}_d(\rho) := \int_\rho^\infty (\sinh x)^{-(d - 1)}\,\mathrm{d}x$. -/
noncomputable def radialIntegral (d : ℕ) (ρ : ℝ) : ℝ :=
  ∫ x in Set.Ioi ρ, (Real.sinh x ^ (d - 1))⁻¹

/-- Definitional unfolding of `radialIntegral`. -/
theorem radialIntegral_def (d : ℕ) (ρ : ℝ) :
    radialIntegral d ρ = ∫ x in Set.Ioi ρ, (Real.sinh x ^ (d - 1))⁻¹ := by rfl

private lemma exp_sub_bound_sinh {ρ x : ℝ} (hx : ρ ≤ x) :
    ((1 - Real.exp (-2 * ρ)) / 2) * Real.exp x ≤ Real.sinh x := by
  have hexp_le : Real.exp (-2 * x) ≤ Real.exp (-2 * ρ) := Real.exp_le_exp.mpr (by linarith)
  have hprod : Real.exp (-2 * x) * Real.exp x = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.sinh_eq]; nlinarith [mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos x).le]

/-- For `2 ≤ d` and `0 < ρ`, `x ↦ (sinh x ^ (d - 1))⁻¹` is integrable on `(ρ, ∞)`. -/
theorem integrableOn_inv_sinh_pow {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun x ↦ (Real.sinh x ^ (d - 1))⁻¹) (Set.Ioi ρ) volume := by
  let c : ℝ := (1 - Real.exp (-2 * ρ)) / 2
  have hc : 0 < c := by
    dsimp [c]; linarith [Real.exp_lt_one_iff.mpr (show -2 * ρ < 0 by linarith)]
  have ha : -((d - 1 : ℕ) : ℝ) < 0 :=
    neg_lt_zero.mpr (by exact_mod_cast (show 0 < d - 1 by omega))
  have hcont : ContinuousOn (fun x ↦ (Real.sinh x ^ (d - 1))⁻¹) (Set.Ioi ρ) :=
    ContinuousOn.inv₀ (Real.continuous_sinh.continuousOn.pow _) fun _ hx ↦
      pow_ne_zero _ (Real.sinh_pos_iff.mpr (hρ.trans hx)).ne'
  refine ((integrableOn_exp_mul_Ioi ha ρ).const_mul (c ^ (d - 1))⁻¹).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  rw [Real.norm_of_nonneg
    (inv_nonneg.mpr (pow_nonneg (Real.sinh_pos_iff.mpr (hρ.trans hx)).le _))]
  have hpow := pow_le_pow_left₀ (mul_nonneg hc.le (Real.exp_pos x).le)
    (exp_sub_bound_sinh hx.out.le) (d - 1)
  refine (inv_anti₀ (pow_pos (mul_pos hc (Real.exp_pos x)) _) hpow).trans_eq ?_
  rw [mul_pow, mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg, neg_mul]

/-- Sharpness of `2 ≤ d`: at `d = 1`, `(sinh x ^ 0)⁻¹ = 1` is not integrable on `(ρ, ∞)`. -/
theorem not_integrableOn_inv_sinh_pow_one (ρ : ℝ) :
    ¬ IntegrableOn (fun x ↦ (Real.sinh x ^ (1 - 1))⁻¹) (Set.Ioi ρ) volume := by
  simp [integrableOn_const_iff]

/-- Antiderivative evaluation principle on `(ρ, ∞)` for `radialIntegral`. -/
theorem radialIntegral_eq_of_hasDerivAt_of_tendsto {d : ℕ} {F : ℝ → ℝ}
    (hderiv : ∀ x > 0, HasDerivAt F (-(Real.sinh x ^ (d - 1))⁻¹) x)
    (htend : Tendsto F atTop (𝓝 0)) {ρ : ℝ} (hρ : 0 < ρ) : radialIntegral d ρ = F ρ := by
  rw [radialIntegral_def]
  have hd_neg : ∀ x ∈ Set.Ici ρ, HasDerivAt (fun t ↦ -F t) ((Real.sinh x ^ (d - 1))⁻¹) x :=
    fun x hx ↦ (hderiv x (hρ.trans_le hx)).neg.congr_deriv (neg_neg _)
  have hnn : ∀ x ∈ Set.Ioi ρ, (0 : ℝ) ≤ (Real.sinh x ^ (d - 1))⁻¹ := fun x hx ↦
    inv_nonneg.mpr (pow_nonneg (Real.sinh_pos_iff.mpr (hρ.trans hx)).le _)
  linarith [integral_Ioi_of_hasDerivAt_of_nonneg' hd_neg hnn (by simpa using htend.neg)]

/-- For `2 ≤ d` and `0 < ρ`, `radialIntegral d ρ` is strictly positive. -/
theorem radialIntegral_pos {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < radialIntegral d ρ := by
  rw [radialIntegral_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · refine (by simp : (0 : ENNReal) < volume (Set.Ioi ρ)).trans_le (measure_mono fun x hx ↦ ?_)
    exact ⟨inv_ne_zero (pow_ne_zero _ (Real.sinh_pos_iff.mpr (hρ.trans hx)).ne'), hx⟩
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun _ hx ↦
      inv_nonneg.mpr (pow_nonneg (Real.sinh_pos_iff.mpr (hρ.trans hx)).le _)
  · exact integrableOn_inv_sinh_pow hd hρ

/-- Derivative of `radialIntegral d` on `(0, ∞)` for `2 ≤ d`. -/
theorem hasDerivAt_radialIntegral {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (radialIntegral d) (-(Real.sinh ρ ^ (d - 1))⁻¹) ρ := by
  let a : ℝ := ρ / 2
  have hint_a := integrableOn_inv_sinh_pow hd (half_pos hρ)
  have hcont : ContinuousAt (fun x ↦ (Real.sinh x ^ (d - 1))⁻¹) ρ :=
    ContinuousAt.inv₀ (Real.continuous_sinh.continuousAt.pow _)
      (pow_ne_zero _ (Real.sinh_pos_iff.mpr hρ).ne')
  have hsmeas := (Real.continuous_sinh.measurable.pow_const
    (d - 1)).inv.stronglyMeasurable.stronglyMeasurableAtFilter (l := 𝓝 ρ) (μ := volume)
  have hint_ivl : IntervalIntegrable (fun x ↦ (Real.sinh x ^ (d - 1))⁻¹) volume a ρ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_lt_self hρ).le).mpr
      (hint_a.mono_set Ioc_subset_Ioi_self)
  have hd_ivl : HasDerivAt (fun u ↦ radialIntegral d a - ∫ x in a..u, (Real.sinh x ^ (d - 1))⁻¹)
      (-(Real.sinh ρ ^ (d - 1))⁻¹) ρ := by
    simpa using (intervalIntegral.integral_hasDerivAt_right hint_ivl hsmeas hcont).const_sub _
  refine hd_ivl.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (half_lt_self hρ)] with u hu
  have hsplit : radialIntegral d a =
      (∫ x in Set.Ioc a u, (Real.sinh x ^ (d - 1))⁻¹) + radialIntegral d u := by
    rw [radialIntegral_def, radialIntegral_def, ← Ioc_union_Ioi_eq_Ioi hu.out.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_a.mono_set Ioc_subset_Ioi_self) (hint_a.mono_set (Ioi_subset_Ioi hu.out.le))]
  rw [intervalIntegral.integral_of_le hu.out.le]; linarith

/-- Explicit `deriv` formula `deriv (radialIntegral d) ρ = -(sinh ρ ^ (d - 1))⁻¹`. -/
theorem deriv_radialIntegral {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (radialIntegral d) ρ = -(Real.sinh ρ ^ (d - 1))⁻¹ :=
  (hasDerivAt_radialIntegral hd hρ).deriv

/-- Decay at infinity `lim_{ρ → +∞} radialIntegral d ρ = 0` for `2 ≤ d`. -/
theorem tendsto_radialIntegral_atTop {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (radialIntegral d) atTop (𝓝 0) := by
  have hint1 := integrableOn_inv_sinh_pow hd zero_lt_one
  have hsub : Tendsto (fun ρ ↦ radialIntegral d 1 - ∫ x in (1 : ℝ)..ρ, (Real.sinh x ^ (d - 1))⁻¹)
      atTop (𝓝 0) := by
    simpa [radialIntegral_def] using
      (intervalIntegral_tendsto_integral_Ioi 1 hint1 tendsto_id).const_sub (radialIntegral d 1)
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ
  have hsplit : radialIntegral d 1 =
      (∫ x in Set.Ioc 1 ρ, (Real.sinh x ^ (d - 1))⁻¹) + radialIntegral d ρ := by
    rw [radialIntegral_def, radialIntegral_def, ← Ioc_union_Ioi_eq_Ioi hρ.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint1.mono_set Ioc_subset_Ioi_self) (hint1.mono_set (Ioi_subset_Ioi hρ.le))]
  rw [intervalIntegral.integral_of_le hρ.le]; linarith

private lemma eq_const_on_Set {s : Set ℝ} (hs_conv : Convex ℝ s) (hs_open : IsOpen s) {h : ℝ → ℝ}
    (hd : ∀ x ∈ s, HasDerivAt h 0 x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : h x = h y := by
  refine hs_conv.is_const_of_fderivWithin_eq_zero
    (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ ?_) hx hy
  rw [fderivWithin_eq_fderiv (hs_open.uniqueDiffWithinAt hz) (hd z hz).differentiableAt,
    (hd z hz).hasFDerivAt.fderiv]; simp

private lemma hasDerivAt_sinh_pow (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.sinh t ^ m) ((m : ℝ) * Real.sinh x ^ (m - 1) * Real.cosh x) x := by
  simpa only [Pi.pow_def] using (Real.hasDerivAt_sinh x).pow m

/-- Second derivative of `radialIntegral d` on `(0, ∞)`, proving the radial harmonic ODE
`deriv (deriv (radialIntegral d)) ρ + (d - 1) * coth ρ * deriv (radialIntegral d) ρ = 0`. -/
theorem radialHarmonicODE_radialIntegral {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (deriv (radialIntegral d)) ρ +
      ((d - 1 : ℕ) : ℝ) * Real.coth ρ * deriv (radialIntegral d) ρ = 0 := by
  have hsh : Real.sinh ρ ≠ 0 := (Real.sinh_pos_iff.mpr hρ).ne'
  have hpow_ne : Real.sinh ρ ^ (d - 1) ≠ 0 := pow_ne_zero _ hsh
  have hd2 : HasDerivAt (fun t ↦ -(Real.sinh t ^ (d - 1))⁻¹)
      (((d - 1 : ℕ) : ℝ) * Real.coth ρ * (Real.sinh ρ ^ (d - 1))⁻¹) ρ := by
    refine ((hasDerivAt_sinh_pow (d - 1) ρ).inv hpow_ne).neg.congr_deriv ?_
    have hp : Real.sinh ρ ^ (d - 1) = Real.sinh ρ ^ (d - 1 - 1) * Real.sinh ρ := by
      conv_lhs => rw [show d - 1 = (d - 1 - 1) + 1 by omega, pow_succ]
    rw [Real.coth_def, hp]; field_simp [hsh]
  have hev : deriv (radialIntegral d) =ᶠ[𝓝 ρ] fun t ↦ -(Real.sinh t ^ (d - 1))⁻¹ := by
    filter_upwards [Ioi_mem_nhds hρ] with t ht using deriv_radialIntegral hd ht
  rw [(hd2.congr_of_eventuallyEq hev).deriv, deriv_radialIntegral hd hρ]; ring

/-- General solution of the first-order radial ODE `g' + (d - 1) * coth ρ * g = 0` on `(0, ∞)`. -/
theorem firstOrderRadialODE_iff {d : ℕ} {g : ℝ → ℝ} (hg : DifferentiableOn ℝ g (Set.Ioi 0)) :
    (∀ ρ > 0, deriv g ρ + ((d - 1 : ℕ) : ℝ) * Real.coth ρ * g ρ = 0) ↔
      ∃ c₀ : ℝ, ∀ ρ > 0, g ρ = c₀ * (Real.sinh ρ ^ (d - 1))⁻¹ := by
  constructor
  · intro hode
    refine ⟨g 1 * Real.sinh 1 ^ (d - 1), fun ρ hρ ↦ ?_⟩
    have hd_prod : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t ↦ g t * Real.sinh t ^ (d - 1)) 0 x := fun x hx ↦ by
      have hsh_ne : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
      refine (((hg.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt).mul
        (hasDerivAt_sinh_pow (d - 1) x)).congr_deriv ?_
      have hode_x := hode x hx
      rcases eq_or_ne (d - 1) 0 with hd0 | hd0
      · simp only [hd0, Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one] at hode_x ⊢
        linarith
      · rw [show Real.sinh x ^ (d - 1) = Real.sinh x ^ (d - 1 - 1) * Real.sinh x by
          conv_lhs => rw [show d - 1 = (d - 1 - 1) + 1 by omega, pow_succ]]
        rw [Real.coth_def] at hode_x
        have hlin : deriv g x * Real.sinh x + ((d - 1 : ℕ) : ℝ) * Real.cosh x * g x = 0 := by
          have := congrArg (· * Real.sinh x) hode_x; field_simp [hsh_ne] at this; linarith
        linear_combination Real.sinh x ^ (d - 1 - 1) * hlin
    rw [← mul_inv_cancel_right₀ (pow_ne_zero _ (Real.sinh_pos_iff.mpr hρ).ne') (g ρ),
      eq_const_on_Set (convex_Ioi 0) isOpen_Ioi hd_prod hρ one_pos]
  · rintro ⟨c₀, hc₀⟩ ρ hρ
    have hsh : Real.sinh ρ ≠ 0 := (Real.sinh_pos_iff.mpr hρ).ne'
    have hd_rhs : HasDerivAt (fun t ↦ c₀ * (Real.sinh t ^ (d - 1))⁻¹)
        (-(((d - 1 : ℕ) : ℝ) * Real.coth ρ * (c₀ * (Real.sinh ρ ^ (d - 1))⁻¹))) ρ := by
      refine (((hasDerivAt_sinh_pow (d - 1) ρ).inv (pow_ne_zero _ hsh)).const_mul
        c₀).congr_deriv ?_
      rcases eq_or_ne (d - 1) 0 with hd0 | hd0
      · simp [hd0]
      · rw [Real.coth_def, show Real.sinh ρ ^ (d - 1) = Real.sinh ρ ^ (d - 1 - 1) * Real.sinh ρ by
          conv_lhs => rw [show d - 1 = (d - 1 - 1) + 1 by omega, pow_succ]]
        field_simp [hsh]
    have hev : g =ᶠ[𝓝 ρ] fun t ↦ c₀ * (Real.sinh t ^ (d - 1))⁻¹ := by
      filter_upwards [Ioi_mem_nhds hρ] with t ht using hc₀ t ht
    rw [(hd_rhs.congr_of_eventuallyEq hev).deriv, hc₀ ρ hρ]; ring

/-! ### Antiderivative recurrence, indefinite integrals, and finite-sum representations -/

/-- Algebraic splitting `(sinh x ^ m)⁻¹ = cosh x / sinh x ^ m * cosh x - (sinh x ^ (m - 2))⁻¹`
for `2 ≤ m` and `x ≠ 0`. -/
theorem inv_sinh_pow_eq_cosh_div_mul_sub {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : x ≠ 0) :
    (Real.sinh x ^ m)⁻¹ =
      Real.cosh x / Real.sinh x ^ m * Real.cosh x - (Real.sinh x ^ (m - 2))⁻¹ := by
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  rw [show Real.sinh x ^ m = Real.sinh x ^ (m - 2) * Real.sinh x ^ 2 by
    conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]]
  field_simp [hsh]; linarith [Real.cosh_sq_sub_sinh_sq x]

/-- Indefinite antiderivative recurrence for `(sinh x ^ m)⁻¹` (`2 ≤ m`, `x ≠ 0`). -/
theorem hasDerivAt_inv_sinh_pow_recurrence {m : ℕ} (hm : 2 ≤ m) {F : ℝ → ℝ} {x : ℝ}
    (hx : x ≠ 0) (hF : HasDerivAt F (Real.sinh x ^ (m - 2))⁻¹ x) :
    HasDerivAt (fun t ↦ -Real.cosh t / (((m - 1 : ℕ) : ℝ) * Real.sinh t ^ (m - 1)) -
      ((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * F t) (Real.sinh x ^ m)⁻¹ x := by
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  have hc1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow1_ne : Real.sinh x ^ (m - 1) ≠ 0 := pow_ne_zero _ hsh
  have hpow2_ne : Real.sinh x ^ (m - 2) ≠ 0 := pow_ne_zero _ hsh
  have hd_pow : HasDerivAt (fun t ↦ Real.sinh t ^ (m - 1))
      (((m - 1 : ℕ) : ℝ) * Real.sinh x ^ (m - 2) * Real.cosh x) x := by
    simpa [show m - 1 - 1 = m - 2 by omega] using hasDerivAt_sinh_pow (m - 1) x
  have hd_comb := (((Real.hasDerivAt_cosh x).mul (hd_pow.inv hpow1_ne)).const_mul
    (-(((m - 1 : ℕ) : ℝ)⁻¹))).sub (hF.const_mul (((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)))
  refine (hd_comb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.inv_apply]; ring)).congr_deriv ?_
  dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.inv_apply]
  have hp1 : Real.sinh x ^ (m - 1) = Real.sinh x ^ (m - 2) * Real.sinh x := by
    conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
  have hpm : Real.sinh x ^ m = Real.sinh x ^ (m - 2) * Real.sinh x ^ 2 := by
    conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
  have hcast : ((m - 1 : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ) + 1 := by
    rw [show m - 1 = (m - 2) + 1 by omega]; push_cast; ring
  have hpyth := Real.cosh_sq_sub_sinh_sq x
  rw [hp1, hpm]; field_simp [hsh, hpow2_ne, hc1_ne]; rw [hcast]; nlinarith

private lemma tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((Real.tendsto_exp_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_div_const
      two_pos)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.sinh_eq]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

private lemma tendsto_cosh_div_sinh_pow_atTop {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun t ↦ Real.cosh t / Real.sinh t ^ k) atTop (𝓝 0) := by
  have hinv0 : Tendsto (fun t ↦ (Real.sinh t ^ (k - 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp tendsto_sinh_atTop)
  have hprod : Tendsto (fun t ↦ Real.coth t * (Real.sinh t ^ (k - 1))⁻¹) atTop (𝓝 0) := by
    simpa using Real.tendsto_coth_atTop.mul hinv0
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hsh : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht).ne'
  rw [Real.coth_def, show Real.sinh t ^ k = Real.sinh t * Real.sinh t ^ (k - 1) by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']]
  field_simp [hsh]

private lemma tendsto_sum_zero {s : Finset ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ k ∈ s, Tendsto (f k) atTop (𝓝 0)) : Tendsto (fun x ↦ ∑ k ∈ s, f k x) atTop (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have h := (hf a (Finset.mem_cons_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_cons.mpr (Or.inr hk)))
    rw [add_zero] at h
    exact h.congr fun _ ↦ (Finset.sum_cons ha).symm

/-- Two-step recurrence for `radialIntegral d ρ` when `4 ≤ d` and `0 < ρ`. -/
theorem radialIntegral_recurrence {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    radialIntegral d ρ = Real.cosh ρ / (((d - 2 : ℕ) : ℝ) * Real.sinh ρ ^ (d - 2)) -
      ((d - 3 : ℕ) : ℝ) / ((d - 2 : ℕ) : ℝ) * radialIntegral (d - 2) ρ := by
  have hd2 : 2 ≤ d - 2 := by omega
  refine radialIntegral_eq_of_hasDerivAt_of_tendsto (d := d)
    (F := fun t ↦ Real.cosh t / (((d - 2 : ℕ) : ℝ) * Real.sinh t ^ (d - 2)) -
      ((d - 3 : ℕ) : ℝ) / ((d - 2 : ℕ) : ℝ) * radialIntegral (d - 2) t)
    (fun x hx ↦ ?_) ?_ hρ
  · have hsub := (hasDerivAt_radialIntegral hd2 hx).neg.congr_deriv
      (by rw [neg_neg, show d - 2 - 1 = (d - 1) - 2 by omega])
    refine (hasDerivAt_inv_sinh_pow_recurrence (m := d - 1) (by omega) hx.ne'
      hsub).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.neg_apply]
    rw [show d - 1 - 1 = d - 2 by omega, show d - 1 - 2 = d - 3 by omega]; ring
  · have ht1_aux : Tendsto (fun t ↦ (((d - 2 : ℕ) : ℝ)⁻¹) * (Real.cosh t / Real.sinh t ^ (d - 2)))
        atTop (𝓝 0) := by
      simpa using (tendsto_cosh_div_sinh_pow_atTop (k := d - 2) hd2).const_mul _
    have ht1 : Tendsto (fun t ↦ Real.cosh t / (((d - 2 : ℕ) : ℝ) * Real.sinh t ^ (d - 2)))
        atTop (𝓝 0) := ht1_aux.congr fun t ↦ by ring
    have ht2 : Tendsto (fun t ↦ ((d - 3 : ℕ) : ℝ) / ((d - 2 : ℕ) : ℝ) * radialIntegral (d - 2) t)
        atTop (𝓝 0) := by simpa using (tendsto_radialIntegral_atTop hd2).const_mul _
    simpa using ht1.sub ht2

/-- Explicit odd-power indefinite antiderivative $\mathfrak{I}_{2 n + 1}(x)$ on $(0, \infty)$. -/
noncomputable def oddSinhAntideriv (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * ((Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) / ((2 * n)‼ : ℝ)) *
    (Real.log (Real.coth (x / 2)) + Real.cosh x * ∑ k ∈ Finset.Icc 1 n,
      (Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * (-1 : ℝ) ^ k /
        ((Int.doubleFactorial (2 * (k : ℤ) - 1) : ℝ) * Real.sinh x ^ (2 * k)))

/-- Definitional unfolding of `oddSinhAntideriv`. -/
theorem oddSinhAntideriv_def (n : ℕ) (x : ℝ) :
    oddSinhAntideriv n x =
      (-1 : ℝ) ^ (n + 1) * ((Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) / ((2 * n)‼ : ℝ)) *
        (Real.log (Real.coth (x / 2)) + Real.cosh x * ∑ k ∈ Finset.Icc 1 n,
          (Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * (-1 : ℝ) ^ k /
            ((Int.doubleFactorial (2 * (k : ℤ) - 1) : ℝ) * Real.sinh x ^ (2 * k))) := by rfl

/-- `oddSinhAntideriv n` has derivative `(sinh x ^ (2 * n + 1))⁻¹` at every `x > 0`. -/
theorem hasDerivAt_oddSinhAntideriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (oddSinhAntideriv n) (Real.sinh x ^ (2 * n + 1))⁻¹ x := by
  induction n with
  | zero =>
    have hfun : oddSinhAntideriv 0 = fun t ↦ -Real.log (Real.coth (t / 2)) := by
      ext t; simp [oddSinhAntideriv_def]
    rw [hfun, Nat.mul_zero, zero_add, pow_one]
    exact (hasDerivAt_log_coth_half hx).neg.congr_deriv (neg_neg _)
  | succ n ih =>
    refine (hasDerivAt_inv_sinh_pow_recurrence (m := 2 * n + 3) (by omega) hx.ne'
      ih).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [oddSinhAntideriv_def, oddSinhAntideriv_def, Finset.sum_Icc_succ_top (by omega)]
    set S : ℝ := Real.log (Real.coth (t / 2)) + Real.cosh t * ∑ k ∈ Finset.Icc 1 n,
      (Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * (-1 : ℝ) ^ k /
        ((Int.doubleFactorial (2 * (k : ℤ) - 1) : ℝ) * Real.sinh t ^ (2 * k))
    have hdf_odd : (Int.doubleFactorial (2 * ((n + 1 : ℕ) : ℤ) - 1) : ℝ) =
        ((2 * n + 1 : ℕ) : ℝ) * (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) := by
      rw [show (2 * ((n + 1 : ℕ) : ℤ) - 1) = (2 * (n : ℤ) - 1) + 2 by push_cast; ring,
        Int.cast_doubleFactorial_add_two (by omega)]; push_cast; ring
    have hdf_even : ((2 * (n + 1))‼ : ℝ) = ((2 * n + 2 : ℕ) : ℝ) * ((2 * n)‼ : ℝ) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.doubleFactorial_add_two]; push_cast; ring
    have hdf_k : (Int.doubleFactorial (2 * ((n + 1 : ℕ) : ℤ) - 2) : ℝ) = ((2 * n)‼ : ℝ) := by
      rw [show (2 * ((n + 1 : ℕ) : ℤ) - 2) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
        Int.doubleFactorial_natCast]
    let s : ℝ := (-1 : ℝ) ^ (n + 1)
    have hs_succ : (-1 : ℝ) ^ (n + 1 + 1) = -s := by dsimp [s]; rw [pow_succ]; ring
    have hs2 : s ^ 2 = 1 := by dsimp [s]; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hne1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne_df1 : (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero _)
    have hne_df2 : ((2 * n)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have hsh_pow : Real.sinh t ^ (2 * n + 2) ≠ 0 := pow_ne_zero _ (Real.sinh_pos_iff.mpr ht).ne'
    rw [show 2 * n + 3 - 1 = 2 * n + 2 by omega, show 2 * n + 3 - 2 = 2 * n + 1 by omega,
      hdf_k, hdf_even, hdf_odd, hs_succ, show (-1 : ℝ) ^ (n + 1) = s from rfl]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega,
      show Real.log (Real.coth (t / 2)) + Real.cosh t * ((∑ k ∈ Finset.Icc 1 n,
        (Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * (-1 : ℝ) ^ k /
          ((Int.doubleFactorial (2 * (k : ℤ) - 1) : ℝ) * Real.sinh t ^ (2 * k))) +
        ((2 * n)‼ : ℝ) * s / (((2 * n + 1 : ℕ) : ℝ) *
          (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) * Real.sinh t ^ (2 * n + 2))) =
        S + Real.cosh t * (((2 * n)‼ : ℝ) * s / (((2 * n + 1 : ℕ) : ℝ) *
          (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) * Real.sinh t ^ (2 * n + 2))) by
          dsimp [S]; ring]
    field_simp [hne1, hne2, hne_df1, hne_df2, hsh_pow]
    linear_combination -(Real.cosh t * ((2 * n)‼ : ℝ)) * hs2

/-- Finite-sum representation of `radialIntegral d ρ` for even `d ≥ 2` and `0 < ρ`. -/
theorem radialIntegral_even_eq {d : ℕ} (hd : 2 ≤ d) (heven : Even d) {ρ : ℝ} (hρ : 0 < ρ) :
    radialIntegral d ρ = (-1 : ℝ) ^ (d / 2 - 1) *
      ((Int.doubleFactorial ((d : ℤ) - 3) : ℝ) / (Int.doubleFactorial ((d : ℤ) - 2) : ℝ)) *
      (Real.log (Real.coth (ρ / 2)) + Real.cosh ρ * ∑ k ∈ Finset.Icc 1 (d / 2 - 1),
        (Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * (-1 : ℝ) ^ k /
          ((Int.doubleFactorial (2 * (k : ℤ) - 1) : ℝ) * Real.sinh ρ ^ (2 * k))) := by
  obtain ⟨m, rfl⟩ := heven.exists_two_nsmul
  rw [smul_eq_mul] at hd ⊢
  let n : ℕ := m - 1
  have hdf2 : Int.doubleFactorial (((2 * m : ℕ) : ℤ) - 2) = (2 * n)‼ := by
    rw [show (((2 * m : ℕ) : ℤ) - 2) = ((2 * n : ℕ) : ℤ) by omega, Int.doubleFactorial_natCast]
  rw [show 2 * m / 2 - 1 = n by omega,
    show ((2 * m : ℕ) : ℤ) - 3 = 2 * (n : ℤ) - 1 by omega, hdf2]
  have hfun_eq : ∀ x : ℝ, (-1 : ℝ) ^ n *
      ((Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) / ((2 * n)‼ : ℝ)) *
      (Real.log (Real.coth (x / 2)) + Real.cosh x * ∑ k ∈ Finset.Icc 1 n,
        (Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * (-1 : ℝ) ^ k /
          ((Int.doubleFactorial (2 * (k : ℤ) - 1) : ℝ) * Real.sinh x ^ (2 * k))) =
      -oddSinhAntideriv n x := fun x ↦ by rw [oddSinhAntideriv_def, pow_succ (-1 : ℝ) n]; ring
  rw [hfun_eq ρ]
  refine radialIntegral_eq_of_hasDerivAt_of_tendsto (d := 2 * m)
    (F := fun x ↦ -oddSinhAntideriv n x) (fun x hx ↦ ?_) ?_ hρ
  · rw [show 2 * m - 1 = 2 * n + 1 by omega]
    exact (hasDerivAt_oddSinhAntideriv n hx).neg
  · have hcoth1 : Tendsto (fun x : ℝ ↦ Real.coth (x / 2)) atTop (𝓝 1) :=
      Real.tendsto_coth_atTop.comp (tendsto_id.atTop_div_const two_pos)
    have hlog0 : Tendsto (fun x : ℝ ↦ Real.log (Real.coth (x / 2))) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hcoth1
      rw [Real.log_one] at h; exact h
    have hs := tendsto_sum_zero (s := Finset.Icc 1 n)
      (f := fun k x ↦ ((Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * (-1 : ℝ) ^ k /
        (Int.doubleFactorial (2 * (k : ℤ) - 1) : ℝ)) * (Real.cosh x / Real.sinh x ^ (2 * k)))
      fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        simpa using (tendsto_cosh_div_sinh_pow_atTop (k := 2 * k) (by omega)).const_mul _
    have hsum0 : Tendsto (fun x : ℝ ↦ Real.cosh x * ∑ k ∈ Finset.Icc 1 n,
        (Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * (-1 : ℝ) ^ k /
          ((Int.doubleFactorial (2 * (k : ℤ) - 1) : ℝ) * Real.sinh x ^ (2 * k)))
        atTop (𝓝 0) := hs.congr fun x ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simpa [oddSinhAntideriv_def] using ((hlog0.add hsum0).const_mul
      ((-1 : ℝ) ^ (n + 1) * ((Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) / ((2 * n)‼ : ℝ)))).neg

/-- Explicit hyperbolic-sine even-power indefinite antiderivative $\mathfrak{I}_{2 n}(x)$. -/
noncomputable def evenSinhAntiderivSinh (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) *
    ((Int.doubleFactorial (2 * (n : ℤ) - 2) : ℝ) / (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ)) *
    Real.cosh x * ∑ k ∈ Finset.Icc 1 n,
      (Int.doubleFactorial (2 * (k : ℤ) - 3) : ℝ) * (-1 : ℝ) ^ k /
        ((Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * Real.sinh x ^ (2 * k - 1))

/-- Definitional unfolding of `evenSinhAntiderivSinh`. -/
theorem evenSinhAntiderivSinh_def (n : ℕ) (x : ℝ) :
    evenSinhAntiderivSinh n x =
      (-1 : ℝ) ^ (n + 1) * ((Int.doubleFactorial (2 * (n : ℤ) - 2) : ℝ) /
        (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ)) * Real.cosh x * ∑ k ∈ Finset.Icc 1 n,
          (Int.doubleFactorial (2 * (k : ℤ) - 3) : ℝ) * (-1 : ℝ) ^ k /
            ((Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * Real.sinh x ^ (2 * k - 1)) := by rfl

/-- For `1 ≤ n` and `x ≠ 0`, `evenSinhAntiderivSinh n` has derivative `(sinh x ^ (2 * n))⁻¹`. -/
theorem hasDerivAt_evenSinhAntiderivSinh {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (evenSinhAntiderivSinh n) (Real.sinh x ^ (2 * n))⁻¹ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    have hfun : evenSinhAntiderivSinh 1 = fun t ↦ -Real.coth t := by
      ext t; simp [evenSinhAntiderivSinh_def, Real.coth_def]; ring
    rw [hfun]; exact (Real.hasDerivAt_coth hx).neg.congr_deriv (by ring)
  | succ m ih =>
    let n : ℕ := m + 1
    have hrec := hasDerivAt_inv_sinh_pow_recurrence (m := 2 * n + 2) (by omega) hx
      (ih (Nat.succ_le_succ (Nat.zero_le m)))
    refine (hrec.congr_deriv
      (by rw [show 2 * (m + 1 + 1) = 2 * n + 2 by omega])).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    change evenSinhAntiderivSinh (n + 1) t = _
    rw [evenSinhAntiderivSinh_def, evenSinhAntiderivSinh_def, Finset.sum_Icc_succ_top (by omega)]
    set S : ℝ := ∑ k ∈ Finset.Icc 1 n,
      (Int.doubleFactorial (2 * (k : ℤ) - 3) : ℝ) * (-1 : ℝ) ^ k /
        ((Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * Real.sinh t ^ (2 * k - 1))
    have hdf_even : (Int.doubleFactorial (2 * ((n + 1 : ℕ) : ℤ) - 2) : ℝ) =
        ((2 * n : ℕ) : ℝ) * (Int.doubleFactorial (2 * (n : ℤ) - 2) : ℝ) := by
      rw [show (2 * ((n + 1 : ℕ) : ℤ) - 2) = (2 * (n : ℤ) - 2) + 2 by push_cast; ring,
        Int.cast_doubleFactorial_add_two (by omega)]; push_cast; ring
    have hdf_odd : (Int.doubleFactorial (2 * ((n + 1 : ℕ) : ℤ) - 1) : ℝ) =
        ((2 * n + 1 : ℕ) : ℝ) * (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) := by
      rw [show (2 * ((n + 1 : ℕ) : ℤ) - 1) = (2 * (n : ℤ) - 1) + 2 by push_cast; ring,
        Int.cast_doubleFactorial_add_two (by omega)]; push_cast; ring
    have hdf_k : (Int.doubleFactorial (2 * ((n + 1 : ℕ) : ℤ) - 3) : ℝ) =
        (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) := by congr 2; push_cast; ring
    let s : ℝ := (-1 : ℝ) ^ (n + 1)
    have hs_succ : (-1 : ℝ) ^ (n + 1 + 1) = -s := by dsimp [s]; rw [pow_succ]; ring
    have hs2 : s ^ 2 = 1 := by dsimp [s]; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hne1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : ((2 * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne_df1 : (Int.doubleFactorial (2 * (n : ℤ) - 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero _)
    have hne_df2 : (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero _)
    have hsh_pow : Real.sinh t ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ (Real.sinh_ne_zero.mpr ht)
    rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, show 2 * n + 2 - 2 = 2 * n by omega,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega, hdf_k, hdf_even, hdf_odd, hs_succ,
      show (-1 : ℝ) ^ (n + 1) = s from rfl, show ((m + 1 : ℕ) : ℤ) = n from rfl]
    field_simp [hne1, hne2, hne_df1, hne_df2, hsh_pow]
    linear_combination -(Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) * hs2

/-- Hyperbolic-sine finite-sum representation of `radialIntegral d ρ` for odd `d ≥ 2` (`d ≥ 3`)
and `0 < ρ`. -/
theorem radialIntegral_odd_sinh_sum_eq {d : ℕ} (hd : 2 ≤ d) (hodd : Odd d) {ρ : ℝ}
    (hρ : 0 < ρ) :
    radialIntegral d ρ = (-1 : ℝ) ^ ((d - 1) / 2) *
      ((Int.doubleFactorial ((d : ℤ) - 3) : ℝ) / (Int.doubleFactorial ((d : ℤ) - 2) : ℝ)) *
      (1 + Real.cosh ρ * ∑ k ∈ Finset.Icc 1 ((d - 1) / 2),
        (Int.doubleFactorial (2 * (k : ℤ) - 3) : ℝ) * (-1 : ℝ) ^ k /
          ((Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * Real.sinh ρ ^ (2 * k - 1))) := by
  obtain ⟨n, rfl⟩ := hodd
  have hn1 : 1 ≤ n := by omega
  rw [show (2 * n + 1 - 1) / 2 = n by omega,
    show ((2 * n + 1 : ℕ) : ℤ) - 3 = 2 * (n : ℤ) - 2 by push_cast; ring,
    show ((2 * n + 1 : ℕ) : ℤ) - 2 = 2 * (n : ℤ) - 1 by push_cast; ring]
  let c : ℝ := (-1 : ℝ) ^ n *
    ((Int.doubleFactorial (2 * (n : ℤ) - 2) : ℝ) / (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ))
  have hfun_eq : ∀ x : ℝ, c * (1 + Real.cosh x * ∑ k ∈ Finset.Icc 1 n,
      (Int.doubleFactorial (2 * (k : ℤ) - 3) : ℝ) * (-1 : ℝ) ^ k /
        ((Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * Real.sinh x ^ (2 * k - 1))) =
      c - evenSinhAntiderivSinh n x := fun x ↦ by
    dsimp [c]; rw [evenSinhAntiderivSinh_def, pow_succ (-1 : ℝ) n]; ring
  rw [hfun_eq ρ]
  refine radialIntegral_eq_of_hasDerivAt_of_tendsto (d := 2 * n + 1)
    (F := fun x ↦ c - evenSinhAntiderivSinh n x) (fun x hx ↦ ?_) ?_ hρ
  · rw [show 2 * n + 1 - 1 = 2 * n by omega]
    simpa using (hasDerivAt_evenSinhAntiderivSinh hn1 hx.ne').const_sub c
  · have htail0 := tendsto_sum_zero (s := Finset.Icc 2 n)
      (f := fun k x ↦ ((Int.doubleFactorial (2 * (k : ℤ) - 3) : ℝ) * (-1 : ℝ) ^ k /
        (Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ)) * (Real.cosh x / Real.sinh x ^ (2 * k - 1)))
      fun k hk ↦ by
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        simpa using (tendsto_cosh_div_sinh_pow_atTop (k := 2 * k - 1) (by omega)).const_mul _
    have h1 : Tendsto (fun x : ℝ ↦ -Real.coth x + ∑ k ∈ Finset.Icc 2 n,
        ((Int.doubleFactorial (2 * (k : ℤ) - 3) : ℝ) * (-1 : ℝ) ^ k /
          (Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ)) *
          (Real.cosh x / Real.sinh x ^ (2 * k - 1))) atTop (𝓝 (-1)) := by
      simpa using Real.tendsto_coth_atTop.neg.add htail0
    have hsum_lim : Tendsto (fun x : ℝ ↦ Real.cosh x * ∑ k ∈ Finset.Icc 1 n,
        (Int.doubleFactorial (2 * (k : ℤ) - 3) : ℝ) * (-1 : ℝ) ^ k /
          ((Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * Real.sinh x ^ (2 * k - 1)))
        atTop (𝓝 (-1)) := h1.congr fun x ↦ by
      have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by ext k; simp; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, Finset.mul_sum]
      congr 1
      · simp [Real.coth_def]; ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h := hsum_lim.const_mul ((-1 : ℝ) ^ (n + 1) *
      ((Int.doubleFactorial (2 * (n : ℤ) - 2) : ℝ) / (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ)))
    rw [show ((-1 : ℝ) ^ (n + 1) * ((Int.doubleFactorial (2 * (n : ℤ) - 2) : ℝ) /
        (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ))) * (-1) = c by
      dsimp [c]; rw [pow_succ (-1 : ℝ) n]; ring] at h
    have hanti_lim : Tendsto (evenSinhAntiderivSinh n) atTop (𝓝 c) :=
      h.congr fun x ↦ by rw [evenSinhAntiderivSinh_def]; ring
    simpa using hanti_lim.const_sub c

/-- Explicit hyperbolic-cotangent even-power indefinite antiderivative $\mathfrak{I}_{2 n}(x)$. -/
noncomputable def evenSinhAntiderivCoth (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ) * ∑ k ∈ Finset.Icc 1 n,
    (-1 : ℝ) ^ k * Real.coth x ^ (2 * k - 1) /
      (((2 * k - 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ) * ((n - k).factorial : ℝ))

/-- Definitional unfolding of `evenSinhAntiderivCoth`. -/
theorem evenSinhAntiderivCoth_def (n : ℕ) (x : ℝ) :
    evenSinhAntiderivCoth n x =
      (-1 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ k * Real.coth x ^ (2 * k - 1) /
          (((2 * k - 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ) * ((n - k).factorial : ℝ)) := by rfl

private noncomputable def wallisPoly (m : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ j * (m.choose j : ℝ) * u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)

private lemma continuous_wallisPoly (m : ℕ) : Continuous (wallisPoly m) := by
  unfold wallisPoly; fun_prop

private lemma hasDerivAt_wallisPoly (m : ℕ) (u : ℝ) :
    HasDerivAt (wallisPoly m) ((1 - u ^ 2) ^ m) u := by
  have hs := HasDerivAt.sum (𝕜 := ℝ) (u := Finset.range (m + 1))
    (A := fun j (x : ℝ) ↦ (-1 : ℝ) ^ j * (m.choose j : ℝ) * x ^ (2 * j + 1) /
      ((2 * j + 1 : ℕ) : ℝ))
    (A' := fun j ↦ (-1 : ℝ) ^ j * (m.choose j : ℝ) * u ^ (2 * j)) (x := u) fun j _ ↦ by
      have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine (((hasDerivAt_id u).pow (2 * j + 1)).const_mul
        ((-1 : ℝ) ^ j * (m.choose j : ℝ) / ((2 * j + 1 : ℕ) : ℝ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by dsimp; ring) |>.congr_deriv ?_
      dsimp only [Pi.pow_apply, id_eq]
      rw [show 2 * j + 1 - 1 = 2 * j by omega]; field_simp [hne]
  refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    simp [wallisPoly])).congr_deriv ?_
  rw [show (1 - u ^ 2) ^ m = (-(u ^ 2) + 1) ^ m by ring, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, show -(u ^ 2) = (-1 : ℝ) * u ^ 2 by ring, mul_pow, ← pow_mul]; ring

private lemma wallisPoly_one (m : ℕ) :
    wallisPoly m 1 = ((2 * m)‼ : ℝ) / ((2 * m + 1)‼ : ℝ) := by
  induction m with
  | zero => simp [wallisPoly]
  | succ m ih =>
    let Q : ℝ → ℝ := fun u ↦ ((2 * m + 3 : ℕ) : ℝ) * wallisPoly (m + 1) u -
      ((2 * m + 2 : ℕ) : ℝ) * wallisPoly m u - u * (1 - u ^ 2) ^ (m + 1)
    have hdQ : ∀ u ∈ (Set.univ : Set ℝ), HasDerivAt Q 0 u := fun u _ ↦ by
      have hdu2 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * u)) u := by
        simpa using ((hasDerivAt_id u).pow 2).const_sub (1 : ℝ)
      refine (((hasDerivAt_wallisPoly (m + 1) u).const_mul ((2 * m + 3 : ℕ) : ℝ)).sub
        ((hasDerivAt_wallisPoly m u).const_mul ((2 * m + 2 : ℕ) : ℝ)) |>.sub
          ((hasDerivAt_id u).mul (hdu2.pow (m + 1)))).congr_deriv ?_
      dsimp only [id_eq, Pi.pow_apply]
      rw [show m + 1 - 1 = m by omega]; push_cast; ring
    have hQ10 : Q 1 = Q 0 := eq_const_on_Set convex_univ isOpen_univ hdQ (mem_univ 1) (mem_univ 0)
    have hQ1 : ((2 * m + 3 : ℕ) : ℝ) * wallisPoly (m + 1) 1 =
        ((2 * m + 2 : ℕ) : ℝ) * wallisPoly m 1 := by
      have h0 : Q 0 = 0 := by simp [Q, wallisPoly]
      have h1 : Q 1 = ((2 * m + 3 : ℕ) : ℝ) * wallisPoly (m + 1) 1 -
          ((2 * m + 2 : ℕ) : ℝ) * wallisPoly m 1 := by simp [Q]
      linarith
    have hne3 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne_odd : ((2 * m + 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    rw [show ((2 * (m + 1))‼ : ℝ) = ((2 * m + 2 : ℕ) : ℝ) * ((2 * m)‼ : ℝ) by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.doubleFactorial_add_two]; push_cast; ring,
      show ((2 * (m + 1) + 1)‼ : ℝ) = ((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 1)‼ : ℝ) by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two]
        push_cast; ring,
      eq_div_iff (mul_ne_zero hne3 hne_odd)]
    have hmul : wallisPoly m 1 * ((2 * m + 1)‼ : ℝ) = ((2 * m)‼ : ℝ) := by
      rw [ih, div_mul_cancel₀ _ hne_odd]
    linear_combination ((2 * m + 1)‼ : ℝ) * hQ1 + ((2 * m + 2 : ℕ) : ℝ) * hmul

private lemma evenSinhAntiderivCoth_eq_wallisPoly {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    evenSinhAntiderivCoth n x = (-1 : ℝ) ^ n * wallisPoly (n - 1) (Real.coth x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [evenSinhAntiderivCoth_def, Nat.add_sub_cancel]
  unfold wallisPoly; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
    (fun j hj ↦ ⟨1 + j,
      Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
    fun k hk ↦ ?_
  have hk' := Finset.mem_Icc.mp hk
  let j := k - 1
  have hle : j ≤ m := by dsimp [j]; omega
  have hchoose : (m.factorial : ℝ) =
      (m.choose j : ℝ) * ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) := by
    simpa [mul_assoc] using
      congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial hle).symm
  have hden : (j.factorial : ℝ) * ((m - j).factorial : ℝ) ≠ 0 := mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j)))
  have hodd : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show k = 1 + j by dsimp [j]; omega, show 2 * (1 + j) - 1 = 2 * j + 1 by omega,
    show 1 + j - 1 = j by omega, show m + 1 - (1 + j) = m - j by omega, hchoose,
    pow_succ (-1 : ℝ) (m + 1), pow_add (-1 : ℝ) 1 j, pow_one]
  field_simp [hden, hodd]

/-- For `1 ≤ n` and `x ≠ 0`, `evenSinhAntiderivCoth n` has derivative `(sinh x ^ (2 * n))⁻¹`. -/
theorem hasDerivAt_evenSinhAntiderivCoth {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (evenSinhAntiderivCoth n) (Real.sinh x ^ (2 * n))⁻¹ x := by
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  rw [funext (evenSinhAntiderivCoth_eq_wallisPoly hn)]
  have hdc := (hasDerivAt_wallisPoly (n - 1) (Real.coth x)).comp x (Real.hasDerivAt_coth hx)
  refine ((hdc.const_mul ((-1 : ℝ) ^ n)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have h1sub : (1 - Real.coth x ^ 2) ^ (n - 1) =
      (-1 : ℝ) ^ (n - 1) * (Real.sinh x ^ (2 * (n - 1)))⁻¹ := by
    have h : 1 - Real.coth x ^ 2 = (-1 : ℝ) * (Real.sinh x ^ 2)⁻¹ := by
      linarith [Real.coth_sq_sub_one hx, one_div (Real.sinh x ^ 2)]
    rw [h, mul_pow, inv_pow, ← pow_mul]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1) * (-1) = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, ← pow_add, show (m + 1) + m = 2 * m + 1 by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; ring
  rw [h1sub, show (-1 : ℝ) ^ n * (((-1 : ℝ) ^ (n - 1) * (Real.sinh x ^ (2 * (n - 1)))⁻¹) *
      (-1 / Real.sinh x ^ 2)) = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1) * (-1)) *
        (Real.sinh x ^ (2 * (n - 1)) * Real.sinh x ^ 2)⁻¹ by field_simp [hsh],
    hsign, one_mul, ← pow_add, show 2 * (n - 1) + 2 = 2 * n by omega]

/-- Hyperbolic-cotangent finite-sum representation of `radialIntegral d ρ` for odd `d ≥ 2`
(`d ≥ 3`) and `0 < ρ`. -/
theorem radialIntegral_odd_coth_sum_eq {d : ℕ} (hd : 2 ≤ d) (hodd : Odd d) {ρ : ℝ}
    (hρ : 0 < ρ) :
    radialIntegral d ρ = (-1 : ℝ) ^ ((d - 1) / 2) *
      ((Int.doubleFactorial ((d : ℤ) - 3) : ℝ) / (Int.doubleFactorial ((d : ℤ) - 2) : ℝ) +
        (((d - 3) / 2).factorial : ℝ) * ∑ k ∈ Finset.Icc 1 ((d - 1) / 2),
          (-1 : ℝ) ^ k * Real.coth ρ ^ (2 * k - 1) /
            (((2 * k - 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ) *
              (((d - 2 * k - 1) / 2).factorial : ℝ))) := by
  obtain ⟨n, rfl⟩ := hodd
  have hn1 : 1 ≤ n := by omega
  have hdf3 : Int.doubleFactorial (((2 * n + 1 : ℕ) : ℤ) - 3) = (2 * (n - 1))‼ := by
    rw [show (((2 * n + 1 : ℕ) : ℤ) - 3) = ((2 * (n - 1) : ℕ) : ℤ) by omega,
      Int.doubleFactorial_natCast]
  have hdf2 : Int.doubleFactorial (((2 * n + 1 : ℕ) : ℤ) - 2) = (2 * (n - 1) + 1)‼ := by
    rw [show (((2 * n + 1 : ℕ) : ℤ) - 2) = ((2 * (n - 1) + 1 : ℕ) : ℤ) by omega,
      Int.doubleFactorial_natCast]
  rw [show (2 * n + 1 - 1) / 2 = n by omega,
    show (2 * n + 1 - 3) / 2 = n - 1 by omega, hdf3, hdf2]
  have hsum_eq : (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k * Real.coth ρ ^ (2 * k - 1) /
      (((2 * k - 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ) *
        (((2 * n + 1 - 2 * k - 1) / 2).factorial : ℝ))) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k * Real.coth ρ ^ (2 * k - 1) /
        (((2 * k - 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ) * ((n - k).factorial : ℝ)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have := (Finset.mem_Icc.mp hk).2; rw [show (2 * n + 1 - 2 * k - 1) / 2 = n - k by omega]
  rw [hsum_eq]
  let c : ℝ := (-1 : ℝ) ^ n * (((2 * (n - 1))‼ : ℝ) / ((2 * (n - 1) + 1)‼ : ℝ))
  have hfun_eq : (-1 : ℝ) ^ n * ((((2 * (n - 1))‼ : ℝ) / ((2 * (n - 1) + 1)‼ : ℝ)) +
      ((n - 1).factorial : ℝ) * ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k * Real.coth ρ ^ (2 * k - 1) /
        (((2 * k - 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ) * ((n - k).factorial : ℝ))) =
      c - evenSinhAntiderivCoth n ρ := by
    dsimp [c]; rw [evenSinhAntiderivCoth_def, pow_succ (-1 : ℝ) n]; ring
  rw [hfun_eq]
  refine radialIntegral_eq_of_hasDerivAt_of_tendsto (d := 2 * n + 1)
    (F := fun x ↦ c - evenSinhAntiderivCoth n x) (fun x hx ↦ ?_) ?_ hρ
  · rw [show 2 * n + 1 - 1 = 2 * n by omega]
    simpa using (hasDerivAt_evenSinhAntiderivCoth hn1 hx.ne').const_sub c
  · have hw : Tendsto (fun t ↦ (-1 : ℝ) ^ n * wallisPoly (n - 1) (Real.coth t)) atTop
        (𝓝 ((-1 : ℝ) ^ n * wallisPoly (n - 1) 1)) :=
      (((continuous_wallisPoly (n - 1)).tendsto 1).comp Real.tendsto_coth_atTop).const_mul _
    rw [wallisPoly_one] at hw
    have hlim_w : Tendsto (evenSinhAntiderivCoth n) atTop (𝓝 c) :=
      hw.congr fun t ↦ (evenSinhAntiderivCoth_eq_wallisPoly hn1 t).symm
    simpa using hlim_w.const_sub c

/-- Smoothness (`C^∞`) of `radialIntegral d` on `(0, ∞)` for all `2 ≤ d`. -/
theorem contDiffOn_radialIntegral {d : ℕ} (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (radialIntegral d) (Set.Ioi 0) := by
  have hcoth_half : ContDiffOn ℝ ∞ (fun ρ : ℝ ↦ Real.coth (ρ / 2)) (Set.Ioi 0) := by
    rw [show (fun ρ : ℝ ↦ Real.coth (ρ / 2)) = fun ρ ↦ Real.cosh (ρ / 2) / Real.sinh (ρ / 2) from
      funext fun ρ ↦ Real.coth_def (ρ / 2)]
    exact (Real.contDiff_cosh.comp (contDiff_id.div_const 2)).contDiffOn.div
      (Real.contDiff_sinh.comp (contDiff_id.div_const 2)).contDiffOn fun _ hρ ↦
        (Real.sinh_pos_iff.mpr (half_pos hρ)).ne'
  have hlog_coth := hcoth_half.log fun _ hρ ↦ (Real.coth_pos_of_pos (half_pos hρ)).ne'
  have hsinh_pow : ∀ m : ℕ, ContDiffOn ℝ ∞ (fun ρ : ℝ ↦ (Real.sinh ρ ^ m)⁻¹) (Set.Ioi 0) :=
    fun m ↦ (Real.contDiff_sinh.pow m).contDiffOn.inv fun _ hρ ↦
      pow_ne_zero m (Real.sinh_pos_iff.mpr hρ).ne'
  rcases Nat.even_or_odd d with heven | hodd
  · refine ContDiffOn.congr ?_ (fun _ hρ ↦ radialIntegral_even_eq hd heven hρ)
    refine contDiffOn_const.mul (hlog_coth.add (Real.contDiff_cosh.contDiffOn.mul ?_))
    exact ContDiffOn.sum fun k _ ↦ ((contDiffOn_const (c :=
      (Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * (-1 : ℝ) ^ k /
        (Int.doubleFactorial (2 * (k : ℤ) - 1) : ℝ))).mul (hsinh_pow (2 * k))).congr
      fun _ _ ↦ by ring
  · refine ContDiffOn.congr ?_ (fun _ hρ ↦ radialIntegral_odd_sinh_sum_eq hd hodd hρ)
    refine contDiffOn_const.mul (contDiffOn_const.add (Real.contDiff_cosh.contDiffOn.mul ?_))
    exact ContDiffOn.sum fun k _ ↦ ((contDiffOn_const (c :=
      (Int.doubleFactorial (2 * (k : ℤ) - 3) : ℝ) * (-1 : ℝ) ^ k /
        (Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ))).mul (hsinh_pow (2 * k - 1))).congr
      fun _ _ ↦ by ring

/-! ### Explicit small-dimension evaluations $d \in \{2, 3, 4, 5, 6, 7\}$ -/

/-- Closed-form evaluation $\mathcal{I}_2(\rho) = \log \coth(\rho / 2)$ for `0 < ρ`. -/
theorem radialIntegral_two {ρ : ℝ} (hρ : 0 < ρ) :
    radialIntegral 2 ρ = Real.log (Real.coth (ρ / 2)) := by
  simpa using radialIntegral_even_eq (le_rfl : 2 ≤ 2) (by decide) hρ

/-- Logarithmic cosh-ratio form
$\mathcal{I}_2(\rho) = \frac{1}{2} \log \frac{\cosh \rho + 1}{\cosh \rho - 1}$ for `0 < ρ`. -/
theorem radialIntegral_two_eq_half_log {ρ : ℝ} (hρ : 0 < ρ) :
    radialIntegral 2 ρ = (1 / 2 : ℝ) * Real.log ((Real.cosh ρ + 1) / (Real.cosh ρ - 1)) := by
  rw [radialIntegral_two hρ, half_log_cosh_add_div_sub_eq_log_coth_half hρ]

/-- Closed-form evaluation $\mathcal{I}_3(\rho) = \coth \rho - 1$ for `0 < ρ`. -/
theorem radialIntegral_three {ρ : ℝ} (hρ : 0 < ρ) : radialIntegral 3 ρ = Real.coth ρ - 1 := by
  rw [radialIntegral_odd_coth_sum_eq (by decide : 2 ≤ 3) (by decide) hρ]; norm_num; ring

/-- Exponential form $\mathcal{I}_3(\rho) = e^{-\rho} / \sinh \rho$ for `0 < ρ`. -/
theorem radialIntegral_three_eq_exp_div_sinh {ρ : ℝ} (hρ : 0 < ρ) :
    radialIntegral 3 ρ = Real.exp (-ρ) / Real.sinh ρ := by
  rw [radialIntegral_three hρ, Real.coth_def, ← Real.cosh_sub_sinh]
  field_simp [(Real.sinh_pos_iff.mpr hρ).ne']

/-- Closed-form evaluation
$\mathcal{I}_4(\rho) = -\frac{1}{2} \log \coth(\rho / 2) + \frac{\cosh \rho}{2 \sinh^2 \rho}$. -/
theorem radialIntegral_four {ρ : ℝ} (hρ : 0 < ρ) :
    radialIntegral 4 ρ =
      -(1 / 2 : ℝ) * Real.log (Real.coth (ρ / 2)) + Real.cosh ρ / (2 * Real.sinh ρ ^ 2) := by
  rw [radialIntegral_recurrence (le_rfl : 4 ≤ 4) hρ, show 4 - 2 = 2 by rfl, radialIntegral_two hρ]
  norm_num; ring

/-- Closed-form evaluation
$\mathcal{I}_5(\rho) = \frac{1}{3}(\coth^3 \rho - 1) - (\coth \rho - 1)$. -/
theorem radialIntegral_five {ρ : ℝ} (hρ : 0 < ρ) :
    radialIntegral 5 ρ = (1 / 3 : ℝ) * (Real.coth ρ ^ 3 - 1) - (Real.coth ρ - 1) := by
  rw [radialIntegral_odd_coth_sum_eq (by decide : 2 ≤ 5) (by decide) hρ,
    show Finset.Icc 1 ((5 - 1) / 2) = {1, 2} by decide, Finset.sum_pair (by decide),
    show ((5 : ℕ) : ℤ) - 3 = 2 by rfl, show ((5 : ℕ) : ℤ) - 2 = 3 by rfl,
    show Int.doubleFactorial 2 = 2 by decide, show Int.doubleFactorial 3 = 3 by decide]
  norm_num; ring

/-- Closed-form evaluation
$\mathcal{I}_6(\rho) = \frac{3}{8} \log \coth(\rho / 2) + \frac{\cosh \rho}{4 \sinh^4 \rho}
- \frac{3 \cosh \rho}{8 \sinh^2 \rho}$. -/
theorem radialIntegral_six {ρ : ℝ} (hρ : 0 < ρ) :
    radialIntegral 6 ρ =
      (3 / 8 : ℝ) * Real.log (Real.coth (ρ / 2)) + Real.cosh ρ / (4 * Real.sinh ρ ^ 4) -
        3 * Real.cosh ρ / (8 * Real.sinh ρ ^ 2) := by
  rw [radialIntegral_recurrence (by decide : 4 ≤ 6) hρ, show 6 - 2 = 4 by rfl,
    radialIntegral_four hρ]
  norm_num; ring

/-- Closed-form evaluation
$\mathcal{I}_7(\rho) = \frac{1}{5}(\coth^5 \rho - 1) - \frac{2}{3}(\coth^3 \rho - 1)
+ \coth \rho - 1$. -/
theorem radialIntegral_seven {ρ : ℝ} (hρ : 0 < ρ) :
    radialIntegral 7 ρ =
      (1 / 5 : ℝ) * (Real.coth ρ ^ 5 - 1) - (2 / 3 : ℝ) * (Real.coth ρ ^ 3 - 1) +
        Real.coth ρ - 1 := by
  rw [radialIntegral_odd_coth_sum_eq (by decide : 2 ≤ 7) (by decide) hρ,
    show Finset.Icc 1 ((7 - 1) / 2) = {1, 2, 3} by decide,
    show ((7 : ℕ) : ℤ) - 3 = 4 by rfl, show ((7 : ℕ) : ℤ) - 2 = 5 by rfl,
    show Int.doubleFactorial 4 = 8 by decide, show Int.doubleFactorial 5 = 15 by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num; ring

/-! ### Small-$\rho$ asymptotics and near-origin integrability -/

private lemma tendsto_nhdsGT_zero_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  (hf.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_sinh_div_self_nhdsGT_zero :
    Tendsto (fun ρ : ℝ ↦ Real.sinh ρ / ρ) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.sinh 1 0 := by simpa [Real.cosh_zero] using Real.hasDerivAt_sinh 0
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr fun ρ ↦ ?_
  simp [slope_def_field, div_eq_inv_mul]

private lemma tendsto_self_div_sinh_nhdsGT_zero :
    Tendsto (fun ρ : ℝ ↦ ρ / Real.sinh ρ) (𝓝[>] 0) (𝓝 1) := by
  simpa [inv_div] using tendsto_sinh_div_self_nhdsGT_zero.inv₀ one_ne_zero

private lemma radialIntegral_two_sub_log_two_div_eq {ρ : ℝ} (hρ : 0 < ρ) :
    radialIntegral 2 ρ - Real.log (2 / ρ) = Real.log (Real.mulCoth (ρ / 2)) := by
  have hmul : Real.coth (ρ / 2) = Real.mulCoth (ρ / 2) * (2 / ρ) := by
    rw [Real.mulCoth_of_ne_zero (half_pos hρ).ne']; field_simp [hρ.ne']
  rw [radialIntegral_two hρ, hmul,
    Real.log_mul (Real.mulCoth_pos (ρ / 2)).ne' (div_pos two_pos hρ).ne']; ring

/-- Refined logarithmic asymptotic
$\lim_{\rho \to 0^+} (\mathcal{I}_2(\rho) - \log(2 / \rho)) = 0$. -/
theorem tendsto_radialIntegral_two_sub_log_two_div :
    Tendsto (fun ρ ↦ radialIntegral 2 ρ - Real.log (2 / ρ)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun ρ : ℝ ↦ Real.log (Real.mulCoth (ρ / 2))) 0 :=
    ContinuousAt.log (Real.continuous_mulCoth.comp (continuous_id.div_const 2)).continuousAt
      (by simp [Real.mulCoth_zero])
  have ht : Tendsto (fun ρ : ℝ ↦ Real.log (Real.mulCoth (ρ / 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.mulCoth_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ using
    (radialIntegral_two_sub_log_two_div_eq hρ).symm

/-- Leading small-$\rho$ asymptotic
$\lim_{\rho \to 0^+} \mathcal{I}_2(\rho) / (-\log \rho) = 1$. -/
theorem tendsto_radialIntegral_two_div_neg_log :
    Tendsto (fun ρ ↦ radialIntegral 2 ρ / (-Real.log ρ)) (𝓝[>] 0) (𝓝 1) := by
  have ht0 : Tendsto (fun ρ : ℝ ↦ Real.log (Real.mulCoth (ρ / 2))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_radialIntegral_two_sub_log_two_div.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ using
        radialIntegral_two_sub_log_two_div_eq hρ)
  have hnum : Tendsto (fun ρ : ℝ ↦ Real.log (Real.mulCoth (ρ / 2)) + Real.log 2)
      (𝓝[>] 0) (𝓝 (Real.log 2)) := by simpa using ht0.add_const (Real.log 2)
  have hinv_log : Tendsto (fun ρ : ℝ ↦ (Real.log ρ)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have hquot : Tendsto
      (fun ρ : ℝ ↦ 1 - (Real.log (Real.mulCoth (ρ / 2)) + Real.log 2) * (Real.log ρ)⁻¹)
      (𝓝[>] 0) (𝓝 1) := by simpa using (hnum.mul hinv_log).const_sub (1 : ℝ)
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
  have hlog_ne : Real.log ρ ≠ 0 := (Real.log_neg hρ.1 hρ.2).ne
  have hI2 := radialIntegral_two_sub_log_two_div_eq hρ.1
  rw [Real.log_div two_ne_zero hρ.1.ne'] at hI2
  rw [show radialIntegral 2 ρ = Real.log (Real.mulCoth (ρ / 2)) + Real.log 2 - Real.log ρ by
    linarith]
  field_simp [hlog_ne]; ring

/-- Exact small-$\rho$ Euclidean singularity matching for `3 ≤ d`:
$\lim_{\rho \to 0^+} (d - 2) \rho^{d - 2} \mathcal{I}_d(\rho) = 1$. -/
theorem tendsto_mul_pow_radialIntegral {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun ρ ↦ ((d - 2 : ℕ) : ℝ) * ρ ^ (d - 2) * radialIntegral d ρ) (𝓝[>] 0) (𝓝 1) := by
  suffices hmain : ∀ m : ℕ,
      Tendsto (fun ρ ↦ ((m + 1 : ℕ) : ℝ) * ρ ^ (m + 1) * radialIntegral (m + 3) ρ)
        (𝓝[>] 0) (𝓝 1) by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simpa [show m + 3 - 2 = m + 1 by omega] using hmain m
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | m
    · have hexp : Tendsto (fun ρ : ℝ ↦ Real.exp (-ρ)) (𝓝[>] 0) (𝓝 1) := by
        have h := tendsto_nhdsGT_zero_of_continuous (f := fun ρ : ℝ ↦ Real.exp (-ρ))
          (Real.continuous_exp.comp continuous_neg)
        rw [neg_zero, Real.exp_zero] at h; exact h
      have hprod : Tendsto (fun ρ : ℝ ↦ Real.exp (-ρ) * (ρ / Real.sinh ρ)) (𝓝[>] 0) (𝓝 1) := by
        simpa using hexp.mul tendsto_self_div_sinh_nhdsGT_zero
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      rw [Nat.zero_add, Nat.cast_one, one_mul, pow_one, radialIntegral_three_eq_exp_div_sinh hρ]
      ring
    · have hr : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsGT_zero_of_continuous continuous_id
      have hr2 : Tendsto (fun ρ : ℝ ↦ ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_nhdsGT_zero_of_continuous (continuous_pow 2)
      have hmul_log : Tendsto (fun ρ : ℝ ↦ ρ * (ρ * Real.log ρ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hr.mul (tendsto_nhdsGT_zero_of_continuous Real.continuous_mul_log)
      have hterm_log : Tendsto (fun ρ : ℝ ↦ ρ ^ 2 * radialIntegral 2 ρ) (𝓝[>] 0) (𝓝 0) := by
        have hsum : Tendsto (fun ρ : ℝ ↦ ρ ^ 2 * (radialIntegral 2 ρ - Real.log (2 / ρ)) +
            (ρ ^ 2 * Real.log 2 - ρ * (ρ * Real.log ρ))) (𝓝[>] 0) (𝓝 0) := by
          simpa using (hr2.mul tendsto_radialIntegral_two_sub_log_two_div).add
            ((hr2.mul_const (Real.log 2)).sub hmul_log)
        refine hsum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
        rw [Real.log_div two_ne_zero hρ.ne']; ring
      have hc : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) := by
        simpa using tendsto_nhdsGT_zero_of_continuous Real.continuous_cosh
      have hcomb : Tendsto (fun ρ : ℝ ↦
          Real.cosh ρ * (ρ / Real.sinh ρ) ^ 2 - ρ ^ 2 * radialIntegral 2 ρ) (𝓝[>] 0) (𝓝 1) := by
        simpa using (hc.mul (tendsto_self_div_sinh_nhdsGT_zero.pow 2)).sub hterm_log
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      rw [show (1 + 1 : ℕ) = 2 by rfl, show (1 + 3 : ℕ) = 4 by rfl, Nat.cast_ofNat,
        radialIntegral_four hρ, radialIntegral_two hρ]; ring
    · have hih := ih m (by omega)
      have hc : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) := by
        simpa using tendsto_nhdsGT_zero_of_continuous Real.continuous_cosh
      have hr2 : Tendsto (fun ρ : ℝ ↦ ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_nhdsGT_zero_of_continuous (continuous_pow 2)
      have hcomb : Tendsto (fun ρ : ℝ ↦ Real.cosh ρ * (ρ / Real.sinh ρ) ^ (m + 3) -
          ρ ^ 2 * (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
            (((m + 1 : ℕ) : ℝ) * ρ ^ (m + 1) * radialIntegral (m + 3) ρ)) (𝓝[>] 0) (𝓝 1) := by
        simpa using (hc.mul (tendsto_self_div_sinh_nhdsGT_zero.pow (m + 3))).sub
          ((hr2.mul_const (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))).mul hih)
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      have hm3_ne : ((m + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsh : Real.sinh ρ ^ (m + 3) ≠ 0 := pow_ne_zero _ (Real.sinh_pos_iff.mpr hρ).ne'
      rw [show m + 2 + 1 = m + 3 by omega, show m + 2 + 3 = m + 5 by omega,
        radialIntegral_recurrence (by omega : 4 ≤ m + 5) hρ,
        show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, div_pow,
        show ρ ^ (m + 3) = ρ ^ 2 * ρ ^ (m + 1) by
          rw [← pow_add, show 2 + (m + 1) = m + 3 by omega]]
      field_simp [hm3_ne, hm1_ne, hsh]

/-- Small-$\rho$ power-law limit
$\lim_{\rho \to 0^+} \rho^{d - 2} \mathcal{I}_d(\rho) = (d - 2)^{-1}$ for `3 ≤ d`. -/
theorem tendsto_pow_mul_radialIntegral {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun ρ ↦ ρ ^ (d - 2) * radialIntegral d ρ) (𝓝[>] 0) (𝓝 (((d - 2 : ℕ) : ℝ)⁻¹)) := by
  have hne : ((d - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : Tendsto (fun ρ ↦ (((d - 2 : ℕ) : ℝ)⁻¹) *
      (((d - 2 : ℕ) : ℝ) * ρ ^ (d - 2) * radialIntegral d ρ))
      (𝓝[>] 0) (𝓝 (((d - 2 : ℕ) : ℝ)⁻¹)) := by
    simpa using (tendsto_mul_pow_radialIntegral hd).const_mul (((d - 2 : ℕ) : ℝ)⁻¹)
  exact h.congr fun ρ ↦ by field_simp [hne]

/-- Vanishing product at the origin:
$\lim_{\rho \to 0^+} \sinh^{d - 1}\rho \, \mathcal{I}_d(\rho) = 0$ for all `2 ≤ d`. -/
theorem tendsto_sinh_pow_mul_radialIntegral_nhdsGT_zero {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun ρ ↦ Real.sinh ρ ^ (d - 1) * radialIntegral d ρ) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hr : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsGT_zero_of_continuous continuous_id
    have hmul_log : Tendsto (fun ρ : ℝ ↦ ρ * Real.log ρ) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_nhdsGT_zero_of_continuous Real.continuous_mul_log
    have hlin : Tendsto (fun ρ : ℝ ↦ ρ * radialIntegral 2 ρ) (𝓝[>] 0) (𝓝 0) := by
      have hsum : Tendsto (fun ρ : ℝ ↦
          ρ * (radialIntegral 2 ρ - Real.log (2 / ρ)) + (ρ * Real.log 2 - ρ * Real.log ρ))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (hr.mul tendsto_radialIntegral_two_sub_log_two_div).add
          ((hr.mul_const (Real.log 2)).sub hmul_log)
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      rw [Real.log_div two_ne_zero hρ.ne']; ring
    have hprod : Tendsto (fun ρ : ℝ ↦ (Real.sinh ρ / ρ) * (ρ * radialIntegral 2 ρ))
        (𝓝[>] 0) (𝓝 0) := by simpa using tendsto_sinh_div_self_nhdsGT_zero.mul hlin
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    simp only [Nat.reduceSub, pow_one]; field_simp [hρ.ne']
  · have hsinh0 : Tendsto Real.sinh (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_nhdsGT_zero_of_continuous Real.continuous_sinh
    have hprod : Tendsto (fun ρ : ℝ ↦ Real.sinh ρ * (Real.sinh ρ / ρ) ^ (d - 2) *
        (ρ ^ (d - 2) * radialIntegral d ρ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hsinh0.mul (tendsto_sinh_div_self_nhdsGT_zero.pow (d - 2))).mul
        (tendsto_pow_mul_radialIntegral hd3)
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have hpow_ρ : ρ ^ (d - 2) ≠ 0 := pow_ne_zero _ hρ.ne'
    rw [div_pow, show Real.sinh ρ ^ (d - 1) = Real.sinh ρ * Real.sinh ρ ^ (d - 2) by
      rw [← pow_succ', show (d - 2) + 1 = d - 1 by omega]]
    field_simp [hpow_ρ]

/-- Near-origin integrability: `ρ ↦ sinh ρ ^ (d - 1) * radialIntegral d ρ` is integrable on
`(0, B]` for every `2 ≤ d` and `B : ℝ`. -/
theorem integrableOn_sinh_pow_mul_radialIntegral_Ioc {d : ℕ} (hd : 2 ≤ d) (B : ℝ) :
    IntegrableOn (fun ρ ↦ Real.sinh ρ ^ (d - 1) * radialIntegral d ρ) (Set.Ioc 0 B) volume := by
  rcases le_or_gt B 0 with hB | hB
  · rw [Set.Ioc_eq_empty (not_lt.mpr hB)]; exact integrableOn_empty
  · let g : ℝ → ℝ := fun ρ ↦ if 0 < ρ then Real.sinh ρ ^ (d - 1) * radialIntegral d ρ else 0
    have hcont : ContinuousOn g (Set.Icc 0 B) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · have ht_gt : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
          have h0 : g 0 = 0 := by simp [g]
          rw [h0]
          refine (tendsto_sinh_pow_mul_radialIntegral_nhdsGT_zero hd).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
          dsimp only [g]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hρ h).symm
        have ht_ins : Tendsto g (𝓝[insert (0 : ℝ) (Set.Ioi 0)] 0) (𝓝 (g 0)) := by
          rw [nhdsWithin_insert, tendsto_sup]; exact ⟨tendsto_pure_nhds _ _, ht_gt⟩
        exact ht_ins.mono_left (nhdsWithin_mono 0 fun y hy ↦
          (eq_or_lt_of_le hy.1).imp Eq.symm id)
      · have hc_at : ContinuousAt (fun ρ ↦ Real.sinh ρ ^ (d - 1) * radialIntegral d ρ) x :=
          (Real.continuous_sinh.continuousAt.pow _).mul
            (hasDerivAt_radialIntegral hd hxpos).continuousAt
        have hev : g =ᶠ[𝓝 x] fun ρ ↦ Real.sinh ρ ^ (d - 1) * radialIntegral d ρ := by
          filter_upwards [Ioi_mem_nhds hxpos] with ρ (hρ : 0 < ρ)
          dsimp only [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd hρ h
        exact (hc_at.congr hev.symm).continuousWithinAt
    exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun ρ hρ ↦ by dsimp only [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd hρ.1 h)
      measurableSet_Ioc

end Papers.arxiv_1201_4406
