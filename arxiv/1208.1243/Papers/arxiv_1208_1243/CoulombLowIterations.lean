module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjørn Jensen, "A novel isospectral
   deformation chain in supersymmetric quantum mechanics", arXiv:1208.1243 (v1),
   https://arxiv.org/abs/1208.1243. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1208_1243.CoulombBase

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First- and Second-Iteration $s$-State Coulomb Deformations

Formalization of the $s$-state ($l = 0, q = 1$) first- and second-iteration Coulomb deformations
in Section 5 of `arXiv:1208.1243v1` (Eqs. (49)–(53)): closed-form superpotentials $\hat{W}_{10}$
and $\hat{W}_{20}$, physical partner potentials $\hat{V}_{-1}$ and $\hat{V}_{-2}$, the rational
$C_{11} = 0$ specialization, regeneration of Eq. (7) and of the original Coulomb superpotential $W$
at $C_{21} = 0$, and direct identification with `sumChainW` at levels $m = 1, 2$.

## Main declarations

* `Papers.arxiv_1208_1243.coulombS1Denom`, `Papers.arxiv_1208_1243.coulombS1W10`,
  `Papers.arxiv_1208_1243.coulombS1VMinus`, `Papers.arxiv_1208_1243.coulombS1W10Zero`,
  `Papers.arxiv_1208_1243.coulombS1VMinusZero`: $s$-state first-step deformation and its
  rational $C_{11} = 0$ specialization.
* `Papers.arxiv_1208_1243.isIsospectralOn_coulombS1W10`,
  `Papers.arxiv_1208_1243.isIsospectralOn_coulombS1W10Zero`,
  `Papers.arxiv_1208_1243.coulombS1W10_eq_baseReciprocalExplicit`: isospectrality, physical
  potentials, and Eq. (7) regeneration for the first $s$-state iteration.
* `Papers.arxiv_1208_1243.coulombS2Denom`, `Papers.arxiv_1208_1243.coulombS2W20`,
  `Papers.arxiv_1208_1243.coulombS2VMinus`,
  `Papers.arxiv_1208_1243.isIsospectralOn_coulombS2W20`,
  `Papers.arxiv_1208_1243.coulombS2W20_zero_left`,
  `Papers.arxiv_1208_1243.coulombS2W20_eq_sumChainW`: second-iteration $s$-state deformation,
  regeneration of $W$ at $C_{21} = 0$, and equivalence with `sumChainW` at $m = 2$.

## Source correspondence

* `main.tex:315-327` (Eqs. (49)–(51)): `coulombS1Denom`, `coulombS1W10`, `coulombS1VMinus`,
  `coulombW10_sState_eq_coulombS1W10`, `coulombS1W10_eq_baseReciprocalExplicit`,
  `isIsospectralOn_coulombS1W10`, `coulombS1W10Zero`, `coulombS1VMinusZero`,
  `coulombS1W10_zero_eq`, `isIsospectralOn_coulombS1W10Zero`.
* `main.tex:328-336` (Eqs. (52)–(53)): `coulombS2Denom`, `coulombS2W20`, `coulombS2VMinus`,
  `coulombS2W20_eq_baseReciprocalExplicit`, `coulombS2W20_eq_sumChainW`,
  `isIsospectralOn_coulombS2W20`, `coulombS2W20_zero_left`, `minusPotential_coulombS2W20_zero_left`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_1208_1243

/-! ### First-Step $s$-State ($l = 0, q = 1$) Deformation and Physical Potential -/

/-- $s$-state first-step denominator $C_{11} - C_{12} (x^2 + 2x + 2) e^{-x}$. -/
def coulombS1Denom (C₁₁ C₁₂ x : ℝ) : ℝ :=
  C₁₁ - C₁₂ * (x ^ 2 + 2 * x + 2) * Real.exp (-x)

/-- Defining formula for `coulombS1Denom`. -/
theorem coulombS1Denom_def (C₁₁ C₁₂ : ℝ) :
    coulombS1Denom C₁₁ C₁₂ = fun x ↦ C₁₁ - C₁₂ * (x ^ 2 + 2 * x + 2) * Real.exp (-x) := by rfl

/-- Pointwise evaluation of `coulombS1Denom`. -/
@[simp, grind =]
theorem coulombS1Denom_apply (C₁₁ C₁₂ x : ℝ) :
    coulombS1Denom C₁₁ C₁₂ x = C₁₁ - C₁₂ * (x ^ 2 + 2 * x + 2) * Real.exp (-x) := by rfl

/-- $s$-state first-step deformed superpotential
$\hat{W}_{10}(x) = \frac{1}{2} - \frac{1}{x} +
\frac{C_{12} x^2 e^{-x}}{C_{11} - C_{12} (x^2 + 2x + 2) e^{-x}}$. -/
def coulombS1W10 (C₁₁ C₁₂ x : ℝ) : ℝ :=
  1 / 2 - 1 / x + C₁₂ * x ^ 2 * Real.exp (-x) / coulombS1Denom C₁₁ C₁₂ x

/-- Function-level defining formula for `coulombS1W10`. -/
theorem coulombS1W10_def (C₁₁ C₁₂ : ℝ) :
    coulombS1W10 C₁₁ C₁₂ = fun x ↦
      1 / 2 - 1 / x + C₁₂ * x ^ 2 * Real.exp (-x) / coulombS1Denom C₁₁ C₁₂ x := by rfl

/-- Pointwise evaluation of `coulombS1W10`. -/
@[simp, grind =]
theorem coulombS1W10_apply (C₁₁ C₁₂ x : ℝ) :
    coulombS1W10 C₁₁ C₁₂ x =
      1 / 2 - 1 / x + C₁₂ * x ^ 2 * Real.exp (-x) / coulombS1Denom C₁₁ C₁₂ x := by rfl

/-- $s$-state first-step physical potential $\hat{V}_{-1}(x)$. -/
def coulombS1VMinus (C₁₁ C₁₂ x : ℝ) : ℝ :=
  1 / 4 - 1 / x + C₁₂ * x * (2 * x - 4) * Real.exp (-x) / coulombS1Denom C₁₁ C₁₂ x +
    2 * C₁₂ ^ 2 * x ^ 4 * Real.exp (-2 * x) / coulombS1Denom C₁₁ C₁₂ x ^ 2

/-- Function-level defining formula for `coulombS1VMinus`. -/
theorem coulombS1VMinus_def (C₁₁ C₁₂ : ℝ) :
    coulombS1VMinus C₁₁ C₁₂ = fun x ↦
      1 / 4 - 1 / x + C₁₂ * x * (2 * x - 4) * Real.exp (-x) / coulombS1Denom C₁₁ C₁₂ x +
        2 * C₁₂ ^ 2 * x ^ 4 * Real.exp (-2 * x) / coulombS1Denom C₁₁ C₁₂ x ^ 2 := by rfl

/-- Pointwise evaluation of `coulombS1VMinus`. -/
@[simp, grind =]
theorem coulombS1VMinus_apply (C₁₁ C₁₂ x : ℝ) :
    coulombS1VMinus C₁₁ C₁₂ x =
      1 / 4 - 1 / x + C₁₂ * x * (2 * x - 4) * Real.exp (-x) / coulombS1Denom C₁₁ C₁₂ x +
        2 * C₁₂ ^ 2 * x ^ 4 * Real.exp (-2 * x) / coulombS1Denom C₁₁ C₁₂ x ^ 2 := by rfl

/-- Rational $C_{11} = 0$ specialization of the $s$-state deformed superpotential:
$\hat{W}_{10}(x) = \frac{1}{2} - \frac{1}{x} - \frac{x^2}{x^2 + 2x + 2}$. -/
def coulombS1W10Zero (x : ℝ) : ℝ := 1 / 2 - 1 / x - x ^ 2 / (x ^ 2 + 2 * x + 2)

/-- Function-level defining formula for `coulombS1W10Zero`. -/
theorem coulombS1W10Zero_def :
    coulombS1W10Zero = fun x ↦ 1 / 2 - 1 / x - x ^ 2 / (x ^ 2 + 2 * x + 2) := by rfl

/-- Pointwise evaluation of `coulombS1W10Zero`. -/
@[simp, grind =]
theorem coulombS1W10Zero_apply (x : ℝ) :
    coulombS1W10Zero x = 1 / 2 - 1 / x - x ^ 2 / (x ^ 2 + 2 * x + 2) := by rfl

/-- Rational $C_{11} = 0$ specialization of the $s$-state physical potential:
$\hat{V}_{-1}(x) = \frac{1}{4} - \frac{1}{x} + \frac{4 x (x + 2)}{(x^2 + 2x + 2)^2}$. -/
def coulombS1VMinusZero (x : ℝ) : ℝ := 1 / 4 - 1 / x + 4 * x * (x + 2) / (x ^ 2 + 2 * x + 2) ^ 2

/-- Function-level defining formula for `coulombS1VMinusZero`. -/
theorem coulombS1VMinusZero_def :
    coulombS1VMinusZero = fun x ↦ 1 / 4 - 1 / x + 4 * x * (x + 2) / (x ^ 2 + 2 * x + 2) ^ 2 := by
  rfl

/-- Pointwise evaluation of `coulombS1VMinusZero`. -/
@[simp, grind =]
theorem coulombS1VMinusZero_apply (x : ℝ) :
    coulombS1VMinusZero x = 1 / 4 - 1 / x + 4 * x * (x + 2) / (x ^ 2 + 2 * x + 2) ^ 2 := by rfl

private lemma sq_add_two_mul_add_two_pos (x : ℝ) : 0 < x ^ 2 + 2 * x + 2 := by nlinarith

private lemma hasDerivAt_coulombS1Denom (C₁₁ C₁₂ x : ℝ) :
    HasDerivAt (coulombS1Denom C₁₁ C₁₂) (C₁₂ * x ^ 2 * Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun y ↦ C₁₁ - C₁₂ * (y ^ 2 + 2 * y + 2) * Real.exp (-y))
      (0 - ((C₁₂ * (2 * x + 2) * Real.exp (-x)) +
        C₁₂ * (x ^ 2 + 2 * x + 2) * (Real.exp (-x) * (-1)))) x := by
    have hpoly : HasDerivAt (fun y : ℝ ↦ C₁₂ * (y ^ 2 + 2 * y + 2)) (C₁₂ * (2 * x + 2)) x := by
      have hp := (((hasDerivAt_pow 2 x).fun_add ((hasDerivAt_id' x).const_mul 2)).add_const 2)
      exact (hp.const_mul C₁₂).congr_deriv (by ring)
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_id' x).fun_neg.exp
    exact (hasDerivAt_const x C₁₁).fun_sub (hpoly.fun_mul hexp)
  exact h1.congr_deriv (by ring)

/-- Exact closed-form evaluation of `coulombW10` at `q = 1, l = 0` after absorbing the lower
integration limit at `x₀` into `C₁₁`. -/
theorem coulombW10_sState_eq_coulombS1W10 (x₀ x C₁₁ C₁₂ : ℝ) :
    let C₁₁' := C₁₁ + C₁₂ * (x₀ ^ 2 + 2 * x₀ + 2) * Real.exp (-x₀)
    coulombP1 1 0 x₀ C₁₁ C₁₂ x = coulombS1Denom C₁₁' C₁₂ x ∧
      coulombW10 1 0 x₀ C₁₁ C₁₂ x = coulombS1W10 C₁₁' C₁₂ x := by
  intro C₁₁'
  have hd : ∀ t : ℝ,
      HasDerivAt (fun y ↦ -(y ^ 2 + 2 * y + 2) * Real.exp (-y)) (t ^ 2 * Real.exp (-t)) t :=
    fun t ↦ by
      have hp : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 + 2 * y + 2)) (-(2 * t + 2)) t :=
        (((hasDerivAt_pow 2 t).fun_add ((hasDerivAt_id' t).const_mul 2)).add_const 2).fun_neg
          |>.congr_deriv (by ring)
      have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_id' t).fun_neg.exp
      exact (hp.fun_mul he).congr_deriv (by ring)
  have hint : antideriv x₀ (fun t ↦ t ^ (2 * coulombB 0) * Real.exp (-2 * coulombA 1 0 * t)) x =
      -(x ^ 2 + 2 * x + 2) * Real.exp (-x) + (x₀ ^ 2 + 2 * x₀ + 2) * Real.exp (-x₀) := by
    have hcongr : EqOn (fun t : ℝ ↦ t ^ (2 * coulombB 0) * Real.exp (-2 * coulombA 1 0 * t))
        (fun t : ℝ ↦ t ^ 2 * Real.exp (-t)) (uIcc x₀ x) := fun t _ ↦ by
      dsimp only
      rw [coulombB_apply, coulombA_apply]
      have ht2 : t ^ (2 * (0 + 1 : ℝ)) = t ^ 2 := by
        rw [show (2 : ℝ) * (0 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [ht2, show -2 * (1 ^ 2 / (2 * (0 + 1 : ℝ))) * t = -t by ring]
    rw [antideriv_apply, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        (Continuous.intervalIntegrable (by fun_prop) x₀ x)]
    ring
  have hP : coulombP1 1 0 x₀ C₁₁ C₁₂ x = coulombS1Denom C₁₁' C₁₂ x := by
    rw [coulombP1_apply, hint, coulombS1Denom_apply]; dsimp only [C₁₁']; ring
  refine ⟨hP, ?_⟩
  have hA : coulombA 1 0 = 1 / 2 := by rw [coulombA_apply]; norm_num
  have hB : coulombB 0 = 1 := by rw [coulombB_apply]; norm_num
  have hx2 : x ^ (2 * (1 : ℝ)) = x ^ 2 := by
    rw [show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [coulombW10_apply, hP, coulombS1W10_apply, hA, hB, hx2,
    show -2 * (1 / 2 : ℝ) * x = -x by ring]

/-- Regeneration of the Eq. (7) form from `coulombS1W10` when `C₁₂ ≠ 0`. -/
theorem coulombS1W10_eq_baseReciprocalExplicit {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (C₁₁ C₁₂ : ℝ) (hC₁₂ : C₁₂ ≠ 0) :
    let C₀₁ := (C₁₁ * Real.exp x₀ / C₁₂ - (x₀ ^ 2 + 2 * x₀ + 2)) / x₀ ^ 2
    coulombS1W10 C₁₁ C₁₂ x = baseReciprocalExplicit (coulombW 1 0) x₀ C₀₁ x := by
  intro C₀₁
  let κ : ℝ := Real.exp (2 * coulombA 1 0 * x₀) * x₀ ^ (-2 * coulombB 0)
  have hκ : κ = Real.exp x₀ / x₀ ^ 2 := by
    simp only [κ, coulombA_apply, coulombB_apply]
    rw [show 2 * (1 ^ 2 / (2 * (0 + 1 : ℝ))) * x₀ = x₀ by ring,
      show (-2 : ℝ) * (0 + 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx₀.le,
      Real.rpow_natCast, div_eq_mul_inv]
  have hκ0 : κ ≠ 0 := by rw [hκ]; exact div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 hx₀.ne')
  let C₁₁_pre : ℝ := C₁₁ - C₁₂ * (x₀ ^ 2 + 2 * x₀ + 2) * Real.exp (-x₀)
  have hs := (coulombW10_sState_eq_coulombS1W10 x₀ x C₁₁_pre C₁₂).2
  have hC₁₁_sim : C₁₁_pre + C₁₂ * (x₀ ^ 2 + 2 * x₀ + 2) * Real.exp (-x₀) = C₁₁ := by
    dsimp only [C₁₁_pre]; ring
  rw [hC₁₁_sim] at hs
  have hsum := (coulombW10_eq_sumChainW 1 0 hx₀ hx C₁₁_pre C₁₂).2
  have hgen := sumChainW_one_eq_baseReciprocalExplicit isOpen_Ioi (convex_Ioi 0)
    (differentiableOn_coulombW 1 0 fun _ (hy : 0 < _) ↦ hy.ne').continuousOn hx₀ hx
    (C := fun _ ↦ (C₁₁_pre, C₁₂ / κ)) (div_ne_zero hC₁₂ hκ0)
  rw [← hs, hsum, hgen]
  congr 1
  dsimp only [C₀₁, C₁₁_pre]
  rw [hκ, Real.exp_neg]
  field_simp [hC₁₂, hx₀.ne', Real.exp_ne_zero]

/-- Isospectrality and minus partner potential of `coulombS1W10` on any open `U ⊆ {x | x ≠ 0}`
where `coulombS1Denom C₁₁ C₁₂` is nonvanishing. -/
theorem isIsospectralOn_coulombS1W10 {U : Set ℝ} (hU : IsOpen U) (hU0 : ∀ x ∈ U, x ≠ 0)
    (C₁₁ C₁₂ : ℝ) (hD_ne : ∀ x ∈ U, coulombS1Denom C₁₁ C₁₂ x ≠ 0) :
    IsIsospectralOn U (coulombW 1 0) (coulombS1W10 C₁₁ C₁₂) ∧
      ∀ x ∈ U, minusPotential (coulombS1W10 C₁₁ C₁₂) x = coulombS1VMinus C₁₁ C₁₂ x := by
  have hW_diff : DifferentiableOn ℝ (coulombW 1 0) U := differentiableOn_coulombW 1 0 hU0
  have hEq : (fun y ↦ coulombW 1 0 y +
      C₁₂ * y ^ 2 * Real.exp (-y) / coulombS1Denom C₁₁ C₁₂ y) = coulombS1W10 C₁₁ C₁₂ := by
    ext y; rw [coulombS1W10_apply, coulombW_apply]; norm_num
  have hS_diff : DifferentiableOn ℝ (coulombS1W10 C₁₁ C₁₂) U := fun x hx ↦ by
    have hD := hasDerivAt_coulombS1Denom C₁₁ C₁₂ x
    have hW := (hW_diff.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have hN : DifferentiableAt ℝ (fun y ↦ C₁₂ * y ^ 2 * Real.exp (-y)) x := by fun_prop
    rw [← hEq]
    exact (hW.differentiableAt.fun_add
      (hN.fun_div hD.differentiableAt (hD_ne x hx))).differentiableWithinAt
  have hDer : ∀ x ∈ U, HasDerivAt (coulombS1W10 C₁₁ C₁₂)
      (1 / x ^ 2 + ((C₁₂ * (2 * x - x ^ 2) * Real.exp (-x)) * coulombS1Denom C₁₁ C₁₂ x -
        (C₁₂ * x ^ 2 * Real.exp (-x)) ^ 2) / coulombS1Denom C₁₁ C₁₂ x ^ 2) x := fun x hx ↦ by
    have hx0 := hU0 x hx
    have hWx : HasDerivAt (coulombW 1 0) (1 / x ^ 2) x := by
      simpa using hasDerivAt_coulombW 1 0 hx0
    have hN : HasDerivAt (fun y ↦ C₁₂ * y ^ 2 * Real.exp (-y))
        (C₁₂ * (2 * x - x ^ 2) * Real.exp (-x)) x := by
      have h1 := (((hasDerivAt_pow 2 x).const_mul C₁₂).fun_mul ((hasDerivAt_id' x).fun_neg.exp))
      exact h1.congr_deriv (by ring)
    have hFrac := hN.fun_div (hasDerivAt_coulombS1Denom C₁₁ C₁₂ x) (hD_ne x hx)
    rw [← hEq]
    exact (hWx.fun_add hFrac).congr_deriv (by ring)
  refine ⟨isIsospectralOn_iff.mpr ⟨hW_diff, hS_diff, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have hD0 := hD_ne x hx
    have hx0 := hU0 x hx
    rw [plusPotential_apply, plusPotential_coulombW (by norm_num) hx0, coulombVPlus_apply,
      (hDer x hx).deriv, coulombS1W10_apply]
    field_simp [hx0, hD0]
    ring
  · have hD0 := hD_ne x hx
    have hx0 := hU0 x hx
    rw [minusPotential_apply, (hDer x hx).deriv, coulombS1W10_apply, coulombS1VMinus_apply,
      show Real.exp (-2 * x) = (Real.exp (-x)) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring]
    field_simp [hx0, hD0]
    ring

/-- When `C₁₁ = 0` and `C₁₂ ≠ 0`, `coulombS1W10` reduces to `coulombS1W10Zero` and `coulombS1VMinus`
reduces to `coulombS1VMinusZero`. -/
theorem coulombS1W10_zero_eq {C₁₂ x : ℝ} (hC₁₂ : C₁₂ ≠ 0) :
    coulombS1W10 0 C₁₂ x = coulombS1W10Zero x ∧
      coulombS1VMinus 0 C₁₂ x = coulombS1VMinusZero x := by
  have hpoly : x ^ 2 + 2 * x + 2 ≠ 0 := (sq_add_two_mul_add_two_pos x).ne'
  have hexp : Real.exp (-x) ≠ 0 := Real.exp_ne_zero _
  have h2e : Real.exp (-2 * x) = (Real.exp (-x)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hden : coulombS1Denom 0 C₁₂ x = -(C₁₂ * (x ^ 2 + 2 * x + 2) * Real.exp (-x)) := by
    rw [coulombS1Denom_apply, zero_sub]
  constructor
  · rw [coulombS1W10_apply, coulombS1W10Zero_apply, hden]
    field_simp [hC₁₂, hpoly, hexp]; ring
  · have hT1 : C₁₂ * x * (2 * x - 4) * Real.exp (-x) / coulombS1Denom 0 C₁₂ x =
        -(x * (2 * x - 4)) / (x ^ 2 + 2 * x + 2) := by
      rw [hden]; field_simp [hC₁₂, hpoly, hexp]
    have hT2 : 2 * C₁₂ ^ 2 * x ^ 4 * Real.exp (-2 * x) / coulombS1Denom 0 C₁₂ x ^ 2 =
        2 * x ^ 4 / (x ^ 2 + 2 * x + 2) ^ 2 := by
      rw [hden, h2e]; field_simp [hC₁₂, hpoly, hexp]
    have hT_comb : -(x * (2 * x - 4)) / (x ^ 2 + 2 * x + 2) +
        2 * x ^ 4 / (x ^ 2 + 2 * x + 2) ^ 2 =
        4 * x * (x + 2) / (x ^ 2 + 2 * x + 2) ^ 2 := by
      rw [← mul_div_mul_right (-(x * (2 * x - 4))) (x ^ 2 + 2 * x + 2) hpoly, ← sq, ← add_div]
      congr 1
      ring
    rw [coulombS1VMinus_apply, coulombS1VMinusZero_apply, hT1, hT2, add_assoc, hT_comb]

/-- Isospectrality and rational physical potential for `coulombS1W10Zero` on any open `U` not
containing `0` (in particular `Ioi 0`). -/
theorem isIsospectralOn_coulombS1W10Zero {U : Set ℝ} (hU : IsOpen U) (hU0 : ∀ x ∈ U, x ≠ 0) :
    IsIsospectralOn U (coulombW 1 0) coulombS1W10Zero ∧
      ∀ x ∈ U, minusPotential coulombS1W10Zero x = coulombS1VMinusZero x := by
  have hD_ne : ∀ x ∈ U, coulombS1Denom 0 1 x ≠ 0 := fun x _ ↦ by
    rw [coulombS1Denom_apply, zero_sub, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero one_ne_zero (sq_add_two_mul_add_two_pos x).ne')
      (Real.exp_ne_zero _)
  have hEq : EqOn (coulombS1W10 0 1) coulombS1W10Zero U :=
    fun x _ ↦ (coulombS1W10_zero_eq one_ne_zero).1
  obtain ⟨hIso, hMin⟩ := isIsospectralOn_coulombS1W10 hU hU0 0 1 hD_ne
  rcases isIsospectralOn_iff.mp hIso with ⟨hW, hS, hPlus⟩
  refine ⟨isIsospectralOn_iff.mpr ⟨hW, hS.congr hEq.symm, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [← plusPotential_congr_open hU hEq hx, hPlus hx]
  · rw [← minusPotential_congr_open hU hEq hx, hMin x hx, (coulombS1W10_zero_eq one_ne_zero).2]

/-! ### Second-Iteration $s$-State Deformation, Regeneration, and Physical Potential -/

/-- Second-iteration $s$-state denominator
$C_{21} (x^2 + 2x + 2)^2 + C_{22} (x^2 + 2x + 2) e^x$. -/
def coulombS2Denom (C₂₁ C₂₂ x : ℝ) : ℝ :=
  C₂₁ * (x ^ 2 + 2 * x + 2) ^ 2 + C₂₂ * (x ^ 2 + 2 * x + 2) * Real.exp x

/-- Defining formula for `coulombS2Denom`. -/
theorem coulombS2Denom_def (C₂₁ C₂₂ : ℝ) :
    coulombS2Denom C₂₁ C₂₂ = fun x ↦
      C₂₁ * (x ^ 2 + 2 * x + 2) ^ 2 + C₂₂ * (x ^ 2 + 2 * x + 2) * Real.exp x := by rfl

/-- Pointwise evaluation of `coulombS2Denom`. -/
@[simp, grind =]
theorem coulombS2Denom_apply (C₂₁ C₂₂ x : ℝ) :
    coulombS2Denom C₂₁ C₂₂ x =
      C₂₁ * (x ^ 2 + 2 * x + 2) ^ 2 + C₂₂ * (x ^ 2 + 2 * x + 2) * Real.exp x := by rfl

/-- Second-iteration $s$-state superpotential
$\hat{W}_{20}(x) = \hat{W}_{10}(x) + \frac{C_{22} x^2 e^x}{D_2(x)}$. -/
def coulombS2W20 (C₂₁ C₂₂ x : ℝ) : ℝ :=
  coulombS1W10Zero x + C₂₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x

/-- Defining formula for `coulombS2W20`. -/
theorem coulombS2W20_def (C₂₁ C₂₂ : ℝ) :
    coulombS2W20 C₂₁ C₂₂ = fun x ↦
      coulombS1W10Zero x + C₂₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x := by rfl

/-- Pointwise evaluation of `coulombS2W20`. -/
@[simp, grind =]
theorem coulombS2W20_apply (C₂₁ C₂₂ x : ℝ) :
    coulombS2W20 C₂₁ C₂₂ x =
      coulombS1W10Zero x + C₂₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x := by rfl

/-- Second-iteration $s$-state physical potential $\hat{V}_{-2}(x)$. -/
def coulombS2VMinus (C₂₁ C₂₂ x : ℝ) : ℝ :=
  coulombS1VMinusZero x +
    (C₂₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x) *
      (-4 * (1 / x + (1 / 2 * x ^ 2) / (x ^ 2 + 2 * x + 2)) +
        2 * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x) /
          (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x))

/-- Defining formula for `coulombS2VMinus`. -/
theorem coulombS2VMinus_def (C₂₁ C₂₂ : ℝ) :
    coulombS2VMinus C₂₁ C₂₂ = fun x ↦
      coulombS1VMinusZero x +
        (C₂₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x) *
          (-4 * (1 / x + (1 / 2 * x ^ 2) / (x ^ 2 + 2 * x + 2)) +
            2 * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x) /
              (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x)) := by rfl

/-- Pointwise evaluation of `coulombS2VMinus`. -/
@[simp, grind =]
theorem coulombS2VMinus_apply (C₂₁ C₂₂ x : ℝ) :
    coulombS2VMinus C₂₁ C₂₂ x =
      coulombS1VMinusZero x +
        (C₂₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x) *
          (-4 * (1 / x + (1 / 2 * x ^ 2) / (x ^ 2 + 2 * x + 2)) +
            2 * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x) /
              (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x)) := by rfl

private lemma hasDerivAt_exp_div_quad (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp y / (y ^ 2 + 2 * y + 2))
      (t ^ 2 * Real.exp t / (t ^ 2 + 2 * t + 2) ^ 2) t := by
  have hpoly : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 2 * y + 2) (2 * t + 2) t :=
    (((hasDerivAt_pow 2 t).fun_add ((hasDerivAt_id' t).const_mul 2)).add_const 2).congr_deriv
      (by ring)
  exact ((Real.hasDerivAt_exp t).fun_div hpoly (sq_add_two_mul_add_two_pos t).ne').congr_deriv
    (by ring)

private lemma hasDerivAt_coulombS2Factor (C₂₁ C₂₂ t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ C₂₁ + C₂₂ * (Real.exp y / (y ^ 2 + 2 * y + 2)))
      (C₂₂ * (t ^ 2 * Real.exp t / (t ^ 2 + 2 * t + 2) ^ 2)) t :=
  ((hasDerivAt_exp_div_quad t).const_mul C₂₂).const_add C₂₁

private lemma antideriv_coulombS1W10Zero_Ioi {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) :
    antideriv x₀ coulombS1W10Zero x =
      (-x / 2 - Real.log x + Real.log (x ^ 2 + 2 * x + 2)) -
        (-x₀ / 2 - Real.log x₀ + Real.log (x₀ ^ 2 + 2 * x₀ + 2)) := by
  have hsub := (convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset hx₀ hx
  have hd : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ -y / 2 - Real.log y + Real.log (y ^ 2 + 2 * y + 2))
        (coulombS1W10Zero t) t := fun t (ht : 0 < t) ↦ by
    have hpoly : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 2 * y + 2) (2 * t + 2) t :=
      (((hasDerivAt_pow 2 t).fun_add ((hasDerivAt_id' t).const_mul 2)).add_const 2).congr_deriv
        (by ring)
    have hl1 := (((hasDerivAt_id' t).fun_neg.div_const 2).fun_sub
      ((hasDerivAt_id' t).log ht.ne'))
    have hl2 := hpoly.log (sq_add_two_mul_add_two_pos t).ne'
    refine (hl1.fun_add hl2).congr_deriv ?_
    rw [coulombS1W10Zero_apply]
    field_simp [ht.ne', (sq_add_two_mul_add_two_pos t).ne']
    ring
  have hcont : ContinuousOn coulombS1W10Zero (Ioi 0) :=
    (isIsospectralOn_iff.mp (isIsospectralOn_coulombS1W10Zero isOpen_Ioi
      fun _ (hy : 0 < _) ↦ hy.ne').1).2.1.continuousOn
  rw [antideriv_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hd t (hsub ht))
    (hcont.mono hsub).intervalIntegrable]

private lemma exp_neg_two_antideriv_coulombS1W10Zero {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) :
    Real.exp (-2 * antideriv x₀ coulombS1W10Zero x) =
      (Real.exp (-x₀) * ((x₀ ^ 2 + 2 * x₀ + 2) / x₀) ^ 2) *
        (x ^ 2 * Real.exp x / (x ^ 2 + 2 * x + 2) ^ 2) := by
  rw [antideriv_coulombS1W10Zero_Ioi hx₀ hx]
  have hlog : ∀ y : ℝ, 0 < y →
      Real.exp (2 * Real.log y - 2 * Real.log (y ^ 2 + 2 * y + 2)) =
        y ^ 2 / (y ^ 2 + 2 * y + 2) ^ 2 := fun y hy ↦ by
    rw [Real.exp_sub, show 2 * Real.log y = Real.log (y ^ 2) by
        rw [Real.log_pow]; norm_num,
      show 2 * Real.log (y ^ 2 + 2 * y + 2) = Real.log ((y ^ 2 + 2 * y + 2) ^ 2) by
        rw [Real.log_pow]; norm_num,
      Real.exp_log (sq_pos_of_pos hy),
      Real.exp_log (sq_pos_of_pos (sq_add_two_mul_add_two_pos y))]
  have hsplit : -2 * ((-x / 2 - Real.log x + Real.log (x ^ 2 + 2 * x + 2)) -
      (-x₀ / 2 - Real.log x₀ + Real.log (x₀ ^ 2 + 2 * x₀ + 2))) =
      (-x₀ + (2 * Real.log (x₀ ^ 2 + 2 * x₀ + 2) - 2 * Real.log x₀)) +
        (x + (2 * Real.log x - 2 * Real.log (x ^ 2 + 2 * x + 2))) := by ring
  rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_add, hlog x hx]
  have hlog₀ : Real.exp (2 * Real.log (x₀ ^ 2 + 2 * x₀ + 2) - 2 * Real.log x₀) =
      ((x₀ ^ 2 + 2 * x₀ + 2) / x₀) ^ 2 := by
    rw [show 2 * Real.log (x₀ ^ 2 + 2 * x₀ + 2) - 2 * Real.log x₀ =
        -(2 * Real.log x₀ - 2 * Real.log (x₀ ^ 2 + 2 * x₀ + 2)) by ring,
      Real.exp_neg, hlog x₀ hx₀, inv_div, div_pow]
  rw [hlog₀]; ring

/-- Bridge identifying `coulombS2W20 C₂₁ C₂₂` with `baseReciprocalExplicit coulombS1W10Zero` on
`(0, ∞)` when `C₂₂ ≠ 0`. -/
theorem coulombS2W20_eq_baseReciprocalExplicit {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (C₂₁ C₂₂ : ℝ) (hC₂₂ : C₂₂ ≠ 0) :
    let κ₁ : ℝ := Real.exp (-x₀) * ((x₀ ^ 2 + 2 * x₀ + 2) / x₀) ^ 2
    let C₀₁ : ℝ := κ₁ * (C₂₁ / C₂₂ + Real.exp x₀ / (x₀ ^ 2 + 2 * x₀ + 2))
    coulombS2W20 C₂₁ C₂₂ x = baseReciprocalExplicit coulombS1W10Zero x₀ C₀₁ x := by
  intro κ₁ C₀₁
  have hκ₁_ne : κ₁ ≠ 0 :=
    mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 (div_ne_zero (sq_add_two_mul_add_two_pos x₀).ne'
      hx₀.ne'))
  have hsub := (convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset hx₀ hx
  have hint : antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ coulombS1W10Zero u)) x =
      κ₁ * (Real.exp x / (x ^ 2 + 2 * x + 2) - Real.exp x₀ / (x₀ ^ 2 + 2 * x₀ + 2)) := by
    have hcont_exp : Continuous (fun t : ℝ ↦ Real.exp t / (t ^ 2 + 2 * t + 2)) :=
      Real.continuous_exp.div (by fun_prop) fun t ↦ (sq_add_two_mul_add_two_pos t).ne'
    have hcont_der : Continuous (fun t : ℝ ↦ t ^ 2 * Real.exp t / (t ^ 2 + 2 * t + 2) ^ 2) :=
      ((continuous_pow 2).mul Real.continuous_exp).div (by fun_prop) fun t ↦
        pow_ne_zero 2 (sq_add_two_mul_add_two_pos t).ne'
    rw [antideriv_apply, intervalIntegral.integral_congr fun u hu ↦
        exp_neg_two_antideriv_coulombS1W10Zero hx₀ (hsub hu),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_exp_div_quad t)
        (hcont_der.intervalIntegrable x₀ x)]
  rw [baseReciprocalExplicit_apply, baseDenominator_apply, hint,
    exp_neg_two_antideriv_coulombS1W10Zero hx₀ hx, coulombS2W20_apply, coulombS2Denom_apply]
  have hden_eq : C₀₁ + κ₁ * (Real.exp x / (x ^ 2 + 2 * x + 2) -
      Real.exp x₀ / (x₀ ^ 2 + 2 * x₀ + 2)) =
      (κ₁ / C₂₂) * (C₂₁ + C₂₂ * (Real.exp x / (x ^ 2 + 2 * x + 2))) := by
    dsimp only [C₀₁]
    field_simp [hC₂₂]
    ring
  rw [hden_eq]
  have hpoly : x ^ 2 + 2 * x + 2 ≠ 0 := (sq_add_two_mul_add_two_pos x).ne'
  by_cases hlin : C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x = 0
  · have h1 : C₂₁ * (x ^ 2 + 2 * x + 2) ^ 2 + C₂₂ * (x ^ 2 + 2 * x + 2) * Real.exp x = 0 := by
      calc C₂₁ * (x ^ 2 + 2 * x + 2) ^ 2 + C₂₂ * (x ^ 2 + 2 * x + 2) * Real.exp x
          = (x ^ 2 + 2 * x + 2) * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) := by ring
        _ = 0 := by rw [hlin, mul_zero]
    have h2 : C₂₁ + C₂₂ * (Real.exp x / (x ^ 2 + 2 * x + 2)) = 0 := by
      have hdiv : (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) / (x ^ 2 + 2 * x + 2) = 0 := by
        rw [hlin, zero_div]
      rwa [show C₂₁ + C₂₂ * (Real.exp x / (x ^ 2 + 2 * x + 2)) =
        (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) / (x ^ 2 + 2 * x + 2) by
        field_simp [hpoly]]
    simp [h1, h2]
  · have h2 : C₂₁ + C₂₂ * (Real.exp x / (x ^ 2 + 2 * x + 2)) ≠ 0 := by
      intro h0
      apply hlin
      have hmul := congrArg (· * (x ^ 2 + 2 * x + 2)) h0
      simp only [zero_mul] at hmul
      calc C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x
          = (C₂₁ + C₂₂ * (Real.exp x / (x ^ 2 + 2 * x + 2))) * (x ^ 2 + 2 * x + 2) := by
            field_simp [hpoly]
        _ = 0 := hmul
    congr 1
    dsimp only [κ₁]
    field_simp [hκ₁_ne, hC₂₂, hpoly, h2, hx₀.ne']

/-- Canonical `sumChainW` parameter sequence generating `coulombS1W10Zero` at `m = 1`,
`coulombS2W20` at `m = 2`, and (with `Function.update` at `3`) `coulombS3W30Closed` at `m = 3`. -/
def coulombS2ChainConsts (x₀ C₂₁ C₂₂ : ℝ) : ℕ → ℝ × ℝ
  | 1 => ((x₀ ^ 2 + 2 * x₀ + 2) * Real.exp (-x₀), -(Real.exp (-x₀) * x₀ ^ 2))
  | 2 => (C₂₁ + C₂₂ * Real.exp x₀ / (x₀ ^ 2 + 2 * x₀ + 2),
      C₂₂ * (Real.exp (-x₀) * x₀ ^ 2))
  | _ => (0, 0)

/-- Defining formula for `coulombS2ChainConsts`. -/
theorem coulombS2ChainConsts_def (x₀ C₂₁ C₂₂ : ℝ) (n : ℕ) :
    coulombS2ChainConsts x₀ C₂₁ C₂₂ n = match n with
      | 1 => ((x₀ ^ 2 + 2 * x₀ + 2) * Real.exp (-x₀), -(Real.exp (-x₀) * x₀ ^ 2))
      | 2 => (C₂₁ + C₂₂ * Real.exp x₀ / (x₀ ^ 2 + 2 * x₀ + 2),
          C₂₂ * (Real.exp (-x₀) * x₀ ^ 2))
      | _ => (0, 0) := by cases n <;> rfl

private lemma coulombS2ChainConsts_one_eq (x₀ C₂₁ C₂₂ : ℝ) :
    coulombS2ChainConsts x₀ C₂₁ C₂₂ 1 =
      ((x₀ ^ 2 + 2 * x₀ + 2) * Real.exp (-x₀), -(Real.exp (-x₀) * x₀ ^ 2)) := rfl

private lemma coulombS2ChainConsts_two_eq (x₀ C₂₁ C₂₂ : ℝ) :
    coulombS2ChainConsts x₀ C₂₁ C₂₂ 2 =
      (C₂₁ + C₂₂ * Real.exp x₀ / (x₀ ^ 2 + 2 * x₀ + 2),
        C₂₂ * (Real.exp (-x₀) * x₀ ^ 2)) := rfl

/-- Exact exponential integrating-factor kernel for the $s$-state Coulomb superpotential
`coulombW 1 0` on `(0, ∞)`. -/
theorem exp_neg_two_antideriv_coulombW_sState {x₀ u : ℝ} (hx₀ : 0 < x₀) (hu : 0 < u) :
    Real.exp (-2 * antideriv x₀ (coulombW 1 0) u) =
      (Real.exp x₀ / x₀ ^ 2) * (u ^ 2 * Real.exp (-u)) := by
  have h1 : Real.exp (-2 * antideriv x₀ (coulombW 1 0) u) =
      (Real.exp (2 * coulombA 1 0 * x₀) * x₀ ^ (-2 * coulombB 0)) *
        (u ^ (2 * coulombB 0) * Real.exp (-2 * coulombA 1 0 * u)) := by
    have hsub := (convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset hx₀ hu
    have hcont : ContinuousOn (coulombW 1 0) (Ioi 0) :=
      (differentiableOn_coulombW 1 0 fun _ (hy : 0 < _) ↦ hy.ne').continuousOn
    have hd : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun y ↦ 1 / 2 * y - Real.log y) (coulombW 1 0 t) t := fun t (ht : 0 < t) ↦ by
      refine (((hasDerivAt_id' t).const_mul (1 / 2 : ℝ)).fun_sub
        ((hasDerivAt_id' t).log ht.ne')).congr_deriv ?_
      rw [coulombW_apply]; field_simp [ht.ne']; ring
    have hint : antideriv x₀ (coulombW 1 0) u =
        (1 / 2 * u - Real.log u) - (1 / 2 * x₀ - Real.log x₀) := by
      rw [antideriv_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hd t (hsub ht)) (hcont.mono hsub).intervalIntegrable]
    rw [hint, coulombA_apply, coulombB_apply, Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hx₀,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [h1, coulombA_apply, coulombB_apply]
  have hκ : Real.exp (2 * (1 ^ 2 / (2 * (0 + 1 : ℝ))) * x₀) * x₀ ^ (-2 * (0 + 1 : ℝ)) =
      Real.exp x₀ / x₀ ^ 2 := by
    rw [show (2 : ℝ) * (1 ^ 2 / (2 * (0 + 1))) * x₀ = x₀ by ring,
      show (-2 : ℝ) * (0 + 1) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx₀.le, Real.rpow_natCast, div_eq_mul_inv]
  have hu2 : u ^ (2 * (0 + 1 : ℝ)) = u ^ 2 := by
    rw [show (2 : ℝ) * (0 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have harg : -2 * (1 ^ 2 / (2 * (0 + 1 : ℝ))) * u = -u := by ring
  rw [hκ, hu2, harg]

/-- Direct evaluation of the level-1 and level-2 `polyChain` factors and `sumChainW` for
`coulombS2ChainConsts` on `(0, ∞)`. -/
theorem coulombS2W20_eq_sumChainW {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (C₂₁ C₂₂ : ℝ) (hD₂ : C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x ≠ 0) :
    let C := coulombS2ChainConsts x₀ C₂₁ C₂₂
    polyChain (coulombW 1 0) x₀ C 1 x = (x ^ 2 + 2 * x + 2) * Real.exp (-x) ∧
      polyChain (coulombW 1 0) x₀ C 2 x =
        Real.exp (-x) * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) ∧
      coulombS2W20 C₂₁ C₂₂ x = sumChainW (coulombW 1 0) x₀ C 2 x := by
  intro C
  have hP1 : ∀ y ∈ Ioi (0 : ℝ),
      polyChain (coulombW 1 0) x₀ C 1 y = (y ^ 2 + 2 * y + 2) * Real.exp (-y) :=
    fun y (hy : 0 < y) ↦ by
      have hsub := (convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset hx₀ hy
      have hd : ∀ t : ℝ,
          HasDerivAt (fun z ↦ -(z ^ 2 + 2 * z + 2) * Real.exp (-z)) (t ^ 2 * Real.exp (-t)) t :=
        fun t ↦ by
          have hp : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 + 2 * z + 2)) (-(2 * t + 2)) t :=
            (((hasDerivAt_pow 2 t).fun_add ((hasDerivAt_id' t).const_mul 2)).add_const 2).fun_neg
              |>.congr_deriv (by ring)
          have he : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (Real.exp (-t) * (-1)) t :=
            (hasDerivAt_id' t).fun_neg.exp
          exact (hp.fun_mul he).congr_deriv (by ring)
      rw [polyChain_succ, polyChain_zero, one_mul, polyChainFactor_apply, Nat.sub_self,
        antideriv_apply, intervalIntegral.integral_congr fun t ht ↦ by
          have h0 : polyChain (coulombW 1 0) x₀ C 0 t = 1 := polyChain_zero _ _ _ _
          rw [h0, inv_one, one_pow, one_mul, exp_neg_two_antideriv_coulombW_sState hx₀ (hsub ht)],
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
          (Continuous.intervalIntegrable (by fun_prop) x₀ y)]
      dsimp only [C]
      rw [coulombS2ChainConsts_one_eq, Real.exp_neg]
      field_simp [Real.exp_ne_zero x₀, hx₀.ne']
      ring
  have hF2 : ∀ y ∈ Ioi (0 : ℝ), polyChainFactor (coulombW 1 0) x₀ C 2 y =
      C₂₁ + C₂₂ * (Real.exp y / (y ^ 2 + 2 * y + 2)) := fun y (hy : 0 < y) ↦ by
    have hsub := (convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset hx₀ hy
    have hcont : Continuous (fun t : ℝ ↦ t ^ 2 * Real.exp t / (t ^ 2 + 2 * t + 2) ^ 2) :=
      ((continuous_pow 2).mul Real.continuous_exp).div (by fun_prop) fun t ↦
        pow_ne_zero 2 (sq_add_two_mul_add_two_pos t).ne'
    have hker : EqOn (fun u ↦ (polyChain (coulombW 1 0) x₀ C 1 u)⁻¹ ^ 2 *
        Real.exp (-2 * antideriv x₀ (coulombW 1 0) u))
        (fun u ↦ (Real.exp x₀ / x₀ ^ 2) *
          (u ^ 2 * Real.exp u / (u ^ 2 + 2 * u + 2) ^ 2)) (uIcc x₀ y) := fun u hu ↦ by
      dsimp only
      rw [hP1 u (hsub hu), exp_neg_two_antideriv_coulombW_sState hx₀ (hsub hu)]
      have hexp2 : (Real.exp (-u))⁻¹ ^ 2 * Real.exp (-u) = Real.exp u := by
        rw [Real.exp_neg, inv_inv, sq, mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero u), mul_one]
      have hfrac : ((u ^ 2 + 2 * u + 2) * Real.exp (-u))⁻¹ ^ 2 =
          (Real.exp (-u))⁻¹ ^ 2 / (u ^ 2 + 2 * u + 2) ^ 2 := by
        rw [mul_inv, mul_pow, inv_pow, mul_comm, ← div_eq_mul_inv]
      calc ((u ^ 2 + 2 * u + 2) * Real.exp (-u))⁻¹ ^ 2 *
            (Real.exp x₀ / x₀ ^ 2 * (u ^ 2 * Real.exp (-u)))
          = ((Real.exp (-u))⁻¹ ^ 2 / (u ^ 2 + 2 * u + 2) ^ 2) *
              (Real.exp x₀ / x₀ ^ 2 * (u ^ 2 * Real.exp (-u))) := by rw [hfrac]
        _ = (Real.exp x₀ / x₀ ^ 2) * (u ^ 2 * ((Real.exp (-u))⁻¹ ^ 2 * Real.exp (-u)) /
              (u ^ 2 + 2 * u + 2) ^ 2) := by ring
        _ = (Real.exp x₀ / x₀ ^ 2) * (u ^ 2 * Real.exp u / (u ^ 2 + 2 * u + 2) ^ 2) := by
            rw [hexp2]
    rw [polyChainFactor_apply, show (2 : ℕ) - 1 = 1 by rfl, antideriv_apply,
      intervalIntegral.integral_congr hker, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_exp_div_quad t)
        (hcont.intervalIntegrable x₀ y)]
    dsimp only [C]
    rw [coulombS2ChainConsts_two_eq, Real.exp_neg]
    field_simp [Real.exp_ne_zero x₀, hx₀.ne']
    ring
  have hP2 : ∀ y ∈ Ioi (0 : ℝ), polyChain (coulombW 1 0) x₀ C 2 y =
      Real.exp (-y) * (C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y) :=
    fun y (hy : 0 < y) ↦ by
      rw [polyChain_succ, hP1 y hy, hF2 y hy]
      have hpoly : y ^ 2 + 2 * y + 2 ≠ 0 := (sq_add_two_mul_add_two_pos y).ne'
      field_simp [hpoly]
  have hP2_d : HasDerivAt (polyChain (coulombW 1 0) x₀ C 2)
      (-Real.exp (-x) * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) +
        Real.exp (-x) * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y)
        (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x) x :=
      ((((hasDerivAt_pow 2 x).fun_add ((hasDerivAt_id' x).const_mul 2)).add_const 2).const_mul
        C₂₁ |>.fun_add ((Real.hasDerivAt_exp x).const_mul C₂₂)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y) *
        (C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y))
        (-Real.exp (-x) * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) +
          Real.exp (-x) * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x)) x :=
      ((hasDerivAt_id' x).fun_neg.exp.fun_mul h1).congr_deriv (by ring)
    exact h2.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hP2)
  refine ⟨hP1 x hx, hP2 x hx, ?_⟩
  have hpoly : x ^ 2 + 2 * x + 2 ≠ 0 := (sq_add_two_mul_add_two_pos x).ne'
  have hexp : Real.exp (-x) ≠ 0 := Real.exp_ne_zero _
  have hS2Den : coulombS2Denom C₂₁ C₂₂ x =
      (x ^ 2 + 2 * x + 2) * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) := by
    rw [coulombS2Denom_apply]; ring
  rw [sumChainW_apply, logDeriv_apply, hP2_d.deriv, hP2 x hx, coulombS2W20_apply,
    coulombS1W10Zero_apply, hS2Den, coulombW_apply]
  norm_num
  set P : ℝ := x ^ 2 + 2 * x + 2
  set L : ℝ := C₂₁ * P + C₂₂ * Real.exp x
  have hlogD : (-(Real.exp (-x) * L) + Real.exp (-x) * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x)) /
      (Real.exp (-x) * L) = (-L + (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x)) / L := by
    rw [show -(Real.exp (-x) * L) + Real.exp (-x) * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x) =
        Real.exp (-x) * (-L + (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x)) by ring,
      mul_div_mul_left _ _ hexp]
  have htail : -(x ^ 2 / P) + C₂₂ * x ^ 2 * Real.exp x / (P * L) =
      (-L + (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x)) / L := by
    rw [eq_div_iff hD₂, add_mul, neg_mul,
      show x ^ 2 / P * L = x ^ 2 * L / P by ring,
      show C₂₂ * x ^ 2 * Real.exp x / (P * L) * L = C₂₂ * x ^ 2 * Real.exp x / P by
        rw [mul_comm P L, div_mul_eq_mul_div, mul_comm (C₂₂ * x ^ 2 * Real.exp x) L,
          mul_div_mul_left _ _ hD₂],
      ← neg_div, ← add_div, div_eq_iff hpoly]
    dsimp only [L, P]
    ring
  rw [sub_eq_add_neg (1 / 2 - x⁻¹), add_assoc, htail, ← hlogD]

/-- Isospectrality and minus partner potential of `coulombS2W20` on any open `U ⊆ {x | x ≠ 0}`
where `C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x` is nonvanishing. -/
theorem isIsospectralOn_coulombS2W20 {U : Set ℝ} (hU : IsOpen U) (hU0 : ∀ x ∈ U, x ≠ 0)
    (C₂₁ C₂₂ : ℝ) (hD_ne : ∀ x ∈ U, C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x ≠ 0) :
    IsIsospectralOn U (coulombW 1 0) (coulombS2W20 C₂₁ C₂₂) ∧
      ∀ x ∈ U, minusPotential (coulombS2W20 C₂₁ C₂₂) x = coulombS2VMinus C₂₁ C₂₂ x := by
  have hS1 := isIsospectralOn_coulombS1W10Zero hU hU0
  rcases isIsospectralOn_iff.mp hS1.1 with ⟨hW, _, hS1_plus⟩
  have hS2Den_eq : ∀ y : ℝ, coulombS2Denom C₂₁ C₂₂ y =
      (y ^ 2 + 2 * y + 2) * (C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y) := fun y ↦ by
    rw [coulombS2Denom_apply]; ring
  have hS2Den_ne : ∀ x ∈ U, coulombS2Denom C₂₁ C₂₂ x ≠ 0 := fun x hx ↦ by
    rw [hS2Den_eq x]
    exact mul_ne_zero (sq_add_two_mul_add_two_pos x).ne' (hD_ne x hx)
  have hS2Den_d : ∀ x : ℝ, HasDerivAt (coulombS2Denom C₂₁ C₂₂)
      ((2 * x + 2) * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) +
        (x ^ 2 + 2 * x + 2) * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x)) x := fun x ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 2 * y + 2) (2 * x + 2) x :=
      (((hasDerivAt_pow 2 x).fun_add ((hasDerivAt_id' x).const_mul 2)).add_const 2).congr_deriv
        (by ring)
    have hl : HasDerivAt (fun y : ℝ ↦ C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y)
        (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x) x :=
      (hp.const_mul C₂₁).fun_add ((Real.hasDerivAt_exp x).const_mul C₂₂)
    exact (hp.fun_mul hl).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hS2Den_eq y)
  have hS1_d : ∀ x ∈ U, HasDerivAt coulombS1W10Zero
      (1 / x ^ 2 - (2 * x * (x ^ 2 + 2 * x + 2) - x ^ 2 * (2 * x + 2)) /
        (x ^ 2 + 2 * x + 2) ^ 2) x := fun x hx ↦ by
    have hx0 := hU0 x hx
    have hpoly : x ^ 2 + 2 * x + 2 ≠ 0 := (sq_add_two_mul_add_two_pos x).ne'
    have hinv : HasDerivAt (fun y : ℝ ↦ 1 / 2 - 1 / y) (1 / x ^ 2) x := by
      have h := (hasDerivAt_const x (1 / 2 : ℝ)).fun_sub
        ((hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id' x) hx0)
      exact h.congr_deriv (by ring)
    have hq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (y ^ 2 + 2 * y + 2))
        ((2 * x * (x ^ 2 + 2 * x + 2) - x ^ 2 * (2 * x + 2)) / (x ^ 2 + 2 * x + 2) ^ 2) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 2 * y + 2) (2 * x + 2) x :=
        (((hasDerivAt_pow 2 x).fun_add ((hasDerivAt_id' x).const_mul 2)).add_const 2).congr_deriv
          (by ring)
      exact ((hasDerivAt_pow 2 x).fun_div hp hpoly).congr_deriv (by ring)
    exact (hinv.fun_sub hq).congr_deriv (by ring)
  let dRfn : ℝ → ℝ := fun x ↦
    (C₂₂ * (2 * x + x ^ 2) * Real.exp x * coulombS2Denom C₂₁ C₂₂ x -
      C₂₂ * x ^ 2 * Real.exp x *
        ((2 * x + 2) * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) +
          (x ^ 2 + 2 * x + 2) * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x))) /
      coulombS2Denom C₂₁ C₂₂ x ^ 2
  have hS2_d : ∀ x ∈ U, HasDerivAt (coulombS2W20 C₂₁ C₂₂)
      ((1 / x ^ 2 - (2 * x * (x ^ 2 + 2 * x + 2) - x ^ 2 * (2 * x + 2)) /
          (x ^ 2 + 2 * x + 2) ^ 2) + dRfn x) x := fun x hx ↦ by
    have hnum_d : HasDerivAt (fun y ↦ C₂₂ * y ^ 2 * Real.exp y)
        (C₂₂ * (2 * x + x ^ 2) * Real.exp x) x := by
      have h1 := ((hasDerivAt_pow 2 x).const_mul C₂₂).fun_mul (Real.hasDerivAt_exp x)
      exact h1.congr_deriv (by ring)
    have hquot := hnum_d.fun_div (hS2Den_d x) (hS2Den_ne x hx)
    have hfun : (fun y ↦ coulombS1W10Zero y +
        C₂₂ * y ^ 2 * Real.exp y / coulombS2Denom C₂₁ C₂₂ y) = coulombS2W20 C₂₁ C₂₂ := by
      ext y; rw [coulombS2W20_apply]
    rw [← hfun]
    exact (hS1_d x hx).fun_add hquot
  have hS2_diff : DifferentiableOn ℝ (coulombS2W20 C₂₁ C₂₂) U := fun x hx ↦
    (hS2_d x hx).differentiableAt.differentiableWithinAt
  have hdR_id : ∀ x ∈ U,
      let R := C₂₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x
      2 * coulombS1W10Zero x * R + R ^ 2 + dRfn x = 0 := fun x hx ↦ by
    intro R
    have hpoly : x ^ 2 + 2 * x + 2 ≠ 0 := (sq_add_two_mul_add_two_pos x).ne'
    have hD := hD_ne x hx
    have hx0 := hU0 x hx
    have hPL : (x ^ 2 + 2 * x + 2) ^ 2 * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hpoly) (pow_ne_zero 2 hD)
    set P : ℝ := x ^ 2 + 2 * x + 2
    set L : ℝ := C₂₁ * P + C₂₂ * Real.exp x
    have hR_eq : R = C₂₂ * x ^ 2 * Real.exp x / (P * L) := by
      dsimp only [R]; rw [hS2Den_eq x]
    have h1 : 2 * coulombS1W10Zero x * R =
        ((x ^ 2 - 2 * x) * P - 2 * x ^ 4) * C₂₂ * Real.exp x * L / (P ^ 2 * L ^ 2) := by
      rw [hR_eq, coulombS1W10Zero_apply]
      have hW1 : (1 / 2 - 1 / x - x ^ 2 / P) * x ^ 2 = (x ^ 2 - 2 * x) / 2 - x ^ 4 / P := by
        have hxdiv : (1 / x) * x ^ 2 = x := by
          rw [div_mul_eq_mul_div, one_mul, sq, mul_div_cancel_left₀ _ hx0]
        rw [sub_mul, sub_mul, hxdiv]
        ring
      rw [show 2 * (1 / 2 - 1 / x - x ^ 2 / P) * (C₂₂ * x ^ 2 * Real.exp x / (P * L)) =
          2 * ((1 / 2 - 1 / x - x ^ 2 / P) * x ^ 2) * C₂₂ * Real.exp x / (P * L) by ring, hW1]
      rw [div_eq_div_iff (mul_ne_zero hpoly hD) hPL]
      have hdivP : (x ^ 4 / P) * (P ^ 2 * L ^ 2) = x ^ 4 * P * L ^ 2 := by
        rw [div_mul_eq_mul_div, show x ^ 4 * (P ^ 2 * L ^ 2) = (x ^ 4 * P * L ^ 2) * P by ring,
          mul_div_cancel_right₀ _ hpoly]
      linear_combination -(2 * C₂₂ * Real.exp x) * hdivP
    have h2 : R ^ 2 = C₂₂ ^ 2 * x ^ 4 * Real.exp x ^ 2 / (P ^ 2 * L ^ 2) := by
      rw [hR_eq, div_pow]; ring
    have h3 : dRfn x =
        (C₂₂ * (2 * x + x ^ 2) * Real.exp x * (P * L) -
          C₂₂ * x ^ 2 * Real.exp x *
            ((2 * x + 2) * L + P * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x))) / (P ^ 2 * L ^ 2) := by
      dsimp only [dRfn]; rw [hS2Den_eq x]; ring
    rw [h1, h2, h3, ← add_div, ← add_div, div_eq_zero_iff]
    left
    dsimp only [L, P]
    ring
  refine ⟨isIsospectralOn_iff.mpr ⟨hW, hS2_diff, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have hW1_d := (hS1_d x hx).deriv
    have hW2_d := (hS2_d x hx).deriv
    have hzero := hdR_id x hx
    dsimp only at hzero
    rw [plusPotential_apply, hW2_d, coulombS2W20_apply, ← hS1_plus hx, plusPotential_apply, hW1_d]
    linear_combination hzero
  · have hW1_d := (hS1_d x hx).deriv
    have hW2_d := (hS2_d x hx).deriv
    have hzero := hdR_id x hx
    dsimp only at hzero
    have hMin1 := hS1.2 x hx
    rw [minusPotential_apply, hW1_d] at hMin1
    rw [minusPotential_apply, hW2_d, coulombS2W20_apply, coulombS2VMinus_apply]
    have hpoly : x ^ 2 + 2 * x + 2 ≠ 0 := (sq_add_two_mul_add_two_pos x).ne'
    have hD := hD_ne x hx
    set P : ℝ := x ^ 2 + 2 * x + 2
    set L : ℝ := C₂₁ * P + C₂₂ * Real.exp x
    set R : ℝ := C₂₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x
    have hrem : 2 * (2 * coulombS1W10Zero x + R) =
        -4 * (1 / x + (1 / 2 * x ^ 2) / P) + 2 * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x) / L := by
      rw [coulombS1W10Zero_apply]
      have hR_eq : R = C₂₂ * x ^ 2 * Real.exp x / (P * L) := by
        dsimp only [R]; rw [hS2Den_eq x]
      rw [hR_eq]
      have hid : 2 * (2 * (1 / 2 - x ^ 2 / P) + C₂₂ * x ^ 2 * Real.exp x / (P * L)) =
          -4 * ((1 / 2 * x ^ 2) / P) + 2 * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x) / L := by
        have hPL : P * L ≠ 0 := mul_ne_zero hpoly hD
        have hP1 : (x ^ 2 / P) * (P * L) = x ^ 2 * L := by
          rw [div_mul_eq_mul_div, show x ^ 2 * (P * L) = (x ^ 2 * L) * P by ring,
            mul_div_cancel_right₀ _ hpoly]
        have hL1 : (C₂₂ * x ^ 2 * Real.exp x / (P * L)) * (P * L) = C₂₂ * x ^ 2 * Real.exp x :=
          div_mul_cancel₀ _ hPL
        have hL2 : (2 * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x) / L) * (P * L) =
            2 * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x) * P := by
          rw [mul_comm P L, ← mul_assoc, div_mul_cancel₀ _ hD]
        have hP2 : ((1 / 2 * x ^ 2) / P) * (P * L) = 1 / 2 * x ^ 2 * L := by
          rw [show (1 / 2 * x ^ 2) / P * (P * L) = 1 / 2 * (x ^ 2 / P * (P * L)) by ring, hP1]
          ring
        have hpoly_id : 2 * (P * L) - 2 * x ^ 2 * L + 2 * C₂₂ * x ^ 2 * Real.exp x -
            2 * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x) * P = 0 := by
          dsimp only [L, P]; ring
        apply mul_right_cancel₀ hPL
        linear_combination -4 * hP1 + 2 * hL1 - hL2 + 4 * hP2 + hpoly_id
      linear_combination hid
    linear_combination hMin1 - hzero + R * hrem

/-- Regeneration of the original Coulomb superpotential `coulombW 1 0` from `coulombS2W20` when
`C₂₁ = 0` and `C₂₂ ≠ 0`. -/
theorem coulombS2W20_zero_left {C₂₂ x : ℝ} (hC₂₂ : C₂₂ ≠ 0) :
    coulombS2W20 0 C₂₂ x = coulombW 1 0 x := by
  have hpoly : x ^ 2 + 2 * x + 2 ≠ 0 := (sq_add_two_mul_add_two_pos x).ne'
  have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
  rw [coulombS2W20_apply, coulombS1W10Zero_apply, coulombS2Denom_apply, coulombW_apply]
  field_simp [hC₂₂, hpoly, hexp]
  ring

/-- When `C₂₁ = 0` and `C₂₂ ≠ 0`, `coulombS2VMinus` regenerates the original $s$-state Coulomb
potential `coulombVMinus 1 0` for `x ≠ 0`. -/
theorem minusPotential_coulombS2W20_zero_left {C₂₂ x : ℝ} (hC₂₂ : C₂₂ ≠ 0) (hx : x ≠ 0) :
    coulombS2VMinus 0 C₂₂ x = coulombVMinus 1 0 x := by
  have hpoly : x ^ 2 + 2 * x + 2 ≠ 0 := (sq_add_two_mul_add_two_pos x).ne'
  have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
  rw [coulombS2VMinus_apply, coulombS1VMinusZero_apply, coulombS2Denom_apply, coulombVMinus_sState]
  simp only [zero_mul, zero_add]
  have hT1 : C₂₂ * x ^ 2 * Real.exp x / (C₂₂ * (x ^ 2 + 2 * x + 2) * Real.exp x) =
      x ^ 2 / (x ^ 2 + 2 * x + 2) := by
    field_simp [hC₂₂, hpoly, hexp]
  have hT2 : 2 * (C₂₂ * Real.exp x) / (C₂₂ * Real.exp x) = 2 := by
    field_simp [hC₂₂, hexp]
  rw [hT1, hT2]
  have hinner : -4 * (1 / x + 1 / 2 * x ^ 2 / (x ^ 2 + 2 * x + 2)) + 2 =
      -(4 * (x + 2)) / (x * (x ^ 2 + 2 * x + 2)) := by
    rw [eq_div_iff (mul_ne_zero hx hpoly)]
    have h1 : (1 / x) * (x * (x ^ 2 + 2 * x + 2)) = x ^ 2 + 2 * x + 2 := by
      rw [one_div, inv_mul_cancel_left₀ hx]
    have h2 : (1 / 2 * x ^ 2 / (x ^ 2 + 2 * x + 2)) * (x * (x ^ 2 + 2 * x + 2)) =
        1 / 2 * x ^ 3 := by
      rw [div_mul_eq_mul_div,
        show (1 / 2 * x ^ 2) * (x * (x ^ 2 + 2 * x + 2)) =
          (1 / 2 * x ^ 3) * (x ^ 2 + 2 * x + 2) by ring,
        mul_div_cancel_right₀ _ hpoly]
    linear_combination -4 * h1 - 4 * h2
  have hprod : x ^ 2 / (x ^ 2 + 2 * x + 2) * (-(4 * (x + 2)) / (x * (x ^ 2 + 2 * x + 2))) =
      -(4 * x * (x + 2)) / (x ^ 2 + 2 * x + 2) ^ 2 := by
    rw [div_mul_div_comm, show (x ^ 2 + 2 * x + 2) * (x * (x ^ 2 + 2 * x + 2)) =
        x * (x ^ 2 + 2 * x + 2) ^ 2 by ring,
      show x ^ 2 * -(4 * (x + 2)) = x * -(4 * x * (x + 2)) by ring, mul_div_mul_left _ _ hx]
  rw [hinner, hprod]
  ring

end Papers.arxiv_1208_1243

end
