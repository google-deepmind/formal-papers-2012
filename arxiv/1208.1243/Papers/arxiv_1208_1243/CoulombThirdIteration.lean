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

public import Papers.arxiv_1208_1243.CoulombLowIterations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Third-Iteration $s$-State Coulomb Formalization Note, Sharp Repair, and Regeneration

Formalization of the third-iteration Coulomb claim in Section 5 of `arXiv:1208.1243v1` (Eq. (54)):
the literal paper expression `coulombS3W30Paper` (integrating
$P_1^{-1} P_2^{-1} e^{-2\int W} = (P_2 / P_1)^{-1} e^{-2\int \hat{W}_{10}}$—the first power
of the step-2 factor $f_2 = P_2 / P_1$—instead of
$P_2^{-2} e^{-2\int W} = (P_2 / P_1)^{-2} e^{-2\int \hat{W}_{10}}$),
its exact `plusPotential` discrepancy formula and smooth positive counterexample on `(0, ∞)`,
verification that Eq. (54) with $C_{31} = 0$ fails to regenerate $\hat{W}_{10}$ or $W$, the sharp
anchored integral repair `coulombS3W30Repair` and closed-form elementary repair
`coulombS3W30Closed`, direct derivation from `sumChainW` at level $m = 3$, unconditional open-set
isospectrality, regeneration of $\hat{W}_{10}$ at $C_{31} = 0$, 2-parameter collapse, and joint
non-vacuity witness.

## Main declarations

* `Papers.arxiv_1208_1243.coulombS3PaperDenom`, `Papers.arxiv_1208_1243.coulombS3W30Paper`:
  literal Eq. (54) denominator and superpotential.
* `Papers.arxiv_1208_1243.plusPotential_coulombS3W30Paper_sub`,
  `Papers.arxiv_1208_1243.coulombS3W30Paper_not_isospectral`,
  `Papers.arxiv_1208_1243.coulombS3W30Paper_zero_ne_prev`: exact discrepancy formula, smooth
  positive counterexample refuting isospectrality of Eq. (54), and non-regeneration at $C_{31} = 0$.
* `Papers.arxiv_1208_1243.coulombS3RepairDenom`, `Papers.arxiv_1208_1243.coulombS3W30Repair`,
  `Papers.arxiv_1208_1243.coulombS3ClosedDenom`, `Papers.arxiv_1208_1243.coulombS3W30Closed`:
  sharp repaired anchored integral and closed-form elementary third-iteration superpotentials.
* `Papers.arxiv_1208_1243.coulombS3W30Repair_eq_closed`,
  `Papers.arxiv_1208_1243.coulombS3W30Closed_eq_sumChainW`,
  `Papers.arxiv_1208_1243.isIsospectralOn_coulombS3W30Repair`,
  `Papers.arxiv_1208_1243.isIsospectralOn_coulombS3W30Closed`: equivalence, level-3 `sumChainW`
  bridge, and isospectrality theorems.
* `Papers.arxiv_1208_1243.coulombS3W30Closed_zero_eq_coulombS1W10Zero`,
  `Papers.arxiv_1208_1243.coulombS3W30Closed_eq_coulombS2W20`,
  `Papers.arxiv_1208_1243.coulomb_chain_nonvacuity_witness`,
  `Papers.arxiv_1208_1243.coulomb_chain_nontrivial_witness`: regeneration of $\hat{W}_{10}$ at
  $C_{31} = 0$, 2-parameter collapse, and joint non-vacuity and nontriviality witnesses on `(0, ∞)`.

## Source correspondence

* `main.tex:338-343` (Eq. (54)): all declarations in this module.

## Formalization notes

* `main.tex:340-342` (`arXiv:1208.1243v1`, Eq. (54)): $\hat{W}_{30}$ integrates
  $P_1^{-1} P_2^{-1} e^{-2\int W} = (P_2 / P_1)^{-1} e^{-2\int \hat{W}_{10}}$ (the first power
  of the step-2 factor $f_2 = P_2 / P_1$, producing a logarithmic term) instead of
  $P_2^{-2} e^{-2\int W} = (P_2 / P_1)^{-2} e^{-2\int \hat{W}_{10}}$, violating isospectrality
  (`coulombS3W30Paper_not_isospectral`). In the sharp repair `coulombS3W30Repair` /
  `coulombS3W30Closed` (the true $m = 3$ instance of `sumChainW`), the integral evaluates in
  elementary closed form with no logarithmic singularity, and setting the absorbed constant
  `C₃₁ = 0` regenerates $\hat{W}_{10}$ (`coulombS3W30Closed_zero_eq_coulombS1W10Zero`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_1208_1243

private lemma sq_add_two_mul_add_two_pos (x : ℝ) : 0 < x ^ 2 + 2 * x + 2 := by nlinarith

/-! ### Literal Eq. (54) Superpotential and Isospectrality Counterexample -/

/-- Literal Eq. (54) denominator from `arXiv:1208.1243v1`:
$C_{31} + \frac{C_{32}}{C_{22}} \ln \left|\frac{C_{21}(x^2 + 2x + 2) + C_{22} e^x}{x^2 + 2x +
2}\right|$. -/
def coulombS3PaperDenom (C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ) : ℝ :=
  C₃₁ + (C₃₂ / C₂₂) * Real.log |(C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) /
    (x ^ 2 + 2 * x + 2)|

/-- Defining formula for `coulombS3PaperDenom`. -/
theorem coulombS3PaperDenom_def (C₂₁ C₂₂ C₃₁ C₃₂ : ℝ) :
    coulombS3PaperDenom C₂₁ C₂₂ C₃₁ C₃₂ = fun x ↦
      C₃₁ + (C₃₂ / C₂₂) * Real.log |(C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) /
        (x ^ 2 + 2 * x + 2)| := by rfl

/-- Pointwise evaluation of `coulombS3PaperDenom`. -/
@[simp, grind =]
theorem coulombS3PaperDenom_apply (C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ) :
    coulombS3PaperDenom C₂₁ C₂₂ C₃₁ C₃₂ x =
      C₃₁ + (C₃₂ / C₂₂) * Real.log |(C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) /
        (x ^ 2 + 2 * x + 2)| := by rfl

/-- Literal Eq. (54) superpotential from `arXiv:1208.1243v1`. -/
def coulombS3W30Paper (C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ) : ℝ :=
  coulombS2W20 C₂₁ C₂₂ x +
    (C₃₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x) /
      coulombS3PaperDenom C₂₁ C₂₂ C₃₁ C₃₂ x

/-- Defining formula for `coulombS3W30Paper`. -/
theorem coulombS3W30Paper_def (C₂₁ C₂₂ C₃₁ C₃₂ : ℝ) :
    coulombS3W30Paper C₂₁ C₂₂ C₃₁ C₃₂ = fun x ↦
      coulombS2W20 C₂₁ C₂₂ x +
        (C₃₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x) /
          coulombS3PaperDenom C₂₁ C₂₂ C₃₁ C₃₂ x := by rfl

/-- Pointwise evaluation of `coulombS3W30Paper`. -/
@[simp, grind =]
theorem coulombS3W30Paper_apply (C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ) :
    coulombS3W30Paper C₂₁ C₂₂ C₃₁ C₃₂ x =
      coulombS2W20 C₂₁ C₂₂ x +
        (C₃₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x) /
          coulombS3PaperDenom C₂₁ C₂₂ C₃₁ C₃₂ x := by rfl

private lemma hasDerivAt_coulombS2Factor_loc (C₂₁ C₂₂ t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ C₂₁ + C₂₂ * (Real.exp y / (y ^ 2 + 2 * y + 2)))
      (C₂₂ * (t ^ 2 * Real.exp t / (t ^ 2 + 2 * t + 2) ^ 2)) t := by
  have hpoly : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 2 * y + 2) (2 * t + 2) t :=
    (((hasDerivAt_pow 2 t).fun_add ((hasDerivAt_id' t).const_mul 2)).add_const 2).congr_deriv
      (by ring)
  have hq := (Real.hasDerivAt_exp t).fun_div hpoly (sq_add_two_mul_add_two_pos t).ne'
  exact ((hq.const_mul C₂₂).const_add C₂₁).congr_deriv (by ring)

private lemma hasDerivAt_coulombS3PaperDenom {C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ} (hC₂₂ : C₂₂ ≠ 0)
    (hD : C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x ≠ 0) :
    HasDerivAt (coulombS3PaperDenom C₂₁ C₂₂ C₃₁ C₃₂)
      (C₃₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x) x := by
  have hpoly : x ^ 2 + 2 * x + 2 ≠ 0 := (sq_add_two_mul_add_two_pos x).ne'
  have hlin : C₂₁ + C₂₂ * (Real.exp x / (x ^ 2 + 2 * x + 2)) ≠ 0 := by
    intro h0
    apply hD
    have hmul := congrArg (· * (x ^ 2 + 2 * x + 2)) h0
    simp only [zero_mul] at hmul
    calc C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x
        = (C₂₁ + C₂₂ * (Real.exp x / (x ^ 2 + 2 * x + 2))) * (x ^ 2 + 2 * x + 2) := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hpoly]
      _ = 0 := hmul
  have hlog := hasDerivAt_log_abs (hasDerivAt_coulombS2Factor_loc C₂₁ C₂₂ x) hlin
  have hd := (hlog.const_mul (C₃₂ / C₂₂)).const_add C₃₁
  have hfun : (fun y ↦ C₃₁ + (C₃₂ / C₂₂) * Real.log |C₂₁ + C₂₂ *
      (Real.exp y / (y ^ 2 + 2 * y + 2))|) = coulombS3PaperDenom C₂₁ C₂₂ C₃₁ C₃₂ := by
    ext y
    have hy : y ^ 2 + 2 * y + 2 ≠ 0 := (sq_add_two_mul_add_two_pos y).ne'
    rw [coulombS3PaperDenom_apply]
    congr 4
    rw [eq_div_iff hy, add_mul, mul_assoc, div_mul_cancel₀ _ hy]
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [coulombS2Denom_apply]
  set P : ℝ := x ^ 2 + 2 * x + 2
  set L : ℝ := C₂₁ * P + C₂₂ * Real.exp x
  have hS2 : C₂₁ * P ^ 2 + C₂₂ * P * Real.exp x = P * L := by dsimp only [L]; ring
  have hfrac : C₂₁ + C₂₂ * (Real.exp x / P) = L / P := by
    rw [eq_div_iff hpoly, add_mul, mul_assoc, div_mul_cancel₀ _ hpoly]
  rw [hS2, hfrac]
  field_simp [hC₂₂, hpoly, hD]

/-- Exact discrepancy formula for the literal Eq. (54) superpotential `coulombS3W30Paper`:
$V_+(\hat{W}_{30}^{\mathrm{paper}})(x) - V_+(x) =
\frac{C_{32}}{C_{22}} \frac{R_2(x)^2}{D_3^{\mathrm{paper}}(x)}$ where
$R_2(x) = C_{22} x^2 e^x / D_2(x)$. -/
theorem plusPotential_coulombS3W30Paper_sub {U : Set ℝ} (hU : IsOpen U) (hU0 : ∀ x ∈ U, x ≠ 0)
    {C₂₁ C₂₂ C₃₁ C₃₂ : ℝ} (hC₂₂ : C₂₂ ≠ 0)
    (hD2 : ∀ x ∈ U, C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x ≠ 0)
    (hD3 : ∀ x ∈ U, coulombS3PaperDenom C₂₁ C₂₂ C₃₁ C₃₂ x ≠ 0) {x : ℝ} (hx : x ∈ U) :
    let R₂ := C₂₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x
    plusPotential (coulombS3W30Paper C₂₁ C₂₂ C₃₁ C₃₂) x - plusPotential (coulombW 1 0) x =
      (C₃₂ / C₂₂) * R₂ ^ 2 / coulombS3PaperDenom C₂₁ C₂₂ C₃₁ C₃₂ x := by
  intro R₂
  have hS2 := isIsospectralOn_coulombS2W20 hU hU0 C₂₁ C₂₂ hD2
  rcases isIsospectralOn_iff.mp hS2.1 with ⟨_, hW2_diff, hW2_iso⟩
  let W₂ := coulombS2W20 C₂₁ C₂₂
  let D₃ := coulombS3PaperDenom C₂₁ C₂₂ C₃₁ C₃₂
  have hW2_d : HasDerivAt W₂ (deriv W₂ x) x :=
    (hW2_diff.differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have hD3_d : HasDerivAt D₃ (C₃₂ / C₂₂ * R₂) x := by
    have hd := hasDerivAt_coulombS3PaperDenom (C₃₁ := C₃₁) (C₃₂ := C₃₂) hC₂₂ (hD2 x hx)
    exact hd.congr_deriv (by dsimp only [R₂]; field_simp [hC₂₂])
  have hD2'_ev : (fun y ↦ C₃₂ * y ^ 2 * Real.exp y / coulombS2Denom C₂₁ C₂₂ y) =ᶠ[𝓝 x]
      fun y ↦ (C₃₂ / C₂₂) * (W₂ y - coulombS1W10Zero y) := by
    filter_upwards [hU.mem_nhds hx] with y _
    simp only [W₂, coulombS2W20_apply, add_sub_cancel_left]
    field_simp [hC₂₂]
  have hS1_diff := (isIsospectralOn_iff.mp (isIsospectralOn_coulombS1W10Zero hU hU0).1).2.1
  have hR2_hasD : HasDerivAt (fun y ↦ W₂ y - coulombS1W10Zero y)
      (deriv W₂ x - deriv coulombS1W10Zero x) x :=
    hW2_d.fun_sub (hS1_diff.differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have hnum_d : HasDerivAt (fun y ↦ C₃₂ * y ^ 2 * Real.exp y / coulombS2Denom C₂₁ C₂₂ y)
      ((C₃₂ / C₂₂) * (deriv W₂ x - deriv coulombS1W10Zero x)) x :=
    (hR2_hasD.const_mul (C₃₂ / C₂₂)).congr_of_eventuallyEq hD2'_ev
  have hW3_d : HasDerivAt (coulombS3W30Paper C₂₁ C₂₂ C₃₁ C₃₂)
      (deriv W₂ x + (((C₃₂ / C₂₂) * (deriv W₂ x - deriv coulombS1W10Zero x)) * D₃ x -
        (C₃₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x) * (C₃₂ / C₂₂ * R₂)) /
        D₃ x ^ 2) x := by
    have hsum := hW2_d.fun_add (hnum_d.fun_div hD3_d (hD3 x hx))
    have heq : (fun y ↦ W₂ y +
        (C₃₂ * y ^ 2 * Real.exp y / coulombS2Denom C₂₁ C₂₂ y) / D₃ y) =
        coulombS3W30Paper C₂₁ C₂₂ C₃₁ C₃₂ := rfl
    rwa [heq] at hsum
  have hplus1 : plusPotential coulombS1W10Zero x = plusPotential (coulombW 1 0) x :=
    (isIsospectralOn_iff.mp (isIsospectralOn_coulombS1W10Zero hU hU0).1).2.2 hx
  have hplus2 : plusPotential W₂ x = plusPotential (coulombW 1 0) x := hW2_iso hx
  have hW2_eq : W₂ x = coulombS1W10Zero x + R₂ := coulombS2W20_apply C₂₁ C₂₂ x
  have hR2_ode : deriv W₂ x - deriv coulombS1W10Zero x =
      -(2 * coulombS1W10Zero x * R₂ + R₂ ^ 2) := by
    have heq : W₂ x ^ 2 + deriv W₂ x = coulombS1W10Zero x ^ 2 + deriv coulombS1W10Zero x := by
      simpa [plusPotential_apply] using hplus2.trans hplus1.symm
    rw [hW2_eq] at heq
    linarith
  have hD3_ne : D₃ x ≠ 0 := hD3 x hx
  rw [plusPotential_apply, hW3_d.deriv, coulombS3W30Paper_apply, ← hplus2, plusPotential_apply]
  change (W₂ x + (C₃₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x) / D₃ x) ^ 2 +
      (deriv W₂ x + (((C₃₂ / C₂₂) * (deriv W₂ x - deriv coulombS1W10Zero x)) * D₃ x -
        (C₃₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x) * (C₃₂ / C₂₂ * R₂)) /
        D₃ x ^ 2) - (W₂ x ^ 2 + deriv W₂ x) = (C₃₂ / C₂₂) * R₂ ^ 2 / D₃ x
  rw [hR2_ode, hW2_eq, show C₃₂ * x ^ 2 * Real.exp x / coulombS2Denom C₂₁ C₂₂ x =
    (C₃₂ / C₂₂) * R₂ by dsimp only [R₂]; field_simp [hC₂₂]]
  field_simp [hC₂₂, hD3_ne]
  ring

/-- Non-vacuous smooth positive counterexample refuting isospectrality of Eq. (54)
`coulombS3W30Paper`: for `C₂₁ = C₂₂ = C₃₁ = C₃₂ = 1` on `U = Ioi 0`, all denominators are
strictly positive on `(0, ∞)`, yet `V_+(Ŵ₃₀^paper)(x) > V_+(W)(x)` for every `x > 0` and
`¬ IsIsospectralOn (Ioi 0) (coulombW 1 0) (coulombS3W30Paper 1 1 1 1)`. -/
theorem coulombS3W30Paper_not_isospectral :
    let U : Set ℝ := Ioi 0
    let W_hat := coulombS3W30Paper 1 1 1 1
    (∀ x ∈ U, 0 < coulombS2Denom 1 1 x) ∧
      (∀ x ∈ U, 0 < coulombS3PaperDenom 1 1 1 1 x) ∧
      DifferentiableOn ℝ W_hat U ∧
      (∀ x ∈ U, plusPotential (coulombW 1 0) x < plusPotential W_hat x) ∧
      ¬ IsIsospectralOn U (coulombW 1 0) W_hat := by
  intro U W_hat
  have hD2_pos : ∀ x ∈ U, 0 < 1 * (x ^ 2 + 2 * x + 2) + 1 * Real.exp x := fun x _ ↦
    add_pos (by simpa using sq_add_two_mul_add_two_pos x) (by simpa using Real.exp_pos x)
  have hS2_pos : ∀ x ∈ U, 0 < coulombS2Denom 1 1 x := fun x _ ↦ by
    rw [coulombS2Denom_apply]
    have hp := sq_add_two_mul_add_two_pos x
    nlinarith [Real.exp_pos x]
  have hD3_pos : ∀ x ∈ U, 0 < coulombS3PaperDenom 1 1 1 1 x := fun x _ ↦ by
    rw [coulombS3PaperDenom_apply]
    have hp := sq_add_two_mul_add_two_pos x
    have hgt1 : 1 < (1 * (x ^ 2 + 2 * x + 2) + 1 * Real.exp x) / (x ^ 2 + 2 * x + 2) := by
      rw [one_mul, one_mul, add_div, div_self hp.ne']
      linarith [div_pos (Real.exp_pos x) hp]
    have hlog_pos : 0 < Real.log |(1 * (x ^ 2 + 2 * x + 2) + 1 * Real.exp x) /
        (x ^ 2 + 2 * x + 2)| := by
      rw [abs_of_pos (lt_trans zero_lt_one hgt1)]
      exact Real.log_pos hgt1
    linarith
  have hW_diff : DifferentiableOn ℝ W_hat U := fun x hx ↦ by
    have hS2 := isIsospectralOn_coulombS2W20 isOpen_Ioi (fun _ (hy : 0 < _) ↦ hy.ne') 1 1
      fun y hy ↦ (hD2_pos y hy).ne'
    have hW2_d := (isIsospectralOn_iff.mp hS2.1).2.1.differentiableAt (isOpen_Ioi.mem_nhds hx)
    have hS2Den_diff : DifferentiableAt ℝ (coulombS2Denom 1 1) x := by
      rw [coulombS2Denom_def]; fun_prop
    have hnum : DifferentiableAt ℝ (fun y ↦ 1 * y ^ 2 * Real.exp y / coulombS2Denom 1 1 y) x :=
      ((by fun_prop : DifferentiableAt ℝ (fun y : ℝ ↦ 1 * y ^ 2 * Real.exp y) x).div
        hS2Den_diff (hS2_pos x hx).ne')
    have hden := (hasDerivAt_coulombS3PaperDenom (C₃₁ := 1) (C₃₂ := 1)
      one_ne_zero (hD2_pos x hx).ne').differentiableAt
    exact (hW2_d.fun_add (hnum.fun_div hden (hD3_pos x hx).ne')).differentiableWithinAt
  have hgt : ∀ x ∈ U, plusPotential (coulombW 1 0) x < plusPotential W_hat x :=
    fun x (hx : 0 < x) ↦ by
    have hsub := plusPotential_coulombS3W30Paper_sub isOpen_Ioi (fun _ (hy : 0 < _) ↦ hy.ne')
      one_ne_zero (fun y hy ↦ (hD2_pos y hy).ne') (fun y hy ↦ (hD3_pos y hy).ne') hx
    have hR2 : 0 < 1 * x ^ 2 * Real.exp x / coulombS2Denom 1 1 x :=
      div_pos (mul_pos (mul_pos one_pos (sq_pos_of_pos hx)) (Real.exp_pos x)) (hS2_pos x hx)
    have hdiff_pos : 0 < (1 / 1 : ℝ) * (1 * x ^ 2 * Real.exp x / coulombS2Denom 1 1 x) ^ 2 /
        coulombS3PaperDenom 1 1 1 1 x :=
      div_pos (mul_pos (by norm_num) (sq_pos_of_pos hR2)) (hD3_pos x hx)
    linarith [hsub]
  refine ⟨hS2_pos, hD3_pos, hW_diff, hgt, fun hIso ↦ ?_⟩
  have h1 : (1 : ℝ) ∈ U := by simp [U]
  exact (hgt 1 h1).ne' ((isIsospectralOn_iff.mp hIso).2.2 h1)

/-- For the literal Eq. (54) expression `coulombS3W30Paper`, setting `C₃₁ = 0` indeed fails to
regenerate `coulombS1W10Zero` or `coulombW 1 0` (verified at `C₂₁ = C₂₂ = C₃₂ = 1`, `x = 1`). -/
theorem coulombS3W30Paper_zero_ne_prev :
    0 < coulombS2Denom 1 1 1 ∧
      0 < coulombS3PaperDenom 1 1 0 1 1 ∧
      coulombS3W30Paper 1 1 0 1 1 ≠ coulombS1W10Zero 1 ∧
      coulombS3W30Paper 1 1 0 1 1 ≠ coulombW 1 0 1 := by
  have hS2 : 0 < coulombS2Denom 1 1 1 := by
    rw [coulombS2Denom_apply]; positivity
  have hgt1 : 1 < (1 * (1 ^ 2 + 2 * 1 + 2) + 1 * Real.exp 1) / (1 ^ 2 + 2 * 1 + 2) := by
    norm_num; linarith [Real.exp_pos 1]
  have hlog : 0 < Real.log |(1 * (1 ^ 2 + 2 * 1 + 2) + 1 * Real.exp 1) / (1 ^ 2 + 2 * 1 + 2)| := by
    rw [abs_of_pos (lt_trans zero_lt_one hgt1)]
    exact Real.log_pos hgt1
  have hD3 : 0 < coulombS3PaperDenom 1 1 0 1 1 := by
    rw [coulombS3PaperDenom_apply]; linarith
  have h_gt_s1 : coulombS1W10Zero 1 < coulombS3W30Paper 1 1 0 1 1 := by
    rw [coulombS3W30Paper_apply, coulombS2W20_apply]
    have h1 : 0 < 1 * (1 : ℝ) ^ 2 * Real.exp 1 / coulombS2Denom 1 1 1 :=
      div_pos (by positivity) hS2
    have h2 : 0 < (1 * (1 : ℝ) ^ 2 * Real.exp 1 / coulombS2Denom 1 1 1) /
        coulombS3PaperDenom 1 1 0 1 1 := div_pos h1 hD3
    linarith
  have h_ne_w : coulombS3W30Paper 1 1 0 1 1 ≠ coulombW 1 0 1 := by
    intro heq
    have hD3_eq : coulombS3PaperDenom 1 1 0 1 1 = Real.log ((5 + Real.exp 1) / 5) := by
      rw [coulombS3PaperDenom_apply, abs_of_pos (lt_trans zero_lt_one hgt1)]
      norm_num
    have hS2_eq : coulombS2Denom 1 1 1 = 5 * (5 + Real.exp 1) := by
      rw [coulombS2Denom_apply]; ring
    rw [coulombS3W30Paper_apply, coulombS2W20_apply, coulombS1W10Zero_apply, coulombW_apply,
      hD3_eq, hS2_eq] at heq
    norm_num at heq
    have hlog_ne : Real.log ((5 + Real.exp 1) / 5) ≠ 0 := by
      have hgt : 1 < (5 + Real.exp 1) / 5 := by linarith [Real.exp_pos 1]
      exact (Real.log_pos hgt).ne'
    have h5e0 : 5 + Real.exp 1 ≠ 0 := by positivity
    have hmul := congrArg (· * (5 * (5 + Real.exp 1) * Real.log ((5 + Real.exp 1) / 5))) heq
    field_simp [hlog_ne, h5e0] at hmul
    have hlog_eq : Real.log ((5 + Real.exp 1) / 5) = Real.exp 1 / 5 := by
      nlinarith [Real.exp_pos 1]
    have hexp_eq : (5 + Real.exp 1) / 5 = Real.exp (Real.exp 1 / 5) := by
      rw [← hlog_eq, Real.exp_log (by positivity)]
    have hlt := Real.add_one_lt_exp (div_ne_zero (Real.exp_ne_zero 1) (by norm_num : (5 : ℝ) ≠ 0))
    linarith
  exact ⟨hS2, hD3, h_gt_s1.ne', h_ne_w⟩

/-! ### Sharp Repaired Third-Iteration Superpotential, Sum-Chain Equivalence, and Regeneration -/

/-- Sharp repaired anchored denominator for the third-iteration Coulomb superpotential using
$P_2^{-2} e^{-2\int W} = (P_2 / P_1)^{-2} e^{-2\int \hat{W}_{10}}$:
$C_{31} + C_{32} \int_{x_0}^x \frac{t^2 e^t}{(C_{21}(t^2 + 2t + 2) + C_{22} e^t)^2}\,dt$. -/
def coulombS3RepairDenom (x₀ C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ) : ℝ :=
  C₃₁ + C₃₂ * antideriv x₀
    (fun t ↦ t ^ 2 * Real.exp t / (C₂₁ * (t ^ 2 + 2 * t + 2) + C₂₂ * Real.exp t) ^ 2) x

/-- Defining formula for `coulombS3RepairDenom`. -/
theorem coulombS3RepairDenom_def (x₀ C₂₁ C₂₂ C₃₁ C₃₂ : ℝ) :
    coulombS3RepairDenom x₀ C₂₁ C₂₂ C₃₁ C₃₂ = fun x ↦
      C₃₁ + C₃₂ * antideriv x₀
        (fun t ↦ t ^ 2 * Real.exp t / (C₂₁ * (t ^ 2 + 2 * t + 2) + C₂₂ * Real.exp t) ^ 2) x :=
  by rfl

/-- Pointwise evaluation of `coulombS3RepairDenom`. -/
@[simp, grind =]
theorem coulombS3RepairDenom_apply (x₀ C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ) :
    coulombS3RepairDenom x₀ C₂₁ C₂₂ C₃₁ C₃₂ x =
      C₃₁ + C₃₂ * antideriv x₀
        (fun t ↦ t ^ 2 * Real.exp t / (C₂₁ * (t ^ 2 + 2 * t + 2) + C₂₂ * Real.exp t) ^ 2) x :=
  by rfl

/-- Sharp repaired third-iteration Coulomb superpotential in anchored integral form. -/
def coulombS3W30Repair (x₀ C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ) : ℝ :=
  coulombS2W20 C₂₁ C₂₂ x +
    (C₃₂ * x ^ 2 * Real.exp x / (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) ^ 2) /
      coulombS3RepairDenom x₀ C₂₁ C₂₂ C₃₁ C₃₂ x

/-- Defining formula for `coulombS3W30Repair`. -/
theorem coulombS3W30Repair_def (x₀ C₂₁ C₂₂ C₃₁ C₃₂ : ℝ) :
    coulombS3W30Repair x₀ C₂₁ C₂₂ C₃₁ C₃₂ = fun x ↦
      coulombS2W20 C₂₁ C₂₂ x +
        (C₃₂ * x ^ 2 * Real.exp x / (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) ^ 2) /
          coulombS3RepairDenom x₀ C₂₁ C₂₂ C₃₁ C₃₂ x := by rfl

/-- Pointwise evaluation of `coulombS3W30Repair`. -/
@[simp, grind =]
theorem coulombS3W30Repair_apply (x₀ C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ) :
    coulombS3W30Repair x₀ C₂₁ C₂₂ C₃₁ C₃₂ x =
      coulombS2W20 C₂₁ C₂₂ x +
        (C₃₂ * x ^ 2 * Real.exp x / (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) ^ 2) /
          coulombS3RepairDenom x₀ C₂₁ C₂₂ C₃₁ C₃₂ x := by rfl

/-- Closed-form elementary denominator for the repaired third-iteration Coulomb superpotential (with
lower integration limit absorbed into `C₃₁`):
$C_{31} - \frac{C_{32} (x^2 + 2x + 2)}{C_{22} (C_{21}(x^2 + 2x + 2) + C_{22} e^x)}$. -/
def coulombS3ClosedDenom (C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ) : ℝ :=
  C₃₁ - C₃₂ * (x ^ 2 + 2 * x + 2) / (C₂₂ * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x))

/-- Defining formula for `coulombS3ClosedDenom`. -/
theorem coulombS3ClosedDenom_def (C₂₁ C₂₂ C₃₁ C₃₂ : ℝ) :
    coulombS3ClosedDenom C₂₁ C₂₂ C₃₁ C₃₂ = fun x ↦
      C₃₁ - C₃₂ * (x ^ 2 + 2 * x + 2) / (C₂₂ * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x)) :=
  by rfl

/-- Pointwise evaluation of `coulombS3ClosedDenom`. -/
@[simp, grind =]
theorem coulombS3ClosedDenom_apply (C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ) :
    coulombS3ClosedDenom C₂₁ C₂₂ C₃₁ C₃₂ x =
      C₃₁ - C₃₂ * (x ^ 2 + 2 * x + 2) / (C₂₂ * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x)) :=
  by rfl

/-- Closed-form elementary repaired third-iteration Coulomb superpotential. -/
def coulombS3W30Closed (C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ) : ℝ :=
  coulombS2W20 C₂₁ C₂₂ x +
    (C₃₂ * x ^ 2 * Real.exp x / (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) ^ 2) /
      coulombS3ClosedDenom C₂₁ C₂₂ C₃₁ C₃₂ x

/-- Defining formula for `coulombS3W30Closed`. -/
theorem coulombS3W30Closed_def (C₂₁ C₂₂ C₃₁ C₃₂ : ℝ) :
    coulombS3W30Closed C₂₁ C₂₂ C₃₁ C₃₂ = fun x ↦
      coulombS2W20 C₂₁ C₂₂ x +
        (C₃₂ * x ^ 2 * Real.exp x / (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) ^ 2) /
          coulombS3ClosedDenom C₂₁ C₂₂ C₃₁ C₃₂ x := by rfl

/-- Pointwise evaluation of `coulombS3W30Closed`. -/
@[simp, grind =]
theorem coulombS3W30Closed_apply (C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ) :
    coulombS3W30Closed C₂₁ C₂₂ C₃₁ C₃₂ x =
      coulombS2W20 C₂₁ C₂₂ x +
        (C₃₂ * x ^ 2 * Real.exp x / (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) ^ 2) /
          coulombS3ClosedDenom C₂₁ C₂₂ C₃₁ C₃₂ x := by rfl

private lemma hasDerivAt_coulombS3_primitive {C₂₁ C₂₂ t : ℝ} (hC₂₂ : C₂₂ ≠ 0)
    (hD : C₂₁ * (t ^ 2 + 2 * t + 2) + C₂₂ * Real.exp t ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ -(y ^ 2 + 2 * y + 2) /
        (C₂₂ * (C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y)))
      (t ^ 2 * Real.exp t / (C₂₁ * (t ^ 2 + 2 * t + 2) + C₂₂ * Real.exp t) ^ 2) t := by
  have hnum : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 + 2 * y + 2)) (-(2 * t + 2)) t :=
    (((hasDerivAt_pow 2 t).fun_add ((hasDerivAt_id' t).const_mul 2)).add_const 2).fun_neg
      |>.congr_deriv (by ring)
  have hden : HasDerivAt (fun y : ℝ ↦ C₂₂ * (C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y))
      (C₂₂ * (C₂₁ * (2 * t + 2) + C₂₂ * Real.exp t)) t := by
    have h1 := ((hasDerivAt_pow 2 t).fun_add ((hasDerivAt_id' t).const_mul 2)).add_const 2
    have h2 := ((h1.const_mul C₂₁).fun_add ((Real.hasDerivAt_exp t).const_mul C₂₂)).const_mul C₂₂
    exact h2.congr_deriv (by ring)
  exact (hnum.fun_div hden (mul_ne_zero hC₂₂ hD)).congr_deriv (by field_simp [hC₂₂, hD]; ring)

/-- Exact identification between the anchored repaired third-iteration superpotential
`coulombS3W30Repair` and the closed-form elementary expression `coulombS3W30Closed` on any
convex set `U` where `C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * exp x ≠ 0`. -/
theorem coulombS3W30Repair_eq_closed {U : Set ℝ} (hUc : Convex ℝ U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U)
    (hx : x ∈ U) {C₂₁ C₂₂ : ℝ} (hC₂₂ : C₂₂ ≠ 0)
    (hD2 : ∀ y ∈ U, C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y ≠ 0) (C₃₁ C₃₂ : ℝ) :
    let C₃₁' := C₃₁ + C₃₂ * (x₀ ^ 2 + 2 * x₀ + 2) /
      (C₂₂ * (C₂₁ * (x₀ ^ 2 + 2 * x₀ + 2) + C₂₂ * Real.exp x₀))
    coulombS3RepairDenom x₀ C₂₁ C₂₂ C₃₁ C₃₂ x = coulombS3ClosedDenom C₂₁ C₂₂ C₃₁' C₃₂ x ∧
      coulombS3W30Repair x₀ C₂₁ C₂₂ C₃₁ C₃₂ x = coulombS3W30Closed C₂₁ C₂₂ C₃₁' C₃₂ x := by
  intro C₃₁'
  have hsub := hUc.ordConnected.uIcc_subset hx₀ hx
  have hcont : ContinuousOn
      (fun t ↦ t ^ 2 * Real.exp t / (C₂₁ * (t ^ 2 + 2 * t + 2) + C₂₂ * Real.exp t) ^ 2)
      (uIcc x₀ x) :=
    ((continuousOn_pow 2).mul Real.continuous_exp.continuousOn).div
      ((by fun_prop : Continuous (fun t ↦ (C₂₁ * (t ^ 2 + 2 * t + 2) +
        C₂₂ * Real.exp t) ^ 2)).continuousOn)
      fun t ht ↦ pow_ne_zero 2 (hD2 t (hsub ht))
  have hint : antideriv x₀
      (fun t ↦ t ^ 2 * Real.exp t / (C₂₁ * (t ^ 2 + 2 * t + 2) + C₂₂ * Real.exp t) ^ 2) x =
      -(x ^ 2 + 2 * x + 2) / (C₂₂ * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x)) -
        -(x₀ ^ 2 + 2 * x₀ + 2) / (C₂₂ * (C₂₁ * (x₀ ^ 2 + 2 * x₀ + 2) + C₂₂ * Real.exp x₀)) := by
    rw [antideriv_apply]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hasDerivAt_coulombS3_primitive hC₂₂ (hD2 t (hsub ht))) hcont.intervalIntegrable
  have hden : coulombS3RepairDenom x₀ C₂₁ C₂₂ C₃₁ C₃₂ x =
      coulombS3ClosedDenom C₂₁ C₂₂ C₃₁' C₃₂ x := by
    rw [coulombS3RepairDenom_apply, hint, coulombS3ClosedDenom_apply]
    dsimp only [C₃₁']
    ring
  refine ⟨hden, ?_⟩
  rw [coulombS3W30Repair_apply, coulombS3W30Closed_apply, hden]

/-- Canonical `sumChainW` parameter sequence generating `coulombS3W30Closed` at `m = 3` (obtained by
updating `coulombS2ChainConsts` at index `3`). -/
def coulombS3ChainConsts (x₀ C₂₁ C₂₂ C₃₁ C₃₂ : ℝ) : ℕ → ℝ × ℝ :=
  Function.update (coulombS2ChainConsts x₀ C₂₁ C₂₂) 3
    (C₃₁ - C₃₂ * (x₀ ^ 2 + 2 * x₀ + 2) /
        (C₂₂ * (C₂₁ * (x₀ ^ 2 + 2 * x₀ + 2) + C₂₂ * Real.exp x₀)),
      C₃₂ * (Real.exp (-x₀) * x₀ ^ 2))

/-- Defining formula for `coulombS3ChainConsts`. -/
theorem coulombS3ChainConsts_def (x₀ C₂₁ C₂₂ C₃₁ C₃₂ : ℝ) :
    coulombS3ChainConsts x₀ C₂₁ C₂₂ C₃₁ C₃₂ =
      Function.update (coulombS2ChainConsts x₀ C₂₁ C₂₂) 3
        (C₃₁ - C₃₂ * (x₀ ^ 2 + 2 * x₀ + 2) /
            (C₂₂ * (C₂₁ * (x₀ ^ 2 + 2 * x₀ + 2) + C₂₂ * Real.exp x₀)),
          C₃₂ * (Real.exp (-x₀) * x₀ ^ 2)) := by rfl

private lemma polyChain_sState_update3_le2 {x₀ C₂₁ C₂₂ C₃₁ C₃₂ : ℝ} (x : ℝ) :
    ∀ k ≤ 2, polyChain (coulombW 1 0) x₀ (coulombS3ChainConsts x₀ C₂₁ C₂₂ C₃₁ C₃₂) k x =
      polyChain (coulombW 1 0) x₀ (coulombS2ChainConsts x₀ C₂₁ C₂₂) k x := by
  intro k hk
  induction k generalizing x with
  | zero => simp [polyChain_zero]
  | succ m ih =>
    rw [polyChain_succ, polyChain_succ, ih x (by omega), polyChainFactor_apply,
      polyChainFactor_apply]
    have hne : m + 1 ≠ 3 := by omega
    have hC : coulombS3ChainConsts x₀ C₂₁ C₂₂ C₃₁ C₃₂ (m + 1) =
        coulombS2ChainConsts x₀ C₂₁ C₂₂ (m + 1) := Function.update_of_ne hne _ _
    rw [hC, Nat.add_sub_cancel]
    have hfun : (fun u ↦ (polyChain (coulombW 1 0) x₀
          (coulombS3ChainConsts x₀ C₂₁ C₂₂ C₃₁ C₃₂) m u)⁻¹ ^ 2 *
          Real.exp (-2 * antideriv x₀ (coulombW 1 0) u)) =
        (fun u ↦ (polyChain (coulombW 1 0) x₀ (coulombS2ChainConsts x₀ C₂₁ C₂₂) m u)⁻¹ ^ 2 *
          Real.exp (-2 * antideriv x₀ (coulombW 1 0) u)) := by
      ext u
      rw [ih u (by omega)]
    rw [hfun]

/-- Direct derivation of `coulombS3W30Closed` from `sumChainW (coulombW 1 0) x₀ C 3` on any open
convex `U ⊆ Ioi 0` containing `x₀` where the level-2 and level-3 denominators are nonvanishing. -/
theorem coulombS3W30Closed_eq_sumChainW {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hU_pos : U ⊆ Ioi 0) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {C₂₁ C₂₂ : ℝ} (hC₂₂ : C₂₂ ≠ 0) (C₃₁ C₃₂ : ℝ)
    (hD2 : ∀ y ∈ U, C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y ≠ 0)
    (hD3 : ∀ y ∈ U, coulombS3ClosedDenom C₂₁ C₂₂ C₃₁ C₃₂ y ≠ 0) :
    let C := coulombS3ChainConsts x₀ C₂₁ C₂₂ C₃₁ C₃₂
    polyChainFactor (coulombW 1 0) x₀ C 3 x = coulombS3ClosedDenom C₂₁ C₂₂ C₃₁ C₃₂ x ∧
      coulombS3W30Closed C₂₁ C₂₂ C₃₁ C₃₂ x = sumChainW (coulombW 1 0) x₀ C 3 x := by
  intro C
  have hx₀_pos : 0 < x₀ := hU_pos hx₀
  have hF3 : ∀ y ∈ U, polyChainFactor (coulombW 1 0) x₀ C 3 y =
      coulombS3ClosedDenom C₂₁ C₂₂ C₃₁ C₃₂ y := fun y hy ↦ by
    have hsuby := hUc.ordConnected.uIcc_subset hx₀ hy
    have hcont : ContinuousOn
        (fun t ↦ t ^ 2 * Real.exp t / (C₂₁ * (t ^ 2 + 2 * t + 2) + C₂₂ * Real.exp t) ^ 2)
        (uIcc x₀ y) :=
      ((continuousOn_pow 2).mul Real.continuous_exp.continuousOn).div
        ((by fun_prop : Continuous (fun t ↦ (C₂₁ * (t ^ 2 + 2 * t + 2) +
          C₂₂ * Real.exp t) ^ 2)).continuousOn)
        fun t ht ↦ pow_ne_zero 2 (hD2 t (hsuby ht))
    have hker : EqOn (fun u ↦ (polyChain (coulombW 1 0) x₀ C 2 u)⁻¹ ^ 2 *
        Real.exp (-2 * antideriv x₀ (coulombW 1 0) u))
        (fun u ↦ (Real.exp x₀ / x₀ ^ 2) *
          (u ^ 2 * Real.exp u / (C₂₁ * (u ^ 2 + 2 * u + 2) + C₂₂ * Real.exp u) ^ 2))
        (uIcc x₀ y) := fun u hu ↦ by
      dsimp only
      have huU := hsuby hu
      have hu_pos : 0 < u := hU_pos huU
      have hP2u := (coulombS2W20_eq_sumChainW hx₀_pos hu_pos C₂₁ C₂₂ (hD2 u huU)).2.1
      rw [polyChain_sState_update3_le2 u 2 le_rfl, hP2u,
        exp_neg_two_antideriv_coulombW_sState hx₀_pos hu_pos]
      have hexp2 : (Real.exp (-u))⁻¹ ^ 2 * Real.exp (-u) = Real.exp u := by
        rw [Real.exp_neg, inv_inv, sq, mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero u), mul_one]
      set Lu : ℝ := C₂₁ * (u ^ 2 + 2 * u + 2) + C₂₂ * Real.exp u
      calc (Real.exp (-u) * Lu)⁻¹ ^ 2 *
            (Real.exp x₀ / x₀ ^ 2 * (u ^ 2 * Real.exp (-u)))
          = (Real.exp x₀ / x₀ ^ 2) * (u ^ 2 * ((Real.exp (-u))⁻¹ ^ 2 * Real.exp (-u)) /
              Lu ^ 2) := by
            rw [mul_inv, mul_pow, inv_pow Lu]; ring
        _ = (Real.exp x₀ / x₀ ^ 2) * (u ^ 2 * Real.exp u / Lu ^ 2) := by rw [hexp2]
    rw [polyChainFactor_apply, show (3 : ℕ) - 1 = 2 by rfl, antideriv_apply,
      intervalIntegral.integral_congr hker, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_coulombS3_primitive hC₂₂ (hD2 t (hsuby ht)))
        hcont.intervalIntegrable]
    have hC3 : C 3 = (C₃₁ - C₃₂ * (x₀ ^ 2 + 2 * x₀ + 2) /
        (C₂₂ * (C₂₁ * (x₀ ^ 2 + 2 * x₀ + 2) + C₂₂ * Real.exp x₀)),
      C₃₂ * (Real.exp (-x₀) * x₀ ^ 2)) := by
      simp [C, coulombS3ChainConsts]
    rw [hC3, coulombS3ClosedDenom_apply, Real.exp_neg]
    field_simp [Real.exp_ne_zero x₀, hx₀_pos.ne', hC₂₂, hD2 y hy, hD2 x₀ hx₀]
    ring
  have hPF_ne : ∀ j ∈ Finset.Icc 1 3, ∀ y ∈ U, polyChainFactor (coulombW 1 0) x₀ C j y ≠ 0 :=
    fun j hj y hy ↦ by
      have hy_pos : 0 < y := hU_pos hy
      have hP1 := (coulombS2W20_eq_sumChainW hx₀_pos hy_pos C₂₁ C₂₂ (hD2 y hy)).1
      have hP2 := (coulombS2W20_eq_sumChainW hx₀_pos hy_pos C₂₁ C₂₂ (hD2 y hy)).2.1
      have hP1_ne : (y ^ 2 + 2 * y + 2) * Real.exp (-y) ≠ 0 :=
        mul_ne_zero (sq_add_two_mul_add_two_pos y).ne' (Real.exp_ne_zero _)
      have hP2_ne : Real.exp (-y) * (C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y) ≠ 0 :=
        mul_ne_zero (Real.exp_ne_zero _) (hD2 y hy)
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj3⟩
      interval_cases j
      · have h1 := polyChain_sState_update3_le2 (x₀ := x₀) (C₂₁ := C₂₁) (C₂₂ := C₂₂)
          (C₃₁ := C₃₁) (C₃₂ := C₃₂) y 1 (by norm_num)
        have hF1 : polyChainFactor (coulombW 1 0) x₀ C 1 y =
            polyChain (coulombW 1 0) x₀ C 1 y := by
          rw [polyChain_succ, polyChain_zero, one_mul]
        rw [hF1]
        change polyChain (coulombW 1 0) x₀ (coulombS3ChainConsts x₀ C₂₁ C₂₂ C₃₁ C₃₂) 1 y ≠ 0
        rw [h1, hP1]
        exact hP1_ne
      · have h2 : polyChain (coulombW 1 0) x₀ C 2 y =
            polyChain (coulombW 1 0) x₀ (coulombS2ChainConsts x₀ C₂₁ C₂₂) 2 y :=
          polyChain_sState_update3_le2 y 2 (by norm_num)
        rw [← hP2, ← h2, polyChain_succ] at hP2_ne
        exact right_ne_zero_of_mul hP2_ne
      · rw [hF3 y hy]
        exact hD3 y hy
  refine ⟨hF3 x hx, ?_⟩
  have hW_cont : ContinuousOn (coulombW 1 0) U :=
    (differentiableOn_coulombW 1 0 fun y hy ↦ ne_of_gt (hU_pos hy)).continuousOn
  have hstep := sumChainW_step hU hUc hW_cont hx₀ hx hPF_ne
  have hS2_eq : sumChainW (coulombW 1 0) x₀ C 2 x = coulombS2W20 C₂₁ C₂₂ x := by
    have hfun : polyChain (coulombW 1 0) x₀ C 2 =
        polyChain (coulombW 1 0) x₀ (coulombS2ChainConsts x₀ C₂₁ C₂₂) 2 := by
      ext u; exact polyChain_sState_update3_le2 u 2 le_rfl
    rw [sumChainW_apply, hfun, ← sumChainW_apply]
    exact (coulombS2W20_eq_sumChainW hx₀_pos (hU_pos hx) C₂₁ C₂₂ (hD2 x hx)).2.2.symm
  have hF3_d : HasDerivAt (polyChainFactor (coulombW 1 0) x₀ C 3)
      (C₃₂ * x ^ 2 * Real.exp x / (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) ^ 2) x := by
    have hd_cl : HasDerivAt (coulombS3ClosedDenom C₂₁ C₂₂ C₃₁ C₃₂)
        (C₃₂ * x ^ 2 * Real.exp x / (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) ^ 2) x := by
      have hp := (hasDerivAt_coulombS3_primitive hC₂₂ (hD2 x hx)).const_mul C₃₂
      have hC := hp.const_add C₃₁
      have heq : (fun y : ℝ ↦ C₃₁ + C₃₂ * (-(y ^ 2 + 2 * y + 2) /
          (C₂₂ * (C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y)))) =
          coulombS3ClosedDenom C₂₁ C₂₂ C₃₁ C₃₂ := by
        ext y; rw [coulombS3ClosedDenom_apply]; ring
      rw [heq] at hC
      exact hC.congr_deriv (by ring)
    exact hd_cl.congr_of_eventuallyEq (eventuallyEq_of_mem (hU.mem_nhds hx) hF3)
  rw [hstep, hS2_eq, coulombS3W30Closed_apply, logDeriv_apply, hF3_d.deriv, hF3 x hx]

/-- Isospectrality of the anchored repaired third-iteration Coulomb superpotential
`coulombS3W30Repair` on any open convex set `U ⊆ {x | x ≠ 0}` containing `x₀` where the level-2
and level-3 denominators are nonvanishing. -/
theorem isIsospectralOn_coulombS3W30Repair {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hU0 : ∀ x ∈ U, x ≠ 0) {x₀ : ℝ} (hx₀ : x₀ ∈ U) (C₂₁ C₂₂ C₃₁ C₃₂ : ℝ)
    (hD2 : ∀ x ∈ U, C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x ≠ 0)
    (hD3 : ∀ x ∈ U, coulombS3RepairDenom x₀ C₂₁ C₂₂ C₃₁ C₃₂ x ≠ 0) :
    IsIsospectralOn U (coulombW 1 0) (coulombS3W30Repair x₀ C₂₁ C₂₂ C₃₁ C₃₂) := by
  have hS2 := (isIsospectralOn_coulombS2W20 hU hU0 C₂₁ C₂₂ hD2).1
  rcases isIsospectralOn_iff.mp hS2 with ⟨hW, hW2_diff, hW2_iso⟩
  let W₂ := coulombS2W20 C₂₁ C₂₂
  let D₃ := coulombS3RepairDenom x₀ C₂₁ C₂₂ C₃₁ C₃₂
  have hker : ContinuousOn
      (fun t ↦ t ^ 2 * Real.exp t / (C₂₁ * (t ^ 2 + 2 * t + 2) + C₂₂ * Real.exp t) ^ 2) U :=
    ((continuousOn_pow 2).mul Real.continuous_exp.continuousOn).div
      ((by fun_prop : Continuous (fun t ↦ (C₂₁ * (t ^ 2 + 2 * t + 2) +
        C₂₂ * Real.exp t) ^ 2)).continuousOn)
      fun t ht ↦ pow_ne_zero 2 (hD2 t ht)
  have hD3_d : ∀ x ∈ U, HasDerivAt D₃
      (C₃₂ * x ^ 2 * Real.exp x / (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) ^ 2) x :=
    fun x hx ↦ (((hasDerivAt_antideriv hU hUc hker hx₀ hx).const_mul C₃₂).const_add
      C₃₁).congr_deriv (by ring)
  have hW3_diff : DifferentiableOn ℝ (coulombS3W30Repair x₀ C₂₁ C₂₂ C₃₁ C₃₂) U := fun x hx ↦ by
    have h1 := (hW2_diff.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have hnum : DifferentiableAt ℝ (fun y ↦
        C₃₂ * y ^ 2 * Real.exp y / (C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y) ^ 2) x :=
      ((by fun_prop : DifferentiableAt ℝ (fun y : ℝ ↦ C₃₂ * y ^ 2 * Real.exp y) x).div
        (by fun_prop : DifferentiableAt ℝ
          (fun y : ℝ ↦ (C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y) ^ 2) x)
        (pow_ne_zero 2 (hD2 x hx)))
    exact (h1.differentiableAt.fun_add
      (hnum.fun_div (hD3_d x hx).differentiableAt (hD3 x hx))).differentiableWithinAt
  refine isIsospectralOn_iff.mpr ⟨hW, hW3_diff, fun x hx ↦ ?_⟩
  have hW2_x : HasDerivAt W₂ (deriv W₂ x) x :=
    (hW2_diff.differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have hD2x := hD2 x hx
  have hD3x := hD3 x hx
  have hpoly := (sq_add_two_mul_add_two_pos x).ne'
  have hx0 := hU0 x hx
  set P : ℝ := x ^ 2 + 2 * x + 2
  set L : ℝ := C₂₁ * P + C₂₂ * Real.exp x
  have hg₃_d : HasDerivAt (fun y ↦ C₃₂ * y ^ 2 * Real.exp y /
      (C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y) ^ 2)
      (C₃₂ * Real.exp x * ((2 * x - x ^ 2) * L + 2 * C₂₁ * x ^ 4) / L ^ 3) x := by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 2 * y + 2) (2 * x + 2) x :=
      (((hasDerivAt_pow 2 x).fun_add ((hasDerivAt_id' x).const_mul 2)).add_const 2).congr_deriv
        (by ring)
    have hL : HasDerivAt (fun y ↦ C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y)
        (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x) x :=
      (hp.const_mul C₂₁).fun_add ((Real.hasDerivAt_exp x).const_mul C₂₂)
    have hL2 : HasDerivAt (fun y ↦ (C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y) ^ 2)
        (2 * L * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x)) x :=
      (hL.pow 2).congr_deriv (by dsimp only [L, P]; ring)
    have htop : HasDerivAt (fun y : ℝ ↦ C₃₂ * y ^ 2 * Real.exp y)
        (C₃₂ * (2 * x + x ^ 2) * Real.exp x) x :=
      (((hasDerivAt_pow 2 x).const_mul C₃₂).fun_mul (Real.hasDerivAt_exp x)).congr_deriv
        (by ring)
    refine (htop.fun_div hL2 (pow_ne_zero 2 hD2x)).congr_deriv ?_
    change (C₃₂ * (2 * x + x ^ 2) * Real.exp x * L ^ 2 -
        C₃₂ * x ^ 2 * Real.exp x * (2 * L * (C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x))) /
        (L ^ 2) ^ 2 =
      C₃₂ * Real.exp x * ((2 * x - x ^ 2) * L + 2 * C₂₁ * x ^ 4) / L ^ 3
    have hLp : C₂₁ * (2 * x + 2) + C₂₂ * Real.exp x = L - C₂₁ * x ^ 2 := by
      dsimp only [L, P]; ring
    rw [hLp]
    field_simp [hD2x]
    ring
  have hW3_d := hW2_x.fun_add (hg₃_d.fun_div (hD3_d x hx) hD3x)
  have hW3_eq : (fun y ↦ W₂ y + (C₃₂ * y ^ 2 * Real.exp y /
      (C₂₁ * (y ^ 2 + 2 * y + 2) + C₂₂ * Real.exp y) ^ 2) / D₃ y) =
      coulombS3W30Repair x₀ C₂₁ C₂₂ C₃₁ C₃₂ := rfl
  rw [hW3_eq] at hW3_d
  have hW2_simp : W₂ x = 1 / 2 - 1 / x - C₂₁ * x ^ 2 / L := by
    dsimp only [W₂]
    rw [coulombS2W20_apply, coulombS1W10Zero_apply, coulombS2Denom_apply]
    change 1 / 2 - 1 / x - x ^ 2 / P +
        C₂₂ * x ^ 2 * Real.exp x / (C₂₁ * P ^ 2 + C₂₂ * P * Real.exp x) =
      1 / 2 - 1 / x - C₂₁ * x ^ 2 / L
    have hS2 : C₂₁ * P ^ 2 + C₂₂ * P * Real.exp x = P * L := by dsimp only [L]; ring
    have hL_eq : C₂₂ * Real.exp x = L - C₂₁ * P := by dsimp only [L]; ring
    rw [show C₂₂ * x ^ 2 * Real.exp x = x ^ 2 * (C₂₂ * Real.exp x) by ring, hS2, hL_eq]
    field_simp [hpoly, hD2x]
    ring
  set g₃x : ℝ := C₃₂ * x ^ 2 * Real.exp x / L ^ 2
  set dg₃x : ℝ := C₃₂ * Real.exp x * ((2 * x - x ^ 2) * L + 2 * C₂₁ * x ^ 4) / L ^ 3
  have hid : 2 * W₂ x * g₃x + dg₃x = 0 := by
    rw [hW2_simp]
    dsimp only [g₃x, dg₃x]
    field_simp [hx0, hD2x]
    ring
  rw [plusPotential_apply, hW3_d.deriv, coulombS3W30Repair_apply, ← hW2_iso hx,
    plusPotential_apply]
  change (W₂ x + g₃x / D₃ x) ^ 2 + (deriv W₂ x + (dg₃x * D₃ x - g₃x * g₃x) / D₃ x ^ 2) =
    W₂ x ^ 2 + deriv W₂ x
  have hdiff : (W₂ x + g₃x / D₃ x) ^ 2 + (deriv W₂ x + (dg₃x * D₃ x - g₃x * g₃x) / D₃ x ^ 2) =
      (W₂ x ^ 2 + deriv W₂ x) + (2 * W₂ x * g₃x + dg₃x) / D₃ x := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hD3x)
    have h1 : (g₃x / D₃ x) ^ 2 * D₃ x ^ 2 = g₃x ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hD3x)]
    have h2 : (2 * W₂ x * (g₃x / D₃ x)) * D₃ x ^ 2 = 2 * W₂ x * g₃x * D₃ x := by
      rw [sq, mul_assoc (2 * W₂ x), ← mul_assoc (g₃x / D₃ x), div_mul_cancel₀ _ hD3x]; ring
    have h3 : ((dg₃x * D₃ x - g₃x * g₃x) / D₃ x ^ 2) * D₃ x ^ 2 = dg₃x * D₃ x - g₃x * g₃x :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hD3x)
    have h4 : ((2 * W₂ x * g₃x + dg₃x) / D₃ x) * D₃ x ^ 2 = (2 * W₂ x * g₃x + dg₃x) * D₃ x := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ hD3x]
    linear_combination h1 + h2 + h3 - h4
  rw [hdiff, hid, zero_div, add_zero]

/-- Isospectrality of the closed-form repaired third-iteration Coulomb superpotential
`coulombS3W30Closed` on any open `U ⊆ {x | x ≠ 0}` (not necessarily convex) where `C₂₂ ≠ 0` and
the denominators are nonvanishing. -/
theorem isIsospectralOn_coulombS3W30Closed {U : Set ℝ} (hU : IsOpen U) (hU0 : ∀ x ∈ U, x ≠ 0)
    {C₂₁ C₂₂ : ℝ} (hC₂₂ : C₂₂ ≠ 0) (C₃₁ C₃₂ : ℝ)
    (hD2 : ∀ x ∈ U, C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x ≠ 0)
    (hD3 : ∀ x ∈ U, coulombS3ClosedDenom C₂₁ C₂₂ C₃₁ C₃₂ x ≠ 0) :
    IsIsospectralOn U (coulombW 1 0) (coulombS3W30Closed C₂₁ C₂₂ C₃₁ C₃₂) := by
  have hS2 := (isIsospectralOn_coulombS2W20 hU hU0 C₂₁ C₂₂ hD2).1
  rcases isIsospectralOn_iff.mp hS2 with ⟨hW, _, _⟩
  have hloc : ∀ x ∈ U, ∃ a b : ℝ, x ∈ Ioo a b ∧ Ioo a b ⊆ U ∧
      IsIsospectralOn (Ioo a b) (coulombW 1 0) (coulombS3W30Closed C₂₁ C₂₂ C₃₁ C₃₂) := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨x - ε / 2, x + ε / 2, ⟨by linarith, by linarith⟩, fun y hy ↦
      hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [hy.1, hy.2])), ?_⟩
    have hmem : x ∈ Ioo (x - ε / 2) (x + ε / 2) := ⟨by linarith, by linarith⟩
    have hsub : Ioo (x - ε / 2) (x + ε / 2) ⊆ U := fun y hy ↦
      hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [hy.1, hy.2]))
    let C₃₁' := C₃₁ - C₃₂ * (x ^ 2 + 2 * x + 2) /
      (C₂₂ * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x))
    have hC_simp : C₃₁' + C₃₂ * (x ^ 2 + 2 * x + 2) /
        (C₂₂ * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x)) = C₃₁ := by
      dsimp only [C₃₁']; ring
    have hD3_rep : ∀ y ∈ Ioo (x - ε / 2) (x + ε / 2),
        coulombS3RepairDenom x C₂₁ C₂₂ C₃₁' C₃₂ y ≠ 0 := fun y hy ↦ by
      have heq := (coulombS3W30Repair_eq_closed (convex_Ioo _ _) hmem hy hC₂₂
        (fun z hz ↦ hD2 z (hsub hz)) C₃₁' C₃₂).1
      rw [hC_simp] at heq
      exact heq ▸ hD3 y (hsub hy)
    have hIso_loc := isIsospectralOn_coulombS3W30Repair isOpen_Ioo (convex_Ioo _ _)
      (fun z hz ↦ hU0 z (hsub hz)) hmem C₂₁ C₂₂ C₃₁' C₃₂ (fun z hz ↦ hD2 z (hsub hz)) hD3_rep
    have hEq_loc : EqOn (coulombS3W30Repair x C₂₁ C₂₂ C₃₁' C₃₂)
        (coulombS3W30Closed C₂₁ C₂₂ C₃₁ C₃₂) (Ioo (x - ε / 2) (x + ε / 2)) := fun y hy ↦ by
      have heq := (coulombS3W30Repair_eq_closed (convex_Ioo _ _) hmem hy hC₂₂
        (fun z hz ↦ hD2 z (hsub hz)) C₃₁' C₃₂).2
      rwa [hC_simp] at heq
    rcases isIsospectralOn_iff.mp hIso_loc with ⟨hWl, hRl, hPl⟩
    exact isIsospectralOn_iff.mpr ⟨hWl, hRl.congr hEq_loc.symm, fun y hy ↦ by
      rw [← plusPotential_congr_open isOpen_Ioo hEq_loc hy, hPl hy]⟩
  have hW3_diff : DifferentiableOn ℝ (coulombS3W30Closed C₂₁ C₂₂ C₃₁ C₃₂) U := fun x hx ↦ by
    obtain ⟨a, b, hmem, _, hIso_loc⟩ := hloc x hx
    exact ((isIsospectralOn_iff.mp hIso_loc).2.1.differentiableAt
      (isOpen_Ioo.mem_nhds hmem)).differentiableWithinAt
  refine isIsospectralOn_iff.mpr ⟨hW, hW3_diff, fun x hx ↦ ?_⟩
  obtain ⟨a, b, hmem, _, hIso_loc⟩ := hloc x hx
  exact (isIsospectralOn_iff.mp hIso_loc).2.2 hmem

/-- Regeneration theorem for the true third-iteration closed-form superpotential: setting the
absorbed constant `C₃₁ = 0` (with `C₂₂ ≠ 0`, `C₃₂ ≠ 0`) keeps all denominators nonvanishing and
regenerates `coulombS1W10Zero` identically, refuting the claim that setting `C₃₁ = 0` in the exact
scheme fails to regenerate a previous potential. -/
theorem coulombS3W30Closed_zero_eq_coulombS1W10Zero {C₂₁ C₂₂ C₃₂ x : ℝ} (hC₂₂ : C₂₂ ≠ 0)
    (hC₃₂ : C₃₂ ≠ 0) (hD2 : C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x ≠ 0) :
    coulombS2Denom C₂₁ C₂₂ x ≠ 0 ∧
      coulombS3ClosedDenom C₂₁ C₂₂ 0 C₃₂ x ≠ 0 ∧
      coulombS3W30Closed C₂₁ C₂₂ 0 C₃₂ x = coulombS1W10Zero x := by
  have hpoly : x ^ 2 + 2 * x + 2 ≠ 0 := (sq_add_two_mul_add_two_pos x).ne'
  have hS2 : coulombS2Denom C₂₁ C₂₂ x ≠ 0 := by
    rw [coulombS2Denom_apply, show C₂₁ * (x ^ 2 + 2 * x + 2) ^ 2 +
        C₂₂ * (x ^ 2 + 2 * x + 2) * Real.exp x =
        (x ^ 2 + 2 * x + 2) * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) by ring]
    exact mul_ne_zero hpoly hD2
  have hS3 : coulombS3ClosedDenom C₂₁ C₂₂ 0 C₃₂ x ≠ 0 := by
    rw [coulombS3ClosedDenom_apply, zero_sub, neg_ne_zero]
    exact div_ne_zero (mul_ne_zero hC₃₂ hpoly) (mul_ne_zero hC₂₂ hD2)
  refine ⟨hS2, hS3, ?_⟩
  rw [coulombS3W30Closed_apply, coulombS3ClosedDenom_apply, coulombS2W20_apply,
    coulombS2Denom_apply, zero_sub]
  field_simp [hC₂₂, hC₃₂, hpoly, hD2]
  ring

/-- Collapse to the 2-parameter family: for general constants `C₂₁, C₂₂, C₃₁, C₃₂` with `C₂₂ ≠ 0`,
`coulombS3W30Closed` coincides with `coulombS2W20 (C₃₁ * C₂₁ - C₃₂ / C₂₂) (C₃₁ * C₂₂)`. -/
theorem coulombS3W30Closed_eq_coulombS2W20 {C₂₁ C₂₂ C₃₁ C₃₂ x : ℝ} (hC₂₂ : C₂₂ ≠ 0)
    (hD2 : C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x ≠ 0)
    (hD3 : coulombS3ClosedDenom C₂₁ C₂₂ C₃₁ C₃₂ x ≠ 0) :
    coulombS3W30Closed C₂₁ C₂₂ C₃₁ C₃₂ x =
      coulombS2W20 (C₃₁ * C₂₁ - C₃₂ / C₂₂) (C₃₁ * C₂₂) x := by
  have hpoly : x ^ 2 + 2 * x + 2 ≠ 0 := (sq_add_two_mul_add_two_pos x).ne'
  have hD3' : C₃₁ * C₂₂ * (C₂₁ * (x ^ 2 + 2 * x + 2) + C₂₂ * Real.exp x) -
      C₃₂ * (x ^ 2 + 2 * x + 2) ≠ 0 := by
    intro h0
    apply hD3
    rw [coulombS3ClosedDenom_apply, sub_eq_zero, eq_div_iff (mul_ne_zero hC₂₂ hD2)]
    linarith
  set P : ℝ := x ^ 2 + 2 * x + 2
  set L : ℝ := C₂₁ * P + C₂₂ * Real.exp x
  set M : ℝ := C₃₁ * C₂₂ * L - C₃₂ * P
  have hS2L : coulombS2Denom C₂₁ C₂₂ x = P * L := by
    rw [coulombS2Denom_apply]; dsimp only [L, P]; ring
  have hCl : coulombS3ClosedDenom C₂₁ C₂₂ C₃₁ C₃₂ x = M / (C₂₂ * L) := by
    rw [coulombS3ClosedDenom_apply]
    change C₃₁ - C₃₂ * P / (C₂₂ * L) = M / (C₂₂ * L)
    rw [eq_div_iff (mul_ne_zero hC₂₂ hD2), sub_mul, div_mul_cancel₀ _ (mul_ne_zero hC₂₂ hD2)]
    dsimp only [M]; ring
  have hS2R : coulombS2Denom (C₃₁ * C₂₁ - C₃₂ / C₂₂) (C₃₁ * C₂₂) x = P * M / C₂₂ := by
    rw [coulombS2Denom_apply]
    change (C₃₁ * C₂₁ - C₃₂ / C₂₂) * P ^ 2 + C₃₁ * C₂₂ * P * Real.exp x = P * M / C₂₂
    have hM' : M = C₃₁ * C₂₂ * (C₂₁ * P + C₂₂ * Real.exp x) - C₃₂ * P := rfl
    rw [eq_div_iff hC₂₂, hM']
    field_simp [hC₂₂]
    ring
  rw [coulombS3W30Closed_apply, coulombS2W20_apply, coulombS2W20_apply, hS2L, hCl, hS2R]
  change coulombS1W10Zero x + C₂₂ * x ^ 2 * Real.exp x / (P * L) +
      (C₃₂ * x ^ 2 * Real.exp x / L ^ 2) / (M / (C₂₂ * L)) =
    coulombS1W10Zero x + C₃₁ * C₂₂ * x ^ 2 * Real.exp x / (P * M / C₂₂)
  rw [add_assoc]
  refine congrArg (coulombS1W10Zero x + ·) ?_
  field_simp [hC₂₂, hpoly, hD2, hD3']
  have hM : M + C₃₂ * P = C₃₁ * C₂₂ * L := by dsimp only [M]; ring
  linear_combination (P * L * C₂₂ * x ^ 2 * Real.exp x) * hM

/-- Intended-domain joint non-vacuity witness for the Coulomb chain: at `q = 1, l = 0`, `C₁ = 0`,
`C₂ = 1`, `C₂₁ = C₂₂ = C₃₁ = C₃₂ = 1`, `x₀ = 1`, on `Ioi 0`, `coulombWhittakerSol` solves the
zero-energy Schrödinger equation, `coulombS1W10Zero`, `coulombS2W20 1 1`, and
`coulombS3W30Closed 1 1 1 1` are all isospectral to `coulombW 1 0` with strictly positive
denominators. -/
theorem coulomb_chain_nonvacuity_witness :
    (∀ x ∈ Ioi (0 : ℝ), ODE.schrodingerOp (plusPotential (coulombW 1 0))
        (coulombWhittakerSol 1 0 0 1) x = 0) ∧
      IsIsospectralOn (Ioi 0) (coulombW 1 0) coulombS1W10Zero ∧
      IsIsospectralOn (Ioi 0) (coulombW 1 0) (coulombS2W20 1 1) ∧
      IsIsospectralOn (Ioi 0) (coulombW 1 0) (coulombS3W30Closed 1 1 1 1) := by
  have hD2 : ∀ x ∈ Ioi (0 : ℝ), 1 * (x ^ 2 + 2 * x + 2) + 1 * Real.exp x ≠ 0 := fun x _ ↦
    (add_pos (by simpa using sq_add_two_mul_add_two_pos x) (by simpa using Real.exp_pos x)).ne'
  have hD3 : ∀ x ∈ Ioi (0 : ℝ), coulombS3ClosedDenom 1 1 1 1 x ≠ 0 := fun x _ ↦ by
    simp only [coulombS3ClosedDenom_apply, one_mul]
    have hp := sq_add_two_mul_add_two_pos x
    have hexp := Real.exp_pos x
    have hlt : (x ^ 2 + 2 * x + 2) / (x ^ 2 + 2 * x + 2 + Real.exp x) < 1 :=
      (div_lt_one (add_pos hp hexp)).mpr (by linarith)
    linarith
  exact ⟨(schrodingerOp_coulombWhittakerSol one_ne_zero (by norm_num) 0 1).2.2,
    (isIsospectralOn_coulombS1W10Zero isOpen_Ioi fun _ (hx : 0 < _) ↦ hx.ne').1,
    (isIsospectralOn_coulombS2W20 isOpen_Ioi (fun _ (hx : 0 < _) ↦ hx.ne') 1 1 hD2).1,
    isIsospectralOn_coulombS3W30Closed isOpen_Ioi (fun _ (hx : 0 < _) ↦ hx.ne')
      one_ne_zero 1 1 hD2 hD3⟩

/-- Non-degenerate nontrivial third-iteration witness on `Ioi 0` away from the identity locus:
at `C₂₁ = 1, C₂₂ = 1, C₃₁ = 2, C₃₂ = 1`, all denominators are strictly positive on `Ioi 0`,
`coulombS3W30Closed 1 1 2 1` is isospectral to `coulombW 1 0` on `Ioi 0`, and it is pointwise
distinct from `coulombW 1 0`, `coulombS1W10Zero`, and `coulombS2W20 1 1` on `Ioi 0`. -/
theorem coulomb_chain_nontrivial_witness :
    (∀ x ∈ Ioi (0 : ℝ), 0 < 1 * (x ^ 2 + 2 * x + 2) + 1 * Real.exp x) ∧
      (∀ x ∈ Ioi (0 : ℝ), 0 < coulombS3ClosedDenom 1 1 2 1 x) ∧
      IsIsospectralOn (Ioi 0) (coulombW 1 0) (coulombS3W30Closed 1 1 2 1) ∧
      (∀ x ∈ Ioi (0 : ℝ), coulombS3W30Closed 1 1 2 1 x ≠ coulombW 1 0 x) ∧
      (∀ x ∈ Ioi (0 : ℝ), coulombS3W30Closed 1 1 2 1 x ≠ coulombS1W10Zero x) ∧
      (∀ x ∈ Ioi (0 : ℝ), coulombS3W30Closed 1 1 2 1 x ≠ coulombS2W20 1 1 x) := by
  have hD2_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < 1 * (x ^ 2 + 2 * x + 2) + 1 * Real.exp x := fun x _ ↦
    add_pos (by simpa using sq_add_two_mul_add_two_pos x) (by simpa using Real.exp_pos x)
  have hD2 : ∀ x ∈ Ioi (0 : ℝ), 1 * (x ^ 2 + 2 * x + 2) + 1 * Real.exp x ≠ 0 := fun x hx ↦
    (hD2_pos x hx).ne'
  have hD3_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < coulombS3ClosedDenom 1 1 2 1 x := fun x _ ↦ by
    simp only [coulombS3ClosedDenom_apply, one_mul]
    have hp := sq_add_two_mul_add_two_pos x
    have hexp := Real.exp_pos x
    have hlt : (x ^ 2 + 2 * x + 2) / (x ^ 2 + 2 * x + 2 + Real.exp x) < 1 :=
      (div_lt_one (add_pos hp hexp)).mpr (by linarith)
    linarith
  have hD3 : ∀ x ∈ Ioi (0 : ℝ), coulombS3ClosedDenom 1 1 2 1 x ≠ 0 := fun x hx ↦
    (hD3_pos x hx).ne'
  have hEq2 : ∀ x ∈ Ioi (0 : ℝ),
      coulombS3W30Closed 1 1 2 1 x = coulombS2W20 1 2 x := fun x hx ↦ by
    have h := coulombS3W30Closed_eq_coulombS2W20 (C₂₁ := 1) (C₂₂ := 1) (C₃₁ := 2) (C₃₂ := 1)
      one_ne_zero (hD2 x hx) (hD3 x hx)
    rwa [show (2 : ℝ) * 1 - 1 / 1 = 1 by norm_num, show (2 : ℝ) * 1 = 2 by norm_num] at h
  refine ⟨hD2_pos, hD3_pos,
    isIsospectralOn_coulombS3W30Closed isOpen_Ioi (fun _ (hx : 0 < _) ↦ hx.ne')
      one_ne_zero 2 1 hD2 hD3, ?_, ?_, ?_⟩
  · intro x hx
    rw [hEq2 x hx]
    have hx_pos : 0 < x := hx
    have hp := sq_add_two_mul_add_two_pos x
    have hexp := Real.exp_pos x
    have hdenom : 0 < (x ^ 2 + 2 * x + 2) + 2 * Real.exp x := by linarith
    intro heq
    simp only [coulombS2W20_apply, coulombS2Denom_apply, coulombS1W10Zero_apply,
      coulombW_apply, one_mul] at heq
    have hsub := sub_eq_zero.mpr heq
    have hdiff : -(x ^ 2 / ((x ^ 2 + 2 * x + 2) + 2 * Real.exp x)) = 0 := by
      rw [← hsub]
      field_simp [hp.ne', hdenom.ne']
      ring
    exact (neg_ne_zero.mpr (div_pos (sq_pos_of_pos hx_pos) hdenom).ne') hdiff
  · intro x hx
    rw [hEq2 x hx]
    have hx_pos : 0 < x := hx
    have hp := sq_add_two_mul_add_two_pos x
    have hexp := Real.exp_pos x
    have hd2 : 0 < (x ^ 2 + 2 * x + 2) + 2 * Real.exp x := by linarith
    have hdenom : 0 < (x ^ 2 + 2 * x + 2) * ((x ^ 2 + 2 * x + 2) + 2 * Real.exp x) :=
      mul_pos hp hd2
    intro heq
    simp only [coulombS2W20_apply, coulombS2Denom_apply, coulombS1W10Zero_apply, one_mul] at heq
    have hsub := sub_eq_zero.mpr heq
    have hnum : 2 * x ^ 2 * Real.exp x /
        ((x ^ 2 + 2 * x + 2) * ((x ^ 2 + 2 * x + 2) + 2 * Real.exp x)) = 0 := by
      rw [← hsub]
      field_simp [hp.ne', hd2.ne']
      ring
    exact (div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hx_pos)) hexp) hdenom).ne' hnum
  · intro x hx
    rw [hEq2 x hx]
    have hx_pos : 0 < x := hx
    have hp := sq_add_two_mul_add_two_pos x
    have hexp := Real.exp_pos x
    have hd1 : 0 < (x ^ 2 + 2 * x + 2) + Real.exp x := by linarith
    have hd2 : 0 < (x ^ 2 + 2 * x + 2) + 2 * Real.exp x := by linarith
    intro heq
    simp only [coulombS2W20_apply, coulombS2Denom_apply, coulombS1W10Zero_apply, one_mul] at heq
    have hsub := sub_eq_zero.mpr heq
    have hdiff : x ^ 2 * Real.exp x /
        (((x ^ 2 + 2 * x + 2) + Real.exp x) * ((x ^ 2 + 2 * x + 2) + 2 * Real.exp x)) = 0 := by
      rw [← hsub]
      field_simp [hp.ne', hd1.ne', hd2.ne']
      ring
    exact (div_pos (mul_pos (sq_pos_of_pos hx_pos) hexp) (mul_pos hd1 hd2)).ne' hdiff

end Papers.arxiv_1208_1243

end
