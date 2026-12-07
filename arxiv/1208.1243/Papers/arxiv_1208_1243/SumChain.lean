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

public import Papers.arxiv_1208_1243.BaseDeformations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recursive Sum Isospectral Deformation Chain

Section 3.1 of `arXiv:1208.1243v1`: sum ansatz, coupled Riccati hierarchy, ODE quadrature
($\lambda_n = 1$), chain $P_m$ and $\hat{W}_{m0}$, Figure 1 regeneration, factor antiderivative,
and the $Q_m$ discrepancy, counterexample, sharp repair, and corrected reciprocal laws.

## Source correspondence
* `main.tex:110-141` (Eqs. (13)–(17)): `sumDeform`, `IsSumRiccatiStepOn`,
  `isIsospectralOn_sumDeform_of_isSumRiccatiHierarchy`, `isSumRiccatiHierarchy_iff_isospectral`,
  `not_isSumRiccatiStepOn_succ_one`, `isSumRiccatiStepOn_succ_one_degenerate_witness`,
  `IsSumSecondOrderSolOn`, `isSumRiccatiStepOn_schrodingerSubstitution_iff`, `linearStepFactor`.
* `main.tex:142-184` (Eqs. (18)–(21), Fig. 1): `polyChain`, `polyChainFactor`, `sumChainW`,
  `exp_neg_two_antideriv_sumChainW`, `isIsospectralOn_sumChainW`,
  `sumChainW_one_eq_baseReciprocalExplicit`, `hasDerivAt_neg_inv_mul_polyChainFactor`.
* `main.tex:185-214` (Eqs. (22)–(28)): `shiftedQFactor`, `shiftedQChain`, `shiftedSumW`,
  `isIsospectralOn_shiftedSumW_zero`, `shiftedSumW_one_not_isospectral`, `topLevelShiftedSumW`,
  `isIsospectralOn_topLevelShiftedSumW`, `logDeriv_shiftedQChain_eq_logDeriv_polyChain_add`,
  `deriv_shiftedQChain_one_ne_add_deriv`, `logDeriv_shiftedQChain_one_ne_add_general`,
  `IsSumReciprocalLinearSolOn`, `sumReciprocalX`.

## Formalization notes
* `main.tex:112-126` (`arXiv:1208.1243v1`, Eq. (14)): solving the coupled Riccati hierarchy
  implies isospectrality for all real $\lambda_i$ with $\lambda_0 = 1$
  (`isIsospectralOn_sumDeform_of_isSumRiccatiHierarchy`), while the `↔` equivalence
  `isSumRiccatiHierarchy_iff_isospectral` requires $\lambda_i \neq 0$ for $0 < i \le m$;
  `not_isSumRiccatiStepOn_succ_one` requires pointwise non-degeneracy
  `logDeriv W x + 2 * sumDeform W lam F k x + lam (k + 1) * W x ≠ 0`
  (cf. `isSumRiccatiStepOn_succ_one_degenerate_witness`).
* `main.tex:185-214` (`arXiv:1208.1243v1`): $Q_m$ shifting holds at $m = 0$, fails at $m = 1$
  (`shiftedSumW_one_not_isospectral`), repaired via `isIsospectralOn_topLevelShiftedSumW`;
  Eq. (24) misprints $\lambda_m W(x)$ for $\lambda_n W(x)$ and Eq. (25) omits the prefactor
  $\lambda_n$ multiplying $F_{n0}(x) W(x)$ on both sides (while already keeping $\lambda_n$
  inside the logarithm); `main.tex:213` fails literally for derivatives and for unmatched
  constants, holding sharply for `logDeriv` under matched constants
  (`logDeriv_shiftedQChain_eq_logDeriv_polyChain_add`).
-/

public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology intervalIntegral
namespace Papers.arxiv_1208_1243

/-! ### Recursive Sum Ansatz and Coupled Riccati Hierarchy -/

/-- Sum deformation ansatz $\hat{W}_{m0}(x) = (\sum_{i=0}^m \lambda_i F_i(x)) W(x)$. -/
def sumDeform (W : ℝ → ℝ) (lam : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (m + 1), lam i * F i x) * W x
/-- Defining formula for `sumDeform`. -/
theorem sumDeform_def (W : ℝ → ℝ) (lam : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (m : ℕ) :
    sumDeform W lam F m = fun x ↦ (∑ i ∈ Finset.range (m + 1), lam i * F i x) * W x := by rfl
/-- Pointwise evaluation of `sumDeform`. -/
@[simp, grind =]
theorem sumDeform_apply (W : ℝ → ℝ) (lam : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    sumDeform W lam F m x = (∑ i ∈ Finset.range (m + 1), lam i * F i x) * W x := by rfl

/-- Base case of `sumDeform` when `lam 0 = 1`. -/
theorem sumDeform_zero {W : ℝ → ℝ} {lam : ℕ → ℝ} {F : ℕ → ℝ → ℝ} (h0 : lam 0 = 1) (x : ℝ) :
    sumDeform W lam F 0 x = F 0 x * W x := by simp [sumDeform_apply, h0]

/-- Recursive decomposition of `sumDeform` at level `m + 1`. -/
theorem sumDeform_succ (W : ℝ → ℝ) (lam : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    sumDeform W lam F (m + 1) x = lam (m + 1) * F (m + 1) x * W x + sumDeform W lam F m x := by
  simp only [sumDeform_apply, Finset.sum_range_succ]; ring

/-- Updating `F` at `n > k` leaves `sumDeform W lam F k` unchanged. -/
theorem sumDeform_update_of_lt {W : ℝ → ℝ} {lam : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {k n : ℕ}
    (hkn : k < n) (g : ℝ → ℝ) :
    sumDeform W lam (Function.update F n g) k = sumDeform W lam F k := by
  ext x; simp only [sumDeform_apply]; exact congrArg (· * W x) (Finset.sum_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (by simp only [Finset.mem_range] at hi; omega)])

/-- Differentiability of `sumDeform` on `U` when `W` and `F i` (`i ≤ m`) are differentiable. -/
theorem differentiableOn_sumDeform {U : Set ℝ} {W : ℝ → ℝ} (hW : DifferentiableOn ℝ W U)
    (lam : ℕ → ℝ) {F : ℕ → ℝ → ℝ} {m : ℕ} (hF : ∀ i ≤ m, DifferentiableOn ℝ (F i) U) :
    DifferentiableOn ℝ (sumDeform W lam F m) U := by
  rw [sumDeform_def]; exact (DifferentiableOn.fun_sum fun i hi ↦
    (hF i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).const_mul (lam i)).mul hW

/-- Step-`n` Riccati equation in the coupled sum deformation hierarchy on `U`. -/
def IsSumRiccatiStepOn (W : ℝ → ℝ) (lam : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (n : ℕ) (U : Set ℝ) : Prop :=
  match n with
  | 0 => IsBaseRiccatiSolOn W (F 0) U
  | k + 1 => ODE.IsRiccatiSolOn (fun _ ↦ 0) (fun x ↦ -(logDeriv W x + 2 * sumDeform W lam F k x))
      (fun x ↦ -(lam (k + 1) * W x)) (F (k + 1)) U
/-- Defining formula for `IsSumRiccatiStepOn`. -/
theorem isSumRiccatiStepOn_def (W : ℝ → ℝ) (lam : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (n : ℕ) (U : Set ℝ) :
    IsSumRiccatiStepOn W lam F n U = match n with
      | 0 => IsBaseRiccatiSolOn W (F 0) U
      | k + 1 => ODE.IsRiccatiSolOn (fun _ ↦ 0) (fun x ↦ -(logDeriv W x +
          2 * sumDeform W lam F k x)) (fun x ↦ -(lam (k + 1) * W x)) (F (k + 1)) U := by rfl
/-- Base-step characterization of `IsSumRiccatiStepOn`. -/
@[simp, grind =]
theorem isSumRiccatiStepOn_zero {W : ℝ → ℝ} {lam : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {U : Set ℝ} :
    IsSumRiccatiStepOn W lam F 0 U ↔ IsBaseRiccatiSolOn W (F 0) U := by exact Iff.rfl
/-- Successor-step characterization of `IsSumRiccatiStepOn`. -/
@[simp, grind =]
theorem isSumRiccatiStepOn_succ {W : ℝ → ℝ} {lam : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {k : ℕ} {U : Set ℝ} :
    IsSumRiccatiStepOn W lam F (k + 1) U ↔ ODE.IsRiccatiSolOn (fun _ ↦ 0)
      (fun x ↦ -(logDeriv W x + 2 * sumDeform W lam F k x)) (fun x ↦ -(lam (k + 1) * W x))
      (F (k + 1)) U := by exact Iff.rfl

/-- Derivative form of `IsSumRiccatiStepOn` at level `k + 1` on open `U`. -/
theorem isSumRiccatiStepOn_succ_iff_deriv {U : Set ℝ} (hU : IsOpen U) {W : ℝ → ℝ}
    {lam : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {k : ℕ} (hF : DifferentiableOn ℝ (F (k + 1)) U) :
    IsSumRiccatiStepOn W lam F (k + 1) U ↔ ∀ x ∈ U, deriv (F (k + 1)) x +
      (logDeriv W x + 2 * sumDeform W lam F k x) * F (k + 1) x +
        lam (k + 1) * W x * F (k + 1) x ^ 2 = 0 := by
  rw [isSumRiccatiStepOn_succ, ODE.isRiccatiSolOn_iff]
  exact ⟨fun h x hx ↦ by linarith [((h x hx).hasDerivAt (hU.mem_nhds hx)).deriv], fun h x hx ↦
    ((hF.differentiableAt (hU.mem_nhds hx)).hasDerivAt.hasDerivWithinAt).congr_deriv
      (by linarith [h x hx])⟩

/-- Equivalence between `IsSumRiccatiStepOn` at level `k + 1` and `plusPotential` preservation. -/
theorem isSumRiccatiStepOn_succ_iff_plusPotential_eq {U : Set ℝ} (hU : IsOpen U) {W : ℝ → ℝ}
    (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0) {lam : ℕ → ℝ} {F : ℕ → ℝ → ℝ}
    {k : ℕ} (hWk : DifferentiableOn ℝ (sumDeform W lam F k) U)
    (hF : DifferentiableOn ℝ (F (k + 1)) U) (hlam : lam (k + 1) ≠ 0) :
    IsSumRiccatiStepOn W lam F (k + 1) U ↔ EqOn (plusPotential (sumDeform W lam F (k + 1)))
      (plusPotential (sumDeform W lam F k)) U := by
  rw [isSumRiccatiStepOn_succ_iff_deriv hU hF]; refine forall₂_congr fun x hx ↦ ?_
  have hS := (((((hF.differentiableAt (hU.mem_nhds hx)).hasDerivAt.const_mul (lam (k + 1))).mul
    (hW.differentiableAt (hU.mem_nhds hx)).hasDerivAt).add (hWk.differentiableAt
    (hU.mem_nhds hx)).hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall (sumDeform_succ W lam F k))).deriv
  simp only [plusPotential_apply, hS, logDeriv_apply, sumDeform_succ]
  constructor <;> intro h
  · have h1 := congrArg (· * (lam (k + 1) * W x)) h; simp only [zero_mul] at h1
    rw [← sub_eq_zero, ← h1]; field_simp [hW_ne x hx]; ring
  · rw [← sub_eq_zero] at h; have h1 := congrArg (· / (lam (k + 1) * W x)) h
    simp only [zero_div] at h1; rw [← h1]; field_simp [hlam, hW_ne x hx]; ring

/-- Unconditional forward direction of Eq. (14): solving the coupled Riccati hierarchy through
`m` implies isospectrality at every level `i ≤ m` for arbitrary real `lam` (with `lam 0 = 1`),
without requiring `lam i ≠ 0`. -/
theorem isIsospectralOn_sumDeform_of_isSumRiccatiHierarchy {U : Set ℝ} (hU : IsOpen U)
    {W : ℝ → ℝ} (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0)
    {lam : ℕ → ℝ} (hlam0 : lam 0 = 1) {m : ℕ} {F : ℕ → ℝ → ℝ}
    (hF : ∀ i ≤ m, DifferentiableOn ℝ (F i) U)
    (hHier : ∀ i ≤ m, IsSumRiccatiStepOn W lam F i U) :
    ∀ i ≤ m, IsIsospectralOn U W (sumDeform W lam F i) := by
  induction m with
  | zero =>
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    have h0 : sumDeform W lam F 0 = multiplicativeDeform (F 0) W := by
      ext x; rw [sumDeform_zero hlam0, multiplicativeDeform_apply]
    rw [h0]
    exact (isBaseRiccatiSolOn_iff_isospectral hU hW hW_ne (hF 0 le_rfl)).mp
      (isSumRiccatiStepOn_zero.mp (hHier 0 le_rfl))
  | succ k ih =>
    have hFk := fun i hi ↦ hF i (Nat.le_succ_of_le hi)
    have hPrev := ih hFk (fun i hi ↦ hHier i (Nat.le_succ_of_le hi))
    intro i hi
    rcases Nat.le_succ_iff.mp hi with hik | rfl
    · exact hPrev i hik
    · have hIso_k := hPrev k le_rfl
      have hStep := (isSumRiccatiStepOn_succ_iff_deriv hU (hF _ le_rfl)).mp
        (hHier (k + 1) le_rfl)
      have hWk := differentiableOn_sumDeform hW lam hFk
      refine isIsospectralOn_iff.mpr ⟨hW, differentiableOn_sumDeform hW lam hF, fun x hx ↦ ?_⟩
      have hS := (((((hF (k + 1) le_rfl).differentiableAt (hU.mem_nhds hx)).hasDerivAt.const_mul
        (lam (k + 1))).mul (hW.differentiableAt (hU.mem_nhds hx)).hasDerivAt).add
        (hWk.differentiableAt (hU.mem_nhds hx)).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall (sumDeform_succ W lam F k)) |>.deriv
      have h1 := congrArg (· * (lam (k + 1) * W x)) (hStep x hx)
      simp only [zero_mul] at h1
      have hEqPlus : plusPotential (sumDeform W lam F (k + 1)) x =
          plusPotential (sumDeform W lam F k) x := by
        simp only [plusPotential_apply, hS, logDeriv_apply, sumDeform_succ] at h1 ⊢
        rw [← sub_eq_zero, ← h1]; field_simp [hW_ne x hx]; ring
      exact hEqPlus.trans ((isIsospectralOn_iff.mp hIso_k).2.2 hx)

/-- Equivalence between the coupled Riccati hierarchy through `m` and isospectrality. -/
theorem isSumRiccatiHierarchy_iff_isospectral {U : Set ℝ} (hU : IsOpen U) {W : ℝ → ℝ}
    (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0) {lam : ℕ → ℝ} (hlam0 : lam 0 = 1)
    {m : ℕ} (hlam : ∀ i ≤ m, 0 < i → lam i ≠ 0) {F : ℕ → ℝ → ℝ}
    (hF : ∀ i ≤ m, DifferentiableOn ℝ (F i) U) :
    (∀ i ≤ m, IsSumRiccatiStepOn W lam F i U) ↔
      ∀ i ≤ m, IsIsospectralOn U W (sumDeform W lam F i) := by
  induction m with
  | zero =>
    simp only [Nat.le_zero, forall_eq, isSumRiccatiStepOn_zero,
      show sumDeform W lam F 0 = multiplicativeDeform (F 0) W by
        ext x; rw [sumDeform_zero hlam0, multiplicativeDeform_apply]]
    exact isBaseRiccatiSolOn_iff_isospectral hU hW hW_ne (hF 0 le_rfl)
  | succ k ih =>
    have hFk := fun i hi ↦ hF i (Nat.le_succ_of_le hi)
    have hS := isSumRiccatiStepOn_succ_iff_plusPotential_eq hU hW hW_ne
      (differentiableOn_sumDeform hW lam hFk) (hF _ le_rfl) (hlam _ le_rfl (Nat.succ_pos k))
    have ihk := ih (fun i hi ↦ hlam i (Nat.le_succ_of_le hi)) hFk
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩ <;> rcases Nat.le_succ_iff.mp hi with hik | rfl
    · exact (ihk.mp fun j hj ↦ h j (Nat.le_succ_of_le hj)) i hik
    · exact isIsospectralOn_iff.mpr ⟨hW, differentiableOn_sumDeform hW lam hF,
        (hS.mp (h _ le_rfl)).trans (isIsospectralOn_iff.mp
          ((ihk.mp fun j hj ↦ h j (Nat.le_succ_of_le hj)) k le_rfl)).2.2⟩
    · exact (ihk.mpr fun j hj ↦ h j (Nat.le_succ_of_le hj)) i hik
    · exact hS.mpr fun x hx ↦ ((isIsospectralOn_iff.mp (h _ le_rfl)).2.2 hx).trans
        ((isIsospectralOn_iff.mp (h k (Nat.le_succ k))).2.2 hx).symm

/-- Constant unit factor `F (k + 1) = 1` fails positive-level Riccati steps when
`logDeriv W x + 2 * sumDeform W lam F k x + lam (k + 1) * W x ≠ 0`. -/
theorem not_isSumRiccatiStepOn_succ_one {U : Set ℝ} (hU : IsOpen U) {W : ℝ → ℝ}
    {lam : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {k : ℕ} {x : ℝ} (hx : x ∈ U) (hF1 : EqOn (F (k + 1)) 1 U)
    (hne : logDeriv W x + 2 * sumDeform W lam F k x + lam (k + 1) * W x ≠ 0) :
    ¬ IsSumRiccatiStepOn W lam F (k + 1) U := fun hSol ↦ by
  have h0 := ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq (eventuallyEq_of_mem
    (hU.mem_nhds hx) hF1)).unique (((ODE.isRiccatiSolOn_iff.mp
      (isSumRiccatiStepOn_succ.mp hSol)) x hx).hasDerivAt (hU.mem_nhds hx))
  rw [hF1 hx] at h0; simp only [Pi.one_apply] at h0; exact hne (by linarith)

/-- Explicit witness: `F (k + 1) = 1` fails positive Riccati steps for `W = 1`, `lam = 1`. -/
theorem not_isSumRiccatiStepOn_succ_one_witness (k : ℕ) :
    ¬ IsSumRiccatiStepOn (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 1) (k + 1) Set.univ := by
  refine not_isSumRiccatiStepOn_succ_one isOpen_univ (Set.mem_univ 0) (fun _ _ ↦ rfl) ?_
  rw [logDeriv_apply, deriv_const', zero_div, sumDeform_apply]
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, zero_add]; positivity

/-- Degenerate counter-witness showing the non-degeneracy hypothesis in
`not_isSumRiccatiStepOn_succ_one` is necessary: for `W ≡ 1`, `λ₀ = 1`, `λ₁ = -2`, and
`F ≡ 1`, `F₁₀ = 1` does solve level `1` of Eq. (14). -/
theorem isSumRiccatiStepOn_succ_one_degenerate_witness :
    IsSumRiccatiStepOn (fun _ ↦ 1) (fun i ↦ if i = 0 then 1 else -2)
      (fun _ _ ↦ 1) 1 Set.univ := by
  rw [isSumRiccatiStepOn_succ_iff_deriv isOpen_univ (differentiableOn_const 1)]
  intro x _
  rw [deriv_const', logDeriv_apply, deriv_const', zero_div, sumDeform_apply]
  norm_num [Finset.sum_range_one]

/-! ### Second-Order Linear ODE Substitution and General Quadrature -/

/-- Second-order ODE $U_n'' + (\lambda_n - 1) (U_n')^2 / U_n + 2 W_{\text{prev}} U_n' = 0$. -/
def IsSumSecondOrderSolOn (W_prev : ℝ → ℝ) (lam_n : ℝ) (U_n : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ x ∈ U, deriv (deriv U_n) x + (lam_n - 1) * (deriv U_n x) ^ 2 / U_n x +
    2 * W_prev x * deriv U_n x = 0
/-- Defining formula for `IsSumSecondOrderSolOn`. -/
theorem isSumSecondOrderSolOn_def (W_prev : ℝ → ℝ) (lam_n : ℝ) (U_n : ℝ → ℝ) (U : Set ℝ) :
    IsSumSecondOrderSolOn W_prev lam_n U_n U = (∀ x ∈ U, deriv (deriv U_n) x +
      (lam_n - 1) * (deriv U_n x) ^ 2 / U_n x + 2 * W_prev x * deriv U_n x = 0) := by rfl
/-- Characterization of `IsSumSecondOrderSolOn`. -/
@[simp, grind =]
theorem isSumSecondOrderSolOn_iff {W_prev : ℝ → ℝ} {lam_n : ℝ} {U_n : ℝ → ℝ} {U : Set ℝ} :
    IsSumSecondOrderSolOn W_prev lam_n U_n U ↔ ∀ x ∈ U, deriv (deriv U_n) x +
      (lam_n - 1) * (deriv U_n x) ^ 2 / U_n x + 2 * W_prev x * deriv U_n x = 0 := by exact Iff.rfl

/-- Equivalence between `IsSumRiccatiStepOn` for `schrodingerSubstitution W U_n` and the
second-order ODE on `U`. -/
theorem isSumRiccatiStepOn_schrodingerSubstitution_iff {U : Set ℝ} (hU : IsOpen U) {W : ℝ → ℝ}
    (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0) {lam : ℕ → ℝ} {F : ℕ → ℝ → ℝ}
    (k : ℕ) {U_n : ℝ → ℝ} (hU₁ : DifferentiableOn ℝ U_n U)
    (hU₂ : DifferentiableOn ℝ (deriv U_n) U) (hU_ne : ∀ x ∈ U, U_n x ≠ 0) :
    IsSumRiccatiStepOn W lam (Function.update F (k + 1) (schrodingerSubstitution W U_n))
      (k + 1) U ↔ IsSumSecondOrderSolOn (sumDeform W lam F k) (lam (k + 1)) U_n U := by
  have hSubD : ∀ x ∈ U, HasDerivAt (schrodingerSubstitution W U_n) (-(deriv W x) / W x ^ 2 *
      logDeriv U_n x + (W x)⁻¹ * ((deriv (deriv U_n) x * U_n x - deriv U_n x ^ 2) /
        U_n x ^ 2)) x := fun x hx ↦ by
    rw [schrodingerSubstitution_def]; exact ((hW.differentiableAt (hU.mem_nhds
      hx)).hasDerivAt.inv (hW_ne x hx)).mul (hasDerivAt_logDeriv (hU₁.differentiableAt
      (hU.mem_nhds hx)) (hU₂.differentiableAt (hU.mem_nhds hx)) (hU_ne x hx))
  have hSub : DifferentiableOn ℝ (schrodingerSubstitution W U_n) U := fun x hx ↦
    (hSubD x hx).differentiableAt.differentiableWithinAt
  rw [isSumRiccatiStepOn_succ_iff_deriv hU (by simpa only [Function.update_self] using hSub),
    sumDeform_update_of_lt (Nat.lt_succ_self k), isSumSecondOrderSolOn_iff]
  simp only [Function.update_self]; refine forall₂_congr fun x hx ↦ ?_
  rw [(hSubD x hx).deriv]; simp only [schrodingerSubstitution_apply, logDeriv_apply]
  constructor <;> intro h
  · have h1 := congrArg (· * (W x * U_n x)) h; simp only [zero_mul] at h1
    rw [← h1]; field_simp [hW_ne x hx, hU_ne x hx]; ring
  · have h1 := congrArg (· / (W x * U_n x)) h; simp only [zero_div] at h1
    rw [← h1]; field_simp [hW_ne x hx, hU_ne x hx]; ring

/-- Linear factor $C_1 + C_2 \int_{x_0}^x e^{-2 \int_{x_0}^u W_{\text{prev}}(t)\,dt}\,du$. -/
def linearStepFactor (W_prev : ℝ → ℝ) (x₀ C₁ C₂ x : ℝ) : ℝ :=
  C₁ + C₂ * antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ W_prev u)) x
/-- Defining formula for `linearStepFactor`. -/
theorem linearStepFactor_def (W_prev : ℝ → ℝ) (x₀ C₁ C₂ : ℝ) :
    linearStepFactor W_prev x₀ C₁ C₂ = fun x ↦
      C₁ + C₂ * antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ W_prev u)) x := by rfl
/-- Pointwise evaluation of `linearStepFactor`. -/
@[simp, grind =]
theorem linearStepFactor_apply (W_prev : ℝ → ℝ) (x₀ C₁ C₂ x : ℝ) :
    linearStepFactor W_prev x₀ C₁ C₂ x =
      C₁ + C₂ * antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ W_prev u)) x := by rfl

/-- Derivative of `linearStepFactor` on open convex `U`. -/
theorem hasDerivAt_linearStepFactor {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W_prev : ℝ → ℝ} (hW : ContinuousOn W_prev U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    (C₁ C₂ : ℝ) : HasDerivAt (linearStepFactor W_prev x₀ C₁ C₂)
      (C₂ * Real.exp (-2 * antideriv x₀ W_prev x)) x := by
  simpa only [linearStepFactor_def] using hasDerivAt_const_add_const_mul_integral hU hUc
    (differentiableOn_antideriv hU hUc hW hx₀).continuousOn C₁ C₂ hx₀ hx

/-- Logarithmic derivative formula for `linearStepFactor`. -/
theorem logDeriv_linearStepFactor {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W_prev : ℝ → ℝ} (hW : ContinuousOn W_prev U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    (C₁ C₂ : ℝ) : logDeriv (linearStepFactor W_prev x₀ C₁ C₂) x =
      C₂ * Real.exp (-2 * antideriv x₀ W_prev x) / linearStepFactor W_prev x₀ C₁ C₂ x := by
  rw [logDeriv_apply, (hasDerivAt_linearStepFactor hU hUc hW hx₀ hx C₁ C₂).deriv]

/-- Sufficiency: `linearStepFactor` solves the linear second-order ODE (`λ_n = 1`) on `U`. -/
theorem isSumSecondOrderSolOn_linearStepFactor {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W_prev : ℝ → ℝ} (hW : ContinuousOn W_prev U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) (C₁ C₂ : ℝ) :
    IsSumSecondOrderSolOn W_prev 1 (linearStepFactor W_prev x₀ C₁ C₂) U := fun x hx ↦ by
  have hD1 : EqOn (deriv (linearStepFactor W_prev x₀ C₁ C₂))
      (fun y ↦ C₂ * Real.exp (-2 * antideriv x₀ W_prev y)) U := fun y hy ↦
    (hasDerivAt_linearStepFactor hU hUc hW hx₀ hy C₁ C₂).deriv
  rw [((((hasDerivAt_antideriv hU hUc hW hx₀ hx).const_mul (-2)).exp.const_mul
    C₂).congr_of_eventuallyEq (eventuallyEq_of_mem (hU.mem_nhds hx) hD1)).deriv, hD1 hx]; ring

/-- Necessity: any `C^2` linear second-order ODE solution equals `linearStepFactor`. -/
theorem eq_linearStepFactor_of_isSumSecondOrderSolOn {U : Set ℝ} (hU : IsOpen U)
    (hUc : Convex ℝ U) {W_prev U_n : ℝ → ℝ} (hW : ContinuousOn W_prev U)
    (hU₁ : DifferentiableOn ℝ U_n U) (hU₂ : DifferentiableOn ℝ (deriv U_n) U)
    (hSol : IsSumSecondOrderSolOn W_prev 1 U_n U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U) :
    U_n x = linearStepFactor W_prev x₀ (U_n x₀) (deriv U_n x₀) x := by
  simpa only [linearStepFactor_apply, antideriv_apply] using
    eq_const_add_const_mul_integral_of_second_order hU hUc hW hU₁ hU₂
      (fun y hy ↦ by simpa using hSol y hy) hx₀ hx

/-- Logarithmic-derivative quadrature for any solution of the linear second-order ODE on `U`. -/
theorem logDeriv_eq_of_isSumSecondOrderSolOn {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W_prev U_n : ℝ → ℝ} (hW : ContinuousOn W_prev U) (hU₁ : DifferentiableOn ℝ U_n U)
    (hU₂ : DifferentiableOn ℝ (deriv U_n) U) (hSol : IsSumSecondOrderSolOn W_prev 1 U_n U)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U) :
    logDeriv U_n x = deriv U_n x₀ * Real.exp (-2 * antideriv x₀ W_prev x) /
        linearStepFactor W_prev x₀ (U_n x₀) (deriv U_n x₀) x := by
  have hEq : EqOn U_n (linearStepFactor W_prev x₀ (U_n x₀) (deriv U_n x₀)) U := fun _ hy ↦
    eq_linearStepFactor_of_isSumSecondOrderSolOn hU hUc hW hU₁ hU₂ hSol hx₀ hy
  rw [logDeriv_apply, (eventuallyEq_of_mem (hU.mem_nhds hx) hEq).deriv_eq, hEq hx,
    ← logDeriv_apply]; exact logDeriv_linearStepFactor hU hUc hW hx₀ hx _ _

/-! ### Iterated Polynomial-Integral Chain and Isospectrality -/

/-- Recursive polynomial-integral chain $P_n$ generated from base deformation $W_{00}$. -/
def polyChain (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => 1
  | k + 1 => polyChain W₀₀ x₀ C k x * ((C (k + 1)).1 + (C (k + 1)).2 *
      antideriv x₀ (fun u ↦ (polyChain W₀₀ x₀ C k u)⁻¹ ^ 2 *
        Real.exp (-2 * antideriv x₀ W₀₀ u)) x)
/-- Defining formula for `polyChain`. -/
theorem polyChain_def (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (n : ℕ) :
    polyChain W₀₀ x₀ C n = fun x ↦ match n with
      | 0 => 1
      | k + 1 => polyChain W₀₀ x₀ C k x * ((C (k + 1)).1 + (C (k + 1)).2 *
          antideriv x₀ (fun u ↦ (polyChain W₀₀ x₀ C k u)⁻¹ ^ 2 *
            Real.exp (-2 * antideriv x₀ W₀₀ u)) x) := by cases n <;> rfl
/-- Base value of `polyChain` at index `0`. -/
@[simp, grind =]
theorem polyChain_zero (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (x : ℝ) :
    polyChain W₀₀ x₀ C 0 x = 1 := by rfl

/-- Individual multiplicative factor at index `j` in `polyChain`. -/
def polyChainFactor (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (C j).1 + (C j).2 * antideriv x₀ (fun u ↦ (polyChain W₀₀ x₀ C (j - 1) u)⁻¹ ^ 2 *
    Real.exp (-2 * antideriv x₀ W₀₀ u)) x
/-- Defining formula for `polyChainFactor`. -/
theorem polyChainFactor_def (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (j : ℕ) :
    polyChainFactor W₀₀ x₀ C j = fun x ↦ (C j).1 + (C j).2 *
      antideriv x₀ (fun u ↦ (polyChain W₀₀ x₀ C (j - 1) u)⁻¹ ^ 2 *
        Real.exp (-2 * antideriv x₀ W₀₀ u)) x := by rfl
/-- Pointwise evaluation of `polyChainFactor`. -/
@[simp, grind =]
theorem polyChainFactor_apply (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (j : ℕ) (x : ℝ) :
    polyChainFactor W₀₀ x₀ C j x = (C j).1 + (C j).2 *
      antideriv x₀ (fun u ↦ (polyChain W₀₀ x₀ C (j - 1) u)⁻¹ ^ 2 *
        Real.exp (-2 * antideriv x₀ W₀₀ u)) x := by rfl

/-- Recursive step relation for `polyChain` in terms of `polyChainFactor`. -/
theorem polyChain_succ (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (n : ℕ) (x : ℝ) :
    polyChain W₀₀ x₀ C (n + 1) x =
      polyChain W₀₀ x₀ C n x * polyChainFactor W₀₀ x₀ C (n + 1) x := by rfl

/-- Product representation of `polyChain` over `Finset.Icc 1 n`. -/
theorem polyChain_eq_prod (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (n : ℕ) (x : ℝ) :
    polyChain W₀₀ x₀ C n x = ∏ j ∈ Finset.Icc 1 n, polyChainFactor W₀₀ x₀ C j x := by
  induction n with | zero => simp | succ k ih =>
    rw [polyChain_succ, ih, Finset.prod_Icc_succ_top (by omega)]

/-- Iterated sum-chain superpotential $\hat{W}_{m0}(x) = W_{00}(x) + \logDeriv P_m(x)$. -/
def sumChainW (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  W₀₀ x + logDeriv (polyChain W₀₀ x₀ C m) x
/-- Defining formula for `sumChainW`. -/
theorem sumChainW_def (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (m : ℕ) :
    sumChainW W₀₀ x₀ C m = fun x ↦ W₀₀ x + logDeriv (polyChain W₀₀ x₀ C m) x := by rfl
/-- Pointwise evaluation of `sumChainW`. -/
@[simp, grind =]
theorem sumChainW_apply (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (m : ℕ) (x : ℝ) :
    sumChainW W₀₀ x₀ C m x = W₀₀ x + logDeriv (polyChain W₀₀ x₀ C m) x := by rfl

/-- Base identity `sumChainW W₀₀ x₀ C 0 x = W₀₀ x`. -/
theorem sumChainW_zero (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (x : ℝ) :
    sumChainW W₀₀ x₀ C 0 x = W₀₀ x := by
  simp [sumChainW_apply, funext (polyChain_zero W₀₀ x₀ C), logDeriv_const]

private lemma factor_ne_le {U : Set ℝ} {W₀₀ : ℝ → ℝ} {x₀ : ℝ} {C : ℕ → ℝ × ℝ} {k n : ℕ}
    (h : ∀ j ∈ Finset.Icc 1 n, ∀ y ∈ U, polyChainFactor W₀₀ x₀ C j y ≠ 0) (hkn : k ≤ n) :
    ∀ j ∈ Finset.Icc 1 k, ∀ y ∈ U, polyChainFactor W₀₀ x₀ C j y ≠ 0 :=
  fun j hj ↦ h j (Finset.Icc_subset_Icc_right hkn hj)

/-- Nonvanishing of `polyChain` at `k ≤ n` from nonvanishing factors. -/
theorem polyChain_ne_zero_of_le {U : Set ℝ} {W₀₀ : ℝ → ℝ} {x₀ : ℝ} {C : ℕ → ℝ × ℝ} {n : ℕ}
    (hF_ne : ∀ j ∈ Finset.Icc 1 n, ∀ x ∈ U, polyChainFactor W₀₀ x₀ C j x ≠ 0)
    {k : ℕ} (hkn : k ≤ n) {x : ℝ} (hx : x ∈ U) : polyChain W₀₀ x₀ C k x ≠ 0 := by
  rw [polyChain_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ factor_ne_le hF_ne hkn j hj x hx

private lemma continuousOn_polyChainIntegrand {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) {C : ℕ → ℝ × ℝ} {k : ℕ}
    (hP : ContinuousOn (polyChain W₀₀ x₀ C k) U) (hP_ne : ∀ y ∈ U, polyChain W₀₀ x₀ C k y ≠ 0) :
    ContinuousOn (fun u ↦ (polyChain W₀₀ x₀ C k u)⁻¹ ^ 2 * Real.exp (-2 * antideriv x₀ W₀₀ u))
      U := ((hP.inv₀ hP_ne).pow 2).mul (Real.continuous_exp.comp_continuousOn
  (continuousOn_const.mul (differentiableOn_antideriv hU hUc hW₀₀ hx₀).continuousOn))

/-- Differentiability of `polyChain` on open convex `U` when factors through `n` are nonzero. -/
theorem differentiableOn_polyChain {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) {C : ℕ → ℝ × ℝ}
    {n : ℕ} (hF_ne : ∀ j ∈ Finset.Icc 1 n, ∀ x ∈ U, polyChainFactor W₀₀ x₀ C j x ≠ 0) :
    DifferentiableOn ℝ (polyChain W₀₀ x₀ C n) U := by
  induction n with
  | zero => rw [funext (polyChain_zero W₀₀ x₀ C)]; exact differentiableOn_const 1
  | succ k ih =>
    have hFk := factor_ne_le hF_ne (Nat.le_succ k)
    rw [funext (polyChain_succ W₀₀ x₀ C k), polyChainFactor_def]; exact (ih hFk).mul
      ((differentiableOn_const _).add ((differentiableOn_antideriv hU hUc
        (continuousOn_polyChainIntegrand hU hUc hW₀₀ hx₀ (ih hFk).continuousOn
          fun x hx ↦ polyChain_ne_zero_of_le hFk le_rfl hx) hx₀).const_mul _))

/-- Derivative of `polyChainFactor` at level `n + 1` on open convex `U`. -/
theorem hasDerivAt_polyChainFactor {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {C : ℕ → ℝ × ℝ} {n : ℕ}
    (hF_ne : ∀ j ∈ Finset.Icc 1 n, ∀ y ∈ U, polyChainFactor W₀₀ x₀ C j y ≠ 0) :
    HasDerivAt (polyChainFactor W₀₀ x₀ C (n + 1)) ((C (n + 1)).2 *
      ((polyChain W₀₀ x₀ C n x)⁻¹ ^ 2 * Real.exp (-2 * antideriv x₀ W₀₀ x))) x := by
  simpa only [polyChainFactor_def, Nat.add_sub_cancel] using ((hasDerivAt_antideriv hU hUc
    (continuousOn_polyChainIntegrand hU hUc hW₀₀ hx₀
      (differentiableOn_polyChain hU hUc hW₀₀ hx₀ hF_ne).continuousOn
      fun y hy ↦ polyChain_ne_zero_of_le hF_ne le_rfl hy) hx₀ hx).const_mul
    (C (n + 1)).2).const_add (C (n + 1)).1

/-- Exponential identity for the combined base-and-log-modulus potential. -/
theorem exp_neg_two_add_log_abs_polyChain {W₀₀ : ℝ → ℝ} {x₀ x : ℝ} {C : ℕ → ℝ × ℝ} {n : ℕ}
    (hP_ne : polyChain W₀₀ x₀ C n x ≠ 0) :
    Real.exp (-2 * (antideriv x₀ W₀₀ x + Real.log |polyChain W₀₀ x₀ C n x|)) =
      (polyChain W₀₀ x₀ C n x)⁻¹ ^ 2 * Real.exp (-2 * antideriv x₀ W₀₀ x) := by
  rw [mul_add, Real.exp_add, mul_comm (Real.exp _), show Real.exp (-2 * Real.log
    |polyChain W₀₀ x₀ C n x|) = (polyChain W₀₀ x₀ C n x)⁻¹ ^ 2 by rw [show (-2 : ℝ) *
    Real.log |polyChain W₀₀ x₀ C n x| = -(Real.log |polyChain W₀₀ x₀ C n x| * 2) by ring,
    Real.exp_neg, Real.exp_mul, Real.exp_log (abs_pos.mpr hP_ne), Real.rpow_two, sq_abs, inv_pow]]

/-- Derivative `(d/dx) (antideriv x₀ W₀₀ x + log |polyChain ... n x|) = sumChainW ...`. -/
theorem hasDerivAt_add_log_abs_polyChain {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {C : ℕ → ℝ × ℝ} {n : ℕ}
    (hF_ne : ∀ j ∈ Finset.Icc 1 n, ∀ y ∈ U, polyChainFactor W₀₀ x₀ C j y ≠ 0) :
    HasDerivAt (fun y ↦ antideriv x₀ W₀₀ y + Real.log |polyChain W₀₀ x₀ C n y|)
      (sumChainW W₀₀ x₀ C n x) x :=
  ((hasDerivAt_antideriv hU hUc hW₀₀ hx₀ hx).add (hasDerivAt_log_abs
    ((differentiableOn_polyChain hU hUc hW₀₀ hx₀ hF_ne).differentiableAt
      (hU.mem_nhds hx)).hasDerivAt (polyChain_ne_zero_of_le hF_ne le_rfl hx))).congr_deriv
    (by rw [sumChainW_apply, logDeriv_apply])

/-- Step decomposition for `sumChainW` via `logDeriv` of `polyChainFactor`. -/
theorem sumChainW_step {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {C : ℕ → ℝ × ℝ} {n : ℕ}
    (hF_ne : ∀ j ∈ Finset.Icc 1 (n + 1), ∀ y ∈ U, polyChainFactor W₀₀ x₀ C j y ≠ 0) :
    sumChainW W₀₀ x₀ C (n + 1) x =
      sumChainW W₀₀ x₀ C n x + logDeriv (polyChainFactor W₀₀ x₀ C (n + 1)) x := by
  have hFn := factor_ne_le hF_ne (Nat.le_succ n)
  rw [sumChainW_apply, show polyChain W₀₀ x₀ C (n + 1) = polyChain W₀₀ x₀ C n *
      polyChainFactor W₀₀ x₀ C (n + 1) from funext (polyChain_succ W₀₀ x₀ C n), logDeriv_mul x
    (polyChain_ne_zero_of_le hFn le_rfl hx) (hF_ne _ (Finset.mem_Icc.mpr ⟨Nat.succ_pos n,
      le_rfl⟩) x hx) ((differentiableOn_polyChain hU hUc hW₀₀ hx₀ hFn).differentiableAt
      (hU.mem_nhds hx)) (hasDerivAt_polyChainFactor hU hUc hW₀₀ hx₀ hx hFn).differentiableAt,
    sumChainW_apply, add_assoc]

/-- Additive-sum representation of `logDeriv (polyChain ...)` over `Finset.Icc 1 m`. -/
theorem logDeriv_polyChain_eq_sum {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {C : ℕ → ℝ × ℝ} {m : ℕ}
    (hF_ne : ∀ j ∈ Finset.Icc 1 m, ∀ y ∈ U, polyChainFactor W₀₀ x₀ C j y ≠ 0) :
    logDeriv (polyChain W₀₀ x₀ C m) x =
      ∑ j ∈ Finset.Icc 1 m, logDeriv (polyChainFactor W₀₀ x₀ C j) x := by
  rw [show polyChain W₀₀ x₀ C m = ∏ j ∈ Finset.Icc 1 m, polyChainFactor W₀₀ x₀ C j by
      ext y; rw [Finset.prod_apply, polyChain_eq_prod],
    logDeriv_prod (fun j hj ↦ hF_ne j hj x hx) fun j hj ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1)
      exact (hasDerivAt_polyChainFactor hU hUc hW₀₀ hx₀ hx
        (factor_ne_le hF_ne (Nat.le_trans (Nat.le_succ k)
          (Finset.mem_Icc.mp hj).2))).differentiableAt]

/-- Additive-sum representation of `sumChainW` over `Finset.Icc 1 m`. -/
theorem sumChainW_eq_sum {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {C : ℕ → ℝ × ℝ} {m : ℕ}
    (hF_ne : ∀ j ∈ Finset.Icc 1 m, ∀ y ∈ U, polyChainFactor W₀₀ x₀ C j y ≠ 0) :
    sumChainW W₀₀ x₀ C m x =
      W₀₀ x + ∑ j ∈ Finset.Icc 1 m, logDeriv (polyChainFactor W₀₀ x₀ C j) x := by
  rw [sumChainW_apply, logDeriv_polyChain_eq_sum hU hUc hW₀₀ hx₀ hx hF_ne]

/-- Continuity of `sumChainW` on `U` when `W₀₀` is continuous and factors are nonvanishing. -/
theorem continuousOn_sumChainW {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) {C : ℕ → ℝ × ℝ} {m : ℕ}
    (hF_ne : ∀ j ∈ Finset.Icc 1 m, ∀ y ∈ U, polyChainFactor W₀₀ x₀ C j y ≠ 0) :
    ContinuousOn (sumChainW W₀₀ x₀ C m) U := by
  induction m with
  | zero => rw [funext (sumChainW_zero W₀₀ x₀ C)]; exact hW₀₀
  | succ k ih =>
    have hFk := factor_ne_le hF_ne (Nat.le_succ k)
    have hFd (y : ℝ) (hy : y ∈ U) := hasDerivAt_polyChainFactor hU hUc hW₀₀ hx₀ hy hFk
    exact ((ih hFk).add (((continuousOn_polyChainIntegrand hU hUc hW₀₀ hx₀
      (differentiableOn_polyChain hU hUc hW₀₀ hx₀ hFk).continuousOn
      fun y hy ↦ polyChain_ne_zero_of_le hFk le_rfl hy).const_mul _).div (fun y hy ↦
      (hFd y hy).continuousAt.continuousWithinAt) fun y hy ↦ hF_ne _ (Finset.mem_Icc.mpr
      ⟨Nat.succ_pos k, le_rfl⟩) y hy)).congr fun x hx ↦ by
      rw [sumChainW_step hU hUc hW₀₀ hx₀ hx hF_ne, logDeriv_apply, (hFd x hx).deriv]; rfl

/-- Antiderivative exponential identity for `sumChainW` anchored at `x₀`. -/
theorem exp_neg_two_antideriv_sumChainW {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {C : ℕ → ℝ × ℝ} {n : ℕ}
    (hF_ne : ∀ j ∈ Finset.Icc 1 n, ∀ y ∈ U, polyChainFactor W₀₀ x₀ C j y ≠ 0) :
    Real.exp (-2 * antideriv x₀ (sumChainW W₀₀ x₀ C n) x) = (polyChain W₀₀ x₀ C n x₀) ^ 2 *
      ((polyChain W₀₀ x₀ C n x)⁻¹ ^ 2 * Real.exp (-2 * antideriv x₀ W₀₀ x)) := by
  have hsub := hUc.ordConnected.uIcc_subset hx₀ hx
  have hI : antideriv x₀ (sumChainW W₀₀ x₀ C n) x = (antideriv x₀ W₀₀ x +
      Real.log |polyChain W₀₀ x₀ C n x|) - Real.log |polyChain W₀₀ x₀ C n x₀| := by
    simpa [antideriv_apply, antideriv_self] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hasDerivAt_add_log_abs_polyChain hU hUc hW₀₀ hx₀ (hsub hy) hF_ne)
      ((continuousOn_sumChainW hU hUc hW₀₀ hx₀ hF_ne).mono hsub).intervalIntegrable
  have hsq0 : Real.exp (2 * Real.log |polyChain W₀₀ x₀ C n x₀|) = (polyChain W₀₀ x₀ C n x₀) ^ 2 :=
    by rw [mul_comm, Real.exp_mul, Real.exp_log (abs_pos.mpr
      (polyChain_ne_zero_of_le hF_ne le_rfl hx₀)), Real.rpow_two, sq_abs]
  rw [hI, mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, show -(-2 * Real.log
      |polyChain W₀₀ x₀ C n x₀|) = 2 * Real.log |polyChain W₀₀ x₀ C n x₀| by ring, hsq0,
    exp_neg_two_add_log_abs_polyChain (polyChain_ne_zero_of_le hF_ne le_rfl hx),
    mul_comm _ ((polyChain W₀₀ x₀ C n x₀) ^ 2)]

private lemma isIsospectralOn_of_exp_div {U : Set ℝ} (hU : IsOpen U) {W₀₀ Wm Φ D W_new : ℝ → ℝ}
    (c : ℝ) (hW₀₀ : DifferentiableOn ℝ W₀₀ U) (hWm : IsIsospectralOn U W₀₀ Wm)
    (hΦ : ∀ x ∈ U, HasDerivAt Φ (Wm x) x)
    (hD : ∀ x ∈ U, HasDerivAt D (c * Real.exp (-2 * Φ x)) x) (hD_ne : ∀ x ∈ U, D x ≠ 0)
    (hEq : EqOn W_new (fun y ↦ Wm y + c * Real.exp (-2 * Φ y) / D y) U) :
    IsIsospectralOn U W₀₀ W_new := by
  rcases isIsospectralOn_iff.mp hWm with ⟨_, hWd, hWe⟩
  exact isIsospectralOn_iff.mpr ⟨hW₀₀, (differentiableOn_add_exp_div hU c hWd hΦ hD hD_ne).congr
    hEq, fun x hx ↦ by rw [plusPotential_congr_open hU hEq hx,
      (plusPotential_add_exp_div hU c hWd hΦ hD hD_ne hx).1, hWe hx]⟩

/-- Isospectrality of `sumChainW W₀₀ x₀ C m` with `W₀₀` for arbitrary `m : ℕ` on `U`. -/
theorem isIsospectralOn_sumChainW {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : DifferentiableOn ℝ W₀₀ U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) {C : ℕ → ℝ × ℝ}
    {m : ℕ} (hF_ne : ∀ j ∈ Finset.Icc 1 m, ∀ x ∈ U, polyChainFactor W₀₀ x₀ C j x ≠ 0) :
    IsIsospectralOn U W₀₀ (sumChainW W₀₀ x₀ C m) := by
  induction m with
  | zero => rw [funext (sumChainW_zero W₀₀ x₀ C)]; exact isIsospectralOn_refl hW₀₀
  | succ n ih =>
    have hFn := factor_ne_le hF_ne (Nat.le_succ n)
    have hD (x) (hx : x ∈ U) : HasDerivAt (polyChainFactor W₀₀ x₀ C (n + 1)) ((C (n + 1)).2 *
        Real.exp (-2 * (antideriv x₀ W₀₀ x + Real.log |polyChain W₀₀ x₀ C n x|))) x := by
      simpa only [exp_neg_two_add_log_abs_polyChain (polyChain_ne_zero_of_le hFn le_rfl hx)]
        using hasDerivAt_polyChainFactor hU hUc hW₀₀.continuousOn hx₀ hx hFn
    exact isIsospectralOn_of_exp_div hU (C (n + 1)).2 hW₀₀ (ih hFn)
      (fun x hx ↦ hasDerivAt_add_log_abs_polyChain hU hUc hW₀₀.continuousOn hx₀ hx hFn) hD
      (fun x hx ↦ hF_ne _ (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩) x hx) fun x hx ↦ by
      rw [sumChainW_step hU hUc hW₀₀.continuousOn hx₀ hx hF_ne, logDeriv_apply, (hD x hx).deriv]

/-- Isospectrality of `sumChainW` with ambient `W` via a base deformation `W₀₀`. -/
theorem isIsospectralOn_sumChainW_of_base {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W W₀₀ : ℝ → ℝ} (hBase : IsIsospectralOn U W W₀₀) {x₀ : ℝ} (hx₀ : x₀ ∈ U) {C : ℕ → ℝ × ℝ}
    {m : ℕ} (hF_ne : ∀ j ∈ Finset.Icc 1 m, ∀ x ∈ U, polyChainFactor W₀₀ x₀ C j x ≠ 0) :
    IsIsospectralOn U W (sumChainW W₀₀ x₀ C m) :=
  hBase.trans (isIsospectralOn_sumChainW hU hUc (isIsospectralOn_iff.mp hBase).2.1 hx₀ hF_ne)

/-- Identity-base regeneration: `sumChainW W x₀ C 1` reproduces `baseReciprocalExplicit`. -/
theorem sumChainW_one_eq_baseReciprocalExplicit {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W : ℝ → ℝ} (hW : ContinuousOn W U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {C : ℕ → ℝ × ℝ} (hC2 : (C 1).2 ≠ 0) :
    sumChainW W x₀ C 1 x = baseReciprocalExplicit W x₀ ((C 1).1 / (C 1).2) x := by
  have hd : HasDerivAt (polyChain W x₀ C 1) ((C 1).2 * Real.exp (-2 * antideriv x₀ W x)) x := by
    rw [show polyChain W x₀ C 1 = polyChainFactor W x₀ C 1 by
      ext y; rw [polyChain_succ, polyChain_zero, one_mul]]
    simpa only [polyChain_zero, inv_one, one_pow, one_mul] using
      hasDerivAt_polyChainFactor hU hUc hW hx₀ hx (n := 0) (by simp)
  rw [sumChainW_apply, logDeriv_apply, hd.deriv, show polyChain W x₀ C 1 x = (C 1).1 + (C 1).2 *
      antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ W u)) x by simp [polyChain_succ],
    baseReciprocalExplicit_apply, baseDenominator_apply]; congr 1; field_simp [hC2]

/-- Closed-form antiderivative identity for `polyChainFactor` at level `n + 1`. -/
theorem hasDerivAt_neg_inv_mul_polyChainFactor {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {C : ℕ → ℝ × ℝ} {n : ℕ}
    (hF_ne : ∀ j ∈ Finset.Icc 1 (n + 1), ∀ y ∈ U, polyChainFactor W₀₀ x₀ C j y ≠ 0)
    (hC2 : (C (n + 1)).2 ≠ 0) :
    HasDerivAt (fun y ↦ -((C (n + 1)).2 * polyChainFactor W₀₀ x₀ C (n + 1) y)⁻¹)
      ((polyChain W₀₀ x₀ C (n + 1) x)⁻¹ ^ 2 * Real.exp (-2 * antideriv x₀ W₀₀ x)) x := by
  have hFac := hF_ne (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩) x hx
  refine ((((hasDerivAt_polyChainFactor hU hUc hW₀₀ hx₀ hx (factor_ne_le hF_ne
    (Nat.le_succ n))).const_mul (C (n + 1)).2).inv (mul_ne_zero hC2 hFac)).neg).congr_deriv ?_
  rw [polyChain_succ]; field_simp [hC2, hFac]

/-! ### Shifted Product Erratum, Counterexample, Sharp Repair, and Corrected ODE -/

/-- Individual factor at index `i` in the shifted product $Q_m$. -/
def shiftedQFactor (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ) (i : ℕ)
    (x : ℝ) : ℝ :=
  C3 i + lam i * antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ (sumChainW W₀₀ x₀ C i) u)) x
/-- Defining formula for `shiftedQFactor`. -/
theorem shiftedQFactor_def (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ) (i : ℕ) :
    shiftedQFactor W₀₀ x₀ C lam C3 i = fun x ↦ C3 i + lam i *
      antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ (sumChainW W₀₀ x₀ C i) u)) x := by rfl
/-- Pointwise evaluation of `shiftedQFactor`. -/
@[simp, grind =]
theorem shiftedQFactor_apply (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ)
    (i : ℕ) (x : ℝ) : shiftedQFactor W₀₀ x₀ C lam C3 i x = C3 i + lam i *
      antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ (sumChainW W₀₀ x₀ C i) u)) x := by rfl

/-- Shifted product $Q_m(x) = \prod_{i=0}^m (C_{i3} + \lambda_i \int_{x_0}^x \dots)$. -/
def shiftedQChain (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ) (m : ℕ)
    (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range (m + 1), shiftedQFactor W₀₀ x₀ C lam C3 i x
/-- Defining formula for `shiftedQChain`. -/
theorem shiftedQChain_def (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ) (m : ℕ) :
    shiftedQChain W₀₀ x₀ C lam C3 m = fun x ↦
      ∏ i ∈ Finset.range (m + 1), shiftedQFactor W₀₀ x₀ C lam C3 i x := by rfl
/-- Pointwise evaluation of `shiftedQChain`. -/
@[simp, grind =]
theorem shiftedQChain_apply (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ)
    (m : ℕ) (x : ℝ) : shiftedQChain W₀₀ x₀ C lam C3 m x =
      ∏ i ∈ Finset.range (m + 1), shiftedQFactor W₀₀ x₀ C lam C3 i x := by rfl

/-- Shifted superpotential $\hat{W}_m(x) = \hat{W}_{m0}(x) + \logDeriv Q_m(x)$. -/
def shiftedSumW (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ) (m : ℕ)
    (x : ℝ) : ℝ :=
  sumChainW W₀₀ x₀ C m x + logDeriv (shiftedQChain W₀₀ x₀ C lam C3 m) x
/-- Defining formula for `shiftedSumW`. -/
theorem shiftedSumW_def (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ) (m : ℕ) :
    shiftedSumW W₀₀ x₀ C lam C3 m = fun x ↦
      sumChainW W₀₀ x₀ C m x + logDeriv (shiftedQChain W₀₀ x₀ C lam C3 m) x := by rfl
/-- Pointwise evaluation of `shiftedSumW`. -/
@[simp, grind =]
theorem shiftedSumW_apply (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ)
    (m : ℕ) (x : ℝ) : shiftedSumW W₀₀ x₀ C lam C3 m x =
      sumChainW W₀₀ x₀ C m x + logDeriv (shiftedQChain W₀₀ x₀ C lam C3 m) x := by rfl

/-- Expansion of `shiftedSumW` into base, `polyChain`, and `shiftedQChain` terms. -/
theorem shiftedSumW_eq_add_logDeriv (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ)
    (m : ℕ) (x : ℝ) : shiftedSumW W₀₀ x₀ C lam C3 m x = W₀₀ x +
      logDeriv (polyChain W₀₀ x₀ C m) x + logDeriv (shiftedQChain W₀₀ x₀ C lam C3 m) x := by
  rw [shiftedSumW_apply, sumChainW_apply]

/-- At `m = 0` with `lam 0 = 1`, `shiftedSumW` reduces to `baseReciprocalExplicit`. -/
theorem shiftedSumW_zero_eq_baseReciprocalExplicit {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    (C : ℕ → ℝ × ℝ) {lam : ℕ → ℝ} (hlam0 : lam 0 = 1) (C3 : ℕ → ℝ) :
    shiftedSumW W₀₀ x₀ C lam C3 0 x = baseReciprocalExplicit W₀₀ x₀ (C3 0) x := by
  have hd : HasDerivAt (baseDenominator W₀₀ x₀ (C3 0)) (Real.exp (-2 * antideriv x₀ W₀₀ x))
      x := ((hasDerivAt_const_add_const_mul_integral hU hUc (differentiableOn_antideriv hU hUc
        hW₀₀ hx₀).continuousOn (C3 0) 1 hx₀ hx).congr_of_eventuallyEq (Eventually.of_forall
        fun y ↦ by simp [baseDenominator_apply])).congr_deriv (one_mul _)
  have hQ0 : shiftedQChain W₀₀ x₀ C lam C3 0 = baseDenominator W₀₀ x₀ (C3 0) := by
    ext y; rw [shiftedQChain_apply, Finset.prod_range_one, shiftedQFactor_apply, hlam0, one_mul,
      funext (sumChainW_zero W₀₀ x₀ C), baseDenominator_apply]
  rw [shiftedSumW_apply, sumChainW_zero, hQ0, logDeriv_apply, hd.deriv,
    baseReciprocalExplicit_apply]

/-- At `m = 0` with `lam 0 = 1`, `shiftedSumW` is isospectral to `W`. -/
theorem isIsospectralOn_shiftedSumW_zero {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W W₀₀ : ℝ → ℝ} (hBase : IsIsospectralOn U W W₀₀) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    (C : ℕ → ℝ × ℝ) {lam : ℕ → ℝ} (hlam0 : lam 0 = 1) (C3 : ℕ → ℝ)
    (hD_ne : ∀ x ∈ U, shiftedQFactor W₀₀ x₀ C lam C3 0 x ≠ 0) :
    IsIsospectralOn U W (shiftedSumW W₀₀ x₀ C lam C3 0) := by
  have hEq : EqOn (shiftedSumW W₀₀ x₀ C lam C3 0) (baseReciprocalExplicit W₀₀ x₀ (C3 0)) U :=
    fun _ hx ↦ shiftedSumW_zero_eq_baseReciprocalExplicit hU hUc
      (isIsospectralOn_iff.mp hBase).2.1.continuousOn hx₀ hx C hlam0 C3
  rcases isIsospectralOn_iff.mp (isIsospectralOn_baseReciprocalExplicit hU hUc hBase hx₀ (C3 0)
    fun x hx ↦ by simpa [shiftedQFactor_apply, hlam0, funext (sumChainW_zero W₀₀ x₀ C),
      baseDenominator_apply] using hD_ne x hx) with ⟨hW, hBd, hBe⟩
  exact isIsospectralOn_iff.mpr ⟨hW, hBd.congr hEq, fun x hx ↦ by
    rw [plusPotential_congr_open hU hEq hx, hBe hx]⟩

/-- Explicit smooth positive counterexample at `m = 1` on `U = Ioo (-1/4 : ℝ) 1`: all
denominators are strictly positive on `U`, yet `plusPotential W_hat 0 = 7 ≠ 1`. -/
theorem shiftedSumW_one_not_isospectral {C : ℕ → ℝ × ℝ} {C3 : ℕ → ℝ}
    (hC1 : C 1 = (1, 2)) (hC30 : C3 0 = 1) (hC31 : C3 1 = 1) :
    let U : Set ℝ := Set.Ioo (-1 / 4 : ℝ) 1
    let W : ℝ → ℝ := fun _ ↦ 1
    let lam : ℕ → ℝ := fun _ ↦ 1
    let W_hat := shiftedSumW W 0 C lam C3 1
    (∀ x ∈ U, 0 < polyChainFactor W 0 C 1 x) ∧
      (∀ x ∈ U, 0 < shiftedQFactor W 0 C lam C3 0 x) ∧
      (∀ x ∈ U, 0 < shiftedQFactor W 0 C lam C3 1 x) ∧
      plusPotential W_hat 0 = 7 ∧ plusPotential W 0 = 1 ∧ ¬ IsIsospectralOn U W W_hat := by
  intro U W lam W_hat
  have hUo : IsOpen U := isOpen_Ioo; have hUc : Convex ℝ U := convex_Ioo (-1 / 4 : ℝ) 1
  have hWc : ContinuousOn W U := continuousOn_const
  have h0U : (0 : ℝ) ∈ U := by simp only [U, Set.mem_Ioo]; norm_num
  have hint1 (x : ℝ) : antideriv 0 W x = x := by simp [antideriv_apply, W]
  have hint_exp (x : ℝ) : antideriv 0 (fun u ↦ Real.exp (-2 * u)) x =
      (1 - Real.exp (-2 * x)) / 2 := by
    have hd (u : ℝ) : HasDerivAt (fun v ↦ -Real.exp (-2 * v) / 2) (Real.exp (-2 * u)) u :=
      (((hasDerivAt_id u).const_mul (-2)).exp.neg.div_const 2).congr_deriv (by dsimp; ring)
    rw [antideriv_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
      (Continuous.intervalIntegrable (by fun_prop) 0 x)]
    simp only [mul_zero, Real.exp_zero]; ring
  have hPF1 (x : ℝ) : polyChainFactor W 0 C 1 x = 2 - Real.exp (-2 * x) := by
    simp only [polyChainFactor_apply, hC1, Nat.sub_self, polyChain_zero, inv_one, one_pow,
      one_mul, hint1, hint_exp]; ring
  have hQF0 (x : ℝ) : shiftedQFactor W 0 C lam C3 0 x = (3 - Real.exp (-2 * x)) / 2 := by
    simp only [shiftedQFactor_apply, hC30, funext (sumChainW_zero W 0 C), hint1, hint_exp,
      lam, one_mul]; ring
  have hexp_lt : ∀ x ∈ U, Real.exp (-2 * x) < 5 / 3 := fun x hx ↦ by
    have hlt : Real.exp (1 / 2 : ℝ) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hhalf : Real.exp (1 / 2 : ℝ) < 5 / 3 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact lt_trans (Real.exp_lt_exp.mpr (by linarith [hx.1])) hhalf
  have hPF1p : ∀ x ∈ U, 0 < polyChainFactor W 0 C 1 x := fun x hx ↦ by
    rw [hPF1 x]; linarith [hexp_lt x hx]
  have hQF0p : ∀ x ∈ U, 0 < shiftedQFactor W 0 C lam C3 0 x := fun x hx ↦ by
    rw [hQF0 x]; linarith [hexp_lt x hx]
  have hF1ne : ∀ j ∈ Finset.Icc 1 1, ∀ y ∈ U, polyChainFactor W 0 C j y ≠ 0 := fun j hj y hy ↦
    (Finset.mem_Icc.mp hj |> fun h ↦ show j = 1 by omega) ▸ (hPF1p y hy).ne'
  have hQF1 (x : ℝ) (hx : x ∈ U) :
      shiftedQFactor W 0 C lam C3 1 x = 3 / 2 - (2 * (2 - Real.exp (-2 * x)))⁻¹ := by
    have hsub := hUc.ordConnected.uIcc_subset h0U hx
    have hP0 : polyChain W 0 C 1 0 = 1 := by
      rw [polyChain_succ, polyChain_zero, one_mul, hPF1 0]
      norm_num
    rw [shiftedQFactor_apply, hC31, antideriv_apply, intervalIntegral.integral_congr fun u hu ↦ by
        simpa only [hP0, one_pow, one_mul] using exp_neg_two_antideriv_sumChainW hUo hUc hWc h0U
          (hsub hu) hF1ne, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦
        hasDerivAt_neg_inv_mul_polyChainFactor hUo hUc hWc h0U (hsub hu) hF1ne (by simp [hC1]))
        ((continuousOn_polyChainIntegrand hUo hUc hWc h0U (differentiableOn_polyChain hUo hUc
          hWc h0U hF1ne).continuousOn fun y hy ↦ polyChain_ne_zero_of_le hF1ne le_rfl hy).mono
          hsub).intervalIntegrable]
    simp only [lam, one_mul, hC1, hPF1 0, mul_zero, Real.exp_zero, hPF1 x]; norm_num; ring
  have hQF1p : ∀ x ∈ U, 0 < shiftedQFactor W 0 C lam C3 1 x := fun x hx ↦ by
    rw [hQF1 x hx]; have := inv_strictAnti₀ (by positivity)
      (by linarith [hexp_lt x hx] : (2 / 3 : ℝ) < 2 * (2 - Real.exp (-2 * x)))
    linarith [show (2 / 3 : ℝ)⁻¹ = 3 / 2 by norm_num]
  have hQ0d (x : ℝ) : HasDerivAt (shiftedQFactor W 0 C lam C3 0) (Real.exp (-2 * x)) x :=
    ((((hasDerivAt_id x).const_mul (-2)).exp.const_sub 3).div_const 2 |>.congr_deriv
      (by dsimp; ring)).congr_of_eventuallyEq (Eventually.of_forall hQF0)
  have hQ1d (x : ℝ) (hx : x ∈ U) : HasDerivAt (shiftedQFactor W 0 C lam C3 1)
      (Real.exp (-2 * x) / (2 - Real.exp (-2 * x)) ^ 2) x := by
    have hden : 2 - Real.exp (-2 * x) ≠ 0 := by linarith [hPF1 x, hPF1p x hx]
    have h1 : HasDerivAt (fun y ↦ 2 * (2 - Real.exp (-2 * y))) (4 * Real.exp (-2 * x)) x :=
      ((((hasDerivAt_id x).const_mul (-2)).exp.const_sub 2).const_mul 2).congr_deriv (by
        dsimp; ring)
    exact (((h1.inv (mul_ne_zero two_ne_zero hden)).const_sub (3 / 2 : ℝ)).congr_deriv
      (by field_simp [hden]; ring)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (hUo.mem_nhds hx) hQF1)
  let g : ℝ → ℝ := fun x ↦ (1 + 2 * Real.exp (-2 * x) / (2 - Real.exp (-2 * x))) +
    Real.exp (-2 * x) / ((3 - Real.exp (-2 * x)) / 2) +
    (Real.exp (-2 * x) / (2 - Real.exp (-2 * x)) ^ 2) / (3 / 2 - (2 * (2 - Real.exp (-2 * x)))⁻¹)
  have hWg : EqOn W_hat g U := fun x hx ↦ by
    have hd : HasDerivAt (polyChain W 0 C 1) (2 * Real.exp (-2 * x)) x :=
      ((((hasDerivAt_id x).const_mul (-2)).exp.const_sub 2).congr_deriv (by dsimp; ring)
        ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          rw [polyChain_succ, polyChain_zero, one_mul, hPF1 y]; rfl)
    simp only [W_hat, shiftedSumW_apply]
    rw [show shiftedQChain W 0 C lam C3 1 = shiftedQFactor W 0 C lam C3 0 *
        shiftedQFactor W 0 C lam C3 1 by ext y; simp [Finset.prod_range_succ],
      logDeriv_mul x (hQF0p x hx).ne' (hQF1p x hx).ne' (hQ0d x).differentiableAt
        (hQ1d x hx).differentiableAt, sumChainW_apply, logDeriv_apply, hd.deriv, polyChain_succ,
      polyChain_zero, one_mul, hPF1 x, logDeriv_apply, (hQ0d x).deriv, hQF0 x, logDeriv_apply,
      (hQ1d x hx).deriv, hQF1 x hx]; simp only [W, g]; ring
  have hDg : HasDerivAt g (-18 : ℝ) 0 := by
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x)) (-2 : ℝ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).exp
    have h2e := he.const_sub 2
    refine ((((he.const_mul 2).div h2e (by simp; norm_num) |>.const_add 1).add
      (he.div ((he.const_sub 3).div_const 2) (by simp; norm_num))).add ((he.div (h2e.pow 2)
      (by simp; norm_num)).div (((h2e.const_mul 2).inv (by simp; norm_num)).const_sub (3 / 2))
      (by simp; norm_num))).congr_deriv (by simp only [mul_zero, Real.exp_zero]; norm_num)
  have hPh : plusPotential W_hat 0 = 7 := by
    rw [plusPotential_apply, show W_hat 0 = 5 by rw [hWg h0U]; norm_num [g],
      (hDg.congr_of_eventuallyEq (eventuallyEq_of_mem (hUo.mem_nhds h0U) hWg)).deriv]; norm_num
  exact ⟨hPF1p, hQF0p, hQF1p, hPh, by simp [W, plusPotential_apply], fun hIso ↦ by
    have hEq0 := (isIsospectralOn_iff.mp hIso).2.2 h0U; rw [hPh] at hEq0
    simp only [W, plusPotential_apply, deriv_const', add_zero, one_pow] at hEq0; norm_num at hEq0⟩

/-- Sharp repair: shifting only the top-level (`i = m`) factor preserves isospectrality. -/
def topLevelShiftedSumW (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ)
    (m : ℕ) (x : ℝ) : ℝ :=
  sumChainW W₀₀ x₀ C m x + logDeriv (shiftedQFactor W₀₀ x₀ C lam C3 m) x
/-- Defining formula for `topLevelShiftedSumW`. -/
theorem topLevelShiftedSumW_def (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ) (m : ℕ) :
    topLevelShiftedSumW W₀₀ x₀ C lam C3 m = fun x ↦
      sumChainW W₀₀ x₀ C m x + logDeriv (shiftedQFactor W₀₀ x₀ C lam C3 m) x := by rfl
/-- Pointwise evaluation of `topLevelShiftedSumW`. -/
@[simp, grind =]
theorem topLevelShiftedSumW_apply (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ)
    (m : ℕ) (x : ℝ) : topLevelShiftedSumW W₀₀ x₀ C lam C3 m x =
      sumChainW W₀₀ x₀ C m x + logDeriv (shiftedQFactor W₀₀ x₀ C lam C3 m) x := by rfl

/-- At `m = 0`, `topLevelShiftedSumW` equals `shiftedSumW`. -/
theorem topLevelShiftedSumW_zero (W₀₀ : ℝ → ℝ) (x₀ : ℝ) (C : ℕ → ℝ × ℝ) (lam C3 : ℕ → ℝ) :
    topLevelShiftedSumW W₀₀ x₀ C lam C3 0 = shiftedSumW W₀₀ x₀ C lam C3 0 := by
  ext x; rw [topLevelShiftedSumW_apply, shiftedSumW_apply]; congr 2
  ext y; rw [shiftedQChain_apply, Finset.prod_range_one]

/-- Derivative of `shiftedQFactor` at index `i` on open convex `U`. -/
theorem hasDerivAt_shiftedQFactor {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {C : ℕ → ℝ × ℝ} (lam C3 : ℕ → ℝ) {i : ℕ}
    (hF_ne : ∀ j ∈ Finset.Icc 1 i, ∀ y ∈ U, polyChainFactor W₀₀ x₀ C j y ≠ 0) :
    HasDerivAt (shiftedQFactor W₀₀ x₀ C lam C3 i)
      (lam i * Real.exp (-2 * antideriv x₀ (sumChainW W₀₀ x₀ C i) x)) x := by
  simpa only [shiftedQFactor_def] using hasDerivAt_const_add_const_mul_integral hU hUc
    (differentiableOn_antideriv hU hUc (continuousOn_sumChainW hU hUc hW₀₀ hx₀ hF_ne)
      hx₀).continuousOn (C3 i) (lam i) hx₀ hx

/-- Isospectrality of `topLevelShiftedSumW` for arbitrary `m : ℕ` on open convex `U`. -/
theorem isIsospectralOn_topLevelShiftedSumW {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : DifferentiableOn ℝ W₀₀ U) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    {C : ℕ → ℝ × ℝ} (lam C3 : ℕ → ℝ) {m : ℕ}
    (hP_ne : ∀ j ∈ Finset.Icc 1 m, ∀ x ∈ U, polyChainFactor W₀₀ x₀ C j x ≠ 0)
    (hQ_ne : ∀ x ∈ U, shiftedQFactor W₀₀ x₀ C lam C3 m x ≠ 0) :
    IsIsospectralOn U W₀₀ (topLevelShiftedSumW W₀₀ x₀ C lam C3 m) := by
  have hWm := isIsospectralOn_sumChainW hU hUc hW₀₀ hx₀ hP_ne
  have hWc := (isIsospectralOn_iff.mp hWm).2.1.continuousOn
  have hQ (x) (hx : x ∈ U) : HasDerivAt (shiftedQFactor W₀₀ x₀ C lam C3 m)
      (lam m * Real.exp (-2 * antideriv x₀ (sumChainW W₀₀ x₀ C m) x)) x :=
    hasDerivAt_shiftedQFactor hU hUc hW₀₀.continuousOn hx₀ hx lam C3 hP_ne
  exact isIsospectralOn_of_exp_div hU (lam m) hW₀₀ hWm (fun x hx ↦
    hasDerivAt_antideriv hU hUc hWc hx₀ hx) hQ hQ_ne fun x hx ↦ by
    rw [topLevelShiftedSumW_apply, logDeriv_apply, (hQ x hx).deriv]

/-- Factor proportion when `lam ≡ 1` and `C3 i = (P_i x₀)^2 * (C (i + 1)).1 / (C (i + 1)).2`. -/
theorem shiftedQFactor_eq_const_mul_polyChainFactor {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {C : ℕ → ℝ × ℝ} {C3 : ℕ → ℝ} {i : ℕ}
    (hF_ne : ∀ j ∈ Finset.Icc 1 i, ∀ y ∈ U, polyChainFactor W₀₀ x₀ C j y ≠ 0)
    (hC2 : (C (i + 1)).2 ≠ 0)
    (hC3 : C3 i = (polyChain W₀₀ x₀ C i x₀) ^ 2 * (C (i + 1)).1 / (C (i + 1)).2) :
    shiftedQFactor W₀₀ x₀ C (fun _ ↦ 1) C3 i x =
      ((polyChain W₀₀ x₀ C i x₀) ^ 2 / (C (i + 1)).2) *
        polyChainFactor W₀₀ x₀ C (i + 1) x := by
  have hsub := hUc.ordConnected.uIcc_subset hx₀ hx
  have hInt : antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ (sumChainW W₀₀ x₀ C i) u)) x =
      (polyChain W₀₀ x₀ C i x₀) ^ 2 * antideriv x₀ (fun u ↦
        (polyChain W₀₀ x₀ C i u)⁻¹ ^ 2 * Real.exp (-2 * antideriv x₀ W₀₀ u)) x := by
    rw [antideriv_apply, intervalIntegral.integral_congr fun u hu ↦
        exp_neg_two_antideriv_sumChainW hU hUc hW₀₀ hx₀ (hsub hu) hF_ne,
      intervalIntegral.integral_const_mul, antideriv_apply]
  rw [shiftedQFactor_apply, one_mul, hInt, hC3, polyChainFactor_apply, Nat.add_sub_cancel]
  field_simp [hC2]

/-- Sharp `main.tex:213` comparison: for $\lambda \equiv 1$ and matched lower-level constants
`C3 i = (P_i x₀)^2 * (C (i + 1)).1 / (C (i + 1)).2` (`i < m`), `logDeriv Q_m` equals
`logDeriv P_m + logDeriv (shiftedQFactor ... m)`. -/
theorem logDeriv_shiftedQChain_eq_logDeriv_polyChain_add {U : Set ℝ} (hU : IsOpen U)
    (hUc : Convex ℝ U) {W₀₀ : ℝ → ℝ} (hW₀₀ : ContinuousOn W₀₀ U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U)
    (hx : x ∈ U) {C : ℕ → ℝ × ℝ} {C3 : ℕ → ℝ} {m : ℕ}
    (hF_ne : ∀ j ∈ Finset.Icc 1 m, ∀ y ∈ U, polyChainFactor W₀₀ x₀ C j y ≠ 0)
    (hQm_ne : shiftedQFactor W₀₀ x₀ C (fun _ ↦ 1) C3 m x ≠ 0)
    (hC2 : ∀ i < m, (C (i + 1)).2 ≠ 0)
    (hC3 : ∀ i < m, C3 i = (polyChain W₀₀ x₀ C i x₀) ^ 2 * (C (i + 1)).1 / (C (i + 1)).2) :
    logDeriv (shiftedQChain W₀₀ x₀ C (fun _ ↦ 1) C3 m) x =
      logDeriv (polyChain W₀₀ x₀ C m) x +
        logDeriv (shiftedQFactor W₀₀ x₀ C (fun _ ↦ 1) C3 m) x := by
  let lam : ℕ → ℝ := fun _ ↦ 1
  have hQ_ne (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
      shiftedQFactor W₀₀ x₀ C lam C3 i x ≠ 0 := by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) with him | rfl
    · rw [shiftedQFactor_eq_const_mul_polyChainFactor hU hUc hW₀₀ hx₀ hx
        (factor_ne_le hF_ne (Nat.le_of_lt him)) (hC2 i him) (hC3 i him)]
      exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 (polyChain_ne_zero_of_le hF_ne
        (Nat.le_of_lt him) hx₀)) (hC2 i him))
        (hF_ne (i + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos i, him⟩) x hx)
    · exact hQm_ne
  have hQ_diff (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
      DifferentiableAt ℝ (shiftedQFactor W₀₀ x₀ C lam C3 i) x :=
    (hasDerivAt_shiftedQFactor hU hUc hW₀₀ hx₀ hx lam C3
      (factor_ne_le hF_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).differentiableAt
  have hL_eq (i : ℕ) (him : i < m) :
      logDeriv (shiftedQFactor W₀₀ x₀ C lam C3 i) x =
        logDeriv (polyChainFactor W₀₀ x₀ C (i + 1)) x := by
    let c := (polyChain W₀₀ x₀ C i x₀) ^ 2 / (C (i + 1)).2
    have hc : c ≠ 0 := div_ne_zero
      (pow_ne_zero 2 (polyChain_ne_zero_of_le hF_ne (Nat.le_of_lt him) hx₀)) (hC2 i him)
    have hEq : EqOn (shiftedQFactor W₀₀ x₀ C lam C3 i)
        (fun y ↦ c * polyChainFactor W₀₀ x₀ C (i + 1) y) U := fun y hy ↦
      shiftedQFactor_eq_const_mul_polyChainFactor hU hUc hW₀₀ hx₀ hy
        (factor_ne_le hF_ne (Nat.le_of_lt him)) (hC2 i him) (hC3 i him)
    have hev := eventuallyEq_of_mem (hU.mem_nhds hx) hEq
    rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply, logDeriv_const_mul x c hc]
  have hSum : ∀ k, (∑ i ∈ Finset.range k, logDeriv (polyChainFactor W₀₀ x₀ C (i + 1)) x) =
      ∑ j ∈ Finset.Icc 1 k, logDeriv (polyChainFactor W₀₀ x₀ C j) x := fun k ↦ by
    induction k with
    | zero => simp
    | succ r ihr => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.le_add_left 1 r), ihr]
  rw [show shiftedQChain W₀₀ x₀ C lam C3 m = ∏ i ∈ Finset.range (m + 1),
        shiftedQFactor W₀₀ x₀ C lam C3 i by ext y; rw [Finset.prod_apply, shiftedQChain_apply],
    logDeriv_prod hQ_ne hQ_diff, Finset.sum_range_succ,
    Finset.sum_congr rfl (fun i hi ↦ hL_eq i (Finset.mem_range.mp hi)),
    hSum m, logDeriv_polyChain_eq_sum hU hUc hW₀₀ hx₀ hx hF_ne]

private lemma zero_base_pq_eval {C : ℕ → ℝ × ℝ} {C3 : ℕ → ℝ} {c0 : ℝ}
    (hC1 : C 1 = (1, 1)) (hC30 : C3 0 = c0) (hC31 : C3 1 = 1) (hc0 : 1 / 2 < c0) :
    let U : Set ℝ := Set.Ioi (-1 / 2 : ℝ)
    let W₀₀ : ℝ → ℝ := fun _ ↦ 0
    let lam : ℕ → ℝ := fun _ ↦ 1
    (∀ x, polyChainFactor W₀₀ 0 C 1 x = 1 + x) ∧
      (∀ x, polyChain W₀₀ 0 C 1 x = 1 + x) ∧
      (∀ x, shiftedQFactor W₀₀ 0 C lam C3 0 x = c0 + x) ∧
      (∀ x ∈ U, shiftedQFactor W₀₀ 0 C lam C3 1 x = 2 - (1 + x)⁻¹) ∧
      (∀ x ∈ U, 0 < polyChainFactor W₀₀ 0 C 1 x) ∧
      (∀ x ∈ U, 0 < shiftedQFactor W₀₀ 0 C lam C3 0 x) ∧
      (∀ x ∈ U, 0 < shiftedQFactor W₀₀ 0 C lam C3 1 x) := by
  intro U W₀₀ lam
  have hUo : IsOpen U := isOpen_Ioi; have hUc : Convex ℝ U := convex_Ioi (-1 / 2 : ℝ)
  have hWc : ContinuousOn W₀₀ U := continuousOn_const
  have h0U : (0 : ℝ) ∈ U := by simp only [U, Set.mem_Ioi]; norm_num
  have hPF1 (x : ℝ) : polyChainFactor W₀₀ 0 C 1 x = 1 + x := by
    simp [polyChainFactor_apply, hC1, W₀₀]
  have hP1 (x : ℝ) : polyChain W₀₀ 0 C 1 x = 1 + x := by
    simp [polyChain_succ, hC1, W₀₀]
  have hQF0 (x : ℝ) : shiftedQFactor W₀₀ 0 C lam C3 0 x = c0 + x := by
    simp [shiftedQFactor_apply, hC30, funext (sumChainW_zero W₀₀ 0 C), lam, W₀₀]
  have hPF1p : ∀ x ∈ U, 0 < polyChainFactor W₀₀ 0 C 1 x := fun x (hx : (-1 / 2 : ℝ) < x) ↦ by
    rw [hPF1]; linarith
  have hQF0p : ∀ x ∈ U, 0 < shiftedQFactor W₀₀ 0 C lam C3 0 x :=
    fun x (hx : (-1 / 2 : ℝ) < x) ↦ by rw [hQF0]; linarith
  have hF1ne : ∀ j ∈ Finset.Icc 1 1, ∀ y ∈ U, polyChainFactor W₀₀ 0 C j y ≠ 0 :=
    fun j hj y hy ↦ (show j = 1 by have := Finset.mem_Icc.mp hj; omega) ▸ (hPF1p y hy).ne'
  have hQF1 (x : ℝ) (hx : x ∈ U) : shiftedQFactor W₀₀ 0 C lam C3 1 x = 2 - (1 + x)⁻¹ := by
    have hsub := hUc.ordConnected.uIcc_subset h0U hx
    have hP0 : polyChain W₀₀ 0 C 1 0 = 1 := by rw [hP1]; norm_num
    rw [shiftedQFactor_apply, hC31, antideriv_apply, intervalIntegral.integral_congr (fun u hu ↦
        by simpa only [hP0, one_pow, one_mul] using
          exp_neg_two_antideriv_sumChainW hUo hUc hWc h0U (hsub hu) hF1ne),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦
        hasDerivAt_neg_inv_mul_polyChainFactor hUo hUc hWc h0U (hsub hu) hF1ne (by simp [hC1]))
        ((continuousOn_polyChainIntegrand hUo hUc hWc h0U (differentiableOn_polyChain hUo hUc
          hWc h0U hF1ne).continuousOn fun y hy ↦ polyChain_ne_zero_of_le hF1ne le_rfl hy).mono
          hsub).intervalIntegrable]
    simp only [lam, one_mul, hC1, hPF1, add_zero, inv_one]; ring
  have hQF1p : ∀ x ∈ U, 0 < shiftedQFactor W₀₀ 0 C lam C3 1 x := fun x hx ↦ by
    rw [hQF1 x hx]
    have hlt : (1 + x)⁻¹ < (1 / 2 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) (by have : (-1 / 2 : ℝ) < x := hx; linarith)
    linarith [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
  exact ⟨hPF1, hP1, hQF0, hQF1, hPF1p, hQF0p, hQF1p⟩

/-- Literal derivative counterexample (`main.tex:213`): on `U = Ioi (-1 / 2 : ℝ)` with
`W₀₀ ≡ 0`, `lam ≡ 1`, `C 1 = (1, 1)`, and matched constants `C3 0 = 1`, `C3 1 = 1`, every
factor of $P_1$ and $Q_1$ is strictly positive on `U`, yet `deriv Q_1 1` differs from both
`deriv P_1 1 + deriv (shiftedQFactor ... 1) 1` and
`deriv P_1 1 + shiftedQFactor ... 0 1 * deriv (shiftedQFactor ... 1) 1`. -/
theorem deriv_shiftedQChain_one_ne_add_deriv {C : ℕ → ℝ × ℝ} {C3 : ℕ → ℝ}
    (hC1 : C 1 = (1, 1)) (hC30 : C3 0 = 1) (hC31 : C3 1 = 1) :
    let U : Set ℝ := Set.Ioi (-1 / 2 : ℝ)
    let W₀₀ : ℝ → ℝ := fun _ ↦ 0
    let lam : ℕ → ℝ := fun _ ↦ 1
    (∀ x ∈ U, 0 < polyChainFactor W₀₀ 0 C 1 x) ∧
      (∀ x ∈ U, 0 < shiftedQFactor W₀₀ 0 C lam C3 0 x) ∧
      (∀ x ∈ U, 0 < shiftedQFactor W₀₀ 0 C lam C3 1 x) ∧
      (∀ i < 1, C3 i = (polyChain W₀₀ 0 C i 0) ^ 2 * (C (i + 1)).1 / (C (i + 1)).2) ∧
      deriv (shiftedQChain W₀₀ 0 C lam C3 1) 1 ≠
        deriv (polyChain W₀₀ 0 C 1) 1 + deriv (shiftedQFactor W₀₀ 0 C lam C3 1) 1 ∧
      deriv (shiftedQChain W₀₀ 0 C lam C3 1) 1 ≠ deriv (polyChain W₀₀ 0 C 1) 1 +
        shiftedQFactor W₀₀ 0 C lam C3 0 1 * deriv (shiftedQFactor W₀₀ 0 C lam C3 1) 1 := by
  intro U W₀₀ lam
  rcases zero_base_pq_eval hC1 hC30 hC31 (by norm_num) with
    ⟨hPF1, hP1, hQF0, hQF1, hPF1p, hQF0p, hQF1p⟩
  have h1U : (1 : ℝ) ∈ U := by simp only [U, Set.mem_Ioi]; norm_num
  have hDP1 : deriv (polyChain W₀₀ 0 C 1) 1 = 1 :=
    (((hasDerivAt_id (1 : ℝ)).const_add 1).congr_of_eventuallyEq (Eventually.of_forall hP1)).deriv
  have hDQ1f : deriv (shiftedQFactor W₀₀ 0 C lam C3 1) 1 = 1 / 4 := by
    have hd := ((((hasDerivAt_id (1 : ℝ)).const_add 1).inv (by norm_num)).const_sub
      2).congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds h1U) hQF1)
    rw [hd.deriv]; norm_num
  have hQ_eq : EqOn (shiftedQChain W₀₀ 0 C lam C3 1) (fun x ↦ 1 + 2 * x) U := fun x hx ↦ by
    have hne : 1 + x ≠ 0 := by rw [← hPF1]; exact (hPF1p x hx).ne'
    rw [shiftedQChain_apply, Finset.prod_range_succ, Finset.prod_range_one, hQF0 x, hQF1 x hx]
    field_simp [hne]; ring
  have hDQ1 : deriv (shiftedQChain W₀₀ 0 C lam C3 1) 1 = 2 := by
    have hd := ((((hasDerivAt_id (1 : ℝ)).const_mul 2).const_add 1).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds h1U) hQ_eq)).deriv
    simpa using hd
  have hMatch : ∀ i < 1, C3 i =
      (polyChain W₀₀ 0 C i 0) ^ 2 * (C (i + 1)).1 / (C (i + 1)).2 := by
    intro i hi; have : i = 0 := by omega
    subst this; simp [hC30, hC1]
  rw [hDQ1, hDP1, hDQ1f, hQF0 1]
  exact ⟨hPF1p, hQF0p, hQF1p, hMatch, by norm_num, by norm_num⟩

/-- General-constant `logDeriv` counterexample (`main.tex:213`): on `U = Ioi (-1 / 2 : ℝ)` with
`W₀₀ ≡ 0`, `lam ≡ 1`, `C 1 = (1, 1)`, `C3 0 = 2`, `C3 1 = 1`, every factor is strictly positive
on `U`, yet `logDeriv Q_1 0 = 3 / 2 ≠ 2 = logDeriv P_1 0 + logDeriv (shiftedQFactor ... 1) 0`. -/
theorem logDeriv_shiftedQChain_one_ne_add_general {C : ℕ → ℝ × ℝ} {C3 : ℕ → ℝ}
    (hC1 : C 1 = (1, 1)) (hC30 : C3 0 = 2) (hC31 : C3 1 = 1) :
    let U : Set ℝ := Set.Ioi (-1 / 2 : ℝ)
    let W₀₀ : ℝ → ℝ := fun _ ↦ 0
    let lam : ℕ → ℝ := fun _ ↦ 1
    (∀ x ∈ U, 0 < polyChainFactor W₀₀ 0 C 1 x) ∧
      (∀ x ∈ U, 0 < shiftedQFactor W₀₀ 0 C lam C3 0 x) ∧
      (∀ x ∈ U, 0 < shiftedQFactor W₀₀ 0 C lam C3 1 x) ∧
      logDeriv (shiftedQChain W₀₀ 0 C lam C3 1) 0 = 3 / 2 ∧
      logDeriv (polyChain W₀₀ 0 C 1) 0 + logDeriv (shiftedQFactor W₀₀ 0 C lam C3 1) 0 = 2 ∧
      logDeriv (shiftedQChain W₀₀ 0 C lam C3 1) 0 ≠
        logDeriv (polyChain W₀₀ 0 C 1) 0 + logDeriv (shiftedQFactor W₀₀ 0 C lam C3 1) 0 := by
  intro U W₀₀ lam
  rcases zero_base_pq_eval hC1 hC30 hC31 (by norm_num) with
    ⟨_, hP1, hQF0, hQF1, hPF1p, hQF0p, hQF1p⟩
  have h0U : (0 : ℝ) ∈ U := by simp only [U, Set.mem_Ioi]; norm_num
  have hdP1 : HasDerivAt (polyChain W₀₀ 0 C 1) 1 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add 1).congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall hP1)
  have hdQ0 : HasDerivAt (shiftedQFactor W₀₀ 0 C lam C3 0) 1 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add 2).congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall hQF0)
  have hdQ1 : HasDerivAt (shiftedQFactor W₀₀ 0 C lam C3 1) 1 0 :=
    (((((hasDerivAt_id (0 : ℝ)).const_add 1).inv (by norm_num)).const_sub 2).congr_deriv
      (by norm_num)).congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds h0U) hQF1)
  have hLP1 : logDeriv (polyChain W₀₀ 0 C 1) 0 = 1 := by
    rw [logDeriv_apply, hdP1.deriv, hP1 0]; norm_num
  have hLQ0 : logDeriv (shiftedQFactor W₀₀ 0 C lam C3 0) 0 = 1 / 2 := by
    rw [logDeriv_apply, hdQ0.deriv, hQF0 0]; norm_num
  have hLQ1f : logDeriv (shiftedQFactor W₀₀ 0 C lam C3 1) 0 = 1 := by
    rw [logDeriv_apply, hdQ1.deriv, hQF1 0 h0U]; norm_num
  have hLQ1 : logDeriv (shiftedQChain W₀₀ 0 C lam C3 1) 0 = 3 / 2 := by
    rw [show shiftedQChain W₀₀ 0 C lam C3 1 = shiftedQFactor W₀₀ 0 C lam C3 0 *
          shiftedQFactor W₀₀ 0 C lam C3 1 by
        ext y; simp [shiftedQChain_apply, Finset.prod_range_succ],
      logDeriv_mul 0 (hQF0p 0 h0U).ne' (hQF1p 0 h0U).ne' hdQ0.differentiableAt
        hdQ1.differentiableAt, hLQ0, hLQ1f]
    norm_num
  exact ⟨hPF1p, hQF0p, hQF1p, hLQ1, by rw [hLP1, hLQ1f]; norm_num,
    by rw [hLQ1, hLP1, hLQ1f]; norm_num⟩

/-- Corrected reciprocal linear ODE
$X_n'(x) = (\logDeriv W(x) + 2 \hat{W}_{n0}(x)) X_n(x) + \lambda_n W(x)$ within `U`. -/
def IsSumReciprocalLinearSolOn (W : ℝ → ℝ) (lam : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (n : ℕ)
    (X_n : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ x ∈ U, HasDerivWithinAt X_n
    ((logDeriv W x + 2 * sumDeform W lam F n x) * X_n x + lam n * W x) U x
/-- Defining formula for `IsSumReciprocalLinearSolOn`. -/
theorem isSumReciprocalLinearSolOn_def (W : ℝ → ℝ) (lam : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (n : ℕ)
    (X_n : ℝ → ℝ) (U : Set ℝ) : IsSumReciprocalLinearSolOn W lam F n X_n U =
      (∀ x ∈ U, HasDerivWithinAt X_n
        ((logDeriv W x + 2 * sumDeform W lam F n x) * X_n x + lam n * W x) U x) := by rfl
/-- Characterization of `IsSumReciprocalLinearSolOn`. -/
@[simp, grind =]
theorem isSumReciprocalLinearSolOn_iff {W : ℝ → ℝ} {lam : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {n : ℕ}
    {X_n : ℝ → ℝ} {U : Set ℝ} : IsSumReciprocalLinearSolOn W lam F n X_n U ↔
      ∀ x ∈ U, HasDerivWithinAt X_n
        ((logDeriv W x + 2 * sumDeform W lam F n x) * X_n x + lam n * W x) U x := by exact Iff.rfl

/-- Corrected reciprocal linearization equivalence at level `n`. -/
theorem isSumRiccatiStepOn_add_inv_iff {W : ℝ → ℝ} {lam : ℕ → ℝ} (hlam0 : lam 0 = 1)
    {F : ℕ → ℝ → ℝ} {n : ℕ} {X_n : ℝ → ℝ} {U : Set ℝ}
    (hFn : IsSumRiccatiStepOn W lam F n U) (hXn : ∀ x ∈ U, X_n x ≠ 0) :
    IsSumRiccatiStepOn W lam (Function.update F n (fun x ↦ F n x + (X_n x)⁻¹)) n U ↔
      IsSumReciprocalLinearSolOn W lam F n X_n U := by
  cases n with
  | zero =>
    simp only [isSumRiccatiStepOn_zero, Function.update_self] at hFn ⊢
    rw [isBaseRiccatiSolOn_add_inv_iff hFn hXn, isBaseReciprocalLinearSolOn_iff,
      isSumReciprocalLinearSolOn_iff]
    exact forall₂_congr fun x _ ↦ by simp only [sumDeform_zero hlam0, hlam0, one_mul, mul_assoc]
  | succ k =>
    simp only [isSumRiccatiStepOn_succ, Function.update_self,
      sumDeform_update_of_lt (Nat.lt_succ_self k)] at hFn ⊢
    rw [ODE.isRiccatiSolOn_add_inv_iff hFn hXn, isSumReciprocalLinearSolOn_iff]
    exact forall₂_congr fun x _ ↦ by rw [show -(-(logDeriv W x + 2 * sumDeform W lam F k x) +
        2 * -(lam (k + 1) * W x) * F (k + 1) x) * X_n x - -(lam (k + 1) * W x) =
      (logDeriv W x + 2 * sumDeform W lam F (k + 1) x) * X_n x + lam (k + 1) * W x by
      rw [sumDeform_succ]; ring]

/-- Explicit solution $X_n(x)$ to the corrected level-`n` reciprocal linear ODE. -/
def sumReciprocalX (W : ℝ → ℝ) (lam : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (n : ℕ) (x₀ C_n3 x : ℝ) : ℝ :=
  W x * Real.exp (2 * antideriv x₀ (sumDeform W lam F n) x) *
    (C_n3 + lam n * antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ (sumDeform W lam F n) u)) x)
/-- Defining formula for `sumReciprocalX`. -/
theorem sumReciprocalX_def (W : ℝ → ℝ) (lam : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (n : ℕ) (x₀ C_n3 : ℝ) :
    sumReciprocalX W lam F n x₀ C_n3 = fun x ↦ W x * Real.exp (2 * antideriv x₀
      (sumDeform W lam F n) x) * (C_n3 + lam n *
        antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ (sumDeform W lam F n) u)) x) := by rfl
/-- Pointwise evaluation of `sumReciprocalX`. -/
@[simp, grind =]
theorem sumReciprocalX_apply (W : ℝ → ℝ) (lam : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (n : ℕ)
    (x₀ C_n3 x : ℝ) : sumReciprocalX W lam F n x₀ C_n3 x = W x * Real.exp (2 * antideriv x₀
      (sumDeform W lam F n) x) * (C_n3 + lam n *
        antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ (sumDeform W lam F n) u)) x) := by rfl

/-- `sumReciprocalX` solves the corrected reciprocal linear ODE on open convex `U`. -/
theorem isSumReciprocalLinearSolOn_sumReciprocalX {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W : ℝ → ℝ} (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0)
    (lam : ℕ → ℝ) {F : ℕ → ℝ → ℝ} {n : ℕ} (hF : ∀ i ≤ n, DifferentiableOn ℝ (F i) U)
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) (C_n3 : ℝ) :
    IsSumReciprocalLinearSolOn W lam F n (sumReciprocalX W lam F n x₀ C_n3) U := fun x hx ↦ by
  set Wn := sumDeform W lam F n; have hWn := (differentiableOn_sumDeform hW lam hF).continuousOn
  refine (((hW.differentiableAt (hU.mem_nhds hx)).hasDerivAt.mul ((hasDerivAt_antideriv hU hUc
    hWn hx₀ hx).const_mul 2).exp).mul (hasDerivAt_const_add_const_mul_integral hU hUc
    (differentiableOn_antideriv hU hUc hWn hx₀).continuousOn C_n3 (lam n) hx₀
    hx)).hasDerivWithinAt.congr_deriv ?_
  simp only [sumReciprocalX_apply, logDeriv_apply, Pi.mul_apply]
  rw [show -2 * antideriv x₀ Wn x = -(2 * antideriv x₀ Wn x) by ring, Real.exp_neg]
  field_simp [hW_ne x hx, Real.exp_ne_zero]; ring

/-- Corrected level-`n` deformation shift carrying `lam n * F n x * W x` on both sides. -/
theorem lam_mul_add_inv_sumReciprocalX_eq {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W : ℝ → ℝ} (hW : ContinuousOn W U) {lam : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {n : ℕ}
    (hF : ∀ i ≤ n, ContinuousOn (F i) U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    (hWx : W x ≠ 0) (C_n3 : ℝ) :
    lam n * (F n x + (sumReciprocalX W lam F n x₀ C_n3 x)⁻¹) * W x =
      lam n * F n x * W x + logDeriv (fun y ↦ C_n3 + lam n *
        antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ (sumDeform W lam F n) u)) y) x := by
  set Wn := sumDeform W lam F n
  have hWn : ContinuousOn Wn U := (continuousOn_finsetSum _ fun i hi ↦ continuousOn_const.mul
    (hF i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).mul hW
  let D := C_n3 + lam n * antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ Wn u)) x
  rw [logDeriv_apply, (hasDerivAt_const_add_const_mul_integral hU hUc (differentiableOn_antideriv
    hU hUc hWn hx₀).continuousOn C_n3 (lam n) hx₀ hx).deriv, sumReciprocalX_apply]
  change lam n * (F n x + (W x * Real.exp (2 * antideriv x₀ Wn x) * D)⁻¹) * W x =
    lam n * F n x * W x + lam n * Real.exp (-2 * antideriv x₀ Wn x) / D
  by_cases hD0 : D = 0
  · simp [hD0]
  · rw [show -2 * antideriv x₀ Wn x = -(2 * antideriv x₀ Wn x) by ring, Real.exp_neg]
    field_simp [hWx, Real.exp_ne_zero, hD0]

end Papers.arxiv_1208_1243
end
