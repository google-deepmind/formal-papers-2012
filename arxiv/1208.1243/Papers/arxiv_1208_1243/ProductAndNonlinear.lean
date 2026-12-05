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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Recursive Product, Polynomial, Real-Power, and Functional Deformations

Formalization of Sections 3.2 and 4 of `arXiv:1208.1243v1`: recursive product deformations,
integer- and real-power polynomial deformations, and general functional deformations under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1208_1243.productDeform`, `Papers.arxiv_1208_1243.IsProductRiccatiStepOn`,
  `Papers.arxiv_1208_1243.isProductRiccatiHierarchy_iff_isospectral`,
  `Papers.arxiv_1208_1243.productSubstitution`,
  `Papers.arxiv_1208_1243.isProductRiccatiStepOn_substitution_iff`: product deformation chain.
* `Papers.arxiv_1208_1243.polyDeform`, `Papers.arxiv_1208_1243.realPowerDeform`,
  `Papers.arxiv_1208_1243.IsPolyRiccatiSolOn`,
  `Papers.arxiv_1208_1243.IsRealPowerRiccatiSolOn`,
  `Papers.arxiv_1208_1243.isPolyRiccatiSolOn_substitution_iff`,
  `Papers.arxiv_1208_1243.isRealPowerRiccatiSolOn_substitution_iff`: power deformations.
* `Papers.arxiv_1208_1243.functionalDeform`,
  `Papers.arxiv_1208_1243.IsFunctionalRiccatiSolOn`,
  `Papers.arxiv_1208_1243.isFunctionalRiccatiSolOn_one_iff`,
  `Papers.arxiv_1208_1243.functionalRiccati_one_ne_self_counterexample`,
  `Papers.arxiv_1208_1243.functionalReciprocalZ0`,
  `Papers.arxiv_1208_1243.functionalDeform_add_inv_Z0_substitution_eq`: functional deformations.

## Source correspondence

* `main.tex:219-245` (Eqs. (29)–(32)): `productDeform`, `IsProductRiccatiStepOn`,
  `isProductRiccatiHierarchy_iff_isospectral`, `productSubstitution`, `productDeform_collapse`,
  `isProductRiccatiStepOn_substitution_iff`.
* `main.tex:246-265` (Eqs. (33)–(36)): `polyDeform`, `realPowerDeform`, `IsPolyRiccatiSolOn`,
  `IsRealPowerRiccatiSolOn`, `isPolyRiccatiSolOn_iff_isospectral`,
  `isRealPowerRiccatiSolOn_iff_isospectral`, `polySubstitution`, `realPowerSubstitution`,
  `polyDeform_polySubstitution_eq`, `realPowerDeform_realPowerSubstitution_eq`,
  `isPolyRiccatiSolOn_substitution_iff`, `isRealPowerRiccatiSolOn_substitution_iff`.
* `main.tex:266-291` (Eqs. (37)–(42)): `functionalDeform`, `IsFunctionalRiccatiSolOn`,
  `isFunctionalRiccatiSolOn_iff_isospectral`, `isFunctionalRiccatiSolOn_one_iff`,
  `functionalRiccati_one_ne_self_counterexample`, `functionalSubstitution`,
  `isFunctionalRiccatiSolOn_substitution_iff`, `functionalReciprocalZ0`,
  `IsFunctionalReciprocalLinearSolOn`, `isFunctionalRiccatiSolOn_add_inv_iff`,
  `isFunctionalReciprocalLinearSolOn_functionalReciprocalZ0`, `functionalDeform_add_inv_Z0_eq`,
  `baseReciprocalExplicit_functionalDeform_substitution`,
  `functionalDeform_add_inv_Z0_substitution_eq`.

## Formalization notes

* `main.tex:274`: The paper asserts that $H_0(x) = 1$ does not solve Eq. (38) unless
  $\mathcal{F}(W) = W$. The exact condition is isospectrality `IsIsospectralOn U W G`
  (`isFunctionalRiccatiSolOn_one_iff`), which holds for `W = fun _ ↦ 1`, `G = fun _ ↦ -1`
  (`functionalRiccati_one_ne_self_counterexample`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1208_1243

private lemma mul_riccati_iff_isospectral {U : Set ℝ} (hU : IsOpen U) {W G H : ℝ → ℝ}
    (hW : DifferentiableOn ℝ W U) (hG : DifferentiableOn ℝ G U)
    (hG_ne : ∀ x ∈ U, G x ≠ 0) (hH : DifferentiableOn ℝ H U) :
    ODE.IsRiccatiSolOn (fun x ↦ (G x)⁻¹ * plusPotential W x) (fun x ↦ -logDeriv G x)
        (fun x ↦ -G x) H U ↔
      IsIsospectralOn U W (fun x ↦ H x * G x) := by
  rw [ODE.isRiccatiSolOn_iff, isIsospectralOn_iff]
  have hHG : DifferentiableOn ℝ (fun x ↦ H x * G x) U := fun x hx ↦
    ((hH.differentiableAt (hU.mem_nhds hx)).mul
      (hG.differentiableAt (hU.mem_nhds hx))).differentiableWithinAt
  refine ⟨fun h ↦ ⟨hW, hHG, fun x hx ↦ ?_⟩, fun ⟨_, _, hEq⟩ x hx ↦ ?_⟩
  · have hProd := ((h x hx).hasDerivAt (hU.mem_nhds hx)).fun_mul
      (hG.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    simp only [plusPotential_apply, logDeriv_apply, hProd.deriv]
    field_simp [hG_ne x hx]
    ring
  · have hHx := (hH.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have hProd := hHx.fun_mul (hG.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have hEq_at := hEq hx
    simp only [plusPotential_apply, hProd.deriv] at hEq_at
    refine hHx.hasDerivWithinAt.congr_deriv ?_
    rw [plusPotential_apply, logDeriv_apply]
    field_simp [hG_ne x hx]
    linarith

private lemma zero_riccati_iff_deriv {U : Set ℝ} (hU : IsOpen U) {a₁ a₂ F : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F U) :
    ODE.IsRiccatiSolOn 0 a₁ a₂ F U ↔
      ∀ x ∈ U, deriv F x - a₁ x * F x - a₂ x * F x ^ 2 = 0 := by
  rw [ODE.isRiccatiSolOn_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hd := (h x hx).hasDerivAt (hU.mem_nhds hx)
    simp only [Pi.zero_apply, zero_add] at hd
    linarith [hd.deriv]
  · refine (hF.differentiableAt (hU.mem_nhds hx)).hasDerivAt.hasDerivWithinAt.congr_deriv ?_
    simp only [Pi.zero_apply, zero_add]
    linarith [h x hx]

private lemma isIsospectralOn_congr_right_open {U : Set ℝ} (hU : IsOpen U)
    {W W₁ W₂ : ℝ → ℝ} (hW : DifferentiableOn ℝ W U)
    (hW₁ : DifferentiableOn ℝ W₁ U) (hW₂ : DifferentiableOn ℝ W₂ U) (hEq : EqOn W₁ W₂ U) :
    IsIsospectralOn U W W₁ ↔ IsIsospectralOn U W W₂ := by
  simp only [isIsospectralOn_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ ⟨hW, hW₂, fun x hx ↦ ?_⟩, fun ⟨_, _, h⟩ ↦ ⟨hW, hW₁, fun x hx ↦ ?_⟩⟩
  · rw [← plusPotential_congr_open hU hEq hx, h hx]
  · rw [plusPotential_congr_open hU hEq hx, h hx]

/-! ### Recursive Product Deformations -/

/-- Recursive product superpotential $\hat{W}_{m0}(x) = (\prod_{i=0}^m F_{i0}(x)) W(x)$. -/
def productDeform (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (∏ i ∈ Finset.range (m + 1), F i x) * W x

/-- Function-level defining formula for `productDeform`. -/
theorem productDeform_def (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ) (m : ℕ) :
    productDeform F W m = fun x ↦ (∏ i ∈ Finset.range (m + 1), F i x) * W x := by rfl

/-- Pointwise evaluation of `productDeform`. -/
@[simp, grind =]
theorem productDeform_apply (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    productDeform F W m x = (∏ i ∈ Finset.range (m + 1), F i x) * W x := by rfl

/-- Base step of `productDeform` at index `0`. -/
theorem productDeform_zero (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ) (x : ℝ) :
    productDeform F W 0 x = F 0 x * W x := by
  rw [productDeform_apply, show (0 : ℕ) + 1 = 1 from rfl, Finset.range_one, Finset.prod_singleton]

/-- Relation between `productDeform` at index `0` and `multiplicativeDeform`. -/
theorem productDeform_zero_eq_multiplicativeDeform (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ) :
    productDeform F W 0 = multiplicativeDeform (F 0) W := by
  ext x; rw [productDeform_zero, multiplicativeDeform_apply]

/-- Recursive step `productDeform F W (m + 1) x = F (m + 1) x * productDeform F W m x`. -/
theorem productDeform_succ (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    productDeform F W (m + 1) x = F (m + 1) x * productDeform F W m x := by
  simp only [productDeform_apply, Finset.prod_range_succ]; ring

private lemma differentiableOn_productDeform {U : Set ℝ} {W : ℝ → ℝ} {F : ℕ → ℝ → ℝ} (m : ℕ)
    (hW : DifferentiableOn ℝ W U) (hF : ∀ i ≤ m, DifferentiableOn ℝ (F i) U) :
    DifferentiableOn ℝ (productDeform F W m) U := by
  induction m with
  | zero =>
    rw [productDeform_zero_eq_multiplicativeDeform, multiplicativeDeform_def]
    exact (hF 0 (le_refl 0)).mul hW
  | succ k ih =>
    rw [show productDeform F W (k + 1) = fun x ↦ F (k + 1) x * productDeform F W k x from
      funext (productDeform_succ F W k)]
    exact (hF (k + 1) (le_refl (k + 1))).mul (ih fun i hi ↦ hF i (Nat.le_succ_of_le hi))

private lemma productDeform_ne_zero {U : Set ℝ} {W : ℝ → ℝ} {F : ℕ → ℝ → ℝ} (m : ℕ)
    (hW_ne : ∀ x ∈ U, W x ≠ 0) (hF_ne : ∀ i ≤ m, ∀ x ∈ U, F i x ≠ 0)
    {x : ℝ} (hx : x ∈ U) : productDeform F W m x ≠ 0 := by
  rw [productDeform_apply]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi ↦
    hF_ne i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) x hx) (hW_ne x hx)

/-- Step-`n` Riccati equation in the recursive product deformation hierarchy on `U`. -/
def IsProductRiccatiStepOn (W : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (n : ℕ) (U : Set ℝ) : Prop :=
  match n with
  | 0 => IsBaseRiccatiSolOn W (F 0) U
  | k + 1 =>
      ODE.IsRiccatiSolOn (fun x ↦ (W x / productDeform F W k x) * (W x + logDeriv W x))
        (fun x ↦ -logDeriv (productDeform F W k) x) (fun x ↦ -productDeform F W k x) (F (k + 1)) U

/-- Defining formula for `IsProductRiccatiStepOn`. -/
theorem isProductRiccatiStepOn_def (W : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (n : ℕ) (U : Set ℝ) :
    IsProductRiccatiStepOn W F n U =
      match n with
      | 0 => IsBaseRiccatiSolOn W (F 0) U
      | k + 1 =>
          ODE.IsRiccatiSolOn (fun x ↦ (W x / productDeform F W k x) * (W x + logDeriv W x))
            (fun x ↦ -logDeriv (productDeform F W k) x)
            (fun x ↦ -productDeform F W k x) (F (k + 1)) U := by rfl

/-- Base-step characterization of `IsProductRiccatiStepOn` at index `0`. -/
@[simp, grind =]
theorem isProductRiccatiStepOn_zero (W : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (U : Set ℝ) :
    IsProductRiccatiStepOn W F 0 U ↔ IsBaseRiccatiSolOn W (F 0) U := by exact Iff.rfl

/-- Successor-step characterization of `IsProductRiccatiStepOn` at index `k + 1`. -/
@[simp, grind =]
theorem isProductRiccatiStepOn_succ (W : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (k : ℕ) (U : Set ℝ) :
    IsProductRiccatiStepOn W F (k + 1) U ↔
      ODE.IsRiccatiSolOn (fun x ↦ (W x / productDeform F W k x) * (W x + logDeriv W x))
        (fun x ↦ -logDeriv (productDeform F W k) x)
        (fun x ↦ -productDeform F W k x) (F (k + 1)) U := by exact Iff.rfl

/-- Base-step isospectral equivalence for `IsProductRiccatiStepOn` at index `0`. -/
theorem isProductRiccatiStepOn_zero_iff_isospectral {U : Set ℝ} (hU : IsOpen U)
    {W : ℝ → ℝ} {F : ℕ → ℝ → ℝ} (hW : DifferentiableOn ℝ W U)
    (hW_ne : ∀ x ∈ U, W x ≠ 0) (hF₀ : DifferentiableOn ℝ (F 0) U) :
    IsProductRiccatiStepOn W F 0 U ↔ IsIsospectralOn U W (productDeform F W 0) := by
  rw [isProductRiccatiStepOn_zero, productDeform_zero_eq_multiplicativeDeform]
  exact isBaseRiccatiSolOn_iff_isospectral hU hW hW_ne hF₀

/-- Successor-step isospectral equivalence for `IsProductRiccatiStepOn` at index `k + 1`. -/
theorem isProductRiccatiStepOn_succ_iff_isospectral {U : Set ℝ} (hU : IsOpen U)
    {W : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {k : ℕ}
    (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0)
    (hF : ∀ i ≤ k, DifferentiableOn ℝ (F i) U)
    (hF_ne : ∀ i ≤ k, ∀ x ∈ U, F i x ≠ 0)
    (hF_succ : DifferentiableOn ℝ (F (k + 1)) U) :
    IsProductRiccatiStepOn W F (k + 1) U ↔ IsIsospectralOn U W (productDeform F W (k + 1)) := by
  let Wk := productDeform F W k
  have hWk := differentiableOn_productDeform k hW hF
  have hWk_ne : ∀ x ∈ U, Wk x ≠ 0 := fun x hx ↦ productDeform_ne_zero k hW_ne hF_ne hx
  have hMul : (fun x ↦ F (k + 1) x * Wk x) = productDeform F W (k + 1) :=
    funext fun x ↦ (productDeform_succ F W k x).symm
  have hA0 : ∀ x ∈ U, (W x / Wk x) * (W x + logDeriv W x) = (Wk x)⁻¹ * plusPotential W x :=
    fun x hx ↦ by rw [plusPotential_apply, logDeriv_apply]; field_simp [hW_ne x hx, hWk_ne x hx]
  have hRic : IsProductRiccatiStepOn W F (k + 1) U ↔
      ODE.IsRiccatiSolOn (fun x ↦ (Wk x)⁻¹ * plusPotential W x)
        (fun x ↦ -logDeriv Wk x) (fun x ↦ -Wk x) (F (k + 1)) U := by
    rw [isProductRiccatiStepOn_succ]
    refine ⟨fun h ↦ h.congr hA0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
      fun h ↦ h.congr (fun x hx ↦ (hA0 x hx).symm)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩
  rw [hRic, mul_riccati_iff_isospectral hU hW hWk hWk_ne hF_succ, hMul]

/-- Hierarchy equivalence: the coupled product Riccati steps hold up to level `m` if and only
if every iterated product deformation up to level `m` is isospectral to `W` on `U`. -/
theorem isProductRiccatiHierarchy_iff_isospectral {U : Set ℝ} (hU : IsOpen U)
    {W : ℝ → ℝ} {F : ℕ → ℝ → ℝ} (m : ℕ)
    (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0)
    (hF : ∀ i ≤ m, DifferentiableOn ℝ (F i) U) (hF_ne : ∀ i < m, ∀ x ∈ U, F i x ≠ 0) :
    (∀ i ≤ m, IsProductRiccatiStepOn W F i U) ↔
      ∀ i ≤ m, IsIsospectralOn U W (productDeform F W i) := by
  refine forall₂_congr fun i hi ↦ ?_
  cases i with
  | zero => exact isProductRiccatiStepOn_zero_iff_isospectral hU hW hW_ne (hF 0 (Nat.zero_le m))
  | succ k =>
    exact isProductRiccatiStepOn_succ_iff_isospectral hU hW hW_ne
      (fun j hj ↦ hF j (le_trans hj (Nat.le_of_succ_le hi)))
      (fun j hj ↦ hF_ne j (lt_of_le_of_lt hj hi)) (hF (k + 1) hi)

/-- Logarithmic-derivative substitution $F_{n0}(x) = \hat{W}_{(n-1)0}(x)^{-1} \logDeriv U_n(x)$
for the product deformation hierarchy. -/
def productSubstitution (W_prev U_n : ℝ → ℝ) (x : ℝ) : ℝ :=
  (W_prev x)⁻¹ * logDeriv U_n x

/-- Function-level defining formula for `productSubstitution`. -/
theorem productSubstitution_def (W_prev U_n : ℝ → ℝ) :
    productSubstitution W_prev U_n = fun x ↦ (W_prev x)⁻¹ * logDeriv U_n x := by rfl

/-- Pointwise evaluation of `productSubstitution`. -/
@[simp, grind =]
theorem productSubstitution_apply (W_prev U_n : ℝ → ℝ) (x : ℝ) :
    productSubstitution W_prev U_n x = (W_prev x)⁻¹ * logDeriv U_n x := by rfl

/-- Under `productSubstitution`, the product deformation collapses directly to `logDeriv U_n`. -/
theorem productDeform_collapse {F : ℕ → ℝ → ℝ} {W U_n : ℝ → ℝ} {k : ℕ} {x : ℝ}
    (hW_prev : productDeform F W k x ≠ 0)
    (hSub : F (k + 1) x = productSubstitution (productDeform F W k) U_n x) :
    productDeform F W (k + 1) x = logDeriv U_n x := by
  rw [productDeform_succ, hSub, productSubstitution_apply]; field_simp [hW_prev]

/-- Under `Function.update` with `productSubstitution`, the product deformation collapses to
`logDeriv U_n` without extra equality assumptions. -/
theorem productDeform_update_collapse (F : ℕ → ℝ → ℝ) (W U_n : ℝ → ℝ) (k : ℕ) {x : ℝ}
    (hW_prev : productDeform F W k x ≠ 0) :
    productDeform (Function.update F (k + 1) (productSubstitution (productDeform F W k) U_n))
        W (k + 1) x = logDeriv U_n x := by
  let F' := Function.update F (k + 1) (productSubstitution (productDeform F W k) U_n)
  have hprev : productDeform F' W k x = productDeform F W k x := by
    simp only [productDeform_apply]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by simp [F', Nat.ne_of_lt (Finset.mem_range.mp hi)]
  rw [productDeform_succ, hprev, Function.update_self, productSubstitution_apply]
  field_simp [hW_prev]

/-- Reduction of step `k + 1` in the product Riccati hierarchy under `productSubstitution` to
the linear zero-energy Schrödinger equation. -/
theorem isProductRiccatiStepOn_substitution_iff {U : Set ℝ} (hU : IsOpen U)
    {W U_n : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {k : ℕ}
    (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0)
    (hF : ∀ i ≤ k, DifferentiableOn ℝ (F i) U)
    (hF_ne : ∀ i ≤ k, ∀ x ∈ U, F i x ≠ 0)
    (hU_n : DifferentiableOn ℝ U_n U) (hU_n2 : DifferentiableOn ℝ (deriv U_n) U)
    (hU_n_ne : ∀ x ∈ U, U_n x ≠ 0)
    (hSub : EqOn (F (k + 1)) (productSubstitution (productDeform F W k) U_n) U) :
    IsProductRiccatiStepOn W F (k + 1) U ↔
      ∀ x ∈ U, ODE.schrodingerOp (plusPotential W) U_n x = 0 := by
  have hWk := differentiableOn_productDeform k hW hF
  have hWk_ne : ∀ x ∈ U, productDeform F W k x ≠ 0 :=
    fun x hx ↦ productDeform_ne_zero k hW_ne hF_ne hx
  have hL := differentiableOn_logDeriv hU hU_n hU_n2 hU_n_ne
  have hF_succ : DifferentiableOn ℝ (F (k + 1)) U := by
    refine DifferentiableOn.congr (fun x hx ↦ ?_) hSub
    exact (((hWk.differentiableAt (hU.mem_nhds hx)).inv (hWk_ne x hx)).mul
      (hL.differentiableAt (hU.mem_nhds hx))).differentiableWithinAt
  have hW_succ := differentiableOn_productDeform (k + 1) hW fun i hi ↦
    (Nat.le_succ_iff.mp hi).elim (fun hle ↦ hF i hle) (fun heq ↦ heq ▸ hF_succ)
  rw [isProductRiccatiStepOn_succ_iff_isospectral hU hW hW_ne hF hF_ne hF_succ]
  exact (isIsospectralOn_congr_right_open hU hW hW_succ hL
    fun x hx ↦ productDeform_collapse (hWk_ne x hx) (hSub hx)).trans
    (isIsospectralOn_logDeriv_iff hU hW hU_n hU_n2 hU_n_ne)

/-! ### Polynomial and Real-Power Deformations -/

/-- Integer-power polynomial deformation $\hat{W}_{i0}(x) = F(x) W(x)^k + W_{\mathrm{prev}}(x)$.
-/
def polyDeform (F W_prev W : ℝ → ℝ) (k : ℤ) (x : ℝ) : ℝ := F x * W x ^ k + W_prev x

/-- Function-level defining formula for `polyDeform`. -/
theorem polyDeform_def (F W_prev W : ℝ → ℝ) (k : ℤ) :
    polyDeform F W_prev W k = fun x ↦ F x * W x ^ k + W_prev x := by rfl

/-- Pointwise evaluation of `polyDeform`. -/
@[simp, grind =]
theorem polyDeform_apply (F W_prev W : ℝ → ℝ) (k : ℤ) (x : ℝ) :
    polyDeform F W_prev W k x = F x * W x ^ k + W_prev x := by rfl

/-- Real-power deformation $\hat{W}_{i0}(x) = F(x) W(x)^r + W_{\mathrm{prev}}(x)$. -/
def realPowerDeform (F W_prev W : ℝ → ℝ) (r : ℝ) (x : ℝ) : ℝ := F x * W x ^ r + W_prev x

/-- Function-level defining formula for `realPowerDeform`. -/
theorem realPowerDeform_def (F W_prev W : ℝ → ℝ) (r : ℝ) :
    realPowerDeform F W_prev W r = fun x ↦ F x * W x ^ r + W_prev x := by rfl

/-- Pointwise evaluation of `realPowerDeform`. -/
@[simp, grind =]
theorem realPowerDeform_apply (F W_prev W : ℝ → ℝ) (r : ℝ) (x : ℝ) :
    realPowerDeform F W_prev W r x = F x * W x ^ r + W_prev x := by rfl

/-- Generalized Riccati equation for the integer-power deformation factor `F`:
$F'(x) + (k \logDeriv W(x) + 2 W_{\mathrm{prev}}(x)) F(x) + W(x)^k F(x)^2 = 0$ on `U`. -/
def IsPolyRiccatiSolOn (W W_prev F : ℝ → ℝ) (k : ℤ) (U : Set ℝ) : Prop :=
  ODE.IsRiccatiSolOn 0 (fun x ↦ -((k : ℝ) * logDeriv W x + 2 * W_prev x))
    (fun x ↦ -(W x ^ k)) F U

/-- Defining formula for `IsPolyRiccatiSolOn`. -/
theorem isPolyRiccatiSolOn_def (W W_prev F : ℝ → ℝ) (k : ℤ) (U : Set ℝ) :
    IsPolyRiccatiSolOn W W_prev F k U =
      ODE.IsRiccatiSolOn 0 (fun x ↦ -((k : ℝ) * logDeriv W x + 2 * W_prev x))
        (fun x ↦ -(W x ^ k)) F U := by rfl

/-- Characterization of `IsPolyRiccatiSolOn`. -/
@[simp, grind =]
theorem isPolyRiccatiSolOn_iff {W W_prev F : ℝ → ℝ} {k : ℤ} {U : Set ℝ} :
    IsPolyRiccatiSolOn W W_prev F k U ↔
      ODE.IsRiccatiSolOn 0 (fun x ↦ -((k : ℝ) * logDeriv W x + 2 * W_prev x))
        (fun x ↦ -(W x ^ k)) F U := by exact Iff.rfl

/-- Generalized Riccati equation for the real-power deformation factor `F`:
$F'(x) + (r \logDeriv W(x) + 2 W_{\mathrm{prev}}(x)) F(x) + W(x)^r F(x)^2 = 0$ on `U`. -/
def IsRealPowerRiccatiSolOn (W W_prev F : ℝ → ℝ) (r : ℝ) (U : Set ℝ) : Prop :=
  ODE.IsRiccatiSolOn 0 (fun x ↦ -(r * logDeriv W x + 2 * W_prev x))
    (fun x ↦ -(W x ^ r)) F U

/-- Defining formula for `IsRealPowerRiccatiSolOn`. -/
theorem isRealPowerRiccatiSolOn_def (W W_prev F : ℝ → ℝ) (r : ℝ) (U : Set ℝ) :
    IsRealPowerRiccatiSolOn W W_prev F r U =
      ODE.IsRiccatiSolOn 0 (fun x ↦ -(r * logDeriv W x + 2 * W_prev x))
        (fun x ↦ -(W x ^ r)) F U := by rfl

/-- Characterization of `IsRealPowerRiccatiSolOn`. -/
@[simp, grind =]
theorem isRealPowerRiccatiSolOn_iff {W W_prev F : ℝ → ℝ} {r : ℝ} {U : Set ℝ} :
    IsRealPowerRiccatiSolOn W W_prev F r U ↔
      ODE.IsRiccatiSolOn 0 (fun x ↦ -(r * logDeriv W x + 2 * W_prev x))
        (fun x ↦ -(W x ^ r)) F U := by exact Iff.rfl

private lemma power_riccati_iff_isospectral {U : Set ℝ} (hU : IsOpen U)
    {W W_prev F P c : ℝ → ℝ} (hW : DifferentiableOn ℝ W U)
    (hPrev : IsIsospectralOn U W W_prev) (hF : DifferentiableOn ℝ F U)
    (hP : DifferentiableOn ℝ P U) (hP_ne : ∀ x ∈ U, P x ≠ 0)
    (hc : ∀ x ∈ U, HasDerivAt P (c x * P x) x) :
    ODE.IsRiccatiSolOn 0 (fun x ↦ -(c x + 2 * W_prev x)) (fun x ↦ -P x) F U ↔
      IsIsospectralOn U W (fun x ↦ F x * P x + W_prev x) := by
  rcases isIsospectralOn_iff.mp hPrev with ⟨_, hW_prev, hPrevEq⟩
  rw [zero_riccati_iff_deriv hU hF, isIsospectralOn_iff]
  have hFP : DifferentiableOn ℝ (fun x ↦ F x * P x + W_prev x) U := (hF.mul hP).add hW_prev
  have hid : ∀ x ∈ U, plusPotential (fun y ↦ F y * P y + W_prev y) x =
      plusPotential W_prev x +
        P x * (deriv F x - -(c x + 2 * W_prev x) * F x - -P x * F x ^ 2) := fun x hx ↦ by
    have hDef := ((hF.differentiableAt (hU.mem_nhds hx)).hasDerivAt.fun_mul (hc x hx)).fun_add
      (hW_prev.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    simp only [plusPotential_apply, hDef.deriv]; ring
  refine ⟨fun h ↦ ⟨hW, hFP, fun x hx ↦ ?_⟩, fun ⟨_, _, hEq⟩ x hx ↦ ?_⟩
  · rw [hid x hx, h x hx, mul_zero, add_zero, hPrevEq hx]
  · have hmul : P x * (deriv F x - -(c x + 2 * W_prev x) * F x - -P x * F x ^ 2) = 0 := by
      linarith [hid x hx, hEq hx, hPrevEq hx]
    exact (mul_eq_zero.mp hmul).resolve_left (hP_ne x hx)

private lemma power_riccati_substitution_iff {U : Set ℝ} (hU : IsOpen U)
    {W_prev U_fn P c : ℝ → ℝ} (hP : DifferentiableOn ℝ P U)
    (hP_ne : ∀ x ∈ U, P x ≠ 0) (hc : ∀ x ∈ U, HasDerivAt P (c x * P x) x)
    (hU_fn : DifferentiableOn ℝ U_fn U) (hU_fn2 : DifferentiableOn ℝ (deriv U_fn) U)
    (hU_fn_ne : ∀ x ∈ U, U_fn x ≠ 0) :
    ODE.IsRiccatiSolOn 0 (fun x ↦ -(c x + 2 * W_prev x)) (fun x ↦ -P x)
        (fun x ↦ (P x)⁻¹ * logDeriv U_fn x) U ↔
      ∀ x ∈ U, deriv (deriv U_fn) x + 2 * W_prev x * deriv U_fn x = 0 := by
  have hL := differentiableOn_logDeriv hU hU_fn hU_fn2 hU_fn_ne
  have hF : DifferentiableOn ℝ (fun x ↦ (P x)⁻¹ * logDeriv U_fn x) U := (hP.inv hP_ne).mul hL
  rw [zero_riccati_iff_deriv hU hF]
  refine forall₂_congr fun x hx ↦ ?_
  have hInv := (hc x hx).fun_inv (hP_ne x hx)
  have hLog := hasDerivAt_logDeriv (hU_fn.differentiableAt (hU.mem_nhds hx))
    (hU_fn2.differentiableAt (hU.mem_nhds hx)) (hU_fn_ne x hx)
  rw [(hInv.fun_mul hLog).deriv, logDeriv_apply]
  have hid : -(c x * P x) / P x ^ 2 * (deriv U_fn x / U_fn x) +
      (P x)⁻¹ * ((deriv (deriv U_fn) x * U_fn x - deriv U_fn x ^ 2) / U_fn x ^ 2) -
      -(c x + 2 * W_prev x) * ((P x)⁻¹ * (deriv U_fn x / U_fn x)) -
      -P x * ((P x)⁻¹ * (deriv U_fn x / U_fn x)) ^ 2 =
      (deriv (deriv U_fn) x + 2 * W_prev x * deriv U_fn x) / (P x * U_fn x) := by
    field_simp [hP_ne x hx, hU_fn_ne x hx]; ring
  rw [hid, div_eq_zero_iff]
  exact or_iff_left (mul_ne_zero (hP_ne x hx) (hU_fn_ne x hx))

private lemma hasDerivAt_zpow_logDeriv {U : Set ℝ} (hU : IsOpen U) {W : ℝ → ℝ} (k : ℤ)
    (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (fun y ↦ W y ^ k) ((k : ℝ) * logDeriv W x * W x ^ k) x := by
  have hne := hW_ne x hx
  refine ((hasDerivAt_zpow k (W x) (Or.inl hne)).comp x
    (hW.differentiableAt (hU.mem_nhds hx)).hasDerivAt).congr_deriv ?_
  rw [logDeriv_apply, zpow_sub_one₀ hne k]
  field_simp [hne]

private lemma hasDerivAt_rpow_logDeriv {U : Set ℝ} (hU : IsOpen U) {W : ℝ → ℝ} (r : ℝ)
    (hW : DifferentiableOn ℝ W U) (hW_pos : ∀ x ∈ U, 0 < W x) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (fun y ↦ W y ^ r) (r * logDeriv W x * W x ^ r) x := by
  have hpos := hW_pos x hx
  have hne := hpos.ne'
  refine ((hW.differentiableAt (hU.mem_nhds hx)).hasDerivAt.rpow_const (p := r)
    (Or.inl hne)).congr_deriv ?_
  rw [logDeriv_apply, Real.rpow_sub hpos, Real.rpow_one]
  field_simp [hne]

/-- Equivalence between `IsPolyRiccatiSolOn` and isospectrality to a prior isospectral
superpotential `W_prev` on an open set `U` where `W` is differentiable and nonvanishing. -/
theorem isPolyRiccatiSolOn_iff_isospectral {U : Set ℝ} (hU : IsOpen U) {W W_prev F : ℝ → ℝ}
    (k : ℤ) (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0)
    (hPrev : IsIsospectralOn U W W_prev) (hF : DifferentiableOn ℝ F U) :
    IsPolyRiccatiSolOn W W_prev F k U ↔ IsIsospectralOn U W (polyDeform F W_prev W k) := by
  rw [isPolyRiccatiSolOn_iff, polyDeform_def]
  exact power_riccati_iff_isospectral hU hW hPrev hF (hW.zpow (Or.inl hW_ne))
    (fun x hx ↦ zpow_ne_zero k (hW_ne x hx))
    (fun x hx ↦ hasDerivAt_zpow_logDeriv hU k hW hW_ne hx)

/-- Equivalence between `IsRealPowerRiccatiSolOn` and isospectrality to a prior isospectral
superpotential `W_prev` on an open set `U` where `W` is differentiable and strictly positive. -/
theorem isRealPowerRiccatiSolOn_iff_isospectral {U : Set ℝ} (hU : IsOpen U)
    {W W_prev F : ℝ → ℝ} (r : ℝ) (hW : DifferentiableOn ℝ W U)
    (hW_pos : ∀ x ∈ U, 0 < W x) (hPrev : IsIsospectralOn U W W_prev)
    (hF : DifferentiableOn ℝ F U) :
    IsRealPowerRiccatiSolOn W W_prev F r U ↔
      IsIsospectralOn U W (realPowerDeform F W_prev W r) := by
  rw [isRealPowerRiccatiSolOn_iff, realPowerDeform_def]
  exact power_riccati_iff_isospectral hU hW hPrev hF
    (hW.rpow_const fun x hx ↦ Or.inl (hW_pos x hx).ne')
    (fun x hx ↦ (Real.rpow_pos_of_pos (hW_pos x hx) r).ne')
    (fun x hx ↦ hasDerivAt_rpow_logDeriv hU r hW hW_pos hx)

/-- Substitution $F(x) = W(x)^{-k} \logDeriv U_k(x)$ for integer-power deformations. -/
def polySubstitution (W : ℝ → ℝ) (k : ℤ) (U_k : ℝ → ℝ) (x : ℝ) : ℝ :=
  (W x ^ k)⁻¹ * logDeriv U_k x

/-- Function-level defining formula for `polySubstitution`. -/
theorem polySubstitution_def (W : ℝ → ℝ) (k : ℤ) (U_k : ℝ → ℝ) :
    polySubstitution W k U_k = fun x ↦ (W x ^ k)⁻¹ * logDeriv U_k x := by rfl

/-- Pointwise evaluation of `polySubstitution`. -/
@[simp, grind =]
theorem polySubstitution_apply (W : ℝ → ℝ) (k : ℤ) (U_k : ℝ → ℝ) (x : ℝ) :
    polySubstitution W k U_k x = (W x ^ k)⁻¹ * logDeriv U_k x := by rfl

/-- Substitution $F(x) = W(x)^{-r} \logDeriv U_r(x)$ for real-power deformations. -/
def realPowerSubstitution (W : ℝ → ℝ) (r : ℝ) (U_r : ℝ → ℝ) (x : ℝ) : ℝ :=
  (W x ^ r)⁻¹ * logDeriv U_r x

/-- Function-level defining formula for `realPowerSubstitution`. -/
theorem realPowerSubstitution_def (W : ℝ → ℝ) (r : ℝ) (U_r : ℝ → ℝ) :
    realPowerSubstitution W r U_r = fun x ↦ (W x ^ r)⁻¹ * logDeriv U_r x := by rfl

/-- Pointwise evaluation of `realPowerSubstitution`. -/
@[simp, grind =]
theorem realPowerSubstitution_apply (W : ℝ → ℝ) (r : ℝ) (U_r : ℝ → ℝ) (x : ℝ) :
    realPowerSubstitution W r U_r x = (W x ^ r)⁻¹ * logDeriv U_r x := by rfl

/-- Under `polySubstitution`, `polyDeform` collapses to `logDeriv U_k x + W_prev x`,
independent of the integer exponent `k`. -/
theorem polyDeform_polySubstitution_eq {W W_prev U_k : ℝ → ℝ} (k : ℤ) {x : ℝ} (hW : W x ≠ 0) :
    polyDeform (polySubstitution W k U_k) W_prev W k x = logDeriv U_k x + W_prev x := by
  simp only [polyDeform_apply, polySubstitution_apply]; field_simp [zpow_ne_zero k hW]

/-- Under `realPowerSubstitution`, `realPowerDeform` collapses to `logDeriv U_r x + W_prev x`,
independent of the real exponent `r`. -/
theorem realPowerDeform_realPowerSubstitution_eq {W W_prev U_r : ℝ → ℝ} (r : ℝ) {x : ℝ}
    (hW : 0 < W x) :
    realPowerDeform (realPowerSubstitution W r U_r) W_prev W r x = logDeriv U_r x + W_prev x := by
  simp only [realPowerDeform_apply, realPowerSubstitution_apply]
  field_simp [(Real.rpow_pos_of_pos hW r).ne']

/-- Reduction of `IsPolyRiccatiSolOn` under `polySubstitution` to the linear equation
$U_k''(x) + 2 W_{\mathrm{prev}}(x) U_k'(x) = 0$. -/
theorem isPolyRiccatiSolOn_substitution_iff {U : Set ℝ} (hU : IsOpen U)
    {W W_prev U_k : ℝ → ℝ} (k : ℤ)
    (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0)
    (hU_k : DifferentiableOn ℝ U_k U) (hU_k2 : DifferentiableOn ℝ (deriv U_k) U)
    (hU_k_ne : ∀ x ∈ U, U_k x ≠ 0) :
    IsPolyRiccatiSolOn W W_prev (polySubstitution W k U_k) k U ↔
      ∀ x ∈ U, deriv (deriv U_k) x + 2 * W_prev x * deriv U_k x = 0 := by
  rw [isPolyRiccatiSolOn_iff, polySubstitution_def]
  exact power_riccati_substitution_iff hU (hW.zpow (Or.inl hW_ne))
    (fun x hx ↦ zpow_ne_zero k (hW_ne x hx))
    (fun x hx ↦ hasDerivAt_zpow_logDeriv hU k hW hW_ne hx) hU_k hU_k2 hU_k_ne

/-- Reduction of `IsRealPowerRiccatiSolOn` under `realPowerSubstitution` to the linear equation
$U_r''(x) + 2 W_{\mathrm{prev}}(x) U_r'(x) = 0$. -/
theorem isRealPowerRiccatiSolOn_substitution_iff {U : Set ℝ} (hU : IsOpen U)
    {W W_prev U_r : ℝ → ℝ} (r : ℝ)
    (hW : DifferentiableOn ℝ W U) (hW_pos : ∀ x ∈ U, 0 < W x)
    (hU_r : DifferentiableOn ℝ U_r U) (hU_r2 : DifferentiableOn ℝ (deriv U_r) U)
    (hU_r_ne : ∀ x ∈ U, U_r x ≠ 0) :
    IsRealPowerRiccatiSolOn W W_prev (realPowerSubstitution W r U_r) r U ↔
      ∀ x ∈ U, deriv (deriv U_r) x + 2 * W_prev x * deriv U_r x = 0 := by
  rw [isRealPowerRiccatiSolOn_iff, realPowerSubstitution_def]
  exact power_riccati_substitution_iff hU (hW.rpow_const fun x hx ↦ Or.inl (hW_pos x hx).ne')
    (fun x hx ↦ (Real.rpow_pos_of_pos (hW_pos x hx) r).ne')
    (fun x hx ↦ hasDerivAt_rpow_logDeriv hU r hW hW_pos hx) hU_r hU_r2 hU_r_ne

/-! ### Functional Deformations -/

/-- Functional superpotential deformation $\hat{W}(x) = H_0(x) G(x)$. -/
def functionalDeform (H₀ G : ℝ → ℝ) (x : ℝ) : ℝ := H₀ x * G x

/-- Function-level defining formula for `functionalDeform`. -/
theorem functionalDeform_def (H₀ G : ℝ → ℝ) :
    functionalDeform H₀ G = fun x ↦ H₀ x * G x := by rfl

/-- Pointwise evaluation of `functionalDeform`. -/
@[simp, grind =]
theorem functionalDeform_apply (H₀ G : ℝ → ℝ) (x : ℝ) :
    functionalDeform H₀ G x = H₀ x * G x := by rfl

/-- Identification of `functionalDeform` with `multiplicativeDeform`. -/
theorem functionalDeform_eq_multiplicativeDeform (H₀ G : ℝ → ℝ) :
    functionalDeform H₀ G = multiplicativeDeform H₀ G := by
  ext x; rw [functionalDeform_apply, multiplicativeDeform_apply]

/-- Generalized Riccati equation for the functional deformation multiplier `H₀`:
$H_0'(x) + \logDeriv G(x) H_0(x) + G(x) H_0(x)^2 = G(x)^{-1} V_+(x)$ on `U`. -/
def IsFunctionalRiccatiSolOn (W G H₀ : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ODE.IsRiccatiSolOn (fun x ↦ (G x)⁻¹ * plusPotential W x) (fun x ↦ -logDeriv G x)
    (fun x ↦ -G x) H₀ U

/-- Defining formula for `IsFunctionalRiccatiSolOn`. -/
theorem isFunctionalRiccatiSolOn_def (W G H₀ : ℝ → ℝ) (U : Set ℝ) :
    IsFunctionalRiccatiSolOn W G H₀ U =
      ODE.IsRiccatiSolOn (fun x ↦ (G x)⁻¹ * plusPotential W x) (fun x ↦ -logDeriv G x)
        (fun x ↦ -G x) H₀ U := by rfl

/-- Characterization of `IsFunctionalRiccatiSolOn`. -/
@[simp, grind =]
theorem isFunctionalRiccatiSolOn_iff {W G H₀ : ℝ → ℝ} {U : Set ℝ} :
    IsFunctionalRiccatiSolOn W G H₀ U ↔
      ODE.IsRiccatiSolOn (fun x ↦ (G x)⁻¹ * plusPotential W x) (fun x ↦ -logDeriv G x)
        (fun x ↦ -G x) H₀ U := by exact Iff.rfl

/-- Equivalence between `IsFunctionalRiccatiSolOn` and isospectrality of `functionalDeform H₀ G`
on an open set `U` where `W` and `H₀` are differentiable and `G` is differentiable and
nonvanishing. -/
theorem isFunctionalRiccatiSolOn_iff_isospectral {U : Set ℝ} (hU : IsOpen U)
    {W G H₀ : ℝ → ℝ} (hW : DifferentiableOn ℝ W U)
    (hG : DifferentiableOn ℝ G U) (hG_ne : ∀ x ∈ U, G x ≠ 0)
    (hH₀ : DifferentiableOn ℝ H₀ U) :
    IsFunctionalRiccatiSolOn W G H₀ U ↔ IsIsospectralOn U W (functionalDeform H₀ G) := by
  rw [isFunctionalRiccatiSolOn_iff, functionalDeform_def]
  exact mul_riccati_iff_isospectral hU hW hG hG_ne hH₀

/-- Sharp criterion for the constant multiplier $H_0 \equiv 1$ to solve the functional Riccati
equation: `IsFunctionalRiccatiSolOn W G 1 U` holds if and only if `G` is isospectral to `W` on
`U`. -/
theorem isFunctionalRiccatiSolOn_one_iff {U : Set ℝ} (hU : IsOpen U) {W G : ℝ → ℝ}
    (hW : DifferentiableOn ℝ W U) (hG : DifferentiableOn ℝ G U)
    (hG_ne : ∀ x ∈ U, G x ≠ 0) :
    IsFunctionalRiccatiSolOn W G 1 U ↔ IsIsospectralOn U W G := by
  have h1 : functionalDeform 1 G = G := by ext x; simp [functionalDeform_apply]
  have hDiff1 : DifferentiableOn ℝ (1 : ℝ → ℝ) U := differentiableOn_const (1 : ℝ)
  rw [isFunctionalRiccatiSolOn_iff_isospectral hU hW hG hG_ne hDiff1, h1]

/-- Counterexample refuting the claim that $H_0 \equiv 1$ forces $G = W$: taking `W ≡ 1` and
`G ≡ -1` gives `G ≠ W` everywhere yet `IsFunctionalRiccatiSolOn W G 1 Set.univ`. -/
theorem functionalRiccati_one_ne_self_counterexample :
    let W : ℝ → ℝ := fun _ ↦ 1
    let G : ℝ → ℝ := fun _ ↦ -1
    DifferentiableOn ℝ W Set.univ ∧ DifferentiableOn ℝ G Set.univ ∧
      (∀ x ∈ (Set.univ : Set ℝ), G x ≠ 0) ∧
      (∀ x : ℝ, G x ≠ W x) ∧ G ≠ W ∧
      IsIsospectralOn Set.univ W G ∧ IsFunctionalRiccatiSolOn W G 1 Set.univ := by
  dsimp only
  have hW : DifferentiableOn ℝ (fun _ : ℝ ↦ (1 : ℝ)) Set.univ := differentiableOn_const (1 : ℝ)
  have hG : DifferentiableOn ℝ (fun _ : ℝ ↦ (-1 : ℝ)) Set.univ := differentiableOn_const (-1 : ℝ)
  have hG_ne : ∀ x ∈ (Set.univ : Set ℝ), (-1 : ℝ) ≠ 0 := fun _ _ ↦ by norm_num
  have hIso : IsIsospectralOn Set.univ (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (-1 : ℝ)) := by
    rw [isIsospectralOn_iff]
    exact ⟨hW, hG, fun x _ ↦ by simp only [plusPotential_apply, deriv_const']; norm_num⟩
  have hSol : IsFunctionalRiccatiSolOn (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (-1 : ℝ)) 1 Set.univ :=
    (isFunctionalRiccatiSolOn_one_iff isOpen_univ hW hG hG_ne).mpr hIso
  refine ⟨hW, hG, hG_ne, fun _ ↦ by norm_num, fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0, hIso, hSol⟩

/-- Logarithmic-derivative substitution $H_0(x) = G(x)^{-1} \logDeriv U(x)$ for functional
deformations. -/
def functionalSubstitution (G U_fn : ℝ → ℝ) (x : ℝ) : ℝ := (G x)⁻¹ * logDeriv U_fn x

/-- Function-level defining formula for `functionalSubstitution`. -/
theorem functionalSubstitution_def (G U_fn : ℝ → ℝ) :
    functionalSubstitution G U_fn = fun x ↦ (G x)⁻¹ * logDeriv U_fn x := by rfl

/-- Pointwise evaluation of `functionalSubstitution`. -/
@[simp, grind =]
theorem functionalSubstitution_apply (G U_fn : ℝ → ℝ) (x : ℝ) :
    functionalSubstitution G U_fn x = (G x)⁻¹ * logDeriv U_fn x := by rfl

/-- Cancellation `functionalDeform (functionalSubstitution G U_fn) G x = logDeriv U_fn x` when
`G x ≠ 0`. -/
theorem functionalDeform_functionalSubstitution_eq {G U_fn : ℝ → ℝ} {x : ℝ} (hG : G x ≠ 0) :
    functionalDeform (functionalSubstitution G U_fn) G x = logDeriv U_fn x := by
  simp only [functionalDeform_apply, functionalSubstitution_apply]; field_simp [hG]

/-- Reduction of `IsFunctionalRiccatiSolOn` under `functionalSubstitution` to the linear
zero-energy Schrödinger equation. -/
theorem isFunctionalRiccatiSolOn_substitution_iff {U : Set ℝ} (hU : IsOpen U)
    {W G U_fn : ℝ → ℝ} (hW : DifferentiableOn ℝ W U)
    (hG : DifferentiableOn ℝ G U) (hG_ne : ∀ x ∈ U, G x ≠ 0)
    (hU_fn : DifferentiableOn ℝ U_fn U) (hU_fn2 : DifferentiableOn ℝ (deriv U_fn) U)
    (hU_fn_ne : ∀ x ∈ U, U_fn x ≠ 0) :
    IsFunctionalRiccatiSolOn W G (functionalSubstitution G U_fn) U ↔
      ∀ x ∈ U, ODE.schrodingerOp (plusPotential W) U_fn x = 0 := by
  have hL := differentiableOn_logDeriv hU hU_fn hU_fn2 hU_fn_ne
  have hH₀ : DifferentiableOn ℝ (functionalSubstitution G U_fn) U := by
    rw [functionalSubstitution_def]; exact (hG.inv hG_ne).mul hL
  have hM : DifferentiableOn ℝ (functionalDeform (functionalSubstitution G U_fn) G) U := by
    rw [functionalDeform_def]; exact hH₀.mul hG
  rw [isFunctionalRiccatiSolOn_iff_isospectral hU hW hG hG_ne hH₀]
  exact (isIsospectralOn_congr_right_open hU hW hM hL
    fun x hx ↦ functionalDeform_functionalSubstitution_eq (hG_ne x hx)).trans
    (isIsospectralOn_logDeriv_iff hU hW hU_fn hU_fn2 hU_fn_ne)

/-- Explicit reciprocal factor $Z_0(x)$ for the functional Euler–Bernoulli linearization. -/
def functionalReciprocalZ0 (G H₀₀ : ℝ → ℝ) (x₀ C x : ℝ) : ℝ :=
  G x * Real.exp (2 * antideriv x₀ (functionalDeform H₀₀ G) x) *
    baseDenominator (functionalDeform H₀₀ G) x₀ C x

/-- Function-level defining formula for `functionalReciprocalZ0`. -/
theorem functionalReciprocalZ0_def (G H₀₀ : ℝ → ℝ) (x₀ C : ℝ) :
    functionalReciprocalZ0 G H₀₀ x₀ C = fun x ↦
      G x * Real.exp (2 * antideriv x₀ (functionalDeform H₀₀ G) x) *
        baseDenominator (functionalDeform H₀₀ G) x₀ C x := by rfl

/-- Pointwise evaluation of `functionalReciprocalZ0`. -/
@[simp, grind =]
theorem functionalReciprocalZ0_apply (G H₀₀ : ℝ → ℝ) (x₀ C x : ℝ) :
    functionalReciprocalZ0 G H₀₀ x₀ C x =
      G x * Real.exp (2 * antideriv x₀ (functionalDeform H₀₀ G) x) *
        baseDenominator (functionalDeform H₀₀ G) x₀ C x := by rfl

/-- Identification of `functionalReciprocalZ0` with `baseReciprocalX0`. -/
theorem functionalReciprocalZ0_eq_baseReciprocalX0 (G H₀₀ : ℝ → ℝ) (x₀ C : ℝ) :
    functionalReciprocalZ0 G H₀₀ x₀ C = baseReciprocalX0 G H₀₀ x₀ C := by
  ext x; simp only [functionalReciprocalZ0_apply, baseReciprocalX0_apply,
    functionalDeform_eq_multiplicativeDeform]

/-- Explicit reciprocal expression for $(Z_0(x))^{-1}$. -/
theorem inv_functionalReciprocalZ0_eq (G H₀₀ : ℝ → ℝ) (x₀ C x : ℝ) :
    (functionalReciprocalZ0 G H₀₀ x₀ C x)⁻¹ =
      Real.exp (-2 * antideriv x₀ (functionalDeform H₀₀ G) x) /
        (G x * baseDenominator (functionalDeform H₀₀ G) x₀ C x) := by
  rw [functionalReciprocalZ0_apply, mul_right_comm, mul_inv, neg_mul, Real.exp_neg,
    div_eq_mul_inv, mul_comm]

/-- First-order linear ODE for $Z_0$ obtained from $H_0 = H_{00} + Z_0^{-1}$:
$Z_0'(x) = (\logDeriv G(x) + 2 H_{00}(x) G(x)) Z_0(x) + G(x)$ within `U`. -/
def IsFunctionalReciprocalLinearSolOn (G H₀₀ Z₀ : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ x ∈ U, HasDerivWithinAt Z₀ ((logDeriv G x + 2 * H₀₀ x * G x) * Z₀ x + G x) U x

/-- Defining formula for `IsFunctionalReciprocalLinearSolOn`. -/
theorem isFunctionalReciprocalLinearSolOn_def (G H₀₀ Z₀ : ℝ → ℝ) (U : Set ℝ) :
    IsFunctionalReciprocalLinearSolOn G H₀₀ Z₀ U = (∀ x ∈ U,
      HasDerivWithinAt Z₀ ((logDeriv G x + 2 * H₀₀ x * G x) * Z₀ x + G x) U x) := by rfl

/-- Characterization of `IsFunctionalReciprocalLinearSolOn`. -/
@[simp, grind =]
theorem isFunctionalReciprocalLinearSolOn_iff {G H₀₀ Z₀ : ℝ → ℝ} {U : Set ℝ} :
    IsFunctionalReciprocalLinearSolOn G H₀₀ Z₀ U ↔ ∀ x ∈ U,
      HasDerivWithinAt Z₀ ((logDeriv G x + 2 * H₀₀ x * G x) * Z₀ x + G x) U x := by exact Iff.rfl

/-- Euler–Bernoulli reciprocal linearization for functional deformations on `U`. -/
theorem isFunctionalRiccatiSolOn_add_inv_iff {W G H₀₀ Z₀ : ℝ → ℝ} {U : Set ℝ}
    (hH₀₀ : IsFunctionalRiccatiSolOn W G H₀₀ U) (hZ₀ : ∀ x ∈ U, Z₀ x ≠ 0) :
    IsFunctionalRiccatiSolOn W G (fun x ↦ H₀₀ x + (Z₀ x)⁻¹) U ↔
      IsFunctionalReciprocalLinearSolOn G H₀₀ Z₀ U := by
  rw [isFunctionalRiccatiSolOn_iff,
    ODE.isRiccatiSolOn_add_inv_iff (isFunctionalRiccatiSolOn_iff.mp hH₀₀) hZ₀,
    isFunctionalReciprocalLinearSolOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [show -(-logDeriv G x + 2 * (-G x) * H₀₀ x) * Z₀ x - (-G x) =
      (logDeriv G x + 2 * H₀₀ x * G x) * Z₀ x + G x by ring]

/-- `functionalReciprocalZ0` satisfies the linear ODE for $Z_0$ on an open convex set `U`. -/
theorem isFunctionalReciprocalLinearSolOn_functionalReciprocalZ0 {U : Set ℝ} (hU : IsOpen U)
    (hUc : Convex ℝ U) {G H₀₀ : ℝ → ℝ} (hG : DifferentiableOn ℝ G U)
    (hG_ne : ∀ x ∈ U, G x ≠ 0) (hH₀₀ : DifferentiableOn ℝ H₀₀ U)
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) (C : ℝ) :
    IsFunctionalReciprocalLinearSolOn G H₀₀ (functionalReciprocalZ0 G H₀₀ x₀ C) U := by
  rw [functionalReciprocalZ0_eq_baseReciprocalX0, isFunctionalReciprocalLinearSolOn_iff]
  exact isBaseReciprocalLinearSolOn_iff.mp
    (isBaseReciprocalLinearSolOn_baseReciprocalX0 hU hUc hG hG_ne hH₀₀ hx₀ C)

/-- Algebraic equivalence $(H_{00}(x) + Z_0(x)^{-1}) G(x) = \hat{W}_0(x)$ in integral form. -/
theorem functionalDeform_add_inv_Z0_eq {G H₀₀ : ℝ → ℝ} (x₀ C x : ℝ)
    (hG : G x ≠ 0) (hD : baseDenominator (functionalDeform H₀₀ G) x₀ C x ≠ 0) :
    functionalDeform (fun y ↦ H₀₀ y + (functionalReciprocalZ0 G H₀₀ x₀ C y)⁻¹) G x =
      baseReciprocalExplicit (functionalDeform H₀₀ G) x₀ C x := by
  rw [functionalDeform_eq_multiplicativeDeform, functionalReciprocalZ0_eq_baseReciprocalX0]
  rw [functionalDeform_eq_multiplicativeDeform] at hD ⊢
  exact multiplicativeDeform_add_inv_baseReciprocalX0_eq x₀ C x hG hD

private lemma antideriv_functionalDeform_substitution {U : Set ℝ} (hUc : Convex ℝ U)
    {G H₀₀ U_fn : ℝ → ℝ} (hG_ne : ∀ y ∈ U, G y ≠ 0)
    (hH₀₀ : EqOn H₀₀ (functionalSubstitution G U_fn) U) {x₀ u : ℝ} (hx₀ : x₀ ∈ U) (hu : u ∈ U) :
    antideriv x₀ (functionalDeform H₀₀ G) u = antideriv x₀ (logDeriv U_fn) u := by
  simp only [antideriv_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have htU := hUc.ordConnected.uIcc_subset hx₀ hu ht
  rw [functionalDeform_apply, hH₀₀ htU, functionalSubstitution_apply]; field_simp [hG_ne t htU]

private lemma baseDenominator_functionalDeform_substitution {U : Set ℝ} (hUc : Convex ℝ U)
    {G H₀₀ U_fn : ℝ → ℝ} (hG_ne : ∀ y ∈ U, G y ≠ 0)
    (hH₀₀ : EqOn H₀₀ (functionalSubstitution G U_fn) U)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U) (C : ℝ) :
    baseDenominator (functionalDeform H₀₀ G) x₀ C x = baseDenominator (logDeriv U_fn) x₀ C x := by
  simp only [baseDenominator_apply, antideriv_apply]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  congr 2
  have h := antideriv_functionalDeform_substitution hUc hG_ne hH₀₀ hx₀
    (hUc.ordConnected.uIcc_subset hx₀ hx hu)
  simpa only [antideriv_apply] using h

/-- When `H₀₀` equals `functionalSubstitution G U_fn` on a convex set `U`,
`baseReciprocalExplicit (functionalDeform H₀₀ G) x₀ C x` coincides with
`baseReciprocalExplicit (logDeriv U_fn) x₀ C x`. -/
theorem baseReciprocalExplicit_functionalDeform_substitution {U : Set ℝ} (hUc : Convex ℝ U)
    {G H₀₀ U_fn : ℝ → ℝ} (hG_ne : ∀ y ∈ U, G y ≠ 0)
    (hH₀₀ : EqOn H₀₀ (functionalSubstitution G U_fn) U)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U) (C : ℝ) :
    baseReciprocalExplicit (functionalDeform H₀₀ G) x₀ C x =
      baseReciprocalExplicit (logDeriv U_fn) x₀ C x := by
  have hPt : functionalDeform H₀₀ G x = logDeriv U_fn x := by
    rw [functionalDeform_apply, hH₀₀ hx, functionalSubstitution_apply]; field_simp [hG_ne x hx]
  have hInt1 := antideriv_functionalDeform_substitution hUc hG_ne hH₀₀ hx₀ hx
  have hDen := baseDenominator_functionalDeform_substitution hUc hG_ne hH₀₀ hx₀ hx C
  simp only [baseReciprocalExplicit_apply, hPt, hInt1, hDen]

/-- Recovery of `baseReciprocalExplicit (logDeriv U_fn) x₀ C x` from the functional reciprocal
solution when `H₀₀ = functionalSubstitution G U_fn` on `U`. -/
theorem functionalDeform_add_inv_Z0_substitution_eq {U : Set ℝ} (hUc : Convex ℝ U)
    {G H₀₀ U_fn : ℝ → ℝ} (hG_ne : ∀ y ∈ U, G y ≠ 0)
    (hH₀₀ : EqOn H₀₀ (functionalSubstitution G U_fn) U)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U) {C : ℝ}
    (hD : baseDenominator (logDeriv U_fn) x₀ C x ≠ 0) :
    functionalDeform (fun y ↦ H₀₀ y + (functionalReciprocalZ0 G H₀₀ x₀ C y)⁻¹) G x =
      baseReciprocalExplicit (logDeriv U_fn) x₀ C x := by
  have hEq := baseReciprocalExplicit_functionalDeform_substitution hUc hG_ne hH₀₀ hx₀ hx C
  have hDen := baseDenominator_functionalDeform_substitution hUc hG_ne hH₀₀ hx₀ hx C
  rw [functionalDeform_add_inv_Z0_eq x₀ C x (hG_ne x hx) (hDen ▸ hD), hEq]

end Papers.arxiv_1208_1243

end
