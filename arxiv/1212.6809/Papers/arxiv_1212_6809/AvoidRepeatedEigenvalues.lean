module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingfei Pan, Kun Wang, "About the bound of
   the C* exponential length", arXiv:1212.6809, https://arxiv.org/abs/1212.6809. Public domain
   dedication under CC-PDDC (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_1212_6809.Defs

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Transversal Avoidance of Repeated Eigenvalues and Smooth Perturbation (`Lemma \label{deri}`)

Formalizes the real subspace decompositions of $M_n(\mathbb{C})$ into skew-Hermitian and
Hermitian matrices, the local exponential-polar diffeomorphism near $I_n$, the explicit
$(n^2 - 3)$-dimensional charts covering repeated-eigenvalue unitaries, Sard avoidance of
repeated eigenvalues along differentiable $2$-parameter unitary maps, and `Lemma \label{deri}`
from Qingfei Pan and Kun Wang,
*About the bound of the $C^*$ exponential length* (`arXiv:1212.6809`).

## Main declarations

- `skewHermSubmodule`, `hermSubmodule`: the real subspaces of skew-Hermitian and Hermitian
  $n \times n$ complex matrices.
- `skewHermLinearEquiv`, `hermLinearEquiv`, `finrank_skewHermSubmodule`,
  `finrank_hermSubmodule`, `finrank_cstarMatrix`: real dimension calculations
  $\dim_{\mathbb{R}} \mathfrak{u}(n) = n^2$, $\dim_{\mathbb{R}} \mathrm{Herm}_n = n^2$, and
  $\dim_{\mathbb{R}} M_n(\mathbb{C}) = 2n^2$.
- `skewHermExp`: unitary exponential $\exp : \mathfrak{u}(n) \to U(M_n(\mathbb{C}))$.
- `exists_skewHerm_exp_noRepeated`: Sard perturbation producing arbitrarily small skew-Hermitian
  $S$ such that $f(x) \exp(S)$ has no repeated eigenvalues on $[0, 1]^2$.
- `lemma_deri_of_one_le`, `lemma_deri_infty`, `lemma_deri`: `Lemma \label{deri}`, perturbing a
  smooth unitary family on $[0, 1]^2$ to one without repeated eigenvalues that is $\delta$-close
  in value and partial derivatives.

## Source correspondence

`main.tex` (`arXiv:1212.6809`, lines 162--187):
- Section 3, Lemma 3.1: `exists_skewHerm_exp_noRepeated`, `lemma_deri_of_one_le`,
  `lemma_deri_infty`, `lemma_deri`.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder ContDiff Matrix Topology

namespace Papers.arxiv_1212_6809

/-! ### Section 1: Skew-Hermitian and Hermitian Real Subspaces and Exponential Map -/

section SkewHermSubspaces

/-- The real subspace of skew-Hermitian $n \times n$ complex matrices (`star S = -S`). -/
def skewHermSubmodule (n : ℕ) : Submodule ℝ (CStarMatrix (Fin n) (Fin n) ℂ) where
  carrier := {S | star S = -S}
  zero_mem' := by simp
  add_mem' {S T} hS hT := by
    simp only [Set.mem_ofPred_eq] at hS hT ⊢
    rw [star_add, hS, hT, neg_add]
  smul_mem' r {S} hS := by
    simp only [Set.mem_ofPred_eq] at hS ⊢
    ext i j
    simpa [CStarMatrix.star_apply] using
      congrArg (fun z : ℂ ↦ (r : ℂ) * z) (congrFun (congrFun hS i) j)

@[simp]
lemma mem_skewHermSubmodule_iff {n : ℕ} {S : CStarMatrix (Fin n) (Fin n) ℂ} :
    S ∈ skewHermSubmodule n ↔ star S = -S := Iff.rfl

lemma skewHermSubmodule_def (n : ℕ) :
    (skewHermSubmodule n : Set (CStarMatrix (Fin n) (Fin n) ℂ)) = {S | star S = -S} := by
  ext S; exact mem_skewHermSubmodule_iff

theorem isClosed_skewHermSubmodule (n : ℕ) :
    IsClosed (skewHermSubmodule n : Set (CStarMatrix (Fin n) (Fin n) ℂ)) := by
  rw [skewHermSubmodule_def]
  exact isClosed_eq continuous_star continuous_neg

/-- The real subspace of Hermitian $n \times n$ complex matrices (`star H = H`). -/
def hermSubmodule (n : ℕ) : Submodule ℝ (CStarMatrix (Fin n) (Fin n) ℂ) where
  carrier := {H | star H = H}
  zero_mem' := by simp
  add_mem' {H K} hH hK := by
    simp only [Set.mem_ofPred_eq] at hH hK ⊢
    rw [star_add, hH, hK]
  smul_mem' r {H} hH := by
    simp only [Set.mem_ofPred_eq] at hH ⊢
    ext i j
    simpa [CStarMatrix.star_apply] using
      congrArg (fun z : ℂ ↦ (r : ℂ) * z) (congrFun (congrFun hH i) j)

@[simp]
lemma mem_hermSubmodule_iff {n : ℕ} {H : CStarMatrix (Fin n) (Fin n) ℂ} :
    H ∈ hermSubmodule n ↔ star H = H := Iff.rfl

lemma hermSubmodule_def (n : ℕ) :
    (hermSubmodule n : Set (CStarMatrix (Fin n) (Fin n) ℂ)) = {H | star H = H} := by
  ext H; exact mem_hermSubmodule_iff

theorem isClosed_hermSubmodule (n : ℕ) :
    IsClosed (hermSubmodule n : Set (CStarMatrix (Fin n) (Fin n) ℂ)) := by
  rw [hermSubmodule_def]
  exact isClosed_eq continuous_star continuous_id

private def coordsToSkewHermFun (n : ℕ)
    (v : (Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ)) :
    CStarMatrix (Fin n) (Fin n) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    if h1 : i = j then Complex.I * (v.1 i : ℂ)
    else if h2 : i < j then v.2 ⟨(i, j), h2⟩
    else -star (v.2 ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h1)⟩))

private lemma coordsToSkewHermFun_mem (n : ℕ)
    (v : (Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ)) :
    coordsToSkewHermFun n v ∈ skewHermSubmodule n := by
  rw [mem_skewHermSubmodule_iff]
  ext i j
  simp only [CStarMatrix.star_apply, CStarMatrix.neg_apply, coordsToSkewHermFun,
    CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne', not_lt_of_gt hij, hij.ne, hij]
  · simp [Complex.conj_I]
  · simp [hji.ne, hji, hji.ne', not_lt_of_gt hji]

/-- Explicit real linear equivalence identifying `skewHermSubmodule n` with diagonal imaginary
parts and strictly upper-triangular complex entries. -/
def skewHermLinearEquiv (n : ℕ) :
    skewHermSubmodule n ≃ₗ[ℝ] (Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ) where
  toFun S :=
    (fun i ↦ ((S : CStarMatrix (Fin n) (Fin n) ℂ) i i).im,
     fun p ↦ (S : CStarMatrix (Fin n) (Fin n) ℂ) p.1.1 p.1.2)
  invFun v := ⟨coordsToSkewHermFun n v, coordsToSkewHermFun_mem n v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := by ext i <;> simp
  left_inv S := by
    apply Subtype.ext; ext i j
    have hS : star (S : CStarMatrix (Fin n) (Fin n) ℂ) = -(S : CStarMatrix (Fin n) (Fin n) ℂ) :=
      S.2
    simp only [coordsToSkewHermFun, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.ne, hij]
    · simp only [↓reduceDIte]
      have hii := congrArg Complex.re (congrFun (congrFun hS i) i)
      simp only [CStarMatrix.star_apply, CStarMatrix.neg_apply, Complex.star_def,
        Complex.conj_re, Complex.neg_re] at hii
      apply Complex.ext <;> simp
      linarith
    · simp only [hji.ne', ↓reduceDIte, not_lt_of_gt hji]
      have hij' := congrFun (congrFun hS i) j
      simp only [CStarMatrix.star_apply, CStarMatrix.neg_apply] at hij'
      rw [hij', neg_neg]
  right_inv v := by
    ext i
    · simp [coordsToSkewHermFun]
    · simp [coordsToSkewHermFun, i.2.ne, i.2]

private def coordsToHermFun (n : ℕ)
    (v : (Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ)) :
    CStarMatrix (Fin n) (Fin n) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    if h1 : i = j then (v.1 i : ℂ)
    else if h2 : i < j then v.2 ⟨(i, j), h2⟩
    else star (v.2 ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h1)⟩))

private lemma coordsToHermFun_mem (n : ℕ)
    (v : (Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ)) :
    coordsToHermFun n v ∈ hermSubmodule n := by
  rw [mem_hermSubmodule_iff]
  ext i j
  simp only [CStarMatrix.star_apply, coordsToHermFun, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne', not_lt_of_gt hij, hij.ne, hij]
  · simp
  · simp [hji.ne, hji, hji.ne', not_lt_of_gt hji]

/-- Explicit real linear equivalence identifying `hermSubmodule n` with real diagonal entries and
strictly upper-triangular complex entries. -/
def hermLinearEquiv (n : ℕ) :
    hermSubmodule n ≃ₗ[ℝ] (Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ) where
  toFun H :=
    (fun i ↦ ((H : CStarMatrix (Fin n) (Fin n) ℂ) i i).re,
     fun p ↦ (H : CStarMatrix (Fin n) (Fin n) ℂ) p.1.1 p.1.2)
  invFun v := ⟨coordsToHermFun n v, coordsToHermFun_mem n v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := by ext i <;> simp
  left_inv H := by
    apply Subtype.ext; ext i j
    have hH : star (H : CStarMatrix (Fin n) (Fin n) ℂ) =
        (H : CStarMatrix (Fin n) (Fin n) ℂ) := H.2
    simp only [coordsToHermFun, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.ne, hij]
    · simp only [↓reduceDIte]
      have hii := congrArg Complex.im (congrFun (congrFun hH i) i)
      simp only [CStarMatrix.star_apply, Complex.star_def, Complex.conj_im] at hii
      apply Complex.ext <;> simp
      linarith
    · simp only [hji.ne', ↓reduceDIte, not_lt_of_gt hji]
      exact congrFun (congrFun hH i) j
  right_inv v := by
    ext i
    · simp [coordsToHermFun]
    · simp [coordsToHermFun, i.2.ne, i.2]

private lemma card_fin_lt_pairs (n : ℕ) :
    n + 2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n ^ 2 := by
  let e : Fin n × Fin n ≃
      Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2} :=
    { toFun p :=
        if h1 : p.1 = p.2 then Sum.inl p.1
        else if h2 : p.1 < p.2 then Sum.inr (Sum.inl ⟨p, h2⟩)
        else Sum.inr (Sum.inr ⟨(p.2, p.1), lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h1)⟩)
      invFun x := match x with
        | Sum.inl i => (i, i)
        | Sum.inr (Sum.inl p) => p.1
        | Sum.inr (Sum.inr p) => (p.1.2, p.1.1)
      left_inv p := by
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · simp [h.ne, h]
        · simp [h, Prod.ext_iff]
        · simp [h.ne', not_lt_of_gt h]
      right_inv x := by
        rcases x with i | (p | p)
        · simp
        · simp [p.2.ne, p.2]
        · simp [p.2.ne', not_lt_of_gt p.2] }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at hc
  nlinarith

private lemma finrank_coords (n : ℕ) :
    Module.finrank ℝ ((Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ)) = n ^ 2 := by
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype,
    Complex.finrank_real_complex]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm _ 2]
  exact card_fin_lt_pairs n

private instance instFiniteDimensionalSkewHerm (n : ℕ) :
    FiniteDimensional ℝ (skewHermSubmodule n) :=
  (skewHermLinearEquiv n).symm.finiteDimensional

/-- Real dimension of the skew-Hermitian $n \times n$ matrices:
$\dim_{\mathbb{R}} \mathfrak{u}(n) = n^2$. -/
theorem finrank_skewHermSubmodule (n : ℕ) :
    Module.finrank ℝ (skewHermSubmodule n) = n ^ 2 := by
  rw [(skewHermLinearEquiv n).finrank_eq, finrank_coords]

/-- Real dimension of the Hermitian $n \times n$ matrices:
$\dim_{\mathbb{R}} \mathrm{Herm}_n = n^2$. -/
theorem finrank_hermSubmodule (n : ℕ) :
    Module.finrank ℝ (hermSubmodule n) = n ^ 2 := by
  rw [(hermLinearEquiv n).finrank_eq, finrank_coords]

/-- Real dimension of $M_n(\mathbb{C})$: $\dim_{\mathbb{R}} M_n(\mathbb{C}) = 2 n^2$. -/
theorem finrank_cstarMatrix (n : ℕ) :
    Module.finrank ℝ (CStarMatrix (Fin n) (Fin n) ℂ) = 2 * n ^ 2 := by
  let e : CStarMatrix (Fin n) (Fin n) ℂ ≃ₗ[ℝ] Fin n → Fin n → ℂ :=
    { toFun M i j := M i j
      invFun M := CStarMatrix.ofMatrix (Matrix.of M)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- The exponential of any skew-Hermitian matrix is unitary. -/
theorem exp_mem_unitary_of_mem_skewHermSubmodule {n : ℕ}
    {S : CStarMatrix (Fin n) (Fin n) ℂ} (hS : S ∈ skewHermSubmodule n) :
    NormedSpace.exp S ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ) := by
  rw [mem_skewHermSubmodule_iff] at hS
  rw [Unitary.mem_iff, NormedSpace.star_exp, hS]
  let +nondep : NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  constructor
  · rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
      NormedSpace.exp_zero]
  · rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel,
      NormedSpace.exp_zero]

/-- Exponential map from skew-Hermitian $n \times n$ matrices into the unitary group $U(n)$. -/
def skewHermExp (n : ℕ) (S : skewHermSubmodule n) : unitary (CStarMatrix (Fin n) (Fin n) ℂ) :=
  ⟨NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ),
    exp_mem_unitary_of_mem_skewHermSubmodule S.2⟩

lemma skewHermExp_def (n : ℕ) (S : skewHermSubmodule n) :
    skewHermExp n S =
      ⟨NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ),
        exp_mem_unitary_of_mem_skewHermSubmodule S.2⟩ := by rfl

@[simp]
lemma coe_skewHermExp (n : ℕ) (S : skewHermSubmodule n) :
    (skewHermExp n S : CStarMatrix (Fin n) (Fin n) ℂ) =
      NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ) := by rfl

@[simp]
lemma skewHermExp_zero (n : ℕ) : skewHermExp n 0 = 1 := by apply Subtype.ext; simp

end SkewHermSubspaces

/-! ### Section 2: Local Exponential-Polar Diffeomorphism Near the Identity -/

section LocalExpPolar

private instance instNormedSpaceSkewHerm (n : ℕ) : NormedSpace ℝ (skewHermSubmodule n) where
  norm_smul_le r S := by
    change ‖r • (S : CStarMatrix (Fin n) (Fin n) ℂ)‖ ≤
      ‖r‖ * ‖(S : CStarMatrix (Fin n) (Fin n) ℂ)‖
    have hsmul : r • (S : CStarMatrix (Fin n) (Fin n) ℂ) =
        (r : ℂ) • (S : CStarMatrix (Fin n) (Fin n) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul, norm_smul, Complex.norm_real]

private instance instNormedSpaceHerm (n : ℕ) : NormedSpace ℝ (hermSubmodule n) where
  norm_smul_le r H := by
    change ‖r • (H : CStarMatrix (Fin n) (Fin n) ℂ)‖ ≤
      ‖r‖ * ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖
    have hsmul : r • (H : CStarMatrix (Fin n) (Fin n) ℂ) =
        (r : ℂ) • (H : CStarMatrix (Fin n) (Fin n) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul, norm_smul, Complex.norm_real]

private def expPolarMap (n : ℕ) (p : skewHermSubmodule n × hermSubmodule n) :
    CStarMatrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp (p.1 : CStarMatrix (Fin n) (Fin n) ℂ) *
    (1 + (p.2 : CStarMatrix (Fin n) (Fin n) ℂ))

private def subtypeSkewL (n : ℕ) :
    skewHermSubmodule n →L[ℝ] CStarMatrix (Fin n) (Fin n) ℂ where
  toLinearMap := (skewHermSubmodule n).subtype
  cont := continuous_subtype_val

private def subtypeHermL (n : ℕ) :
    hermSubmodule n →L[ℝ] CStarMatrix (Fin n) (Fin n) ℂ where
  toLinearMap := (hermSubmodule n).subtype
  cont := continuous_subtype_val

private def expPolarDerivEquiv (n : ℕ) :
    (skewHermSubmodule n × hermSubmodule n) ≃L[ℝ] CStarMatrix (Fin n) (Fin n) ℂ :=
  let toLin : (skewHermSubmodule n × hermSubmodule n) →ₗ[ℝ] CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun p := (p.1 : CStarMatrix (Fin n) (Fin n) ℂ) + (p.2 : CStarMatrix (Fin n) (Fin n) ℂ)
      map_add' p q := by simp [add_add_add_comm]
      map_smul' r p := by simp [smul_add] }
  let invLin : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℝ] (skewHermSubmodule n × hermSubmodule n) :=
    { toFun M :=
        (⟨((1 / 2 : ℝ) • (M - star M)), by
            rw [mem_skewHermSubmodule_iff]
            ext i j
            simp only [CStarMatrix.star_apply, CStarMatrix.neg_apply, CStarMatrix.smul_apply,
              CStarMatrix.sub_apply, Complex.real_smul, star_sub, star_mul, Complex.star_def,
              Complex.conj_ofReal, Complex.conj_conj]
            ring⟩,
         ⟨((1 / 2 : ℝ) • (M + star M)), by
            rw [mem_hermSubmodule_iff]
            ext i j
            simp only [CStarMatrix.star_apply, CStarMatrix.smul_apply, CStarMatrix.add_apply,
              Complex.real_smul, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
              Complex.conj_conj]
            ring⟩)
      map_add' M N := by ext i j <;> simp [star_add, smul_add] <;> ring
      map_smul' r M := by ext i j <;> simp [CStarMatrix.star_apply, Complex.real_smul] <;> ring }
  { toLinearMap := toLin
    invFun := invLin
    left_inv p := by
      have hS (i j : Fin n) : star ((p.1 : CStarMatrix (Fin n) (Fin n) ℂ) j i) =
          -(p.1 : CStarMatrix (Fin n) (Fin n) ℂ) i j := congrFun (congrFun p.1.2 i) j
      have hH (i j : Fin n) : star ((p.2 : CStarMatrix (Fin n) (Fin n) ℂ) j i) =
          (p.2 : CStarMatrix (Fin n) (Fin n) ℂ) i j := congrFun (congrFun p.2.2 i) j
      ext i j <;>
        (simp only [toLin, invLin, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_mk,
          CStarMatrix.smul_apply, CStarMatrix.sub_apply, CStarMatrix.add_apply, Complex.real_smul,
          CStarMatrix.star_apply, star_add, hS, hH]; push_cast; ring)
    right_inv M := by
      ext i j
      simp only [toLin, invLin, LinearMap.coe_mk, AddHom.coe_mk, CStarMatrix.add_apply,
        CStarMatrix.smul_apply, CStarMatrix.sub_apply, Complex.real_smul]
      push_cast
      ring
    continuous_toFun :=
      ((subtypeSkewL n).comp (ContinuousLinearMap.fst ℝ _ _)).continuous.add
        ((subtypeHermL n).comp (ContinuousLinearMap.snd ℝ _ _)).continuous
    continuous_invFun := by
      refine Continuous.prodMk ?_ ?_
      · exact Continuous.subtype_mk
          ((continuous_const (y := (1 / 2 : ℝ))).smul (continuous_id.sub continuous_star)) _
      · exact Continuous.subtype_mk
          ((continuous_const (y := (1 / 2 : ℝ))).smul (continuous_id.add continuous_star)) _ }

private lemma contDiff_expPolarMap (n : ℕ) : ContDiff ℝ 1 (expPolarMap n) := by
  let ι₁ : skewHermSubmodule n × hermSubmodule n →L[ℝ] CStarMatrix (Fin n) (Fin n) ℂ :=
    (subtypeSkewL n).comp (ContinuousLinearMap.fst ℝ (skewHermSubmodule n) (hermSubmodule n))
  let ι₂ : skewHermSubmodule n × hermSubmodule n →L[ℝ] CStarMatrix (Fin n) (Fin n) ℂ :=
    (subtypeHermL n).comp (ContinuousLinearMap.snd ℝ (skewHermSubmodule n) (hermSubmodule n))
  have h1 : ContDiff ℝ 1 fun p ↦ NormedSpace.exp (ι₁ p) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp ι₁.contDiff
  have h2 : ContDiff ℝ 1 fun p ↦ (1 : CStarMatrix (Fin n) (Fin n) ℂ) + ι₂ p :=
    contDiff_const.add ι₂.contDiff
  exact h1.mul h2

private lemma hasFDerivAt_expPolarMap (n : ℕ) :
    HasFDerivAt (expPolarMap n) (expPolarDerivEquiv n :
      skewHermSubmodule n × hermSubmodule n →L[ℝ] CStarMatrix (Fin n) (Fin n) ℂ)
      ((0, 0) : skewHermSubmodule n × hermSubmodule n) := by
  let z₀ : skewHermSubmodule n × hermSubmodule n := (0, 0)
  let ι₁ : skewHermSubmodule n × hermSubmodule n →L[ℝ] CStarMatrix (Fin n) (Fin n) ℂ :=
    (subtypeSkewL n).comp (ContinuousLinearMap.fst ℝ (skewHermSubmodule n) (hermSubmodule n))
  let ι₂ : skewHermSubmodule n × hermSubmodule n →L[ℝ] CStarMatrix (Fin n) (Fin n) ℂ :=
    (subtypeHermL n).comp (ContinuousLinearMap.snd ℝ (skewHermSubmodule n) (hermSubmodule n))
  have h1 : HasFDerivAt (fun p ↦ NormedSpace.exp (ι₁ p)) ι₁ z₀ := by
    have hexp : HasFDerivAt
        (NormedSpace.exp : CStarMatrix (Fin n) (Fin n) ℂ → CStarMatrix (Fin n) (Fin n) ℂ)
        (ContinuousLinearMap.id ℝ (CStarMatrix (Fin n) (Fin n) ℂ)) (ι₁ z₀) :=
      (show ι₁ z₀ = 0 by simp [ι₁, z₀]) ▸ hasFDerivAt_exp_zero
    exact (hexp.comp z₀ ι₁.hasFDerivAt).congr_fderiv (ContinuousLinearMap.id_comp ι₁)
  have h2 : HasFDerivAt (fun p ↦ (1 : CStarMatrix (Fin n) (Fin n) ℂ) + ι₂ p) ι₂ z₀ :=
    ((hasFDerivAt_const (1 : CStarMatrix (Fin n) (Fin n) ℂ) z₀).add ι₂.hasFDerivAt).congr_fderiv
      (zero_add ι₂)
  exact (h1.mul' h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨S, H⟩ ↦ by
    change NormedSpace.exp (ι₁ z₀) * ι₂ (S, H) + ι₁ (S, H) * (1 + ι₂ z₀) =
      (S : CStarMatrix (Fin n) (Fin n) ℂ) + H
    have h10 : ι₁ z₀ = 0 := by simp [ι₁, z₀]
    have h20 : ι₂ z₀ = 0 := by simp [ι₂, z₀]
    rw [h10, h20, NormedSpace.exp_zero, one_mul, add_zero, mul_one, add_comm]
    rfl)

private lemma eq_zero_of_one_add_sq_eq_one {n : ℕ} {H : CStarMatrix (Fin n) (Fin n) ℂ}
    (hsq : (1 + H) ^ 2 = 1) (hnorm : ‖H‖ < 1) : H = 0 := by
  have h2H : (2 : ℂ) • H = -(H * H) := by
    have hexp : (1 + H) ^ 2 = 1 + (2 : ℂ) • H + H * H := by
      simp only [sq, mul_add, add_mul, one_mul, mul_one, two_smul]
      abel
    rw [hexp] at hsq
    have hsub := congrArg (fun x ↦ x - 1) hsq
    simp only [sub_self] at hsub
    have hsub' : 1 + ((2 : ℂ) • H + H * H) - 1 = 0 := by simpa [add_assoc] using hsub
    rw [add_sub_cancel_left] at hsub'
    exact eq_neg_of_add_eq_zero_left hsub'
  have hineq : 2 * ‖H‖ ≤ ‖H‖ * ‖H‖ := by
    calc
      2 * ‖H‖ = ‖(2 : ℂ) • H‖ := by rw [norm_smul]; norm_num
      _ = ‖-(H * H)‖ := by rw [h2H]
      _ = ‖H * H‖ := norm_neg _
      _ ≤ ‖H‖ * ‖H‖ := norm_mul_le _ _
  have h0 : ‖H‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖H‖ := lt_of_le_of_ne (norm_nonneg H) (Ne.symm hne)
    nlinarith
  exact norm_eq_zero.mp h0

private lemma exists_local_skewHerm_log (n : ℕ) :
    ∃ r₀ > 0, ∃ σ : CStarMatrix (Fin n) (Fin n) ℂ → skewHermSubmodule n,
      DifferentiableOn ℝ σ (Metric.ball 1 r₀) ∧
      (∀ U ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ), ‖U - 1‖ < r₀ →
        U = NormedSpace.exp (σ U : CStarMatrix (Fin n) (Fin n) ℂ)) ∧
      ∃ r₁ > 0, ∀ S : skewHermSubmodule n, ‖S‖ < r₁ →
        NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ) ∈ Metric.ball 1 r₀ ∧
        σ (NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ)) = S := by
  have _ : CompleteSpace (skewHermSubmodule n) := (isClosed_skewHermSubmodule n).completeSpace_coe
  have _ : CompleteSpace (hermSubmodule n) := (isClosed_hermSubmodule n).completeSpace_coe
  have hcd : ContDiffAt ℝ (1 : ℕ∞ω) (expPolarMap n) (0, 0) :=
    (contDiff_expPolarMap n).contDiffAt
  have hfd := hasFDerivAt_expPolarMap n
  have hstrict := hcd.hasStrictFDerivAt hfd one_ne_zero
  let inv := hcd.localInverse hfd one_ne_zero
  have h1_eq : expPolarMap n (0, 0) = 1 := by simp [expPolarMap]
  have hcd_inv : ContDiffAt ℝ (1 : ℕ∞ω) inv 1 := h1_eq ▸ hcd.to_localInverse hfd one_ne_zero
  obtain ⟨u, hu_nhds, hu_cd⟩ := hcd_inv.contDiffOn le_rfl (by simp)
  have hinv_one : inv 1 = (0, 0) := h1_eq ▸ hcd.localInverse_apply_image hfd one_ne_zero
  have hinv_cont : ContinuousAt inv 1 := h1_eq ▸ hstrict.localInverse_continuousAt
  have hη_nhds : {y : CStarMatrix (Fin n) (Fin n) ℂ |
      ‖((inv y).2 : CStarMatrix (Fin n) (Fin n) ℂ)‖ < 1} ∈
      𝓝 (1 : CStarMatrix (Fin n) (Fin n) ℂ) := by
    have hcont : ContinuousAt (fun y ↦ ‖((inv y).2 : CStarMatrix (Fin n) (Fin n) ℂ)‖) 1 :=
      ((continuous_subtype_val.comp continuous_snd).continuousAt.comp hinv_cont).norm
    have hlt : ‖((inv (1 : CStarMatrix (Fin n) (Fin n) ℂ)).2 :
        CStarMatrix (Fin n) (Fin n) ℂ)‖ < 1 := by rw [hinv_one]; simp
    exact hcont.preimage_mem_nhds (Iio_mem_nhds hlt)
  have h_right : ∀ᶠ y in 𝓝 (1 : CStarMatrix (Fin n) (Fin n) ℂ), expPolarMap n (inv y) = y :=
    h1_eq ▸ hstrict.eventually_right_inverse
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hu_nhds h_right) hη_nhds)
  let σ : CStarMatrix (Fin n) (Fin n) ℂ → skewHermSubmodule n := fun y ↦ (inv y).1
  have hσ_diff : DifferentiableOn ℝ σ (Metric.ball 1 r₀) :=
    (ContinuousLinearMap.fst ℝ (skewHermSubmodule n) (hermSubmodule n)).differentiable
      |>.comp_differentiableOn ((hu_cd.differentiableOn one_ne_zero).mono
        (hr₀_sub.trans (Set.inter_subset_left.trans Set.inter_subset_left)))
  have hσ_unitary : ∀ U ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ), ‖U - 1‖ < r₀ →
      U = NormedSpace.exp (σ U : CStarMatrix (Fin n) (Fin n) ℂ) := by
    intro U hU hU_dist
    have hU_mem : U ∈ Metric.ball (1 : CStarMatrix (Fin n) (Fin n) ℂ) r₀ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hU_dist
    have hU_eq : expPolarMap n (inv U) = U := (hr₀_sub hU_mem).1.2
    have hU_norm : ‖((inv U).2 : CStarMatrix (Fin n) (Fin n) ℂ)‖ < 1 := (hr₀_sub hU_mem).2
    set S := (inv U).1
    set H := (inv U).2
    let Sm : CStarMatrix (Fin n) (Fin n) ℂ := S
    let Hm : CStarMatrix (Fin n) (Fin n) ℂ := H
    have hU_star : star U = (1 + Hm) * NormedSpace.exp (-Sm) := by
      rw [← hU_eq, expPolarMap, star_mul, star_add, star_one,
        mem_hermSubmodule_iff.mp H.2, NormedSpace.star_exp, mem_skewHermSubmodule_iff.mp S.2]
    have h1_mul : (1 : CStarMatrix (Fin n) (Fin n) ℂ) = (1 + Hm) ^ 2 := by
      let +nondep : NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
      calc
        (1 : CStarMatrix (Fin n) (Fin n) ℂ) = star U * U := (Unitary.mem_iff.mp hU).1.symm
        _ = (1 + Hm) * NormedSpace.exp (-Sm) * (NormedSpace.exp Sm * (1 + Hm)) := by
              rw [hU_star, ← hU_eq, expPolarMap]
        _ = (1 + Hm) * (NormedSpace.exp (-Sm) * NormedSpace.exp Sm) * (1 + Hm) := by
              simp only [mul_assoc]
        _ = (1 + Hm) * 1 * (1 + Hm) := by
            rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
              NormedSpace.exp_zero]
        _ = (1 + Hm) ^ 2 := by rw [mul_one, sq]
    have hH0 : Hm = 0 := eq_zero_of_one_add_sq_eq_one h1_mul.symm hU_norm
    change U = NormedSpace.exp Sm
    calc
      U = expPolarMap n (S, H) := hU_eq.symm
      _ = NormedSpace.exp Sm := by simp [expPolarMap, Sm, Hm, hH0]
  have hexp_nhds : {S : skewHermSubmodule n |
      NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ) ∈
        Metric.ball (1 : CStarMatrix (Fin n) (Fin n) ℂ) r₀} ∈ 𝓝 (0 : skewHermSubmodule n) := by
    have hcont : ContinuousAt (fun S : skewHermSubmodule n ↦
        NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ)) 0 := by
      rw [ContinuousAt, Submodule.coe_zero, NormedSpace.exp_zero]
      exact (NormedSpace.tendsto_exp_nhds_zero_nhds_one ℝ).comp
        (continuous_subtype_val.continuousAt (x := (0 : skewHermSubmodule n)))
    refine hcont.preimage_mem_nhds ?_
    simpa [NormedSpace.exp_zero] using
      Metric.ball_mem_nhds (1 : CStarMatrix (Fin n) (Fin n) ℂ) hr₀_pos
  have hsrc_nhds : {S : skewHermSubmodule n | inv (expPolarMap n (S, 0)) = (S, 0)} ∈
      𝓝 (0 : skewHermSubmodule n) :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hstrict.eventually_left_inverse
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hexp_nhds hsrc_nhds)
  refine ⟨r₀, hr₀_pos, σ, hσ_diff, hσ_unitary, r₁, hr₁_pos, fun S hS ↦ ?_⟩
  have hS_mem := hr₁_sub (by simpa [Metric.mem_ball, dist_zero_right] using hS)
  refine ⟨hS_mem.1, ?_⟩
  have hΦ : NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ) =
      expPolarMap n (S, (0 : hermSubmodule n)) := by simp [expPolarMap]
  rw [hΦ]
  exact congrArg Prod.fst hS_mem.2

end LocalExpPolar

/-! ### Section 3: Codimension-3 Charts for Repeated-Eigenvalue Unitaries -/

section RepeatedEigenvalueCharts

private def distinctPairEquiv (n : ℕ) (a b : Fin n) (hab : a ≠ b) :
    Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
  let rest := {k : Fin n // k ≠ a ∧ k ≠ b}
  have hcard : Fintype.card rest = n - 2 := by
    let S : Finset (Fin n) := {a, b}
    have hS_card : S.card = 2 := Finset.card_pair hab
    have hcompl : ((Finset.univ : Finset (Fin n)) \ S).card = n - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
        hS_card]
    have heq : Fintype.card rest = ((Finset.univ : Finset (Fin n)) \ S).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun k := ⟨k.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S, k.2.1, k.2.2]⟩⟩
          invFun k := ⟨k.1, by
            have hk := Finset.mem_sdiff.mp k.2
            simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            exact hk.2⟩
          left_inv _ := rfl
          right_inv _ := rfl }
    exact heq.trans hcompl
  let eRest : Fin (n - 2) ≃ rest := (Fintype.equivFinOfCardEq hcard).symm
  { toFun := Sum.elim (fun i : Fin 2 ↦ if i = 0 then a else b) (fun r ↦ (eRest r).1)
    invFun k :=
      if hka : k = a then Sum.inl 0
      else if hkb : k = b then Sum.inl 1
      else Sum.inr (eRest.symm ⟨k, hka, hkb⟩)
    left_inv x := by
      rcases x with i | r
      · fin_cases i <;> simp [hab.symm]
      · have hr := (eRest r).2
        simp [hr.1, hr.2]
    right_inv k := by
      by_cases hka : k = a
      · simp [hka]
      · by_cases hkb : k = b
        · simp [hkb, hab.symm]
        · simp [hka, hkb] }

private lemma distinctPairEquiv_inl_zero (n : ℕ) (a b : Fin n) (hab : a ≠ b) :
    distinctPairEquiv n a b hab (Sum.inl 0) = a := rfl

private lemma distinctPairEquiv_inl_one (n : ℕ) (a b : Fin n) (hab : a ≠ b) :
    distinctPairEquiv n a b hab (Sum.inl 1) = b := rfl

private lemma ofMatrix_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    CStarMatrix.ofMatrix A * CStarMatrix.ofMatrix B = CStarMatrix.ofMatrix (A * B) := by
  ext i j; simp [CStarMatrix.mul_apply, Matrix.mul_apply]

private lemma star_ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    star (CStarMatrix.ofMatrix A) = CStarMatrix.ofMatrix (star A) := by
  ext i j; simp [CStarMatrix.star_apply, Matrix.star_eq_conjTranspose]

private lemma isUnit_det_one_add_conjTranspose_mul_self {k m : ℕ} (M : Matrix (Fin k) (Fin m) ℂ) :
    IsUnit ((1 : Matrix (Fin m) (Fin m) ℂ) + Mᴴ * M).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h0 : (star v ⬝ᵥ ((1 + Mᴴ * M) *ᵥ v)).re = 0 := by
    rw [hv_ker, dotProduct_zero, Complex.zero_re]
  have hquad : star v ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ v)) = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have hexp : (star v ⬝ᵥ ((1 + Mᴴ * M) *ᵥ v)).re =
      (∑ i : Fin m, ‖v i‖ ^ 2) + ∑ j : Fin k, ‖(M *ᵥ v) j‖ ^ 2 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, hquad,
      Complex.add_re]
    have hdot (r : ℕ) (w : Fin r → ℂ) : (star w ⬝ᵥ w).re = ∑ i : Fin r, ‖w i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hdot m v, hdot k (M *ᵥ v)]
  rw [hexp] at h0
  have hsum_v : ∑ i : Fin m, ‖v i‖ ^ 2 = 0 := by
    have h1 : 0 ≤ ∑ i : Fin m, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ j : Fin k, ‖(M *ᵥ v) j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hv0 : v = 0 := by
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_v i
      (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  exact hv_ne hv0

private def blockB (n : ℕ) (A : Matrix (Fin (n - 2)) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin (n - 2)) (Fin 2) ℂ :=
  Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℂ) A

private def blockC (n : ℕ) (A : Matrix (Fin (n - 2)) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin (n - 2)) (Fin (n - 2)) ℂ :=
  Matrix.fromRows (-Aᴴ) (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ)

private lemma blockB_conjTranspose_mul_self (n : ℕ) (A : Matrix (Fin (n - 2)) (Fin 2) ℂ) :
    (blockB n A)ᴴ * blockB n A = 1 + Aᴴ * A := by
  rw [blockB, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows]
  simp

private lemma blockC_conjTranspose_mul_self (n : ℕ) (A : Matrix (Fin (n - 2)) (Fin 2) ℂ) :
    (blockC n A)ᴴ * blockC n A = 1 + A * Aᴴ := by
  rw [blockC, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows]
  simp [add_comm]

private lemma blockB_conjTranspose_mul_blockC (n : ℕ) (A : Matrix (Fin (n - 2)) (Fin 2) ℂ) :
    (blockB n A)ᴴ * blockC n A = 0 := by
  rw [blockB, blockC, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows]
  simp

private def blockP (n : ℕ) (A : Matrix (Fin (n - 2)) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin (n - 2)) (Fin 2 ⊕ Fin (n - 2)) ℂ :=
  blockB n A * (1 + Aᴴ * A)⁻¹ * (blockB n A)ᴴ

private def blockH (n : ℕ) (A : Matrix (Fin (n - 2)) (Fin 2) ℂ)
    (S' : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ) :
    Matrix (Fin 2 ⊕ Fin (n - 2)) (Fin 2 ⊕ Fin (n - 2)) ℂ :=
  blockC n A * (1 + A * Aᴴ)⁻¹ * S' * (1 + A * Aᴴ)⁻¹ * (blockC n A)ᴴ

private abbrev ChartParam (n : ℕ) :=
  ℝ × (Fin (n - 2) → Fin 2 → ℂ) × skewHermSubmodule (n - 2)

private def chartMatrix (n : ℕ) (p q : Fin n) (hpq : p < q) (w : ChartParam n) :
    Matrix (Fin n) (Fin n) ℂ :=
  let e := distinctPairEquiv n p q hpq.ne
  let A := Matrix.of w.2.1
  let S' := CStarMatrix.ofMatrix.symm (w.2.2 : CStarMatrix (Fin (n - 2)) (Fin (n - 2)) ℂ)
  Matrix.reindex e e ((Complex.I * (w.1 : ℂ)) • blockP n A + blockH n A S')

private def chartMap (n : ℕ) (p q : Fin n) (hpq : p < q) (w : ChartParam n) :
    CStarMatrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp (CStarMatrix.ofMatrix (chartMatrix n p q hpq w))

private lemma contDiff_matrix_mul {E ι κ μ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] {A : E → Matrix ι κ ℂ} {B : E → Matrix κ μ ℂ}
    (hA : ∀ i k, ContDiff ℝ ⊤ fun x ↦ A x i k)
    (hB : ∀ k j, ContDiff ℝ ⊤ fun x ↦ B x k j) :
    ∀ i j, ContDiff ℝ ⊤ fun x ↦ (A x * B x) i j := by
  intro i j
  simp_rw [Matrix.mul_apply]
  exact ContDiff.sum fun k _ ↦ (hA i k).mul (hB k j)

private lemma contDiff_matrix_inv {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℂ}
    (hM : ∀ i j, ContDiff ℝ ⊤ fun x ↦ M x i j) (hdet : ∀ x, IsUnit (M x).det) :
    ∀ i j, ContDiff ℝ ⊤ fun x ↦ (M x)⁻¹ i j := by
  intro i j
  have hdet_cd : ContDiff ℝ ⊤ fun x ↦ (M x).det := ContDiff.matrix_det hM
  have hadj_cd : ContDiff ℝ ⊤ fun x ↦ (M x).adjugate i j := by
    simp_rw [Matrix.adjugate_apply]
    refine ContDiff.matrix_det fun a b ↦ ?_
    by_cases ha : a = j
    · subst ha; simpa using contDiff_const
    · simpa [Matrix.updateRow_ne ha] using hM a b
  have hinv_eq : (fun x ↦ (M x)⁻¹ i j) = fun x ↦ (M x).det⁻¹ * (M x).adjugate i j := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hinv_eq]
  exact (hdet_cd.inv fun x ↦ (hdet x).ne_zero).mul hadj_cd

private lemma contDiff_ofMatrix {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {M : E → Matrix ι ι ℂ}
    (hM : ∀ i j, ContDiff ℝ ⊤ fun x ↦ M x i j) :
    ContDiff ℝ ⊤ fun x ↦ CStarMatrix.ofMatrix (M x) := by
  classical
  have heq : (fun x ↦ CStarMatrix.ofMatrix (M x)) =
      fun x ↦ ∑ i : ι, ∑ j : ι,
        (M x i j) • CStarMatrix.ofMatrix (Matrix.single i j (1 : ℂ)) := by
    funext x
    have hmat : M x = ∑ i : ι, ∑ j : ι, (M x i j) • Matrix.single i j (1 : ℂ) := by
      ext a b
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    calc
      CStarMatrix.ofMatrix (M x)
        = (CStarMatrix.ofMatrixL (m := ι) (n := ι) (A := ℂ))
            (∑ i : ι, ∑ j : ι, (M x i j) • Matrix.single i j (1 : ℂ)) := by
              rw [← hmat]; rfl
      _ = ∑ i : ι, ∑ j : ι, (M x i j) • CStarMatrix.ofMatrix (Matrix.single i j (1 : ℂ)) := by
            simp_rw [map_sum, map_smul]; rfl
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hM i j).smul contDiff_const

private lemma contDiff_chartMap (n : ℕ) (p q : Fin n) (hpq : p < q) :
    ContDiff ℝ ⊤ (chartMap n p q hpq) := by
  let pθ : ChartParam n →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _
  let pA : ChartParam n →L[ℝ] (Fin (n - 2) → Fin 2 → ℂ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let pS : ChartParam n →L[ℝ] skewHermSubmodule (n - 2) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hθ : ContDiff ℝ ⊤ fun w : ChartParam n ↦ Complex.I * (w.1 : ℂ) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp pθ.contDiff)
  have hA : ∀ i j, ContDiff ℝ ⊤ fun w : ChartParam n ↦ Matrix.of w.2.1 i j := fun i j ↦
    ((ContinuousLinearMap.proj (R := ℝ) j).comp
      ((ContinuousLinearMap.proj (R := ℝ) i).comp pA)).contDiff
  have hAs : ∀ i j, ContDiff ℝ ⊤ fun w : ChartParam n ↦ (Matrix.of w.2.1)ᴴ i j := fun i j ↦
    Complex.conjCLE.contDiff.comp (hA j i)
  have hS' : ∀ i j, ContDiff ℝ ⊤ fun w : ChartParam n ↦
      CStarMatrix.ofMatrix.symm (w.2.2 : CStarMatrix (Fin (n - 2)) (Fin (n - 2)) ℂ) i j := by
    intro i j
    let ofSymm : CStarMatrix (Fin (n - 2)) (Fin (n - 2)) ℂ →L[ℝ]
        Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ :=
      (CStarMatrix.ofMatrixL (m := Fin (n - 2)) (n := Fin (n - 2))
        (A := ℂ)).symm.toContinuousLinearMap.restrictScalars ℝ
    let projMat : CStarMatrix (Fin (n - 2)) (Fin (n - 2)) ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) i).comp ofSymm)
    exact (projMat.comp ((subtypeSkewL (n - 2)).comp pS)).contDiff
  have hB : ∀ i j, ContDiff ℝ ⊤ fun w : ChartParam n ↦ blockB n (Matrix.of w.2.1) i j := by
    rintro (i | i) j
    · exact contDiff_const
    · exact hA i j
  have hBh : ∀ i j, ContDiff ℝ ⊤ fun w : ChartParam n ↦ (blockB n (Matrix.of w.2.1))ᴴ i j :=
    fun i j ↦ Complex.conjCLE.contDiff.comp (hB j i)
  have hC : ∀ i j, ContDiff ℝ ⊤ fun w : ChartParam n ↦ blockC n (Matrix.of w.2.1) i j := by
    rintro (i | i) j
    · simpa [blockC] using (hAs i j).neg
    · exact contDiff_const
  have hCh : ∀ i j, ContDiff ℝ ⊤ fun w : ChartParam n ↦ (blockC n (Matrix.of w.2.1))ᴴ i j :=
    fun i j ↦ Complex.conjCLE.contDiff.comp (hC j i)
  have hinvB : ∀ i j, ContDiff ℝ ⊤ fun w : ChartParam n ↦
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (Matrix.of w.2.1)ᴴ * Matrix.of w.2.1)⁻¹ i j :=
    contDiff_matrix_inv
      (fun i j ↦ contDiff_const.add (contDiff_matrix_mul hAs hA i j))
      (fun w ↦ isUnit_det_one_add_conjTranspose_mul_self (Matrix.of w.2.1))
  have hinvC : ∀ i j, ContDiff ℝ ⊤ fun w : ChartParam n ↦
      ((1 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ) + Matrix.of w.2.1 * (Matrix.of w.2.1)ᴴ)⁻¹ i j :=
    contDiff_matrix_inv
      (fun i j ↦ contDiff_const.add (contDiff_matrix_mul hA hAs i j))
      (fun w ↦ by
        simpa [Matrix.conjTranspose_conjTranspose] using
          isUnit_det_one_add_conjTranspose_mul_self (Matrix.of w.2.1)ᴴ)
  have hP : ∀ i j, ContDiff ℝ ⊤ fun w : ChartParam n ↦ blockP n (Matrix.of w.2.1) i j :=
    contDiff_matrix_mul (contDiff_matrix_mul hB hinvB) hBh
  have hH : ∀ i j, ContDiff ℝ ⊤ fun w : ChartParam n ↦
      blockH n (Matrix.of w.2.1)
        (CStarMatrix.ofMatrix.symm (w.2.2 : CStarMatrix (Fin (n - 2)) (Fin (n - 2)) ℂ)) i j :=
    contDiff_matrix_mul
      (contDiff_matrix_mul (contDiff_matrix_mul (contDiff_matrix_mul hC hinvC) hS') hinvC) hCh
  have hchart : ∀ i j, ContDiff ℝ ⊤ fun w : ChartParam n ↦ chartMatrix n p q hpq w i j := by
    intro i j
    let e := distinctPairEquiv n p q hpq.ne
    exact (hθ.mul (hP (e.symm i) (e.symm j))).add (hH (e.symm i) (e.symm j))
  exact (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (contDiff_ofMatrix hchart)

private lemma exists_pair_lt_det_ne_zero {n : ℕ} (X₀ : Matrix (Fin n) (Fin 2) ℂ)
    (hX₀ : X₀ᴴ * X₀ = 1) :
    ∃ p q : Fin n, ∃ hpq : p < q,
      IsUnit (Matrix.of fun i j : Fin 2 ↦
        X₀ (distinctPairEquiv n p q hpq.ne (Sum.inl i)) j).det := by
  let c₀ : Fin n → ℂ := fun k ↦ X₀ k 0
  let c₁ : Fin n → ℂ := fun k ↦ X₀ k 1
  have h00 : ∑ k : Fin n, star (c₀ k) * c₀ k = 1 := by
    simpa [c₀, Matrix.mul_apply] using congrFun (congrFun hX₀ 0) 0
  have h01 : ∑ k : Fin n, star (c₀ k) * c₁ k = 0 := by
    simpa [c₀, c₁, Matrix.mul_apply] using congrFun (congrFun hX₀ 0) 1
  have h11 : ∑ k : Fin n, star (c₁ k) * c₁ k = 1 := by
    simpa [c₁, Matrix.mul_apply] using congrFun (congrFun hX₀ 1) 1
  have hc₀_ne : c₀ ≠ 0 := fun hc0 ↦ by simp [hc0] at h00
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hc₀_ne
  let μ : ℂ := c₁ a / c₀ a
  let v : Fin n → ℂ := fun k ↦ c₁ k - μ * c₀ k
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hc1_eq : ∀ k, c₁ k = μ * c₀ k := fun k ↦ sub_eq_zero.mp (congrFun hv0 k)
    have hμ0 : μ = 0 := by
      have h := h01
      simp_rw [hc1_eq, ← mul_assoc, mul_comm (star (c₀ _)) μ, mul_assoc, ← Finset.mul_sum, h00,
        mul_one] at h
      exact h
    have h11' := h11
    simp [hc1_eq, hμ0] at h11'
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hv_ne
  have hva : v a = 0 := by simp [v, μ, div_mul_cancel₀ _ ha]
  have hab_ne : a ≠ b := fun h ↦ hb (h ▸ hva)
  have hdet_ab : c₀ a * c₁ b - c₀ b * c₁ a ≠ 0 := by
    have hdiff : c₀ a * c₁ b - c₀ b * c₁ a = c₀ a * v b := by
      dsimp only [v, μ]
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ ha]
      ring
    rw [hdiff]
    exact mul_ne_zero ha hb
  rcases lt_or_gt_of_ne hab_ne with hab | hba
  · refine ⟨a, b, hab, ?_⟩
    rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
    simpa [c₀, c₁, distinctPairEquiv_inl_zero, distinctPairEquiv_inl_one,
      mul_comm (X₀ a 1) (X₀ b 0)] using hdet_ab
  · refine ⟨b, a, hba, ?_⟩
    rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
    have hneg : X₀ b 0 * X₀ a 1 - X₀ b 1 * X₀ a 0 = -(c₀ a * c₁ b - c₀ b * c₁ a) := by
      simp only [c₀, c₁]; ring
    simpa [distinctPairEquiv_inl_zero, distinctPairEquiv_inl_one, hneg] using
      neg_ne_zero.mpr hdet_ab

private lemma exp_ofMatrix_diagonal {n : ℕ} (α : Fin n → ℂ) :
    NormedSpace.exp (CStarMatrix.ofMatrix (Matrix.diagonal α)) =
      CStarMatrix.ofMatrix (Matrix.diagonal fun k ↦ Complex.exp (α k)) := by
  let φ : (Fin n → ℂ) →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun v := CStarMatrix.ofMatrix (Matrix.diagonal v)
      map_one' := by ext i j; by_cases hij : i = j <;> simp [hij, CStarMatrix.one_apply]
      map_mul' v w := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [CStarMatrix.mul_apply, Matrix.diagonal]
        · simp [CStarMatrix.mul_apply, Matrix.diagonal, hij]
      map_zero' := by ext i j; simp
      map_add' v w := by ext i j; by_cases hij : i = j <;> simp [hij]
      commutes' c := by
        ext i j
        by_cases hij : i = j <;> simp [hij, Algebra.algebraMap_eq_smul_one]
      map_star' v := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [CStarMatrix.star_apply]
        · simp [CStarMatrix.star_apply, hij, Ne.symm hij] }
  have hφ_cont : Continuous φ :=
    (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := ℂ)).continuous.comp
      (continuous_pi fun i ↦ continuous_pi fun j ↦ by
        by_cases hij : i = j
        · subst hij; simpa [Matrix.diagonal] using continuous_apply i
        · simpa [Matrix.diagonal, hij] using continuous_const)
  let +nondep : NormedAlgebra ℚ (Fin n → ℂ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  have hmap := NormedSpace.map_exp φ hφ_cont α
  have hpi : NormedSpace.exp α = fun k ↦ Complex.exp (α k) := by
    ext k; simp [Complex.exp_eq_exp_ℂ]
  rw [hpi] at hmap
  exact hmap.symm

private lemma exp_ofMatrix_conj_unitary {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp (CStarMatrix.ofMatrix (W * D * star W)) =
      CStarMatrix.ofMatrix W * NormedSpace.exp (CStarMatrix.ofMatrix D) *
        star (CStarMatrix.ofMatrix W) := by
  let Wc : CStarMatrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix W
  have hWc1 : Wc * star Wc = 1 := by
    rw [star_ofMatrix, ofMatrix_mul, Matrix.mem_unitaryGroup_iff.mp hW]; rfl
  have hWc2 : star Wc * Wc = 1 := by
    rw [star_ofMatrix, ofMatrix_mul, Matrix.mem_unitaryGroup_iff'.mp hW]; rfl
  let ψ : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun M := Wc * M * star Wc
      map_one' := by simp [hWc1]
      map_mul' M N := by
        simp only [mul_assoc]; rw [← mul_assoc (star Wc) Wc, hWc2, one_mul]
      map_zero' := by simp
      map_add' M N := by simp [mul_add, add_mul]
      commutes' c := by
        simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hWc1]
      map_star' M := by simp [star_mul, mul_assoc] }
  have hψ_cont : Continuous ψ := (continuous_const.mul continuous_id).mul continuous_const
  let +nondep : NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  have hmap := NormedSpace.map_exp ψ hψ_cont (CStarMatrix.ofMatrix D)
  have harg : ψ (CStarMatrix.ofMatrix D) = CStarMatrix.ofMatrix (W * D * star W) := by
    simp [ψ, Wc, star_ofMatrix, ofMatrix_mul]
  rw [harg] at hmap
  exact hmap.symm

private lemma exists_chart_mem_of_not_hasNoRepeatedEigenvalues {n : ℕ}
    {U : CStarMatrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ))
    (hrep : ¬ HasNoRepeatedEigenvalues (CStarMatrix.ofMatrix.symm U)) :
    ∃ p q : Fin n, ∃ hpq : p < q, ∃ w : ChartParam n, U = chartMap n p q hpq w := by
  let Um : Matrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix.symm U
  have hU_eq : U = CStarMatrix.ofMatrix Um := (Equiv.apply_symm_apply CStarMatrix.ofMatrix U).symm
  have hUm : Um ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    apply CStarMatrix.ofMatrix.injective
    rw [← ofMatrix_mul, ← star_ofMatrix, ← hU_eq]
    exact (Unitary.mem_iff.mp hU).1
  have hnorm : IsStarNormal Um :=
    ⟨(Matrix.mem_unitaryGroup_iff'.mp hUm).trans (Matrix.mem_unitaryGroup_iff.mp hUm).symm⟩
  obtain ⟨W, hW, d, hU_diag⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star Um).mp hnorm
  have hd_not_inj : ¬ Function.Injective d := by
    intro hd_inj
    apply hrep
    change HasNoRepeatedEigenvalues Um
    rw [hU_diag]
    exact (hasNoRepeatedEigenvalues_conj_unitary hW).mpr
      ((hasNoRepeatedEigenvalues_diagonal_iff d).mpr hd_inj)
  have hd_norm : ∀ k : Fin n, ‖d k‖ = 1 := by
    intro k
    have hWstar : star W ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_star]
      exact Matrix.mem_unitaryGroup_iff'.mp hW
    have hdiag_eq : Matrix.diagonal d = star W * Um * W := by
      rw [hU_diag]
      simp only [Matrix.mul_assoc]
      rw [Matrix.mem_unitaryGroup_iff'.mp hW, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mem_unitaryGroup_iff'.mp hW, Matrix.one_mul]
    have hdiag_mem : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      hdiag_eq ▸ Submonoid.mul_mem _ (Submonoid.mul_mem _ hWstar hUm) hW
    have hii := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hdiag_mem) k) k
    have hmul : star (d k) * d k = 1 := by simpa [Matrix.mul_apply, Matrix.diagonal] using hii
    have hsq : ‖d k‖ ^ 2 = 1 := by
      have hnorm_eq : ‖star (d k) * d k‖ = 1 := by rw [hmul, norm_one]
      simpa [norm_mul, norm_star, sq] using hnorm_eq
    nlinarith [norm_nonneg (d k)]
  let φ : Fin n → ℝ := fun k ↦ (d k).arg
  have hd_exp : ∀ k : Fin n, Complex.exp (Complex.I * (φ k : ℂ)) = d k := fun k ↦ by
    have h := Complex.norm_mul_exp_arg_mul_I (d k)
    rw [hd_norm k, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  obtain ⟨i₀, j₀, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hd_not_inj
  let θ : ℝ := φ i₀
  have hj₀_exp : Complex.exp (Complex.I * (θ : ℂ)) = d j₀ := by rw [← hij_eq]; exact hd_exp i₀
  let eCol := distinctPairEquiv n i₀ j₀ hij_ne
  let X₀ : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun r b ↦ W r (eCol (Sum.inl b))
  have hX₀ : X₀ᴴ * X₀ = 1 := by
    ext a b
    have hW1 : Wᴴ * W = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
    have he := congrFun (congrFun hW1 (eCol (Sum.inl a))) (eCol (Sum.inl b))
    have hab_iff : (eCol (Sum.inl a) = eCol (Sum.inl b)) ↔ (a = b) :=
      ⟨fun h ↦ by simpa using Sum.inl.inj (eCol.injective h), fun h ↦ by rw [h]⟩
    simpa [X₀, Matrix.mul_apply, Matrix.one_apply, hab_iff] using he
  obtain ⟨p, q, hpq, hX₁_unit⟩ := exists_pair_lt_det_ne_zero X₀ hX₀
  let e := distinctPairEquiv n p q hpq.ne
  let W_blk : Matrix (Fin 2 ⊕ Fin (n - 2)) (Fin 2 ⊕ Fin (n - 2)) ℂ := W.submatrix e eCol
  have hW_blk_left : W_blkᴴ * W_blk = 1 := by
    ext a b
    have hW1 : Wᴴ * W = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
    have he := congrFun (congrFun hW1 (eCol a)) (eCol b)
    rw [Matrix.mul_apply, ← e.sum_comp] at he
    simpa [W_blk, Matrix.mul_apply, Matrix.one_apply, eCol.injective.eq_iff] using he
  have hW_blk_right : W_blk * W_blkᴴ = 1 := by
    ext a b
    have hW2 : W * Wᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW
    have he := congrFun (congrFun hW2 (e a)) (e b)
    rw [Matrix.mul_apply, ← eCol.sum_comp] at he
    simpa [W_blk, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using he
  let X : Matrix (Fin 2 ⊕ Fin (n - 2)) (Fin 2) ℂ := W_blk.toCols₁
  let Y : Matrix (Fin 2 ⊕ Fin (n - 2)) (Fin (n - 2)) ℂ := W_blk.toCols₂
  have hW_cols : W_blk = Matrix.fromCols X Y := (Matrix.fromCols_toCols W_blk).symm
  have hXY_sum : X * Xᴴ + Y * Yᴴ = 1 := by
    have h := hW_blk_right
    rw [hW_cols, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromCols_mul_fromRows] at h
    exact h
  have hXX : Xᴴ * X = 1 ∧ Xᴴ * Y = 0 ∧ Yᴴ * X = 0 ∧ Yᴴ * Y = 1 := by
    have h := hW_blk_left
    rw [hW_cols, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one] at h
    exact Matrix.fromBlocks_inj.mp h
  let X₁ : Matrix (Fin 2) (Fin 2) ℂ := X.toRows₁
  let X₂ : Matrix (Fin (n - 2)) (Fin 2) ℂ := X.toRows₂
  have hX_rows : X = Matrix.fromRows X₁ X₂ := (Matrix.fromRows_toRows X).symm
  have hX₁_eq : X₁ = Matrix.of fun i j : Fin 2 ↦ X₀ (e (Sum.inl i)) j := by ext i j; rfl
  have hX₁_unit' : IsUnit X₁.det := hX₁_eq ▸ hX₁_unit
  have hX₁_mul_inv : X₁ * X₁⁻¹ = 1 := Matrix.mul_nonsing_inv X₁ hX₁_unit'
  have hX₁_inv_mul : X₁⁻¹ * X₁ = 1 := Matrix.nonsing_inv_mul X₁ hX₁_unit'
  let A : Matrix (Fin (n - 2)) (Fin 2) ℂ := X₂ * X₁⁻¹
  have hBX₁ : blockB n A * X₁ = X := by
    rw [blockB, Matrix.fromRows_mul, Matrix.one_mul]
    dsimp only [A]
    rw [Matrix.mul_assoc, hX₁_inv_mul, Matrix.mul_one, ← hX_rows]
  have hB_eq : blockB n A = X * X₁⁻¹ := by
    calc
      blockB n A = (blockB n A * X₁) * X₁⁻¹ := by
        rw [Matrix.mul_assoc, hX₁_mul_inv, Matrix.mul_one]
      _ = X * X₁⁻¹ := by rw [hBX₁]
  have hP_eq : blockP n A = X * Xᴴ := by
    have hinv_eq : (1 + Aᴴ * A)⁻¹ = X₁ * X₁ᴴ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [← blockB_conjTranspose_mul_self n A, hB_eq, Matrix.conjTranspose_mul]
      calc
        ((X₁⁻¹)ᴴ * Xᴴ * (X * X₁⁻¹)) * (X₁ * X₁ᴴ)
          = (X₁⁻¹)ᴴ * (Xᴴ * X) * (X₁⁻¹ * X₁) * X₁ᴴ := by simp only [Matrix.mul_assoc]
        _ = (X₁⁻¹)ᴴ * X₁ᴴ := by rw [hXX.1, Matrix.mul_one, hX₁_inv_mul, Matrix.mul_one]
        _ = (X₁ * X₁⁻¹)ᴴ := (Matrix.conjTranspose_mul X₁ X₁⁻¹).symm
        _ = 1 := by rw [hX₁_mul_inv, Matrix.conjTranspose_one]
    rw [blockP, hinv_eq]
    calc
      blockB n A * (X₁ * X₁ᴴ) * (blockB n A)ᴴ
        = (blockB n A * X₁) * (blockB n A * X₁)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = X * Xᴴ := by rw [hBX₁]
  have hXC : Xᴴ * blockC n A = 0 := by
    have hX_star : Xᴴ = X₁ᴴ * (blockB n A)ᴴ := by rw [← hBX₁, Matrix.conjTranspose_mul]
    rw [hX_star, Matrix.mul_assoc, blockB_conjTranspose_mul_blockC, Matrix.mul_zero]
  let M : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ := Yᴴ * blockC n A
  have hC_YM : blockC n A = Y * M := by
    calc
      blockC n A = 1 * blockC n A := (Matrix.one_mul _).symm
      _ = (X * Xᴴ + Y * Yᴴ) * blockC n A := by rw [hXY_sum]
      _ = X * (Xᴴ * blockC n A) + Y * M := by simp only [Matrix.add_mul, Matrix.mul_assoc, M]
      _ = Y * M := by rw [hXC, Matrix.mul_zero, zero_add]
  have hMM : Mᴴ * M = 1 + A * Aᴴ := by
    calc
      Mᴴ * M = (blockC n A)ᴴ * (Y * Yᴴ) * blockC n A := by
          simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (blockC n A)ᴴ * (1 - X * Xᴴ) * blockC n A := by rw [eq_sub_of_add_eq' hXY_sum]
      _ = (blockC n A)ᴴ * blockC n A - (Xᴴ * blockC n A)ᴴ * (Xᴴ * blockC n A) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 + A * Aᴴ := by
          rw [hXC, Matrix.conjTranspose_zero, Matrix.zero_mul, sub_zero,
            blockC_conjTranspose_mul_self]
  have hM_unit : IsUnit M.det := by
    have hdet_u : IsUnit (Mᴴ * M).det := by
      rw [hMM]
      simpa [Matrix.conjTranspose_conjTranspose] using
        isUnit_det_one_add_conjTranspose_mul_self Aᴴ
    rw [Matrix.det_mul, IsUnit.mul_iff] at hdet_u
    exact hdet_u.2
  have hMs_unit : IsUnit Mᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact hM_unit.map (starRingEnd ℂ)
  have hinvC_eq : (1 + A * Aᴴ)⁻¹ = M⁻¹ * (Mᴴ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← hMM]
    calc
      Mᴴ * M * (M⁻¹ * Mᴴ⁻¹) = Mᴴ * (M * M⁻¹) * Mᴴ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Mᴴ * Mᴴ⁻¹ := by rw [Matrix.mul_nonsing_inv M hM_unit, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv Mᴴ hMs_unit
  let D_log : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ :=
    Matrix.diagonal fun r ↦ Complex.I * (φ (eCol (Sum.inr r)) : ℂ)
  let S'_mat : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ := Mᴴ * D_log * M
  have hS'_mem : CStarMatrix.ofMatrix S'_mat ∈ skewHermSubmodule (n - 2) := by
    rw [mem_skewHermSubmodule_iff]
    ext i j
    have hD_star : D_logᴴ = -D_log := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [D_log, Complex.conj_I]
      · simp [D_log, hab, Ne.symm hab]
    have hS_star : S'_matᴴ = -S'_mat := by
      calc
        (Mᴴ * D_log * M)ᴴ = Mᴴ * D_logᴴ * Mᴴᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = -(Mᴴ * D_log * M) := by rw [hD_star, Matrix.conjTranspose_conjTranspose]; simp
    simpa [CStarMatrix.star_apply, CStarMatrix.neg_apply] using congrFun (congrFun hS_star i) j
  let S' : skewHermSubmodule (n - 2) := ⟨CStarMatrix.ofMatrix S'_mat, hS'_mem⟩
  have hH_eq : blockH n A S'_mat = Y * D_log * Yᴴ := by
    have hCinv : blockC n A * (1 + A * Aᴴ)⁻¹ = Y * (Mᴴ)⁻¹ := by
      calc
        blockC n A * (1 + A * Aᴴ)⁻¹ = (Y * M) * (M⁻¹ * (Mᴴ)⁻¹) := by rw [hC_YM, hinvC_eq]
        _ = Y * (M * M⁻¹) * (Mᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Y * (Mᴴ)⁻¹ := by rw [Matrix.mul_nonsing_inv M hM_unit, Matrix.mul_one]
    have hinvCh : (1 + A * Aᴴ)⁻¹ * (blockC n A)ᴴ = M⁻¹ * Yᴴ := by
      have h := congrArg Matrix.conjTranspose hCinv
      have h1 : (1 + A * Aᴴ)⁻¹ᴴ = (1 + A * Aᴴ)⁻¹ := by
        rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have h2 : ((Mᴴ)⁻¹)ᴴ = M⁻¹ := by
        rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.conjTranspose_mul (blockC n A), h1, Matrix.conjTranspose_mul Y, h2] at h
      exact h
    calc
      blockH n A S'_mat
        = (blockC n A * (1 + A * Aᴴ)⁻¹) * (Mᴴ * D_log * M) *
            ((1 + A * Aᴴ)⁻¹ * (blockC n A)ᴴ) := by
          simp only [blockH, S'_mat, Matrix.mul_assoc]
      _ = (Y * (Mᴴ)⁻¹) * (Mᴴ * D_log * M) * (M⁻¹ * Yᴴ) := by rw [hCinv, hinvCh]
      _ = Y * ((Mᴴ)⁻¹ * Mᴴ) * D_log * (M * M⁻¹) * Yᴴ := by simp only [Matrix.mul_assoc]
      _ = Y * D_log * Yᴴ := by
          rw [Matrix.nonsing_inv_mul Mᴴ hMs_unit, Matrix.mul_one,
            Matrix.mul_nonsing_inv M hM_unit, Matrix.mul_one]
  let D_blk_diag : Fin 2 ⊕ Fin (n - 2) → ℂ :=
    Sum.elim (fun _ ↦ Complex.I * (θ : ℂ)) (fun r ↦ Complex.I * (φ (eCol (Sum.inr r)) : ℂ))
  have hblk_eq : (Complex.I * (θ : ℂ)) • blockP n A + blockH n A S'_mat =
      W_blk * Matrix.diagonal D_blk_diag * W_blkᴴ := by
    have hD_from : Matrix.diagonal D_blk_diag =
        Matrix.fromBlocks ((Complex.I * (θ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 D_log := by
      ext (i | i) (j | j) <;> simp [D_blk_diag, D_log, Matrix.diagonal, Matrix.one_apply]
    rw [hP_eq, hH_eq, hW_cols, hD_from, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  let D_fin : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun k ↦ D_blk_diag (eCol.symm k)
  have hreindex : Matrix.reindex e e (W_blk * Matrix.diagonal D_blk_diag * W_blkᴴ) =
      W * D_fin * star W := by
    ext a b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]; symm
    rw [Matrix.mul_apply]
    dsimp only [D_fin]
    simp_rw [Matrix.mul_diagonal]; symm
    refine Fintype.sum_equiv eCol _ _ fun x ↦ ?_
    simp [W_blk]
  refine ⟨p, q, hpq, (θ, A, S'), ?_⟩
  have hchart_eq : chartMatrix n p q hpq (θ, A, S') = W * D_fin * star W := by
    change Matrix.reindex e e ((Complex.I * (θ : ℂ)) • blockP n A + blockH n A S'_mat) = _
    rw [hblk_eq, hreindex]
  have hexp_D : NormedSpace.exp (CStarMatrix.ofMatrix D_fin) =
      CStarMatrix.ofMatrix (Matrix.diagonal d) := by
    dsimp only [D_fin]
    rw [exp_ofMatrix_diagonal]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, D_blk_diag]
      rcases hcol : eCol.symm i with b | r
      · have hi_eq : i = eCol (Sum.inl b) := (eCol.symm_apply_eq.mp hcol)
        fin_cases b
        · have hi₀ : i = i₀ := by
            simpa [eCol, distinctPairEquiv_inl_zero] using hi_eq
          subst hi₀; exact hd_exp i
        · have hj₀ : i = j₀ := by
            simpa [eCol, distinctPairEquiv_inl_one] using hi_eq
          subst hj₀; exact hj₀_exp
      · have hr_eq : eCol (Sum.inr r) = i := (eCol.symm_apply_eq.mp hcol).symm
        simpa [hr_eq] using hd_exp i
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [chartMap, hchart_eq, exp_ofMatrix_conj_unitary hW D_fin, hexp_D,
    star_ofMatrix, ofMatrix_mul, ofMatrix_mul, ← hU_diag]
  exact hU_eq

end RepeatedEigenvalueCharts

/-! ### Section 4: Sard Avoidance and `Lemma \label{deri}` -/

section SardAndLemmaDeri

private lemma hasNoRepeatedEigenvalues_of_le_one {n : ℕ} (hn : n ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℂ) : HasNoRepeatedEigenvalues M := by
  rw [hasNoRepeatedEigenvalues_iff, Multiset.nodup_iff_count_le_one]
  intro a
  exact (Multiset.count_le_card a M.charpoly.roots).trans
    ((Polynomial.card_roots' M.charpoly).trans (by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hn))

private lemma finrank_sard_domain_lt (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank ℝ ((ℝ × ℝ) × ChartParam n) < Module.finrank ℝ (skewHermSubmodule n) := by
  have h1 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have h2 : Module.finrank ℝ (Fin (n - 2) → Fin 2 → ℂ) = 4 * (n - 2) := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have h3 : Module.finrank ℝ (ChartParam n) = 1 + 4 * (n - 2) + (n - 2) ^ 2 := by
    dsimp only [ChartParam]
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, h2,
      finrank_skewHermSubmodule]
    ring
  rw [Module.finrank_prod, h1, h3, finrank_skewHermSubmodule]
  have hm : n = (n - 2) + 2 := by omega
  nlinarith

/-- **Sard perturbation avoiding repeated eigenvalues**: for any differentiable map `f` from
$[0, 1]^2$ into $U(M_n(\mathbb{C}))$ and any `r > 0`, there exists a skew-Hermitian matrix `S`
with `‖(S : _)‖ < r` such that `f x * exp S` has no repeated eigenvalues for all `x ∈ [0, 1]^2`.
-/
theorem exists_skewHerm_exp_noRepeated {n : ℕ}
    {f : ℝ × ℝ → CStarMatrix (Fin n) (Fin n) ℂ}
    (hf : DifferentiableOn ℝ f (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hfu : ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1, f x ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ))
    {r : ℝ} (hr : 0 < r) :
    ∃ S : skewHermSubmodule n, ‖(S : CStarMatrix (Fin n) (Fin n) ℂ)‖ < r ∧
      ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1,
        HasNoRepeatedEigenvalues
          (CStarMatrix.ofMatrix.symm
            (f x * NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ))) := by
  by_cases hn : n ≤ 1
  · refine ⟨0, by simpa using hr, fun x _ ↦ hasNoRepeatedEigenvalues_of_le_one hn _⟩
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨r₀, hr₀_pos, σ, hσ_diff, _, r₁, hr₁_pos, hr₁_spec⟩ := exists_local_skewHerm_log n
    let _ : MeasurableSpace (skewHermSubmodule n) := borel (skewHermSubmodule n)
    have _ : BorelSpace (skewHermSubmodule n) := ⟨rfl⟩
    let b := Module.finBasis ℝ (skewHermSubmodule n)
    let μ : MeasureTheory.Measure (skewHermSubmodule n) := b.addHaar
    let Q : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
    let starL : CStarMatrix (Fin n) (Fin n) ℂ →L[ℝ] CStarMatrix (Fin n) (Fin n) ℂ :=
      { toFun := star
        map_add' := star_add
        map_smul' r M := by ext i j; simp [CStarMatrix.star_apply, Complex.real_smul]
        cont := continuous_star }
    let G (p q : Fin n) (hpq : p < q) : (ℝ × ℝ) × ChartParam n → skewHermSubmodule n :=
      fun z ↦ σ (star (f z.1) * chartMap n p q hpq z.2)
    let D (p q : Fin n) (hpq : p < q) : Set ((ℝ × ℝ) × ChartParam n) :=
      {z | z.1 ∈ Q ∧ star (f z.1) * chartMap n p q hpq z.2 ∈ Metric.ball 1 r₀}
    have hnull : ∀ (p q : Fin n) (hpq : p < q), μ (G p q hpq '' D p q hpq) = 0 := by
      intro p q hpq
      have hG_diff : DifferentiableOn ℝ (G p q hpq) (D p q hpq) := by
        intro z hz
        have hf_z : DifferentiableWithinAt ℝ (fun y : (ℝ × ℝ) × ChartParam n ↦ f y.1)
            (D p q hpq) z :=
          (hf z.1 hz.1).comp z differentiableWithinAt_fst (fun y hy ↦ hy.1)
        have hsf_z : DifferentiableWithinAt ℝ (fun y : (ℝ × ℝ) × ChartParam n ↦ star (f y.1))
            (D p q hpq) z :=
          starL.differentiableAt.comp_differentiableWithinAt z hf_z
        have hchart_z : DifferentiableWithinAt ℝ
            (fun y : (ℝ × ℝ) × ChartParam n ↦ chartMap n p q hpq y.2) (D p q hpq) z :=
          (((contDiff_chartMap n p q hpq).differentiable (by simp)).differentiableAt.comp z
            differentiableAt_snd).differentiableWithinAt
        exact (hσ_diff _ hz.2).comp z (hsf_z.mul hchart_z) (fun y hy ↦ hy.2)
      exact hG_diff.addHaar_image_eq_zero_of_finrank_lt_finrank μ (finrank_sard_domain_lt n hn2)
    let bad : Set (skewHermSubmodule n) :=
      ⋃ pq : {pq : Fin n × Fin n // pq.1 < pq.2}, G pq.1.1 pq.1.2 pq.2 '' D pq.1.1 pq.1.2 pq.2
    have hbad_null : μ bad = 0 :=
      MeasureTheory.measure_iUnion_null fun pq ↦ hnull pq.1.1 pq.1.2 pq.2
    have hball_pos : 0 < μ (Metric.ball (0 : skewHermSubmodule n) (min r r₁)) :=
      Metric.measure_ball_pos μ 0 (lt_min hr hr₁_pos)
    have hnot_sub : ¬ Metric.ball (0 : skewHermSubmodule n) (min r r₁) ⊆ bad := fun hsub ↦
      (not_le_of_gt hball_pos) ((MeasureTheory.measure_mono hsub).trans hbad_null.le)
    obtain ⟨S, hS_ball, hS_not⟩ := Set.not_subset.mp hnot_sub
    have hS_norm : ‖S‖ < min r r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hS_ball
    obtain ⟨hexp_ball, hσ_exp⟩ := hr₁_spec S (lt_of_lt_of_le hS_norm (min_le_right r r₁))
    refine ⟨S, lt_of_lt_of_le hS_norm (min_le_left r r₁), fun x hx ↦ ?_⟩
    by_contra hrep
    let W : CStarMatrix (Fin n) (Fin n) ℂ :=
      f x * NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ)
    have hW_u : W ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ) :=
      Submonoid.mul_mem _ (hfu x hx) (skewHermExp n S).2
    obtain ⟨p, q, hpq, w, hW_eq⟩ := exists_chart_mem_of_not_hasNoRepeatedEigenvalues hW_u hrep
    have hstar_mul : star (f x) * chartMap n p q hpq w =
        NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ) := by
      rw [← hW_eq, ← mul_assoc, (Unitary.mem_iff.mp (hfu x hx)).1, one_mul]
    apply hS_not
    refine Set.mem_iUnion.mpr ⟨⟨(p, q), hpq⟩, ⟨(x, w), ⟨hx, hstar_mul ▸ hexp_ball⟩, ?_⟩⟩
    change σ (star (f x) * chartMap n p q hpq w) = S
    rw [hstar_mul]
    exact hσ_exp

private lemma norm_coe_mem_unitary_le_one {n : ℕ} {U : CStarMatrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ)) : ‖U‖ ≤ 1 := by
  have h1 : ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ * ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ =
      ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
  have h1_le : ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
    by_contra! h; nlinarith [norm_nonneg (1 : CStarMatrix (Fin n) (Fin n) ℂ)]
  have hUU : ‖U‖ * ‖U‖ = ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self, (Unitary.mem_iff.mp hU).1]
  by_contra! h; nlinarith [norm_nonneg U]

private lemma derivWithin_first_eq_fderivWithin {n : ℕ} {m : ℕ∞ω} (hm : 1 ≤ m)
    {f : ℝ × ℝ → CStarMatrix (Fin n) (Fin n) ℂ}
    (hf : ContDiffOn ℝ m f (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    {x : ℝ × ℝ} (hx : x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) :
    HasDerivWithinAt (fun s ↦ f (s, x.2))
      (fderivWithin ℝ f (Set.Icc 0 1 ×ˢ Set.Icc 0 1) x (1, 0)) (Set.Icc 0 1) x.1 := by
  have hfd : HasFDerivWithinAt f
      (fderivWithin ℝ f (Set.Icc 0 1 ×ˢ Set.Icc 0 1) x) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) x :=
    ((hf.contDiffWithinAt hx).differentiableWithinAt
      (ne_of_gt (lt_of_lt_of_le zero_lt_one hm))).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun s : ℝ ↦ (s, x.2)) ((1, 0) : ℝ × ℝ) (Set.Icc 0 1) x.1 :=
    (hasDerivWithinAt_id x.1 (Set.Icc 0 1)).prodMk (hasDerivWithinAt_const x.1 (Set.Icc 0 1) x.2)
  exact hfd.comp_hasDerivWithinAt x.1 hcurve fun s hs ↦ Set.mk_mem_prod hs hx.2

private lemma derivWithin_second_eq_fderivWithin {n : ℕ} {m : ℕ∞ω} (hm : 1 ≤ m)
    {f : ℝ × ℝ → CStarMatrix (Fin n) (Fin n) ℂ}
    (hf : ContDiffOn ℝ m f (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    {x : ℝ × ℝ} (hx : x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) :
    HasDerivWithinAt (fun t ↦ f (x.1, t))
      (fderivWithin ℝ f (Set.Icc 0 1 ×ˢ Set.Icc 0 1) x (0, 1)) (Set.Icc 0 1) x.2 := by
  have hfd : HasFDerivWithinAt f
      (fderivWithin ℝ f (Set.Icc 0 1 ×ˢ Set.Icc 0 1) x) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) x :=
    ((hf.contDiffWithinAt hx).differentiableWithinAt
      (ne_of_gt (lt_of_lt_of_le zero_lt_one hm))).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun t : ℝ ↦ (x.1, t)) ((0, 1) : ℝ × ℝ) (Set.Icc 0 1) x.2 :=
    (hasDerivWithinAt_const x.2 (Set.Icc 0 1) x.1).prodMk (hasDerivWithinAt_id x.2 (Set.Icc 0 1))
  exact hfd.comp_hasDerivWithinAt x.2 hcurve fun t ht ↦ Set.mk_mem_prod hx.1 ht

/-- **General regularity form of Lemma `\label{deri}`**: for any `1 ≤ m` (including $C^1$,
$C^\infty$, and analytic maps) and any $C^m$ unitary family
$f : [0, 1]^2 \to U(M_n(\mathbb{C}))$, there exists a $C^m$ unitary family $g$ with no
repeated eigenvalues on $[0, 1]^2$ that is $\delta$-close to $f$ in value and both partial
derivatives. -/
theorem lemma_deri_of_one_le {n : ℕ} {m : ℕ∞ω} (hm : 1 ≤ m)
    {f : ℝ × ℝ → CStarMatrix (Fin n) (Fin n) ℂ}
    (hf : ContDiffOn ℝ m f (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hfu : ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1, f x ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ × ℝ → CStarMatrix (Fin n) (Fin n) ℂ,
      ContDiffOn ℝ m g (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1,
        g x ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ) ∧
        HasNoRepeatedEigenvalues (CStarMatrix.ofMatrix.symm (g x)) ∧
        ‖g x - f x‖ < δ ∧
        ‖derivWithin (fun s ↦ g (s, x.2)) (Set.Icc 0 1) x.1 -
          derivWithin (fun s ↦ f (s, x.2)) (Set.Icc 0 1) x.1‖ < δ ∧
        ‖derivWithin (fun t ↦ g (x.1, t)) (Set.Icc 0 1) x.2 -
          derivWithin (fun t ↦ f (x.1, t)) (Set.Icc 0 1) x.2‖ < δ := by
  let Q : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hQ_compact : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_uniq : UniqueDiffOn ℝ Q := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  have hfd_cont : ContinuousOn (fderivWithin ℝ f Q) Q :=
    contDiffOn_zero.mp (hf.fderivWithin hQ_uniq (by simpa using hm))
  obtain ⟨C₁, hC₁⟩ := hQ_compact.exists_bound_of_continuousOn
    (hfd_cont.clm_apply continuousOn_const :
      ContinuousOn (fun x : ℝ × ℝ ↦ fderivWithin ℝ f Q x (1, 0)) Q)
  obtain ⟨C₂, hC₂⟩ := hQ_compact.exists_bound_of_continuousOn
    (hfd_cont.clm_apply continuousOn_const :
      ContinuousOn (fun x : ℝ × ℝ ↦ fderivWithin ℝ f Q x (0, 1)) Q)
  let M : ℝ := max (max C₁ C₂) 1 + 1
  have hM_one : 1 < M := by linarith [le_max_right (max C₁ C₂) 1]
  have hM_pos : 0 < M := zero_lt_one.trans hM_one
  have hM_C₁ : C₁ < M := by linarith [(le_max_left C₁ C₂).trans (le_max_left _ 1)]
  have hM_C₂ : C₂ < M := by linarith [(le_max_right C₁ C₂).trans (le_max_left _ 1)]
  have hexp_nhds : {A : CStarMatrix (Fin n) (Fin n) ℂ | ‖NormedSpace.exp A - 1‖ < δ / M} ∈
      𝓝 (0 : CStarMatrix (Fin n) (Fin n) ℂ) := by
    have hcont : ContinuousAt
        (fun A : CStarMatrix (Fin n) (Fin n) ℂ ↦ ‖NormedSpace.exp A - 1‖) 0 := by
      rw [ContinuousAt, NormedSpace.exp_zero, sub_self, norm_zero]
      simpa using ((NormedSpace.tendsto_exp_nhds_zero_nhds_one ℝ).sub
        (tendsto_const_nhds (x := (1 : CStarMatrix (Fin n) (Fin n) ℂ)))).norm
    exact hcont.preimage_mem_nhds (Iio_mem_nhds (by simp [div_pos hδ hM_pos]))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hexp_nhds
  obtain ⟨S, hS_norm, hS_noRep⟩ :=
    exists_skewHerm_exp_noRepeated
      (hf.differentiableOn (ne_of_gt (lt_of_lt_of_le zero_lt_one hm))) hfu hr_pos
  have hE_diff : ‖NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ) - 1‖ < δ / M :=
    hr_sub (by simpa [Metric.mem_ball, dist_zero_right] using hS_norm)
  let E : CStarMatrix (Fin n) (Fin n) ℂ := NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ)
  let g : ℝ × ℝ → CStarMatrix (Fin n) (Fin n) ℂ := fun x ↦ f x * E
  refine ⟨g, hf.mul contDiffOn_const, fun x hx ↦ ?_⟩
  refine ⟨Submonoid.mul_mem _ (hfu x hx) (skewHermExp n S).2, hS_noRep x hx, ?_, ?_, ?_⟩
  · have hdiff : g x - f x = f x * (E - 1) := by simp [g, mul_sub, mul_one]
    rw [hdiff]
    calc
      ‖f x * (E - 1)‖ ≤ ‖f x‖ * ‖E - 1‖ := norm_mul_le _ _
      _ ≤ 1 * ‖E - 1‖ := mul_le_mul_of_nonneg_right (norm_coe_mem_unitary_le_one (hfu x hx))
          (norm_nonneg _)
      _ = ‖E - 1‖ := one_mul _
      _ < δ / M := hE_diff
      _ ≤ δ := div_le_self hδ.le hM_one.le
  · have hfd₁ := derivWithin_first_eq_fderivWithin hm hf hx
    have hgd₁ := hfd₁.mul_const E
    have hd₁ : derivWithin (fun s ↦ f (s, x.2)) (Set.Icc 0 1) x.1 =
        fderivWithin ℝ f Q x (1, 0) :=
      hfd₁.derivWithin (uniqueDiffOn_Icc_zero_one x.1 hx.1)
    have hgd₁' : derivWithin (fun s ↦ g (s, x.2)) (Set.Icc 0 1) x.1 =
        fderivWithin ℝ f Q x (1, 0) * E :=
      hgd₁.derivWithin (uniqueDiffOn_Icc_zero_one x.1 hx.1)
    rw [hd₁, hgd₁', show fderivWithin ℝ f Q x (1, 0) * E - fderivWithin ℝ f Q x (1, 0) =
        fderivWithin ℝ f Q x (1, 0) * (E - 1) by simp [mul_sub, mul_one]]
    calc
      ‖fderivWithin ℝ f Q x (1, 0) * (E - 1)‖
        ≤ ‖fderivWithin ℝ f Q x (1, 0)‖ * ‖E - 1‖ := norm_mul_le _ _
      _ ≤ M * ‖E - 1‖ := mul_le_mul_of_nonneg_right ((hC₁ x hx).trans hM_C₁.le) (norm_nonneg _)
      _ < M * (δ / M) := mul_lt_mul_of_pos_left hE_diff hM_pos
      _ = δ := mul_div_cancel₀ δ hM_pos.ne'
  · have hfd₂ := derivWithin_second_eq_fderivWithin hm hf hx
    have hgd₂ := hfd₂.mul_const E
    have hd₂ : derivWithin (fun t ↦ f (x.1, t)) (Set.Icc 0 1) x.2 =
        fderivWithin ℝ f Q x (0, 1) :=
      hfd₂.derivWithin (uniqueDiffOn_Icc_zero_one x.2 hx.2)
    have hgd₂' : derivWithin (fun t ↦ g (x.1, t)) (Set.Icc 0 1) x.2 =
        fderivWithin ℝ f Q x (0, 1) * E :=
      hgd₂.derivWithin (uniqueDiffOn_Icc_zero_one x.2 hx.2)
    rw [hd₂, hgd₂', show fderivWithin ℝ f Q x (0, 1) * E - fderivWithin ℝ f Q x (0, 1) =
        fderivWithin ℝ f Q x (0, 1) * (E - 1) by simp [mul_sub, mul_one]]
    calc
      ‖fderivWithin ℝ f Q x (0, 1) * (E - 1)‖
        ≤ ‖fderivWithin ℝ f Q x (0, 1)‖ * ‖E - 1‖ := norm_mul_le _ _
      _ ≤ M * ‖E - 1‖ := mul_le_mul_of_nonneg_right ((hC₂ x hx).trans hM_C₂.le) (norm_nonneg _)
      _ < M * (δ / M) := mul_lt_mul_of_pos_left hE_diff hM_pos
      _ = δ := mul_div_cancel₀ δ hM_pos.ne'

/-- $C^\infty$ version of **Lemma `\label{deri}`**. -/
theorem lemma_deri_infty {n : ℕ} {f : ℝ × ℝ → CStarMatrix (Fin n) (Fin n) ℂ}
    (hf : ContDiffOn ℝ ∞ f (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hfu : ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1, f x ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ × ℝ → CStarMatrix (Fin n) (Fin n) ℂ,
      ContDiffOn ℝ ∞ g (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1,
        g x ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ) ∧
        HasNoRepeatedEigenvalues (CStarMatrix.ofMatrix.symm (g x)) ∧
        ‖g x - f x‖ < δ ∧
        ‖derivWithin (fun s ↦ g (s, x.2)) (Set.Icc 0 1) x.1 -
          derivWithin (fun s ↦ f (s, x.2)) (Set.Icc 0 1) x.1‖ < δ ∧
        ‖derivWithin (fun t ↦ g (x.1, t)) (Set.Icc 0 1) x.2 -
          derivWithin (fun t ↦ f (x.1, t)) (Set.Icc 0 1) x.2‖ < δ :=
  lemma_deri_of_one_le (by simp) hf hfu hδ

/-- **Lemma `\label{deri}`**: every `ContDiffOn ℝ ⊤` map `f` from $[0, 1]^2$ into
$U(M_n(\mathbb{C}))$ admits a `ContDiffOn ℝ ⊤` unitary approximation `g` with no repeated
eigenvalues everywhere on $[0, 1]^2$ that is $\delta$-close to `f` in value and partial
derivatives. -/
theorem lemma_deri {n : ℕ} {f : ℝ × ℝ → CStarMatrix (Fin n) (Fin n) ℂ}
    (hf : ContDiffOn ℝ ⊤ f (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hfu : ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1, f x ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ × ℝ → CStarMatrix (Fin n) (Fin n) ℂ,
      ContDiffOn ℝ ⊤ g (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1,
        g x ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ) ∧
        HasNoRepeatedEigenvalues (CStarMatrix.ofMatrix.symm (g x)) ∧
        ‖g x - f x‖ < δ ∧
        ‖derivWithin (fun s ↦ g (s, x.2)) (Set.Icc 0 1) x.1 -
          derivWithin (fun s ↦ f (s, x.2)) (Set.Icc 0 1) x.1‖ < δ ∧
        ‖derivWithin (fun t ↦ g (x.1, t)) (Set.Icc 0 1) x.2 -
          derivWithin (fun t ↦ f (x.1, t)) (Set.Icc 0 1) x.2‖ < δ :=
  lemma_deri_of_one_le le_top hf hfu hδ

end SardAndLemmaDeri

end Papers.arxiv_1212_6809
