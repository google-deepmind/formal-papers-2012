module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Li, "On the dimension of splines spaces
   over T-meshes with smoothing cofactor-conformality method", arXiv:1210.5312v1,
   https://arxiv.org/abs/1210.5312v1. Original paper copyright (c) 2012 Xin Li, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import PaperLib.NumericalAnalysis.SimplexSpline.SmoothingCofactor
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bi-Degree Polynomial Spaces, Smoothing Cofactors, and Edge Conformality Operators

Formalizes the algebraic foundations of bivariate spline spaces over T-meshes from
Xin Li (*"On the dimension of splines spaces over T-meshes with smoothing cofactor-conformality
method"*, `arXiv:1210.5312`, Sections 2–3):

* **Coordinate-line power factors** `xFactor x₀ k = (X₀ - x₀)^k` and
  `yFactor y₀ k = (X₁ - y₀)^k` and their evaluation via `SimplexSpline.polyEval2`.
* **Bi-degree polynomial submodules** `biDegreeSubmodule d₁ d₂ ≤ MvPolynomial (Fin 2) ℝ` of
  bivariate polynomials of coordinate degrees at most `(d₁, d₂)`, equipped with an explicit
  monomial basis `biDegreeBasis d₁ d₂` and exact dimension `(d₁ + 1) * (d₂ + 1)`.
* **Edge and vertex smoothing cofactors** (Section 3, Equations (1)–(6)): unique factorization
  across coordinate lines `x = x₀` and `y = y₀`, the `ContDiffOn` bridge across open boxes
  `FiniteElement.openBox`, and unique vertex cofactor extraction
  `(λ₁ - λ₂)(x - x₀)^{α+1} = (μ₁ - μ₂)(y - y₀)^{β+1}` via a common bi-degree `(d₁-α-1, d₂-β-1)`
  vertex cofactor `d`.
* **Vanished-edge thresholds and edge conformality operators** (Table 1 and Lemma 3.1):
  `thresholdH d₁ α = ⌈(d₁ + 1)/(d₁ - α)⌉`, `thresholdV d₂ β = ⌈(d₂ + 1)/(d₂ - β)⌉`,
  surjectivity of `horizEdgeMap` and `vertEdgeMap` above threshold, and exact kernel dimensions
  `(d₂ - β)(n(d₁ - α) - d₁ - 1)_+` and `(d₁ - α)(n(d₂ - β) - d₂ - 1)_+` for all `n : ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_1210_5312

open scoped Polynomial

private abbrev Mv2 := MvPolynomial (Fin 2) ℝ
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Coordinate-Line Power Factors and Bi-Degree Polynomial Submodules -/

/-- The univariate horizontal power factor `(X₀ - x₀)^k` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def xFactor (x₀ : ℝ) (k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.X 0 - MvPolynomial.C x₀) ^ k

theorem xFactor_def (x₀ : ℝ) (k : ℕ) :
    xFactor x₀ k = (MvPolynomial.X 0 - MvPolynomial.C x₀) ^ k := rfl

/-- The univariate vertical power factor `(X₁ - y₀)^k` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def yFactor (y₀ : ℝ) (k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.X 1 - MvPolynomial.C y₀) ^ k

theorem yFactor_def (y₀ : ℝ) (k : ℕ) :
    yFactor y₀ k = (MvPolynomial.X 1 - MvPolynomial.C y₀) ^ k := rfl

/-- Evaluation of `xFactor x₀ k` at `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem polyEval2_xFactor (x₀ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    SimplexSpline.polyEval2 (xFactor x₀ k) x = (x 0 - x₀) ^ k := by
  simp [xFactor_def, SimplexSpline.polyEval2_apply]

/-- Evaluation of `yFactor y₀ k` at `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem polyEval2_yFactor (y₀ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    SimplexSpline.polyEval2 (yFactor y₀ k) x = (x 1 - y₀) ^ k := by
  simp [yFactor_def, SimplexSpline.polyEval2_apply]

/-- Submodule of bivariate polynomials in `MvPolynomial (Fin 2) ℝ` of bi-degree at most
`(d₁, d₂)`, i.e. every monomial in the support has `X₀`-degree `≤ d₁` and `X₁`-degree `≤ d₂`. -/
noncomputable def biDegreeSubmodule (d₁ d₂ : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) where
  carrier := {P | ∀ m ∈ P.support, m 0 ≤ d₁ ∧ m 1 ≤ d₂}
  zero_mem' m hm := by simp at hm
  add_mem' {P Q} hP hQ m hm :=
    (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hP m) (hQ m)
  smul_mem' c {P} hP m hm := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hm
    exact hP m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))

theorem biDegreeSubmodule_def (d₁ d₂ : ℕ) :
    (biDegreeSubmodule d₁ d₂ : Set (MvPolynomial (Fin 2) ℝ)) =
      {P | ∀ m ∈ P.support, m 0 ≤ d₁ ∧ m 1 ≤ d₂} := rfl

@[simp, grind =]
theorem mem_biDegreeSubmodule_iff {d₁ d₂ : ℕ} {P : MvPolynomial (Fin 2) ℝ} :
    P ∈ biDegreeSubmodule d₁ d₂ ↔ ∀ m ∈ P.support, m 0 ≤ d₁ ∧ m 1 ≤ d₂ := Iff.rfl

theorem mem_biDegreeSubmodule_iff_coeff {d₁ d₂ : ℕ} {P : MvPolynomial (Fin 2) ℝ} :
    P ∈ biDegreeSubmodule d₁ d₂ ↔ ∀ m : Fin 2 →₀ ℕ, d₁ < m 0 ∨ d₂ < m 1 → P.coeff m = 0 := by
  rw [mem_biDegreeSubmodule_iff]; refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · by_contra h0; have := h m (MvPolynomial.mem_support_iff.mpr h0); omega
  · have h0 := MvPolynomial.mem_support_iff.mp hm; by_contra hlt; exact h0 (h m (by omega))

theorem biDegreeSubmodule_mono {a₁ a₂ b₁ b₂ : ℕ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    biDegreeSubmodule a₁ a₂ ≤ biDegreeSubmodule b₁ b₂ := fun _ hP m hm ↦
  ⟨(hP m hm).1.trans h₁, (hP m hm).2.trans h₂⟩

theorem monomial_mem_biDegreeSubmodule {d₁ d₂ : ℕ} {m : Fin 2 →₀ ℕ}
    (hm0 : m 0 ≤ d₁) (hm1 : m 1 ≤ d₂) (c : ℝ) :
    MvPolynomial.monomial m c ∈ biDegreeSubmodule d₁ d₂ := fun s hs ↦ by
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs); exact ⟨hm0, hm1⟩

theorem mul_mem_biDegreeSubmodule {a₁ a₂ b₁ b₂ : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P ∈ biDegreeSubmodule a₁ a₂) (hQ : Q ∈ biDegreeSubmodule b₁ b₂) :
    P * Q ∈ biDegreeSubmodule (a₁ + b₁) (a₂ + b₂) := fun m hm ↦ by
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  exact ⟨Nat.add_le_add (hP m₁ hm₁).1 (hQ m₂ hm₂).1, Nat.add_le_add (hP m₁ hm₁).2 (hQ m₂ hm₂).2⟩

private lemma C_mem_biDegreeSubmodule_zero (c : ℝ) : MvPolynomial.C c ∈ biDegreeSubmodule 0 0 :=
  mem_biDegreeSubmodule_iff_coeff.mpr fun m hm ↦ by
    rw [MvPolynomial.coeff_C, ite_eq_right_iff]; rintro rfl; simp at hm

theorem xFactor_mem_biDegreeSubmodule (x₀ : ℝ) (k : ℕ) :
    xFactor x₀ k ∈ biDegreeSubmodule k 0 := by
  have h1 : xFactor x₀ 1 ∈ biDegreeSubmodule 1 0 := by
    rw [xFactor_def, pow_one]; refine (biDegreeSubmodule 1 0).sub_mem ?_
      (biDegreeSubmodule_mono zero_le_one le_rfl (C_mem_biDegreeSubmodule_zero x₀))
    refine mem_biDegreeSubmodule_iff_coeff.mpr fun m hm ↦ ?_
    rw [MvPolynomial.coeff_X, ite_eq_right_iff]; rintro rfl; simp at hm
  induction k with
  | zero => simp [xFactor_def]
  | succ k ih =>
    rw [xFactor_def, pow_succ]; simpa [xFactor_def] using mul_mem_biDegreeSubmodule ih h1

theorem yFactor_mem_biDegreeSubmodule (y₀ : ℝ) (k : ℕ) :
    yFactor y₀ k ∈ biDegreeSubmodule 0 k := by
  have h1 : yFactor y₀ 1 ∈ biDegreeSubmodule 0 1 := by
    rw [yFactor_def, pow_one]; refine (biDegreeSubmodule 0 1).sub_mem ?_
      (biDegreeSubmodule_mono le_rfl zero_le_one (C_mem_biDegreeSubmodule_zero y₀))
    refine mem_biDegreeSubmodule_iff_coeff.mpr fun m hm ↦ ?_
    rw [MvPolynomial.coeff_X, ite_eq_right_iff]; rintro rfl; simp at hm
  induction k with
  | zero => simp [yFactor_def]
  | succ k ih =>
    rw [yFactor_def, pow_succ]; simpa [yFactor_def] using mul_mem_biDegreeSubmodule ih h1

/-- Explicit monomial basis of `biDegreeSubmodule d₁ d₂` indexed by
`Fin (d₁ + 1) × Fin (d₂ + 1)`. -/
noncomputable def biDegreeBasis (d₁ d₂ : ℕ) :
    Module.Basis (Fin (d₁ + 1) × Fin (d₂ + 1)) ℝ (biDegreeSubmodule d₁ d₂) := by
  let exp : Fin (d₁ + 1) × Fin (d₂ + 1) → (Fin 2 →₀ ℕ) := fun p ↦
    Finsupp.single 0 p.1.1 + Finsupp.single 1 p.2.1
  have hexp_inj : Function.Injective exp := fun p q h ↦ by
    have h0 : exp p 0 = exp q 0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    have h1 : exp p 1 = exp q 1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
    simp only [exp, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  let v : Fin (d₁ + 1) × Fin (d₂ + 1) → biDegreeSubmodule d₁ d₂ := fun p ↦
    ⟨MvPolynomial.basisMonomials (Fin 2) ℝ (exp p), by
      rw [MvPolynomial.coe_basisMonomials]
      refine monomial_mem_biDegreeSubmodule ?_ ?_ 1 <;>
        simp [exp, Nat.lt_succ_iff.mp p.1.2, Nat.lt_succ_iff.mp p.2.2]⟩
  have hli : LinearIndependent ℝ v :=
    (LinearMap.linearIndependent_iff (biDegreeSubmodule d₁ d₂).subtype
      (biDegreeSubmodule d₁ d₂).ker_subtype).mp
      ((MvPolynomial.basisMonomials (Fin 2) ℝ).linearIndependent.comp exp hexp_inj)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := fun P _ ↦ by
    have hsum : P = ∑ m ∈ P.1.support.attach, P.1.coeff m.1 • (⟨MvPolynomial.monomial m.1 1,
        monomial_mem_biDegreeSubmodule (P.2 m.1 m.2).1 (P.2 m.1 m.2).2 1⟩ :
        biDegreeSubmodule d₁ d₂) := by
      ext1; push_cast
      rw [Finset.sum_attach P.1.support (fun m ↦ P.1.coeff m • MvPolynomial.monomial m 1)]
      conv_lhs => rw [P.1.as_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsum]
    refine Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨(⟨m.1 0, Nat.lt_succ_of_le (P.2 m.1 m.2).1⟩,
      ⟨m.1 1, Nat.lt_succ_of_le (P.2 m.1 m.2).2⟩), ?_⟩
    ext1; dsimp [v]; refine congrArg (fun s ↦ MvPolynomial.monomial s (1 : ℝ)) ?_
    ext i; fin_cases i <;> simp [exp]
  exact Module.Basis.mk hli hspan

instance instModuleFiniteBiDegreeSubmodule (d₁ d₂ : ℕ) :
    Module.Finite ℝ (biDegreeSubmodule d₁ d₂) :=
  Module.Finite.of_basis (biDegreeBasis d₁ d₂)

theorem finrank_biDegreeSubmodule (d₁ d₂ : ℕ) :
    Module.finrank ℝ (biDegreeSubmodule d₁ d₂) = (d₁ + 1) * (d₂ + 1) := by
  rw [Module.finrank_eq_card_basis (biDegreeBasis d₁ d₂), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-! ### 2. Coordinate-Line Cofactors and Vertex Cofactor Uniqueness -/

private noncomputable def shiftEquiv2 (x₀ y₀ : ℝ) : Mv2 ≃ₐ[ℝ] Mv2 :=
  SimplexSpline.affineAlgEquiv2 x₀ y₀ 1 0 0 1 (by norm_num)

private lemma shiftEquiv2_X (x₀ y₀ : ℝ) (i : Fin 2) :
    shiftEquiv2 x₀ y₀ (MvPolynomial.X i) =
      MvPolynomial.C (if i = 0 then x₀ else y₀) + MvPolynomial.X i := by
  apply MvPolynomial.funext; intro u
  rw [show u = ![u 0, u 1] by ext j; fin_cases j <;> rfl, shiftEquiv2,
    SimplexSpline.eval_affineAlgEquiv2]; fin_cases i <;> simp

private lemma shiftEquiv2_mem_biDegree {a b : ℕ} (x₀ y₀ : ℝ) {P : Mv2}
    (hP : P ∈ biDegreeSubmodule a b) : shiftEquiv2 x₀ y₀ P ∈ biDegreeSubmodule a b := by
  have hsum : shiftEquiv2 x₀ y₀ P =
      ∑ m ∈ P.support, shiftEquiv2 x₀ y₀ (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]; rw [map_sum]
  rw [hsum]; refine (biDegreeSubmodule a b).sum_mem fun m hm ↦ ?_
  have hmon : MvPolynomial.monomial m (P.coeff m) =
      MvPolynomial.C (P.coeff m) * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
    refine congrArg (fun s ↦ MvPolynomial.monomial s (P.coeff m)) ?_; ext i; fin_cases i <;> simp
  rw [hmon, map_mul, map_mul, map_pow, map_pow, ← MvPolynomial.algebraMap_eq,
    AlgEquiv.commutes, MvPolynomial.algebraMap_eq, shiftEquiv2_X, shiftEquiv2_X]
  simp only [↓reduceIte]
  have hx : (MvPolynomial.C x₀ + MvPolynomial.X 0) ^ (m 0) ∈ biDegreeSubmodule a 0 := by
    rw [show MvPolynomial.C x₀ + MvPolynomial.X 0 = xFactor (-x₀) 1 by
      rw [xFactor_def, pow_one]; simp [sub_eq_add_neg, add_comm],
      xFactor_def, ← pow_mul, one_mul, ← xFactor_def]
    exact biDegreeSubmodule_mono (hP m hm).1 le_rfl (xFactor_mem_biDegreeSubmodule (-x₀) (m 0))
  have hy : (MvPolynomial.C y₀ + MvPolynomial.X 1) ^ (m 1) ∈ biDegreeSubmodule 0 b := by
    rw [show MvPolynomial.C y₀ + MvPolynomial.X 1 = yFactor (-y₀) 1 by
      rw [yFactor_def, pow_one]; simp [sub_eq_add_neg, add_comm],
      yFactor_def, ← pow_mul, one_mul, ← yFactor_def]
    exact biDegreeSubmodule_mono le_rfl (hP m hm).2 (yFactor_mem_biDegreeSubmodule (-y₀) (m 1))
  simpa using mul_mem_biDegreeSubmodule
    (mul_mem_biDegreeSubmodule (C_mem_biDegreeSubmodule_zero (P.coeff m)) hx) hy

private lemma shiftEquiv2_symm_mem_biDegree {a b : ℕ} (x₀ y₀ : ℝ) {P : Mv2}
    (hP : P ∈ biDegreeSubmodule a b) : (shiftEquiv2 x₀ y₀).symm P ∈ biDegreeSubmodule a b := by
  have heq : (shiftEquiv2 x₀ y₀).symm P = shiftEquiv2 (-x₀) (-y₀) P := by
    refine (shiftEquiv2 x₀ y₀).injective ?_; rw [(shiftEquiv2 x₀ y₀).apply_symm_apply]
    have hid : (shiftEquiv2 x₀ y₀).toAlgHom.comp (shiftEquiv2 (-x₀) (-y₀)).toAlgHom =
        AlgHom.id ℝ Mv2 := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, shiftEquiv2_X,
        map_add, AlgHom.coe_id, id_eq]
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
      fin_cases i <;> simp
    exact congrArg (fun f : Mv2 →ₐ[ℝ] Mv2 ↦ f P) hid.symm
  rw [heq]; exact shiftEquiv2_mem_biDegree (-x₀) (-y₀) hP

private lemma shiftEquiv2_xFactor (x₀ y₀ : ℝ) (k : ℕ) :
    shiftEquiv2 x₀ y₀ (xFactor x₀ k) = (MvPolynomial.X 0 : Mv2) ^ k := by
  rw [xFactor_def, map_pow, map_sub, ← MvPolynomial.algebraMap_eq,
    AlgEquiv.commutes, MvPolynomial.algebraMap_eq, shiftEquiv2_X]; simp

private lemma shiftEquiv2_yFactor (x₀ y₀ : ℝ) (k : ℕ) :
    shiftEquiv2 x₀ y₀ (yFactor y₀ k) = (MvPolynomial.X 1 : Mv2) ^ k := by
  rw [yFactor_def, map_pow, map_sub, ← MvPolynomial.algebraMap_eq,
    AlgEquiv.commutes, MvPolynomial.algebraMap_eq, shiftEquiv2_X]; simp

private lemma xFactor_ne_zero (x₀ : ℝ) (k : ℕ) : xFactor x₀ k ≠ 0 := fun h ↦ by
  have h' : shiftEquiv2 x₀ 0 (xFactor x₀ k) = 0 := by rw [h, map_zero]
  rw [shiftEquiv2_xFactor] at h'; exact pow_ne_zero k (MvPolynomial.X_ne_zero 0) h'

private lemma yFactor_ne_zero (y₀ : ℝ) (k : ℕ) : yFactor y₀ k ≠ 0 := fun h ↦ by
  have h' : shiftEquiv2 0 y₀ (yFactor y₀ k) = 0 := by rw [h, map_zero]
  rw [shiftEquiv2_yFactor] at h'; exact pow_ne_zero k (MvPolynomial.X_ne_zero 1) h'

private lemma coeff_mul_X_pow (i : Fin 2) (Q : Mv2) (k : ℕ) (m : Fin 2 →₀ ℕ) :
    (Q * (MvPolynomial.X i : Mv2) ^ k).coeff (m + Finsupp.single i k) = Q.coeff m := by
  rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul', one_mul,
    ite_eq_left_iff.mpr (fun h ↦ (h le_add_self).elim), add_tsub_cancel_right]

private lemma biDegree_of_mul_xFactor {d₁ d₂ k : ℕ} {x₀ : ℝ} {Q : Mv2}
    (hQ : Q * xFactor x₀ k ∈ biDegreeSubmodule d₁ d₂) : Q ∈ biDegreeSubmodule (d₁ - k) d₂ := by
  have hQ' := shiftEquiv2_mem_biDegree x₀ 0 hQ; rw [map_mul, shiftEquiv2_xFactor] at hQ'
  have hmem : shiftEquiv2 x₀ 0 Q ∈ biDegreeSubmodule (d₁ - k) d₂ := fun m hm ↦ by
    have hb := hQ' _ (MvPolynomial.mem_support_iff.mpr
      (by rw [coeff_mul_X_pow 0]; exact MvPolynomial.mem_support_iff.mp hm))
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, zero_ne_one, add_zero] at hb
    exact ⟨by omega, hb.2⟩
  simpa using shiftEquiv2_symm_mem_biDegree x₀ 0 hmem

private lemma biDegree_of_mul_yFactor {d₁ d₂ k : ℕ} {y₀ : ℝ} {Q : Mv2}
    (hQ : Q * yFactor y₀ k ∈ biDegreeSubmodule d₁ d₂) : Q ∈ biDegreeSubmodule d₁ (d₂ - k) := by
  have hQ' := shiftEquiv2_mem_biDegree 0 y₀ hQ; rw [map_mul, shiftEquiv2_yFactor] at hQ'
  have hmem : shiftEquiv2 0 y₀ Q ∈ biDegreeSubmodule d₁ (d₂ - k) := fun m hm ↦ by
    have hb := hQ' _ (MvPolynomial.mem_support_iff.mpr
      (by rw [coeff_mul_X_pow 1]; exact MvPolynomial.mem_support_iff.mp hm))
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, one_ne_zero, add_zero] at hb
    exact ⟨hb.1, by omega⟩
  simpa using shiftEquiv2_symm_mem_biDegree 0 y₀ hmem

/-- Unique smoothing cofactor across a vertical line `x = x₀` for a bi-degree `(d₁, d₂)`
polynomial divisible by `(X₀ - x₀)^(α + 1)`. -/
theorem existsUnique_xFactor_cofactor {d₁ d₂ α : ℕ} {x₀ : ℝ}
    {P : biDegreeSubmodule d₁ d₂} (hdvd : xFactor x₀ (α + 1) ∣ P.1) :
    ∃! lam : biDegreeSubmodule (d₁ - α - 1) d₂, P.1 = lam.1 * xFactor x₀ (α + 1) := by
  obtain ⟨Q, hQ⟩ := hdvd; rw [mul_comm] at hQ
  have hmem : Q * xFactor x₀ (α + 1) ∈ biDegreeSubmodule d₁ d₂ := by rw [← hQ]; exact P.2
  refine ⟨⟨Q, Nat.sub_sub d₁ α 1 ▸ biDegree_of_mul_xFactor (k := α + 1) hmem⟩, hQ,
    fun lam' hlam' ↦ ?_⟩
  ext1; exact mul_right_cancel₀ (xFactor_ne_zero x₀ (α + 1)) (hlam'.symm.trans hQ)

/-- Unique smoothing cofactor across a horizontal line `y = y₀` for a bi-degree `(d₁, d₂)`
polynomial divisible by `(X₁ - y₀)^(β + 1)`. -/
theorem existsUnique_yFactor_cofactor {d₁ d₂ β : ℕ} {y₀ : ℝ}
    {P : biDegreeSubmodule d₁ d₂} (hdvd : yFactor y₀ (β + 1) ∣ P.1) :
    ∃! mu : biDegreeSubmodule d₁ (d₂ - β - 1), P.1 = mu.1 * yFactor y₀ (β + 1) := by
  obtain ⟨Q, hQ⟩ := hdvd; rw [mul_comm] at hQ
  have hmem : Q * yFactor y₀ (β + 1) ∈ biDegreeSubmodule d₁ d₂ := by rw [← hQ]; exact P.2
  refine ⟨⟨Q, Nat.sub_sub d₂ β 1 ▸ biDegree_of_mul_yFactor (k := β + 1) hmem⟩, hQ,
    fun mu' hmu' ↦ ?_⟩
  ext1; exact mul_right_cancel₀ (yFactor_ne_zero y₀ (β + 1)) (hmu'.symm.trans hQ)

private noncomputable def coordAffine (i : Fin 2) (c : ℝ) : E2 →ᵃ[ℝ] ℝ where
  toFun x := x i - c
  linear := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  map_vadd' _ _ := by simp [vadd_eq_add]; ring

private lemma coord_pow_dvd_of_contDiffOn_openBox (i : Fin 2) {k : ℕ} {a b : Fin 2 → ℝ} {c : ℝ}
    (hc : a i < c ∧ c < b i) (hother : ∀ j : Fin 2, j ≠ i → a j < b j) {P : Mv2}
    (hf : ContDiffOn ℝ k (fun x : E2 ↦ if c ≤ x i then SimplexSpline.polyEval2 P x else 0)
      (FiniteElement.openBox a b : Set E2)) :
    (MvPolynomial.X i - MvPolynomial.C c) ^ (k + 1) ∣ P := by
  have hlin : (coordAffine i c).linear ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : E2 →ₗ[ℝ] ℝ ↦ f (EuclideanSpace.single i 1)) h
    simp [coordAffine] at h0
  have haff : SimplexSpline.affineToMvPoly (coordAffine i c) =
      MvPolynomial.X i - MvPolynomial.C c := by
    rw [SimplexSpline.affineToMvPoly_def]
    fin_cases i <;> simp [coordAffine, EuclideanSpace.proj] <;> ring
  have hdvd := SimplexSpline.dvd_pow_of_contDiffOn_piecewise_line hlin
    (FiniteElement.openBox a b).isOpen
    ⟨WithLp.toLp 2 (fun j ↦ if j = i then c else (a j + b j) / 2),
      FiniteElement.mem_openBox_iff.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa using hc
        · simp only [hj, ↓reduceIte]; have := hother j hj; constructor <;> linarith,
      by simp [coordAffine]⟩
    (hf.congr fun x _ ↦ by
      have hiff : (0 ≤ coordAffine i c x) ↔ (c ≤ x i) := sub_nonneg
      by_cases hx : c ≤ x i
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h (hiff.mpr hx)).elim)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hx (hiff.mp h)).elim)])
  rwa [haff] at hdvd

/-- If a piecewise polynomial `if x₀ ≤ x 0 then polyEval2 P x else 0` is `C^α` on an open box
`FiniteElement.openBox a b` crossing `x 0 = x₀`, then `xFactor x₀ (α + 1) ∣ P`. -/
theorem xFactor_pow_dvd_of_contDiffOn_openBox {α : ℕ} {a b : Fin 2 → ℝ} {x₀ : ℝ}
    (hx₀ : a 0 < x₀ ∧ x₀ < b 0) (hy : a 1 < b 1) {P : MvPolynomial (Fin 2) ℝ}
    (hf : ContDiffOn ℝ α
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ if x₀ ≤ x 0 then SimplexSpline.polyEval2 P x else 0)
      (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 2)))) :
    xFactor x₀ (α + 1) ∣ P :=
  coord_pow_dvd_of_contDiffOn_openBox 0 hx₀
    (fun j hj ↦ by fin_cases j; exacts [(hj rfl).elim, hy]) hf

/-- Two-sided `C^α` jump bridge across `x 0 = x₀` on `FiniteElement.openBox a b`. -/
theorem xFactor_pow_dvd_sub_of_contDiffOn_openBox {α : ℕ} {a b : Fin 2 → ℝ} {x₀ : ℝ}
    (hx₀ : a 0 < x₀ ∧ x₀ < b 0) (hy : a 1 < b 1) {P₁ P₂ : MvPolynomial (Fin 2) ℝ}
    (hf : ContDiffOn ℝ α
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        if x₀ ≤ x 0 then SimplexSpline.polyEval2 P₁ x else SimplexSpline.polyEval2 P₂ x)
      (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 2)))) :
    xFactor x₀ (α + 1) ∣ P₁ - P₂ :=
  xFactor_pow_dvd_of_contDiffOn_openBox hx₀ hy
    ((hf.sub ((SimplexSpline.contDiff_polyEval2 P₂).contDiffOn.of_le le_top)).congr
      fun x _ ↦ by by_cases hx : x₀ ≤ x 0 <;> simp [hx])

/-- If a piecewise polynomial `if y₀ ≤ x 1 then polyEval2 P x else 0` is `C^β` on an open box
`FiniteElement.openBox a b` crossing `x 1 = y₀`, then `yFactor y₀ (β + 1) ∣ P`. -/
theorem yFactor_pow_dvd_of_contDiffOn_openBox {β : ℕ} {a b : Fin 2 → ℝ} {y₀ : ℝ}
    (hx : a 0 < b 0) (hy₀ : a 1 < y₀ ∧ y₀ < b 1) {P : MvPolynomial (Fin 2) ℝ}
    (hf : ContDiffOn ℝ β
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ if y₀ ≤ x 1 then SimplexSpline.polyEval2 P x else 0)
      (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 2)))) :
    yFactor y₀ (β + 1) ∣ P :=
  coord_pow_dvd_of_contDiffOn_openBox 1 hy₀
    (fun j hj ↦ by fin_cases j; exacts [hx, (hj rfl).elim]) hf

/-- Two-sided `C^β` jump bridge across `x 1 = y₀` on `FiniteElement.openBox a b`. -/
theorem yFactor_pow_dvd_sub_of_contDiffOn_openBox {β : ℕ} {a b : Fin 2 → ℝ} {y₀ : ℝ}
    (hx : a 0 < b 0) (hy₀ : a 1 < y₀ ∧ y₀ < b 1) {P₁ P₂ : MvPolynomial (Fin 2) ℝ}
    (hf : ContDiffOn ℝ β
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        if y₀ ≤ x 1 then SimplexSpline.polyEval2 P₁ x else SimplexSpline.polyEval2 P₂ x)
      (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 2)))) :
    yFactor y₀ (β + 1) ∣ P₁ - P₂ :=
  yFactor_pow_dvd_of_contDiffOn_openBox hx hy₀
    ((hf.sub ((SimplexSpline.contDiff_polyEval2 P₂).contDiffOn.of_le le_top)).congr
      fun x _ ↦ by by_cases hy : y₀ ≤ x 1 <;> simp [hy])

private lemma X_one_pow_dvd_of_coeff_eq_zero {r : ℕ} {Q : Mv2}
    (hcoeff : ∀ m : Fin 2 →₀ ℕ, m 1 ≤ r → Q.coeff m = 0) :
    (MvPolynomial.X 1 : Mv2) ^ (r + 1) ∣ Q :=
  ⟨∑ m ∈ Q.support, MvPolynomial.monomial (m - Finsupp.single 1 (r + 1)) (Q.coeff m), by
    rw [Finset.mul_sum]; conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hlt : r < m 1 := by by_contra! h; exact (MvPolynomial.mem_support_iff.mp hm) (hcoeff m h)
    have hexp : Finsupp.single (1 : Fin 2) (r + 1) + (m - Finsupp.single 1 (r + 1)) = m := by
      ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      fin_cases i <;> simp; omega
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, hexp]⟩

/-- **Vertex cofactor extraction (Section 3, Equation (6))**: if
`(λ₁ - λ₂)(x - x₀)^{α + 1} = (μ₁ - μ₂)(y - y₀)^{β + 1}` with `λᵢ` of bi-degree `(d₁-α-1, d₂)`
and `μᵢ` of bi-degree `(d₁, d₂-β-1)`, then there exists a unique vertex cofactor `d` of
bi-degree `(d₁-α-1, d₂-β-1)` satisfying `λ₁ - λ₂ = d(y - y₀)^{β + 1}` and
`μ₁ - μ₂ = d(x - x₀)^{α + 1}`. -/
theorem existsUnique_vertex_cofactor {d₁ d₂ α β : ℕ} {x₀ y₀ : ℝ}
    (lam₁ lam₂ : biDegreeSubmodule (d₁ - α - 1) d₂)
    (mu₁ mu₂ : biDegreeSubmodule d₁ (d₂ - β - 1))
    (heq : (lam₁.1 - lam₂.1) * xFactor x₀ (α + 1) = (mu₁.1 - mu₂.1) * yFactor y₀ (β + 1)) :
    ∃! d : biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1),
      lam₁.1 - lam₂.1 = d.1 * yFactor y₀ (β + 1) ∧
      mu₁.1 - mu₂.1 = d.1 * xFactor x₀ (α + 1) := by
  let τ := shiftEquiv2 x₀ y₀; let L := τ (lam₁.1 - lam₂.1); let M := τ (mu₁.1 - mu₂.1)
  have hLM : L * (MvPolynomial.X 0 : Mv2) ^ (α + 1) = M * (MvPolynomial.X 1 : Mv2) ^ (β + 1) := by
    have h1 := congrArg τ heq
    rwa [map_mul, map_mul, shiftEquiv2_xFactor, shiftEquiv2_yFactor] at h1
  obtain ⟨D₀, hD₀⟩ := X_one_pow_dvd_of_coeff_eq_zero (r := β) (Q := L) fun m hm ↦ by
    have hc := congrArg (fun P : Mv2 ↦ P.coeff (m + Finsupp.single 0 (α + 1))) hLM
    rw [coeff_mul_X_pow 0, MvPolynomial.X_pow_eq_monomial, mul_comm M,
      MvPolynomial.coeff_monomial_mul', one_mul] at hc
    rw [hc, ite_eq_right_iff]; intro hle; have h1 := hle 1; simp at h1; omega
  rw [mul_comm] at hD₀
  have hM : M = D₀ * (MvPolynomial.X 0 : Mv2) ^ (α + 1) :=
    mul_right_cancel₀ (pow_ne_zero (β + 1) (MvPolynomial.X_ne_zero 1))
      (by rw [mul_right_comm, ← hD₀, hLM])
  have hd_eq_lam : τ.symm D₀ * yFactor y₀ (β + 1) = lam₁.1 - lam₂.1 :=
    τ.injective (by rw [map_mul, shiftEquiv2_yFactor, τ.apply_symm_apply, ← hD₀])
  have hd_eq_mu : τ.symm D₀ * xFactor x₀ (α + 1) = mu₁.1 - mu₂.1 :=
    τ.injective (by rw [map_mul, shiftEquiv2_xFactor, τ.apply_symm_apply, ← hM])
  have hd_mem : τ.symm D₀ ∈ biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1) := by
    rw [Nat.sub_sub d₂ β 1]; exact biDegree_of_mul_yFactor
      (hd_eq_lam.symm ▸ (biDegreeSubmodule (d₁ - α - 1) d₂).sub_mem lam₁.2 lam₂.2)
  refine ⟨⟨τ.symm D₀, hd_mem⟩, ⟨hd_eq_lam.symm, hd_eq_mu.symm⟩, fun d' ⟨hd'1, _⟩ ↦ ?_⟩
  ext1; exact mul_right_cancel₀ (yFactor_ne_zero y₀ (β + 1)) (hd'1.symm.trans hd_eq_lam.symm)

/-! ### 3. Vanished-Edge Thresholds and Edge Conformality Operators -/

/-- Horizontal vanished-edge vertex count threshold `N^h = ⌈(d₁ + 1) / (d₁ - α)⌉` (Table 1). -/
def thresholdH (d₁ α : ℕ) : ℕ := (d₁ + 1) ⌈/⌉ (d₁ - α)

theorem thresholdH_def (d₁ α : ℕ) : thresholdH d₁ α = (d₁ + 1) ⌈/⌉ (d₁ - α) := rfl

/-- Vertical vanished-edge vertex count threshold `N^v = ⌈(d₂ + 1) / (d₂ - β)⌉` (Table 1). -/
def thresholdV (d₂ β : ℕ) : ℕ := (d₂ + 1) ⌈/⌉ (d₂ - β)

theorem thresholdV_def (d₂ β : ℕ) : thresholdV d₂ β = (d₂ + 1) ⌈/⌉ (d₂ - β) := rfl

theorem mul_sub_ge_succ_iff_ge_thresholdH {d₁ α : ℕ} (hα : α < d₁) (n : ℕ) :
    d₁ + 1 ≤ n * (d₁ - α) ↔ thresholdH d₁ α ≤ n := by
  rw [thresholdH_def, ceilDiv_le_iff_le_mul (by omega : 0 < d₁ - α), mul_comm]

theorem mul_sub_ge_succ_iff_ge_thresholdV {d₂ β : ℕ} (hβ : β < d₂) (n : ℕ) :
    d₂ + 1 ≤ n * (d₂ - β) ↔ thresholdV d₂ β ≤ n := by
  rw [thresholdV_def, ceilDiv_le_iff_le_mul (by omega : 0 < d₂ - β), mul_comm]

/-- Horizontal l-edge conformality linear map `d ↦ ∑ t, d_t (X₀ - x_t)^{α + 1}` (Equation (7)). -/
noncomputable def horizEdgeMap (d₁ d₂ α β n : ℕ) (x : Fin n → ℝ) :
    (Fin n → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) →ₗ[ℝ]
      biDegreeSubmodule d₁ (d₂ - β - 1) :=
  if hα : α < d₁ then
    { toFun := fun d ↦
        ⟨∑ t : Fin n, (d t).1 * xFactor (x t) (α + 1),
          (biDegreeSubmodule d₁ (d₂ - β - 1)).sum_mem fun t _ ↦ by
            have hm := mul_mem_biDegreeSubmodule (d t).2
              (xFactor_mem_biDegreeSubmodule (x t) (α + 1))
            rwa [show (d₁ - α - 1) + (α + 1) = d₁ by omega, add_zero] at hm⟩
      map_add' := fun _ _ ↦ by ext1; simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun _ _ ↦ by ext1; simp [Finset.smul_sum] }
  else 0

@[simp, grind =]
theorem horizEdgeMap_apply {d₁ d₂ α β n : ℕ} (hα : α < d₁) (x : Fin n → ℝ)
    (d : Fin n → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) :
    (horizEdgeMap d₁ d₂ α β n x d).1 = ∑ t : Fin n, (d t).1 * xFactor (x t) (α + 1) := by
  simp [horizEdgeMap, hα]

/-- Vertical l-edge conformality linear map `d ↦ ∑ t, d_t (X₁ - y_t)^{β + 1}` (Equation (8)). -/
noncomputable def vertEdgeMap (d₁ d₂ α β n : ℕ) (y : Fin n → ℝ) :
    (Fin n → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) →ₗ[ℝ]
      biDegreeSubmodule (d₁ - α - 1) d₂ :=
  if hβ : β < d₂ then
    { toFun := fun d ↦
        ⟨∑ t : Fin n, (d t).1 * yFactor (y t) (β + 1),
          (biDegreeSubmodule (d₁ - α - 1) d₂).sum_mem fun t _ ↦ by
            have hm := mul_mem_biDegreeSubmodule (d t).2
              (yFactor_mem_biDegreeSubmodule (y t) (β + 1))
            rwa [add_zero, show (d₂ - β - 1) + (β + 1) = d₂ by omega] at hm⟩
      map_add' := fun _ _ ↦ by ext1; simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun _ _ ↦ by ext1; simp [Finset.smul_sum] }
  else 0

@[simp, grind =]
theorem vertEdgeMap_apply {d₁ d₂ α β n : ℕ} (hβ : β < d₂) (y : Fin n → ℝ)
    (d : Fin n → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) :
    (vertEdgeMap d₁ d₂ α β n y d).1 = ∑ t : Fin n, (d t).1 * yFactor (y t) (β + 1) := by
  simp [vertEdgeMap, hβ]

/-! ### 4. Rank and Kernel Dimension of Edge Conformality Operators (Lemma 3.1) -/

private noncomputable def revPairing (d : ℕ) (P Q : ℝ[X]) : ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    (-1 : ℝ) ^ k * ((k.factorial * (d - k).factorial : ℕ) : ℝ) * P.coeff k * Q.coeff (d - k)

private lemma revPairing_deriv_skew {d : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
    revPairing d (Polynomial.derivative P) Q + revPairing d P (Polynomial.derivative Q) = 0 := by
  have h1 : revPairing d (Polynomial.derivative P) Q = ∑ m ∈ Finset.Ico 1 (d + 1),
      (-1 : ℝ) ^ (m - 1) * ((m.factorial * (d - m + 1).factorial : ℕ) : ℝ) *
        P.coeff m * Q.coeff (d - m + 1) := by
    rw [revPairing, Finset.range_eq_Ico,
      show Finset.Ico 0 (d + 1) = insert d (Finset.Ico 0 d) by ext x; simp; omega,
      Finset.sum_insert (by simp), Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < d + 1)]
    simp only [zero_mul, mul_zero, zero_add]
    refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ by simp at hk ⊢; omega)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun m hm ↦ ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k hk ↦ ?_)
    simp only [Finset.mem_Ico] at hk
    rw [Nat.add_sub_cancel, Polynomial.coeff_derivative,
      show d - (k + 1) + 1 = d - k by omega, Nat.factorial_succ]; push_cast; ring
  have h2 : revPairing d P (Polynomial.derivative Q) = ∑ m ∈ Finset.Ico 1 (d + 1),
      (-1 : ℝ) ^ m * ((m.factorial * (d - m + 1).factorial : ℕ) : ℝ) *
        P.coeff m * Q.coeff (d - m + 1) := by
    rw [revPairing, Finset.range_eq_Ico,
      show Finset.Ico 0 (d + 1) = insert 0 (Finset.Ico 1 (d + 1)) by ext x; simp; omega,
      Finset.sum_insert (by simp), Nat.sub_zero, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < d + 1)]
    simp only [zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; simp only [Finset.mem_Ico] at hm
    rw [Polynomial.coeff_derivative, show d - m + 1 = (d - m).succ by omega, Nat.factorial_succ]
    push_cast; ring
  rw [h1, h2, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun m hm ↦ ?_
  simp only [Finset.mem_Ico] at hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one, pow_succ]; ring

private lemma coeff_X_sub_C_pow_eq (c : ℝ) (n k : ℕ) :
    ((Polynomial.X - Polynomial.C c) ^ n).coeff k =
      if k ≤ n then (n.choose k : ℝ) * (-c) ^ (n - k) else 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_sub, Polynomial.coeff_sub]
    cases k with
    | zero => simp [ih 0, pow_succ]
    | succ k =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      simp only [ih k, ih (k + 1), Nat.succ_le_succ_iff]
      by_cases hkn : k ≤ n
      · by_cases hkn1 : k + 1 ≤ n
        · simp only [hkn, hkn1, ↓reduceIte, Nat.choose_succ_succ, Nat.cast_add,
            Nat.add_sub_add_right]
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]; ring
        · obtain rfl : k = n := by omega
          simp [hkn1]
      · have hkn1 : ¬ (k + 1 ≤ n) := by omega
        simp [hkn, hkn1]

private lemma succ_mul_choose_eq (n k : ℕ) (hk : k ≤ n) :
    (n + 1) * n.choose k = (n + 1).choose k * (n + 1 - k) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · have h1 := ih k (by omega); have h2 := ih (k + 1) hkn
        have hsub : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
        rw [hsub, Nat.mul_add, mul_one] at h1
        have hsub2 : n + 1 + 1 - (k + 1) = (n + 1 - (k + 1)) + 1 := by omega
        rw [Nat.choose_succ_succ (n + 1) k, Nat.succ_eq_add_one, hsub2]
        calc (n + 1 + 1) * (n + 1).choose (k + 1)
            = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) +
                (n.choose k + n.choose (k + 1)) := by rw [Nat.choose_succ_succ n k]; ring
          _ = ((n + 1).choose k + (n + 1).choose (k + 1)) * ((n + 1 - (k + 1)) + 1) := by
                have hch : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
                  Nat.choose_succ_succ n k
                rw [Nat.mul_add, mul_one, Nat.add_mul ((n + 1).choose k)]
                linarith [h1, h2, hch]
      · obtain rfl : k = n := by omega
        simp

private lemma hasDerivAt_coeff_comp_X_sub_C (P : ℝ[X]) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (P.comp (Polynomial.X - Polynomial.C s)).coeff k)
      (-((Polynomial.derivative P).comp (Polynomial.X - Polynomial.C t)).coeff k) t := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.add_comp, Polynomial.derivative_add, neg_add, add_comm] using hp.fun_add hq
  | monomial n a =>
    have h1 : ∀ s : ℝ, ((Polynomial.monomial n a).comp (Polynomial.X - Polynomial.C s)).coeff k =
        if k ≤ n then a * (n.choose k : ℝ) * (-s) ^ (n - k) else 0 := fun s ↦ by
      rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul, coeff_X_sub_C_pow_eq]
      split_ifs <;> simp [mul_assoc]
    have h2 : (-((Polynomial.derivative (Polynomial.monomial n a)).comp
        (Polynomial.X - Polynomial.C t)).coeff k) = if k ≤ n then
        a * (n.choose k : ℝ) * (((n - k : ℕ) : ℝ) * (-t) ^ (n - k - 1) * (-1)) else 0 := by
      rw [Polynomial.derivative_monomial, Polynomial.monomial_comp, Polynomial.coeff_C_mul,
        coeff_X_sub_C_pow_eq]
      cases n with
      | zero => split_ifs <;> simp
      | succ n =>
        rw [Nat.succ_sub_one]; split_ifs with hkn' hkn hkn
        · rw [Nat.succ_sub hkn', Nat.succ_sub_one]
          have hch : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) =
              ((n + 1).choose k : ℝ) * ((n - k + 1 : ℕ) : ℝ) := by
            have hnat := succ_mul_choose_eq n k hkn'; rw [Nat.succ_sub hkn'] at hnat
            exact_mod_cast hnat
          calc -(a * ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * (-t) ^ (n - k)))
              = -(a * (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) * (-t) ^ (n - k)) := by ring
            _ = -(a * (((n + 1).choose k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) * (-t) ^ (n - k)) := by
                rw [hch]
            _ = a * ((n + 1).choose k : ℝ) * (((n - k + 1 : ℕ) : ℝ) * (-t) ^ (n - k) * (-1)) := by
                ring
        · omega
        · obtain rfl : k = n + 1 := by omega
          simp
        · simp
    rw [funext h1, h2]; by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]; simpa [mul_assoc] using
        (((hasDerivAt_id t).neg.pow (n - k)).const_mul (a * (n.choose k : ℝ)))
    · simp only [hkn, ↓reduceIte]; exact hasDerivAt_const t 0

private lemma revPairing_shift {d : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) (c : ℝ) :
    revPairing d (P.comp (Polynomial.X - Polynomial.C c))
      (Q.comp (Polynomial.X - Polynomial.C c)) = revPairing d P Q := by
  let f : ℝ → ℝ := fun t ↦
    revPairing d (P.comp (Polynomial.X - Polynomial.C t)) (Q.comp (Polynomial.X - Polynomial.C t))
  have hderiv : ∀ t : ℝ, HasDerivAt f 0 t := fun t ↦ by
    have hP' : (P.comp (Polynomial.X - Polynomial.C t)).natDegree ≤ d := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]; exact hP
    have hQ' : (Q.comp (Polynomial.X - Polynomial.C t)).natDegree ≤ d := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]; exact hQ
    refine (HasDerivAt.fun_sum (u := Finset.range (d + 1)) fun k _ ↦
      ((hasDerivAt_coeff_comp_X_sub_C P k t).const_mul
        ((-1 : ℝ) ^ k * ((k.factorial * (d - k).factorial : ℕ) : ℝ))).mul
        (hasDerivAt_coeff_comp_X_sub_C Q (d - k) t)).congr_deriv ?_
    have hskew := revPairing_deriv_skew hP' hQ'
    simp only [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul] at hskew
    simp only [mul_assoc]
    have hsplit : ∑ x ∈ Finset.range (d + 1),
        ((-1 : ℝ) ^ x * (((x.factorial * (d - x).factorial : ℕ) : ℝ) *
          (-((Polynomial.derivative P).comp (Polynomial.X - Polynomial.C t)).coeff x *
            (Q.comp (Polynomial.X - Polynomial.C t)).coeff (d - x))) +
        (-1 : ℝ) ^ x * (((x.factorial * (d - x).factorial : ℕ) : ℝ) *
          ((P.comp (Polynomial.X - Polynomial.C t)).coeff x *
            (-((Polynomial.derivative Q).comp (Polynomial.X - Polynomial.C t)).coeff (d - x))))) =
        -(revPairing d ((Polynomial.derivative P).comp (Polynomial.X - Polynomial.C t))
            (Q.comp (Polynomial.X - Polynomial.C t)) +
          revPairing d (P.comp (Polynomial.X - Polynomial.C t))
            ((Polynomial.derivative Q).comp (Polynomial.X - Polynomial.C t))) := by
      simp only [revPairing, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, hskew, neg_zero]
  simpa [f] using is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) c 0

private lemma dvd_pow_of_revPairing_orth {r α k : ℕ} (hk : k ≤ r + 1) (c : ℝ) {Q : ℝ[X]}
    (hQ : Q.natDegree ≤ r + α + 1)
    (horth : ∀ i : ℕ, i < k →
      revPairing (r + α + 1) ((Polynomial.X - Polynomial.C c) ^ ((r - i) + (α + 1))) Q = 0) :
    (Polynomial.X - Polynomial.C c) ^ k ∣ Q := by
  let Q₁ := Q.comp (Polynomial.X + Polynomial.C c)
  have hQ₁_deg : Q₁.natDegree ≤ r + α + 1 := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]; exact hQ
  have hQ_eq : Q = Q₁.comp (Polynomial.X - Polynomial.C c) := by rw [Polynomial.comp_assoc]; simp
  have hXdvd : Polynomial.X ^ k ∣ Q₁ := by
    rw [Polynomial.X_pow_dvd_iff]; intro i hi; have hir : i ≤ r := by omega
    have h0 := horth i hi
    have hdeg1 : ((Polynomial.X : ℝ[X]) ^ ((r - i) + (α + 1))).natDegree ≤ r + α + 1 := by
      rw [Polynomial.natDegree_X_pow]; omega
    have hcomp : ((Polynomial.X : ℝ[X]) ^ ((r - i) + (α + 1))).comp
        (Polynomial.X - Polynomial.C c) =
        (Polynomial.X - Polynomial.C c) ^ ((r - i) + (α + 1)) := by simp
    rw [← hcomp, hQ_eq, revPairing_shift hdeg1 hQ₁_deg c, revPairing,
      Finset.sum_eq_single ((r - i) + (α + 1))] at h0
    · have hsub2 : r + α + 1 - ((r - i) + (α + 1)) = i := by omega
      rw [Polynomial.coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one, hsub2] at h0
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr
          (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))))
    · intro m _ hm; rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ (hm h).elim)]; simp
    · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
  rw [hQ_eq]; obtain ⟨R, hR⟩ := hXdvd
  exact ⟨R.comp (Polynomial.X - Polynomial.C c), by rw [hR, Polynomial.mul_comp]; simp⟩

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private noncomputable def revPairingDualPoly (d : ℕ) (φ : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ) : ℝ[X] :=
  ∑ j : Fin (d + 1), Polynomial.monomial (d - j.1)
    (φ (Pi.single j 1) / ((-1 : ℝ) ^ j.1 * ((j.1.factorial * (d - j.1).factorial : ℕ) : ℝ)))

private lemma revPairing_dual_natDegree_le (d : ℕ) (φ : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ) :
    (revPairingDualPoly d φ).natDegree ≤ d :=
  (Polynomial.natDegree_sum_le _ _).trans
    (Finset.sup_le fun j _ ↦ (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le d j.1))

private lemma revPairing_dual_coeff (d : ℕ) (φ : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ) (j : Fin (d + 1)) :
    (revPairingDualPoly d φ).coeff (d - j.1) =
      φ (Pi.single j 1) / ((-1 : ℝ) ^ j.1 * ((j.1.factorial * (d - j.1).factorial : ℕ) : ℝ)) := by
  rw [revPairingDualPoly, coeff_finset_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_right (fun h ↦ hi (Fin.ext (by omega)))]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma revPairing_dual_spec (d : ℕ) (φ : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ) (P : ℝ[X]) :
    revPairing d P (revPairingDualPoly d φ) = φ (fun j ↦ P.coeff j.1) := by
  rw [revPairing, ← Fin.sum_univ_eq_sum_range]
  have hφ_expand : φ (fun j ↦ P.coeff j.1) =
      ∑ j : Fin (d + 1), P.coeff j.1 * φ (Pi.single j 1) := by
    have hv : (fun j : Fin (d + 1) ↦ P.coeff j.1) =
        ∑ j : Fin (d + 1), P.coeff j.1 • Pi.single j (1 : ℝ) := by ext i; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hφ_expand]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [revPairing_dual_coeff]
  have hne : (-1 : ℝ) ^ j.1 * ((j.1.factorial * (d - j.1).factorial : ℕ) : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))
  field_simp [hne]

private lemma revPairing_dual_eq_zero_iff (d : ℕ) (φ : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ) :
    revPairingDualPoly d φ = 0 ↔ φ = 0 := by
  refine ⟨fun hQ0 ↦ ?_, fun hφ0 ↦ by simp [revPairingDualPoly, hφ0]⟩; ext j
  have hc : (revPairingDualPoly d φ).coeff (d - j.1) = 0 := by rw [hQ0, Polynomial.coeff_zero]
  rw [revPairing_dual_coeff, div_eq_zero_iff] at hc
  exact hc.resolve_right (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))))

private noncomputable def polyOfVec {a : ℕ} (v : Fin (a + 1) → ℝ) : ℝ[X] :=
  ∑ p : Fin (a + 1), Polynomial.monomial p.1 (v p)

private noncomputable def univEdgeOp (d₁ α n : ℕ) (x : Fin n → ℝ) :
    (Fin n → (Fin (d₁ - α - 1 + 1) → ℝ)) →ₗ[ℝ] (Fin (d₁ + 1) → ℝ) where
  toFun g j :=
    (∑ t : Fin n, polyOfVec (g t) * (Polynomial.X - Polynomial.C (x t)) ^ (α + 1)).coeff j.1
  map_add' _ _ := funext fun _ ↦ by simp [polyOfVec, Finset.sum_add_distrib, add_mul]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [polyOfVec, ← Polynomial.C_mul_monomial, ← Finset.mul_sum, mul_assoc,
      Polynomial.coeff_C_mul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]

private lemma univEdgeOp_single_mem_range {d₁ α n : ℕ} (x : Fin n → ℝ) (t : Fin n)
    (p : Fin (d₁ - α - 1 + 1)) :
    (fun j : Fin (d₁ + 1) ↦
      ((Polynomial.X - Polynomial.C (x t)) ^ (p.1 + (α + 1))).coeff j.1) ∈
      LinearMap.range (univEdgeOp d₁ α n x) := by
  let v : Fin (d₁ - α - 1 + 1) → ℝ := fun i ↦
    if i.1 ≤ p.1 then (p.1.choose i.1 : ℝ) * (-x t) ^ (p.1 - i.1) else 0
  have hpv : polyOfVec v = (Polynomial.X - Polynomial.C (x t)) ^ p.1 := by
    ext k; rw [polyOfVec, coeff_finset_sum, coeff_X_sub_C_pow_eq]
    by_cases hkp : k ≤ p.1
    · rw [Finset.sum_eq_single ⟨k, Nat.lt_of_le_of_lt hkp p.2⟩]
      · simp only [Polynomial.coeff_monomial, Finsupp.single_apply, ↓reduceIte, v, hkp]
      · intro i _ hi
        rw [Polynomial.coeff_monomial, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ (hi (Fin.ext h)).elim)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hkp h).elim)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs with hik
      · subst hik; simp only [v, hkp, ↓reduceIte]
      · rfl
  refine ⟨Pi.single t v, funext fun j ↦ ?_⟩
  simp only [univEdgeOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single t, Pi.single_eq_same, hpv, ← pow_add]
  · intro _ _ hs; simp [Pi.single_eq_of_ne hs, polyOfVec]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma prod_X_sub_C_pow_natDegree {m : ℕ} (z : Fin m → ℝ)
    (e : Fin m → ℕ) :
    (∏ t : Fin m, (Polynomial.X - Polynomial.C (z t)) ^ (e t)).natDegree = ∑ t : Fin m, e t := by
  rw [Polynomial.natDegree_prod _ _ (fun t _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (z t)))]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

private lemma dvd_prod_X_sub_C_pow {m : ℕ} {z : Fin m → ℝ} (hz : Function.Injective z)
    {e : Fin m → ℕ} {Q : ℝ[X]}
    (hdvd : ∀ t : Fin m, (Polynomial.X - Polynomial.C (z t)) ^ (e t) ∣ Q) :
    (∏ t : Fin m, (Polynomial.X - Polynomial.C (z t)) ^ (e t)) ∣ Q :=
  Finset.prod_dvd_of_coprime
    (fun _ _ _ _ hst ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (hz.ne hst)).isUnit).pow)
    (fun t _ ↦ hdvd t)

private lemma univEdgeOp_surjective {d₁ α n : ℕ} (hα : α < d₁) {x : Fin n → ℝ}
    (hx : Function.Injective x) (hn : thresholdH d₁ α ≤ n) :
    Function.Surjective (univEdgeOp d₁ α n x) := by
  set r := d₁ - α - 1
  have hr : r + 1 = d₁ - α := by omega
  have hd₁ : r + α + 1 = d₁ := by omega
  rw [← LinearMap.range_eq_top]; by_contra htop
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range (univEdgeOp d₁ α n x))
    (lt_of_le_of_ne le_top htop)
  let Q := revPairingDualPoly d₁ φ
  have hdvd : ∀ t : Fin n, (Polynomial.X - Polynomial.C (x t)) ^ (r + 1) ∣ Q := fun t ↦
    dvd_pow_of_revPairing_orth le_rfl (x t) (by rw [hd₁]; exact revPairing_dual_natDegree_le d₁ φ)
      fun i hi ↦ by
        rw [hd₁, revPairing_dual_spec]; exact hφ (univEdgeOp_single_mem_range x t ⟨r - i, by omega⟩)
  have hQ0 : Q = 0 := by
    by_contra hQne
    have hle := Polynomial.natDegree_le_of_dvd (dvd_prod_X_sub_C_pow hx hdvd) hQne
    rw [prod_X_sub_C_pow_natDegree x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hr] at hle
    have hQ_deg : Q.natDegree ≤ d₁ := revPairing_dual_natDegree_le d₁ φ
    have := (mul_sub_ge_succ_iff_ge_thresholdH hα n).mpr hn; omega
  exact hφ0 ((revPairing_dual_eq_zero_iff d₁ φ).mp hQ0)

private lemma exists_injective_extend {n m : ℕ} (hnm : n ≤ m) {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    ∃ x' : Fin m → ℝ, Function.Injective x' ∧ ∀ t : Fin n, x' (Fin.castLE hnm t) = x t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k with
  | zero => exact ⟨x, hx, fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨x₁, hx₁, hext⟩ := ih (Nat.le_add_right n k)
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (Finset.univ.image x₁)
    rw [Finset.mem_image] at hz; push Not at hz
    let x₂ : Fin (n + (k + 1)) → ℝ := fun i ↦ if hi : i.1 < n + k then x₁ ⟨i.1, hi⟩ else z
    refine ⟨x₂, ?_, fun t ↦ ?_⟩
    · intro i j hij; dsimp [x₂] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (Fin.mk.inj (hx₁ hij))
      · exact (hz ⟨i.1, hi⟩ (Finset.mem_univ _) hij).elim
      · exact (hz ⟨j.1, hj⟩ (Finset.mem_univ _) hij.symm).elim
      · exact Fin.ext (by omega)
    · dsimp [x₂]; split_ifs with h
      · exact hext t
      · omega

private lemma univEdgeOp_injective {d₁ α n : ℕ} (hα : α < d₁) {x : Fin n → ℝ}
    (hx : Function.Injective x) (hn : n < thresholdH d₁ α) :
    Function.Injective (univEdgeOp d₁ α n x) := by
  set r := d₁ - α - 1
  have hr : r + 1 = d₁ - α := by omega
  have hd₁ : r + α + 1 = d₁ := by omega
  set N := thresholdH d₁ α
  have hN_ge : d₁ + 1 ≤ N * (d₁ - α) := (mul_sub_ge_succ_iff_ge_thresholdH hα N).mpr le_rfl
  have hN_pos : 0 < N := by by_contra! h0; rw [Nat.le_zero.mp h0, zero_mul] at hN_ge; omega
  have hN1_lt : (N - 1) * (d₁ - α) < d₁ + 1 := by
    by_contra! hle; have := (mul_sub_ge_succ_iff_ge_thresholdH hα (N - 1)).mp hle; omega
  have hNM : d₁ + 1 ≤ (N - 1) * (d₁ - α) + (d₁ - α) := by
    have hmul : N * (d₁ - α) = (N - 1) * (d₁ - α) + (d₁ - α) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [Nat.add_mul, one_mul]
    omega
  have hn_le_N1 : n ≤ N - 1 := Nat.le_sub_one_of_lt hn
  obtain ⟨x', hx', hext⟩ := exists_injective_extend (m := N) (by omega : n ≤ N) hx
  let k := (d₁ + 1) - (N - 1) * (d₁ - α)
  have hk_eq : (N - 1) * (d₁ - α) + k = d₁ + 1 := Nat.add_sub_of_le (le_of_lt hN1_lt)
  have hk_le : k ≤ r + 1 := by omega
  let xPrev : Fin (N - 1) → ℝ := fun t ↦ x' (Fin.castLE (by omega) t)
  let tLast : Fin N := ⟨N - 1, by omega⟩; let xLast : ℝ := x' tLast
  let Ψ : ((Fin (N - 1) → (Fin (r + 1) → ℝ)) × (Fin k → ℝ)) →ₗ[ℝ] (Fin (d₁ + 1) → ℝ) :=
    { toFun := fun w j ↦ univEdgeOp d₁ α (N - 1) xPrev w.1 j +
        ∑ p : Fin k, w.2 p *
          ((Polynomial.X - Polynomial.C xLast) ^ ((r - p.1) + (α + 1))).coeff j.1
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]; ring
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; rw [mul_add, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hΨ_surj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top]; by_contra htop
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range Ψ)
      (lt_of_le_of_ne le_top htop)
    let Q := revPairingDualPoly d₁ φ
    have hQ_deg : Q.natDegree ≤ r + α + 1 := by rw [hd₁]; exact revPairing_dual_natDegree_le d₁ φ
    have hdvd_prev : ∀ t : Fin (N - 1), (Polynomial.X - Polynomial.C (xPrev t)) ^ (r + 1) ∣ Q :=
      fun t ↦ dvd_pow_of_revPairing_orth le_rfl (xPrev t) hQ_deg fun i _hi ↦ by
        rw [hd₁, revPairing_dual_spec]
        obtain ⟨g₀, hg₀⟩ := univEdgeOp_single_mem_range xPrev t ⟨r - i, Nat.sub_lt_succ r i⟩
        refine hφ ⟨(g₀, 0), funext fun j ↦ ?_⟩
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero]; exact congrFun hg₀ j
    have hdvd_last : (Polynomial.X - Polynomial.C xLast) ^ k ∣ Q :=
      dvd_pow_of_revPairing_orth hk_le xLast hQ_deg fun i hi ↦ by
        rw [hd₁, revPairing_dual_spec]
        refine hφ ⟨(0, Pi.single ⟨i, hi⟩ 1), funext fun j ↦ ?_⟩
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, map_zero, Pi.zero_apply, zero_add]
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro p _ hp; exact mul_eq_zero.mpr (Or.inl (Pi.single_eq_of_ne hp 1))
        · intro h; exact (h (Finset.mem_univ _)).elim
    let e : Fin N → ℕ := fun t ↦ if t.1 < N - 1 then r + 1 else k
    have hprod_dvd := dvd_prod_X_sub_C_pow (e := e) hx' fun t ↦ by
      dsimp [e]; by_cases ht : t.1 < N - 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)]; exact hdvd_prev ⟨t.1, ht⟩
      · have htN : t.1 < N := t.2
        have hteq : t = tLast := Fin.ext (show t.1 = N - 1 by omega)
        rw [ite_eq_right_iff.mpr (fun h ↦ (ht h).elim), hteq]; exact hdvd_last
    have hQ0 : Q = 0 := by
      by_contra hQne
      have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hQne
      rw [prod_X_sub_C_pow_natDegree x', Finset.sum_fin_eq_sum_range,
        show Finset.range N = Finset.range (N - 1) ∪ {N - 1} by ext i; simp; omega,
        Finset.sum_union (by simp), Finset.sum_singleton] at hle
      have hsum1 : ∑ i ∈ Finset.range (N - 1), (if hi : i < N then e ⟨i, hi⟩ else 0) =
          (N - 1) * (r + 1) := by
        trans ∑ _ ∈ Finset.range (N - 1), (r + 1)
        · exact Finset.sum_congr rfl fun i hi ↦ by
            have hilt : i < N - 1 := Finset.mem_range.mp hi
            simp [e, hilt, show i < N by omega]
        · simp
      have hsum2 : (if hi : N - 1 < N then e ⟨N - 1, hi⟩ else 0) = k := by
        simp [e, show N - 1 < N by omega]
      rw [hsum1, hsum2, hr, hk_eq] at hle
      have hQ_deg' : Q.natDegree ≤ d₁ := revPairing_dual_natDegree_le d₁ φ
      omega
    exact hφ0 ((revPairing_dual_eq_zero_iff d₁ φ).mp hQ0)
  have hΨ_inj : Function.Injective Ψ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hΨ_surj
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one, hr, hk_eq]
  rw [injective_iff_map_eq_zero]; intro g hg
  let g' : Fin (N - 1) → (Fin (r + 1) → ℝ) := fun t ↦ if ht : t.1 < n then g ⟨t.1, ht⟩ else 0
  have hΨ0 : Ψ (g', 0) = 0 := by
    ext j
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, univEdgeOp]
    rw [Finset.sum_fin_eq_sum_range,
      show Finset.range (N - 1) = Finset.range n ∪ Finset.Ico n (N - 1) by ext i; simp; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by simp at hi1 hi2; omega),
      Polynomial.coeff_add]
    have hs1 : (∑ i ∈ Finset.range n, if hi : i < N - 1 then polyOfVec (g' ⟨i, hi⟩) *
        (Polynomial.X - Polynomial.C (xPrev ⟨i, hi⟩)) ^ (α + 1) else 0).coeff j.1 =
        (∑ t : Fin n,
          polyOfVec (g t) * (Polynomial.X - Polynomial.C (x t)) ^ (α + 1)).coeff j.1 := by
      congr 2; rw [Finset.sum_fin_eq_sum_range]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hilt : i < n := Finset.mem_range.mp hi
      split_ifs with hi1
      · have hg' : g' ⟨i, hi1⟩ = g ⟨i, hilt⟩ := by dsimp [g']; split_ifs; rfl
        have hx'' : xPrev ⟨i, hi1⟩ = x ⟨i, hilt⟩ := by simpa [xPrev] using hext ⟨i, hilt⟩
        rw [hg', hx'']
      · omega
    have hs2 : (∑ i ∈ Finset.Ico n (N - 1), if hi : i < N - 1 then polyOfVec (g' ⟨i, hi⟩) *
        (Polynomial.X - Polynomial.C (xPrev ⟨i, hi⟩)) ^ (α + 1) else 0).coeff j.1 = 0 := by
      rw [coeff_finset_sum]; refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_Ico] at hi; split_ifs with hi2
      · have hg' : g' ⟨i, hi2⟩ = 0 := by
          dsimp [g']; split_ifs
          · omega
          · rfl
        simp [hg', polyOfVec]
      · simp
    rw [hs1, hs2, add_zero]; exact congrFun hg j
  have hg'0 : g' = 0 := (Prod.mk.inj (hΨ_inj (hΨ0.trans (map_zero Ψ).symm))).1
  ext t p; simpa [g', dite_eq_left_iff.mpr (fun h ↦ (h t.2).elim)] using
    congrFun (congrFun hg'0 (Fin.castLE hn_le_N1 t)) p

private lemma coeff_gridSum {a b : ℕ} (w : Fin (b + 1) → (Fin (a + 1) → ℝ))
    (q : Fin (b + 1)) (p : Fin (a + 1)) :
    (∑ q' : Fin (b + 1), ∑ p' : Fin (a + 1),
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) p'.1 + Finsupp.single 1 q'.1)
        (w q' p')).coeff (Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 q.1) = w q p := by
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single q]
  · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single p]
    · simp
    · intro p' _ hp'; rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ ?_]
      exact (hp' (Fin.ext (by simpa using Finsupp.ext_iff.mp h 0))).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro q' _ hq'; rw [MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun p' _ ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ ?_]
    exact (hq' (Fin.ext (by simpa using Finsupp.ext_iff.mp h 1))).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

private noncomputable def biDegreeSliceEquiv (a b : ℕ) :
    biDegreeSubmodule a b ≃ₗ[ℝ] (Fin (b + 1) → (Fin (a + 1) → ℝ)) where
  toFun P q p := P.1.coeff (Finsupp.single 0 p.1 + Finsupp.single 1 q.1)
  map_add' _ _ := by ext q p; simp
  map_smul' _ _ := by ext q p; simp
  invFun w := ⟨∑ q : Fin (b + 1), ∑ p : Fin (a + 1),
      MvPolynomial.monomial (Finsupp.single 0 p.1 + Finsupp.single 1 q.1) (w q p),
    (biDegreeSubmodule a b).sum_mem fun q _ ↦ (biDegreeSubmodule a b).sum_mem fun p _ ↦
      monomial_mem_biDegreeSubmodule (by simp [Nat.lt_succ_iff.mp p.2])
        (by simp [Nat.lt_succ_iff.mp q.2]) _⟩
  left_inv P := by
    ext1; ext m
    by_cases hm : m ∈ P.1.support
    · have h0 := coeff_gridSum
        (fun q p ↦ P.1.coeff (Finsupp.single 0 p.1 + Finsupp.single 1 q.1))
        ⟨m 1, Nat.lt_succ_of_le (P.2 m hm).2⟩ ⟨m 0, Nat.lt_succ_of_le (P.2 m hm).1⟩
      have hms : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1) = m := by
        ext i; fin_cases i <;> simp
      rw [hms] at h0; exact h0
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
      rw [ite_eq_right_iff]; intro h; subst h; exact MvPolynomial.notMem_support_iff.mp hm
  right_inv w := by ext q p; exact coeff_gridSum w q p

private lemma coeff_monomial_grid_mul_aeval_X0 (p q' q j : ℕ) (c : ℝ) (f : ℝ[X]) :
    (MvPolynomial.monomial (Finsupp.single 0 p + Finsupp.single 1 q') c *
      Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) f).coeff
        (Finsupp.single 0 j + Finsupp.single 1 q) =
      if q' = q then (Polynomial.monomial p c * f).coeff j else 0 := by
  have hmon : MvPolynomial.monomial (Finsupp.single 0 p + Finsupp.single 1 q') c =
      MvPolynomial.monomial (Finsupp.single 1 q') 1 *
        Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (Polynomial.monomial p c) := by
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, mul_one, add_comm]
  rw [hmon, mul_assoc, ← map_mul]; set g := Polynomial.monomial p c * f
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ hg₁ hg₂ => simp [map_add, mul_add, hg₁, hg₂]; split_ifs <;> ring
  | monomial m a =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, mul_one,
      add_comm (Finsupp.single 1 q'), MvPolynomial.coeff_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    by_cases hq : q' = q
    · subst hq; simp only [↓reduceIte]
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 (by simpa using Finsupp.ext_iff.mp h1 0)).elim
      · subst h2; exact (h1 rfl).elim
      · rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hq (by simpa using Finsupp.ext_iff.mp h 1)).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hq h).elim)]

private lemma horizEdgeMap_slice_comm {d₁ d₂ α β n : ℕ} (hα : α < d₁)
    (x : Fin n → ℝ) (d : Fin n → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1))
    (q : Fin (d₂ - β - 1 + 1)) :
    biDegreeSliceEquiv d₁ (d₂ - β - 1) (horizEdgeMap d₁ d₂ α β n x d) q =
      univEdgeOp d₁ α n x (fun t ↦ biDegreeSliceEquiv (d₁ - α - 1) (d₂ - β - 1) (d t) q) := by
  ext j
  change ((horizEdgeMap d₁ d₂ α β n x d).1).coeff (Finsupp.single 0 j.1 + Finsupp.single 1 q.1) =
    (∑ t : Fin n, polyOfVec (fun p ↦ (d t).1.coeff (Finsupp.single 0 p.1 + Finsupp.single 1 q.1)) *
      (Polynomial.X - Polynomial.C (x t)) ^ (α + 1)).coeff j.1
  rw [horizEdgeMap_apply hα, MvPolynomial.coeff_sum, coeff_finset_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hP : (d t).1 = ∑ q' : Fin (d₂ - β - 1 + 1), ∑ p : Fin (d₁ - α - 1 + 1),
      MvPolynomial.monomial (Finsupp.single 0 p.1 + Finsupp.single 1 q'.1)
        ((d t).1.coeff (Finsupp.single 0 p.1 + Finsupp.single 1 q'.1)) :=
    (congrArg Subtype.val
      ((biDegreeSliceEquiv (d₁ - α - 1) (d₂ - β - 1)).symm_apply_apply (d t))).symm
  have hxf : xFactor (x t) (α + 1) = Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
      ((Polynomial.X - Polynomial.C (x t)) ^ (α + 1)) := by simp [xFactor_def]
  conv_lhs => rw [hP]
  rw [hxf, Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single q]
  · simp only [Finset.sum_mul, MvPolynomial.coeff_sum, polyOfVec, coeff_finset_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_monomial_grid_mul_aeval_X0, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  · intro q' _ hq'; rw [Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [coeff_monomial_grid_mul_aeval_X0, ite_eq_right_iff.mpr (fun h ↦ (hq' (Fin.ext h)).elim)]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Surjectivity of `horizEdgeMap` when the number of vertices `n ≥ thresholdH d₁ α` (Lemma 3.1). -/
theorem horizEdgeMap_surjective {d₁ d₂ α β n : ℕ} (hα : α < d₁) {x : Fin n → ℝ}
    (hx : Function.Injective x) (hn : thresholdH d₁ α ≤ n) :
    Function.Surjective (horizEdgeMap d₁ d₂ α β n x) := by
  intro P
  choose g hg using fun q ↦ univEdgeOp_surjective hα hx hn (biDegreeSliceEquiv d₁ (d₂ - β - 1) P q)
  refine ⟨fun t ↦ (biDegreeSliceEquiv (d₁ - α - 1) (d₂ - β - 1)).symm (fun q ↦ g q t), ?_⟩
  apply (biDegreeSliceEquiv d₁ (d₂ - β - 1)).injective; ext q j
  rw [horizEdgeMap_slice_comm hα]
  have hq : (fun t ↦ biDegreeSliceEquiv (d₁ - α - 1) (d₂ - β - 1)
      ((biDegreeSliceEquiv (d₁ - α - 1) (d₂ - β - 1)).symm (fun q' ↦ g q' t)) q) = g q := by
    ext t p; exact congrFun (congrFun
      ((biDegreeSliceEquiv (d₁ - α - 1) (d₂ - β - 1)).apply_symm_apply _) q) p
  rw [hq, hg q]

/-- Kernel dimension of `horizEdgeMap` for all `n : ℕ` (Lemma 3.1). -/
theorem finrank_ker_horizEdgeMap_all {d₁ d₂ α β n : ℕ} (hα : α < d₁) (hβ : β < d₂)
    {x : Fin n → ℝ} (hx : Function.Injective x) :
    Module.finrank ℝ (LinearMap.ker (horizEdgeMap d₁ d₂ α β n x)) =
      (d₂ - β) * (n * (d₁ - α) - (d₁ + 1)) := by
  by_cases hn : thresholdH d₁ α ≤ n
  · have hrk := LinearMap.finrank_range_add_finrank_ker (horizEdgeMap d₁ d₂ α β n x)
    rw [LinearMap.range_eq_top.mpr (horizEdgeMap_surjective hα hx hn), finrank_top,
      finrank_biDegreeSubmodule, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, finrank_biDegreeSubmodule,
      show d₁ - α - 1 + 1 = d₁ - α by omega, show d₂ - β - 1 + 1 = d₂ - β by omega] at hrk
    have hbound := (mul_sub_ge_succ_iff_ge_thresholdH hα n).mpr hn
    rw [Nat.mul_sub]
    have : (d₂ - β) * (n * (d₁ - α)) = n * ((d₁ - α) * (d₂ - β)) := by ring
    have : (d₂ - β) * (d₁ + 1) = (d₁ + 1) * (d₂ - β) := by ring
    omega
  · push Not at hn; have hinj_u := univEdgeOp_injective hα hx hn
    have hker : LinearMap.ker (horizEdgeMap d₁ d₂ α β n x) = ⊥ := by
      rw [LinearMap.ker_eq_bot]; intro d₁' d₂' hd
      have h0 : horizEdgeMap d₁ d₂ α β n x (d₁' - d₂') = 0 := by rw [map_sub, hd, sub_self]
      have hsub0 : d₁' - d₂' = 0 := by
        funext t
        have hq : ∀ q, biDegreeSliceEquiv (d₁ - α - 1) (d₂ - β - 1) ((d₁' - d₂') t) q = 0 := by
          intro q; have h1 := congrArg (fun P ↦ biDegreeSliceEquiv d₁ (d₂ - β - 1) P q) h0
          rw [horizEdgeMap_slice_comm hα, map_zero] at h1
          exact congrFun (hinj_u (h1.trans (map_zero _).symm)) t
        apply (biDegreeSliceEquiv (d₁ - α - 1) (d₂ - β - 1)).injective
        ext q p; exact congrFun (hq q) p
      exact sub_eq_zero.mp hsub0
    have hlt : n * (d₁ - α) ≤ d₁ + 1 := by
      by_contra! hgt; exact (not_le.mpr hn) ((mul_sub_ge_succ_iff_ge_thresholdH hα n).mp hgt.le)
    rw [hker, finrank_bot, Nat.sub_eq_zero_of_le hlt, mul_zero]

/-- Non-truncating additive kernel dimension of `horizEdgeMap` when `n ≥ thresholdH d₁ α`
(Lemma 3.1). -/
theorem finrank_ker_horizEdgeMap {d₁ d₂ α β n : ℕ} (hα : α < d₁) (hβ : β < d₂)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hn : thresholdH d₁ α ≤ n) :
    Module.finrank ℝ (LinearMap.ker (horizEdgeMap d₁ d₂ α β n x)) + (d₂ - β) * (d₁ + 1) =
      (d₂ - β) * (n * (d₁ - α)) := by
  rw [finrank_ker_horizEdgeMap_all hα hβ hx, Nat.mul_sub]
  have hge := (mul_sub_ge_succ_iff_ge_thresholdH hα n).mpr hn
  exact Nat.sub_add_cancel (Nat.mul_le_mul_left (d₂ - β) hge)

private noncomputable def swapVars : Mv2 ≃ₐ[ℝ] Mv2 :=
  MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)

private lemma coeff_swapVars (P : Mv2) (m : Fin 2 →₀ ℕ) :
    (swapVars P).coeff m = P.coeff (Finsupp.single 0 (m 1) + Finsupp.single 1 (m 0)) := by
  induction P using MvPolynomial.induction_on' generalizing m with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial d c =>
    rw [swapVars, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_monomial,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) d = m ↔
        d = Finsupp.single 0 (m 1) + Finsupp.single 1 (m 0) :=
      ⟨fun h ↦ by subst h; ext i; fin_cases i <;> simp,
       fun h ↦ by subst h; ext i; fin_cases i <;> simp⟩
    by_cases h : d = Finsupp.single 0 (m 1) + Finsupp.single 1 (m 0)
    · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' (hiff.mpr h)).elim),
        ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim)]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (h (hiff.mp h')).elim),
        ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]

private noncomputable def biDegreeSwap (a b : ℕ) :
    biDegreeSubmodule a b ≃ₗ[ℝ] biDegreeSubmodule b a where
  toFun P := ⟨swapVars P.1, mem_biDegreeSubmodule_iff_coeff.mpr fun m hm ↦ by
    rw [coeff_swapVars]; refine (mem_biDegreeSubmodule_iff_coeff.mp P.2) _ ?_
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]; omega⟩
  map_add' _ _ := by ext1; simp [map_add]
  map_smul' _ _ := by ext1; simp [map_smul]
  invFun Q := ⟨swapVars Q.1, mem_biDegreeSubmodule_iff_coeff.mpr fun m hm ↦ by
    rw [coeff_swapVars]; refine (mem_biDegreeSubmodule_iff_coeff.mp Q.2) _ ?_
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]; omega⟩
  left_inv _ := by
    ext1; simp [swapVars, MvPolynomial.rename_rename,
      show (Equiv.swap (0 : Fin 2) 1 ∘ Equiv.swap 0 1) = id from
        funext fun i ↦ Equiv.swap_apply_self _ _ _]
  right_inv _ := by
    ext1; simp [swapVars, MvPolynomial.rename_rename,
      show (Equiv.swap (0 : Fin 2) 1 ∘ Equiv.swap 0 1) = id from
        funext fun i ↦ Equiv.swap_apply_self _ _ _]

private lemma vertEdgeMap_swap_comm {d₁ d₂ α β n : ℕ} (hβ : β < d₂) (y : Fin n → ℝ)
    (d : Fin n → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) :
    biDegreeSwap (d₁ - α - 1) d₂ (vertEdgeMap d₁ d₂ α β n y d) =
      horizEdgeMap d₂ d₁ β α n y (fun t ↦ biDegreeSwap (d₁ - α - 1) (d₂ - β - 1) (d t)) := by
  ext1
  have hswap_y : ∀ y₀, swapVars (yFactor y₀ (β + 1)) = xFactor y₀ (β + 1) := fun y₀ ↦ by
    simp [swapVars, yFactor_def, xFactor_def]
  simp only [biDegreeSwap, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    vertEdgeMap_apply hβ, horizEdgeMap_apply hβ, map_sum, map_mul, hswap_y]

/-- Surjectivity of `vertEdgeMap` when the number of vertices `n ≥ thresholdV d₂ β` (Lemma 3.1). -/
theorem vertEdgeMap_surjective {d₁ d₂ α β n : ℕ} (hβ : β < d₂) {y : Fin n → ℝ}
    (hy : Function.Injective y) (hn : thresholdV d₂ β ≤ n) :
    Function.Surjective (vertEdgeMap d₁ d₂ α β n y) := by
  intro Q
  obtain ⟨d', hd'⟩ := horizEdgeMap_surjective hβ hy hn (biDegreeSwap (d₁ - α - 1) d₂ Q)
  refine ⟨fun t ↦ (biDegreeSwap (d₁ - α - 1) (d₂ - β - 1)).symm (d' t), ?_⟩
  apply (biDegreeSwap (d₁ - α - 1) d₂).injective; rw [vertEdgeMap_swap_comm hβ]
  have h1 : (fun t ↦ biDegreeSwap (d₁ - α - 1) (d₂ - β - 1)
      ((biDegreeSwap (d₁ - α - 1) (d₂ - β - 1)).symm (d' t))) = d' :=
    funext fun t ↦ (biDegreeSwap (d₁ - α - 1) (d₂ - β - 1)).apply_symm_apply _
  rw [h1, hd']

/-- Kernel dimension of `vertEdgeMap` for all `n : ℕ` (Lemma 3.1). -/
theorem finrank_ker_vertEdgeMap_all {d₁ d₂ α β n : ℕ} (hα : α < d₁) (hβ : β < d₂)
    {y : Fin n → ℝ} (hy : Function.Injective y) :
    Module.finrank ℝ (LinearMap.ker (vertEdgeMap d₁ d₂ α β n y)) =
      (d₁ - α) * (n * (d₂ - β) - (d₂ + 1)) := by
  let eDom : (Fin n → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) ≃ₗ[ℝ]
      (Fin n → biDegreeSubmodule (d₂ - β - 1) (d₁ - α - 1)) :=
    LinearEquiv.piCongrRight fun _ ↦ biDegreeSwap (d₁ - α - 1) (d₂ - β - 1)
  have hker : LinearMap.ker (vertEdgeMap d₁ d₂ α β n y) =
      (LinearMap.ker (horizEdgeMap d₂ d₁ β α n y)).comap eDom.toLinearMap := by
    ext d; simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearEquiv.coe_coe, eDom]
    refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
    · have h1 := congrArg (biDegreeSwap (d₁ - α - 1) d₂) hd
      rwa [vertEdgeMap_swap_comm hβ, map_zero] at h1
    · apply (biDegreeSwap (d₁ - α - 1) d₂).injective; rwa [vertEdgeMap_swap_comm hβ, map_zero]
  rw [hker, (Submodule.equivMapOfInjective eDom.toLinearMap eDom.injective _).finrank_eq,
    Submodule.map_comap_eq_of_surjective eDom.surjective, finrank_ker_horizEdgeMap_all hβ hα hy]

/-- Non-truncating additive kernel dimension of `vertEdgeMap` when `n ≥ thresholdV d₂ β`
(Lemma 3.1). -/
theorem finrank_ker_vertEdgeMap {d₁ d₂ α β n : ℕ} (hα : α < d₁) (hβ : β < d₂)
    {y : Fin n → ℝ} (hy : Function.Injective y) (hn : thresholdV d₂ β ≤ n) :
    Module.finrank ℝ (LinearMap.ker (vertEdgeMap d₁ d₂ α β n y)) + (d₁ - α) * (d₂ + 1) =
      (d₁ - α) * (n * (d₂ - β)) := by
  rw [finrank_ker_vertEdgeMap_all hα hβ hy, Nat.mul_sub]
  have hge := (mul_sub_ge_succ_iff_ge_thresholdV hβ n).mpr hn
  exact Nat.sub_add_cancel (Nat.mul_le_mul_left (d₁ - α) hge)

/-- Counterexample witnessing the literal off-by-one error in Lemma 3.1 (`\label{lemma:dim}`,
`README.md#formalization-notes` item #1): for `(d₁, d₂, α, β) = (3, 2, 1, 0)` and `k = 2` (so
`n = k + 1 = 3` distinct
knots `x₀ = 0, x₁ = 1, x₂ = 2`), the actual kernel dimension of `horizEdgeMap` is `4`, whereas
evaluating the paper's literal expressions `(d₂ - β)(k(d₁ - α) - d₁ - 1)_+` at `k = 2` or
`(d₂ - β)(l(d₁ - α) - d₁ - 1)_+` at `l = 1` gives `0 ≠ 4`. -/
theorem lemma_dim_literal_formula_counterexample :
    Module.finrank ℝ (LinearMap.ker (horizEdgeMap 3 2 1 0 3 (fun i : Fin 3 ↦ (i.1 : ℝ)))) = 4 ∧
      (2 - 0) * (2 * (3 - 1) - 3 - 1) ≠ 4 ∧
      (2 - 0) * (1 * (3 - 1) - 3 - 1) ≠ 4 := by
  have hx : Function.Injective (fun i : Fin 3 ↦ (i.1 : ℝ)) := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  refine ⟨?_, by decide, by decide⟩
  rw [finrank_ker_horizEdgeMap_all (by omega : 1 < 3) (by omega : 0 < 2) hx]

end Papers.arxiv_1210_5312
