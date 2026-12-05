module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Branko Ćurgus, Aad Dijksma, "A proof of the
   main theorem on Bezoutians", arXiv:1208.2385, https://arxiv.org/abs/1208.2385. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Papers.arxiv_1208_2385.NullityAndMainTheorem

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Generalized Bezoutians, Homogenization, and Non-Vacuity Witnesses

This module formalizes Section 5 (Final remarks) of Branko Ćurgus and Aad Dijksma,
*A proof of the main theorem on Bezoutians* (`arXiv:1208.2385`), together with concrete complex
non-vacuity witnesses:

* **Block-padding structure of `B_n`**: for `m = max (deg f) (deg g) ≤ n`,
  `B_n = [[B_m, 0], [0, 0]]` (`bezoutianMatrix_eq_pad_zero`), yielding
  `dim ker B_n = (n - m) + dim ker B_m` (`matrixNullity_bezoutian_shift`) and
  `dim ker R_{2n} = (n - m) + dim ker R_{2m}` (`matrixNullity_resultant_shift`).
* **Equation (12)**:
  `dim ker B_n = dim ker R_{2n} = n - m + deg gcd(f, g)` (`generalized_main_theorem_bezoutian`).
* **Homogenization and zeros at infinity**: using the canonical homogenization
  `Polynomial.homogenize` (`f̄(y, z) = ∑_{j=0}^n f_j y^{n-j} z^j`, with `X 0 = z` and `X 1 = y`),
  we prove that `d = (gcd f g).homogenize (n - m + deg gcd(f, g))` is a greatest common divisor of
  `f̄` and `ḡ` in `MvPolynomial (Fin 2) K` (`homogenize_gcd_isGreatestCommonDivisor`), that any
  greatest common divisor (including `GCDMonoid.gcd f̄ ḡ`) has total degree
  `n - m + deg gcd(f, g)` (`totalDegree_eq_of_isGreatestCommonDivisor_homogenize`,
  `generalized_main_theorem_homogenization`), that `y = 0` is a common zero of exact multiplicity
  `n - m` (`zero_at_infinity_multiplicity`), and over `ℂ` that `dim ker B_n` counts all common
  zeros including the zero at infinity (`generalized_main_theorem_bezoutian_complex`).
* **Concrete non-vacuity witnesses over `ℂ`**: non-trivial complex pairs verifying every
  hypothesis of the main and generalized theorems.
-/

public section

namespace Papers.arxiv_1208_2385

open Polynomial
open scoped Matrix

/-! ### Section 5: Generalized Bezoutian $B_n$ and Resultant $R_{2n}$ -/

section GeneralizedNullity

/-- Equivalence `Fin m ⊕ Fin (n - m) ≃ Fin n` splitting indices `0, ..., m - 1` and
`m, ..., n - 1` when `m ≤ n`. -/
def finPadEquiv {m n : ℕ} (hmn : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))

@[simp]
private lemma finPadEquiv_inl_val {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    ((finPadEquiv hmn (Sum.inl i) : Fin n) : ℕ) = (i : ℕ) := by
  simp [finPadEquiv]

@[simp]
private lemma finPadEquiv_inr_val {m n : ℕ} (hmn : m ≤ n) (i : Fin (n - m)) :
    ((finPadEquiv hmn (Sum.inr i) : Fin n) : ℕ) = m + (i : ℕ) := by
  simp [finPadEquiv]

/-- **Section 5 block-padding identity** (line 396): whenever `deg f ≤ m`, `deg g ≤ m`, and
`m ≤ n`, the `n × n` Bezoutian matrix `B_n` is `[[B_m, 0], [0, 0]]` in block form. -/
theorem bezoutianMatrix_eq_pad_zero {R : Type*} [CommRing R] {m n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ m) (hmn : m ≤ n) :
    Matrix.reindex (finPadEquiv hmn).symm (finPadEquiv hmn).symm (bezoutianMatrix n f g) =
      Matrix.fromBlocks (bezoutianMatrix m f g) 0 0 0 := by
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp [bezoutianMatrix_apply]
    | inr j =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, bezoutianMatrix_apply,
        finPadEquiv_inl_val, finPadEquiv_inr_val]
      exact bezoutianCoeff_eq_zero_of_natDegree_le
        (hf.trans (le_trans (Nat.le_add_right m j) (le_max_right _ _)))
        (hg.trans (le_trans (Nat.le_add_right m j) (le_max_right _ _)))
  | inr i =>
    cases y with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, bezoutianMatrix_apply,
        finPadEquiv_inl_val, finPadEquiv_inr_val]
      exact bezoutianCoeff_eq_zero_of_natDegree_le
        (hf.trans (le_trans (Nat.le_add_right m i) (le_max_left _ _)))
        (hg.trans (le_trans (Nat.le_add_right m i) (le_max_left _ _)))
    | inr j =>
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, bezoutianMatrix_apply,
        finPadEquiv_inr_val]
      exact bezoutianCoeff_eq_zero_of_natDegree_le
        (hf.trans (le_trans (Nat.le_add_right m i) (le_max_left _ _)))
        (hg.trans (le_trans (Nat.le_add_right m i) (le_max_left _ _)))

/-- **Section 5 Bezoutian nullity shift** (line 392): for `deg f ≤ m`, `deg g ≤ m`, and `m ≤ n`,
`dim ker B_n = (n - m) + dim ker B_m`. -/
theorem matrixNullity_bezoutian_shift {K : Type*} [Field K] {m n : ℕ} {f g : K[X]}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ m) (hmn : m ≤ n) :
    matrixNullity (bezoutianMatrix n f g) =
      (n - m) + matrixNullity (bezoutianMatrix m f g) := by
  rw [← matrixNullity_reindex (finPadEquiv hmn).symm (finPadEquiv hmn).symm (bezoutianMatrix n f g),
    bezoutianMatrix_eq_pad_zero hf hg hmn, matrixNullity_fromBlocks_diag, matrixNullity_zero,
    Fintype.card_fin, add_comm]

/-- **Section 5 resultant nullity shift** (line 394): for `f ≠ 0 ∨ g ≠ 0`,
`m = max (deg f) (deg g)`, and `m ≤ n`, `dim ker R_{2n} = (n - m) + dim ker R_{2m}`. -/
theorem matrixNullity_resultant_shift {K : Type*} [Field K] {m n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hm : m = max f.natDegree g.natDegree) (hmn : m ≤ n) :
    matrixNullity (resultantMatrix n f g) =
      (n - m) + matrixNullity (resultantMatrix m f g) := by
  classical
  have hf_n : f.natDegree ≤ n := (hm ▸ le_max_left _ _).trans hmn
  have hg_n : g.natDegree ≤ n := (hm ▸ le_max_right _ _).trans hmn
  rw [matrixNullity_resultant_eq_finrank_ker_multiplicationOp hf_n hg_n,
    finrank_ker_multiplicationOp_general hne hf_n hg_n,
    matrixNullity_resultant_eq_natDegree_gcd hne hm, ← hm]

/-- **Equation (12)**: for `f ≠ 0 ∨ g ≠ 0` over a field `K`,
`m = max (deg f) (deg g)`, and `n ≥ m`,
`dim ker B_n = dim ker R_{2n} = n - m + deg gcd(f, g)`. -/
theorem generalized_main_theorem_bezoutian {K : Type*} [Field K] [DecidableEq K]
    {m n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hm : m = max f.natDegree g.natDegree) (hmn : m ≤ n) :
    matrixNullity (bezoutianMatrix n f g) =
      n - m + (EuclideanDomain.gcd f g).natDegree ∧
      matrixNullity (resultantMatrix n f g) =
        n - m + (EuclideanDomain.gcd f g).natDegree := by
  have hf_m : f.natDegree ≤ m := hm ▸ le_max_left _ _
  have hg_m : g.natDegree ≤ m := hm ▸ le_max_right _ _
  constructor
  · rw [matrixNullity_bezoutian_shift hf_m hg_m hmn,
      matrixNullity_bezoutian_eq_natDegree_gcd hne hm]
  · rw [matrixNullity_resultant_shift hne hm hmn,
      matrixNullity_resultant_eq_natDegree_gcd hne hm]

end GeneralizedNullity

/-! ### Homogenizations $\bar{f}, \bar{g}$ and Zeros at Infinity -/

section Homogenization

variable {K : Type*} [Field K]

/-- Predicate asserting that `d` is a greatest common divisor of `a` and `b` in a commutative
monoid: `d ∣ a`, `d ∣ b`, and every common divisor of `a` and `b` divides `d`. -/
def IsGreatestCommonDivisor {M : Type*} [CommMonoid M] (a b d : M) : Prop :=
  d ∣ a ∧ d ∣ b ∧ ∀ u, u ∣ a → u ∣ b → u ∣ d

/-- Definitional unfolding of `IsGreatestCommonDivisor`. -/
theorem isGreatestCommonDivisor_def {M : Type*} [CommMonoid M] (a b d : M) :
    IsGreatestCommonDivisor a b d ↔ d ∣ a ∧ d ∣ b ∧ ∀ u, u ∣ a → u ∣ b → u ∣ d := by rfl

private lemma homogenize_add_eq_X_one_pow_mul (p : K[X]) {a b : ℕ} (hp : p.natDegree ≤ b) :
    p.homogenize (a + b) = (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ a *
      p.homogenize b := by
  have h1 : (1 : K[X]).natDegree ≤ a := by simp
  have hmul := Polynomial.homogenize_mul (1 : K[X]) p h1 hp
  simpa [Polynomial.homogenize_one] using hmul

private lemma eval_homogenize_one_zero (p : K[X]) (d : ℕ) :
    MvPolynomial.eval (![(1 : K), 0]) (p.homogenize d) = p.coeff d := by
  rw [MvPolynomial.eval_eq']
  have hsupp : ∀ m ∈ (p.homogenize d).support,
      (p.homogenize d).coeff m * ∏ i : Fin 2, (![(1 : K), 0] i) ^ (m i) =
        if m = Finsupp.single 0 d then p.coeff d else 0 := by
    intro m hm
    have hdeg : m 0 + m 1 = d := by
      have hne : (p.homogenize d).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      rw [Polynomial.coeff_homogenize] at hne
      by_contra h
      simp [h] at hne
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow,
      one_mul]
    by_cases hm1 : m 1 = 0
    · have hm0 : m 0 = d := by omega
      have hmeq : m = Finsupp.single 0 d := by
        ext i; fin_cases i
        · simp [hm0]
        · simp [hm1]
      rw [hmeq, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), pow_zero, mul_one,
        Polynomial.coeff_homogenize]
      simp
    · have hne : m ≠ Finsupp.single 0 d := by
        intro heq
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
        exact hm1 (by simpa using this)
      rw [zero_pow hm1, mul_zero]
      simp [hne]
  rw [Finset.sum_congr rfl hsupp]
  by_cases hmem : Finsupp.single (0 : Fin 2) d ∈ (p.homogenize d).support
  · rw [Finset.sum_ite_eq' _ (Finsupp.single 0 d)]
    simp [hmem]
  · rw [Finset.sum_ite_eq' _ (Finsupp.single 0 d)]
    simp only [hmem, ↓reduceIte]
    have h0 : (p.homogenize d).coeff (Finsupp.single 0 d) = 0 :=
      MvPolynomial.notMem_support_iff.mp hmem
    rw [Polynomial.coeff_homogenize] at h0
    simpa using h0.symm

private lemma not_X_one_dvd_homogenize_natDegree {p : K[X]} (hp : p ≠ 0) :
    ¬ ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ∣ p.homogenize p.natDegree) := by
  rintro ⟨q, hq⟩
  have hev := congrArg (MvPolynomial.eval (![(1 : K), 0])) hq
  rw [eval_homogenize_one_zero, map_mul, MvPolynomial.eval_X] at hev
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul] at hev
  exact leadingCoeff_ne_zero.mpr hp hev

/-- **Zero-at-infinity multiplicity** (Section 5, line 407): for `f ≠ 0 ∨ g ≠ 0` and
`m = max (deg f) (deg g) ≤ n`, `y = MvPolynomial.X 1` divides both homogenizations
`f̄ = f.homogenize n` and `ḡ = g.homogenize n` to exact multiplicity `n - m`. -/
theorem zero_at_infinity_multiplicity {m n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hm : m = max f.natDegree g.natDegree) (hmn : m ≤ n) :
    ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (n - m) ∣ f.homogenize n ∧
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (n - m) ∣ g.homogenize n) ∧
      ¬ ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (n - m + 1) ∣ f.homogenize n ∧
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (n - m + 1) ∣ g.homogenize n) := by
  have hf_m : f.natDegree ≤ m := hm ▸ le_max_left _ _
  have hg_m : g.natDegree ≤ m := hm ▸ le_max_right _ _
  have hadd : (n - m) + m = n := Nat.sub_add_cancel hmn
  have hdiv_f : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (n - m) ∣
      f.homogenize n := by
    refine ⟨f.homogenize m, ?_⟩
    conv_lhs => rw [← hadd]
    exact homogenize_add_eq_X_one_pow_mul f hf_m
  have hdiv_g : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (n - m) ∣
      g.homogenize n := by
    refine ⟨g.homogenize m, ?_⟩
    conv_lhs => rw [← hadd]
    exact homogenize_add_eq_X_one_pow_mul g hg_m
  refine ⟨⟨hdiv_f, hdiv_g⟩, ?_⟩
  rintro ⟨⟨qf, hqf⟩, ⟨qg, hqg⟩⟩
  have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (n - m) ≠ 0 :=
    pow_ne_zero _ (MvPolynomial.X_ne_zero 1)
  have h_either : (f ≠ 0 ∧ f.natDegree = m) ∨ (g ≠ 0 ∧ g.natDegree = m) := by
    rcases max_choice f.natDegree g.natDegree with hmax | hmax
    · by_cases hf0 : f = 0
      · have hm0 : m = 0 := by rw [hm, hmax, hf0, natDegree_zero]
        have hg0 : g ≠ 0 := hne.resolve_left (not_not.mpr hf0)
        exact Or.inr ⟨hg0, by omega⟩
      · exact Or.inl ⟨hf0, by omega⟩
    · by_cases hg0 : g = 0
      · have hm0 : m = 0 := by rw [hm, hmax, hg0, natDegree_zero]
        have hf0 : f ≠ 0 := hne.resolve_right (not_not.mpr hg0)
        exact Or.inl ⟨hf0, by omega⟩
      · exact Or.inr ⟨hg0, by omega⟩
  rcases h_either with ⟨hf0, hfm⟩ | ⟨hg0, hgm⟩
  · have heq : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (n - m) *
        f.homogenize m =
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (n - m) *
        (MvPolynomial.X 1 * qf) := by
      rw [← homogenize_add_eq_X_one_pow_mul f hf_m, hadd, hqf, pow_succ, mul_assoc]
    have hcancel := mul_left_cancel₀ hX1 heq
    rw [← hfm] at hcancel
    exact not_X_one_dvd_homogenize_natDegree hf0 ⟨qf, hcancel⟩
  · have heq : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (n - m) *
        g.homogenize m =
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (n - m) *
        (MvPolynomial.X 1 * qg) := by
      rw [← homogenize_add_eq_X_one_pow_mul g hg_m, hadd, hqg, pow_succ, mul_assoc]
    have hcancel := mul_left_cancel₀ hX1 heq
    rw [← hgm] at hcancel
    exact not_X_one_dvd_homogenize_natDegree hg0 ⟨qg, hcancel⟩

/-- **Exact GCD of degree-`n` homogenizations**: for `f ≠ 0 ∨ g ≠ 0` and
`m = max (deg f) (deg g) ≤ n`, the polynomial
`d = (gcd f g).homogenize (n - m + deg gcd(f, g))` is a greatest common divisor of
`f.homogenize n` and `g.homogenize n` in `MvPolynomial (Fin 2) K`. -/
theorem homogenize_gcd_isGreatestCommonDivisor [DecidableEq K] {m n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hm : m = max f.natDegree g.natDegree) (hmn : m ≤ n) :
    IsGreatestCommonDivisor (f.homogenize n) (g.homogenize n)
      ((EuclideanDomain.gcd f g).homogenize (n - m + (EuclideanDomain.gcd f g).natDegree)) := by
  set h := EuclideanDomain.gcd f g
  set k := h.natDegree
  set fhat := f / h
  set ghat := g / h
  have hf_m : f.natDegree ≤ m := hm ▸ le_max_left _ _
  have hg_m : g.natDegree ≤ m := hm ▸ le_max_right _ _
  have hf_n : f.natDegree ≤ n := hf_m.trans hmn
  have hg_n : g.natDegree ≤ n := hg_m.trans hmn
  have hh0 : h ≠ 0 := by
    intro hh
    rcases hne with hf0 | hg0
    · exact hf0 (zero_dvd_iff.mp (hh ▸ EuclideanDomain.gcd_dvd_left f g))
    · exact hg0 (zero_dvd_iff.mp (hh ▸ EuclideanDomain.gcd_dvd_right f g))
  have hf_eq : f = fhat * h := by
    rw [mul_comm]
    exact (EuclideanDomain.mul_div_cancel' hh0 (EuclideanDomain.gcd_dvd_left f g)).symm
  have hg_eq : g = ghat * h := by
    rw [mul_comm]
    exact (EuclideanDomain.mul_div_cancel' hh0 (EuclideanDomain.gcd_dvd_right f g)).symm
  have hk_le_m : k ≤ m := by
    rcases hne with hf0 | hg0
    · exact (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left f g) hf0).trans hf_m
    · exact (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right f g) hg0).trans hg_m
  have hfhat_le : fhat.natDegree ≤ m - k := by
    by_cases h0 : fhat = 0
    · simp [h0]
    · have : fhat.natDegree + k = f.natDegree := by rw [hf_eq, natDegree_mul h0 hh0]
      omega
  have hghat_le : ghat.natDegree ≤ m - k := by
    by_cases h0 : ghat = 0
    · simp [h0]
    · have : ghat.natDegree + k = g.natDegree := by rw [hg_eq, natDegree_mul h0 hh0]
      omega
  have hsum_deg : (m - k) + (n - m + k) = n := by omega
  have hdvd_f : h.homogenize (n - m + k) ∣ f.homogenize n := by
    refine ⟨fhat.homogenize (m - k), ?_⟩
    rw [mul_comm, ← Polynomial.homogenize_mul fhat h hfhat_le (by omega : h.natDegree ≤ n - m + k),
      ← hf_eq, hsum_deg]
  have hdvd_g : h.homogenize (n - m + k) ∣ g.homogenize n := by
    refine ⟨ghat.homogenize (m - k), ?_⟩
    rw [mul_comm, ← Polynomial.homogenize_mul ghat h hghat_le (by omega : h.natDegree ≤ n - m + k),
      ← hg_eq, hsum_deg]
  refine ⟨hdvd_f, hdvd_g, ?_⟩
  intro u huf hug
  -- Step 1: `u` is homogeneous of degree `r = u.totalDegree`
  set r := u.totalDegree
  have hu_hom : u.IsHomogeneous r := by
    rcases hne with hf0 | hg0
    · obtain ⟨v, hv⟩ := huf
      have hfn0 : f.homogenize n ≠ 0 := mt (Polynomial.homogenize_eq_zero_iff hf_n).mp hf0
      have hv0 : v ≠ 0 := fun hv0 ↦ hfn0 (by rw [hv, hv0, mul_zero])
      exact MvPolynomial.IsHomogeneous.of_mul_left (hv ▸ Polynomial.isHomogeneous_homogenize f) hv0
    · obtain ⟨v, hv⟩ := hug
      have hgn0 : g.homogenize n ≠ 0 := mt (Polynomial.homogenize_eq_zero_iff hg_n).mp hg0
      have hv0 : v ≠ 0 := fun hv0 ↦ hgn0 (by rw [hv, hv0, mul_zero])
      exact MvPolynomial.IsHomogeneous.of_mul_left (hv ▸ Polynomial.isHomogeneous_homogenize g) hv0
  -- Step 2: Dehomogenize `u` to `u₀ ∈ K[X]`
  set u₀ : K[X] := MvPolynomial.aeval (![Polynomial.X, (1 : K[X])]) u
  have hu_eq : u₀.homogenize r = u :=
    Polynomial.homogenize_eq_of_isHomogeneous hu_hom rfl
  have hu₀_deg : u₀.natDegree ≤ r := by
    refine MvPolynomial.IsHomogeneous.natDegree_aeval_le hu_hom fun i ↦ ?_
    fin_cases i <;> simp
  have hu₀_dvd_f : u₀ ∣ f := by
    obtain ⟨v, hv⟩ := huf
    refine ⟨MvPolynomial.aeval (![Polynomial.X, (1 : K[X])]) v, ?_⟩
    have hmap := congrArg (MvPolynomial.aeval (![Polynomial.X, (1 : K[X])])) hv
    rw [Polynomial.aeval_homogenize_X_one f hf_n, map_mul] at hmap
    exact hmap
  have hu₀_dvd_g : u₀ ∣ g := by
    obtain ⟨v, hv⟩ := hug
    refine ⟨MvPolynomial.aeval (![Polynomial.X, (1 : K[X])]) v, ?_⟩
    have hmap := congrArg (MvPolynomial.aeval (![Polynomial.X, (1 : K[X])])) hv
    rw [Polynomial.aeval_homogenize_X_one g hg_n, map_mul] at hmap
    exact hmap
  have hu₀_dvd_h : u₀ ∣ h := EuclideanDomain.dvd_gcd hu₀_dvd_f hu₀_dvd_g
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hu0 : u = 0 := by rw [← hu_eq, h0, Polynomial.homogenize_zero]
    rcases hne with hf0 | hg0
    · exact (mt (Polynomial.homogenize_eq_zero_iff hf_n).mp hf0)
        (zero_dvd_iff.mp (hu0 ▸ huf))
    · exact (mt (Polynomial.homogenize_eq_zero_iff hg_n).mp hg0)
        (zero_dvd_iff.mp (hu0 ▸ hug))
  -- Step 3: Bound the excess power of `y` in `u`: `r - u₀.natDegree ≤ n - m`
  have hexcess : r - u₀.natDegree ≤ n - m := by
    by_contra hgt
    have hle : n - m + 1 ≤ r - u₀.natDegree := by omega
    have hX_dvd_u : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (n - m + 1) ∣ u := by
      have hu_fac : u = (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (r - u₀.natDegree) *
          u₀.homogenize u₀.natDegree := by
        rw [← hu_eq, ← homogenize_add_eq_X_one_pow_mul u₀ le_rfl, Nat.sub_add_cancel hu₀_deg]
      rw [hu_fac]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hle) _
    exact (zero_at_infinity_multiplicity hne hm hmn).2
      ⟨hX_dvd_u.trans huf, hX_dvd_u.trans hug⟩
  -- Step 4: Write `h = q * u₀` and homogenize to obtain `u ∣ h.homogenize (n - m + k)`
  obtain ⟨q, hq⟩ := hu₀_dvd_h
  have hq_ne : q ≠ 0 := fun hq0 ↦ hh0 (by rw [hq, hq0, mul_zero])
  have hq_deg : q.natDegree + u₀.natDegree = k := by
    rw [show k = h.natDegree from rfl, hq, natDegree_mul hu₀_ne hq_ne, add_comm]
  set s := n - m + k - r
  have hs_ge : q.natDegree ≤ s := by omega
  have hs_add : r + s = n - m + k := by omega
  refine ⟨q.homogenize s, ?_⟩
  rw [← hu_eq, ← Polynomial.homogenize_mul u₀ q hu₀_deg hs_ge, ← hq, hs_add]

/-- Any greatest common divisor `d` of `f.homogenize n` and `g.homogenize n` in
`MvPolynomial (Fin 2) K` has total degree `n - m + deg gcd(f, g)`. -/
theorem totalDegree_eq_of_isGreatestCommonDivisor_homogenize [DecidableEq K]
    {m n : ℕ} {f g : K[X]} {d : MvPolynomial (Fin 2) K}
    (hne : f ≠ 0 ∨ g ≠ 0) (hm : m = max f.natDegree g.natDegree) (hmn : m ≤ n)
    (hd : IsGreatestCommonDivisor (f.homogenize n) (g.homogenize n) d) :
    d.totalDegree = n - m + (EuclideanDomain.gcd f g).natDegree := by
  set h := EuclideanDomain.gcd f g
  set k := h.natDegree
  set d₀ := h.homogenize (n - m + k)
  have hd₀ := homogenize_gcd_isGreatestCommonDivisor hne hm hmn
  have hdvd1 : d ∣ d₀ := hd₀.2.2 d hd.1 hd.2.1
  have hdvd2 : d₀ ∣ d := hd.2.2 d₀ hd₀.1 hd₀.2.1
  have hh0 : h ≠ 0 := by
    intro hh
    rcases hne with hf0 | hg0
    · exact hf0 (zero_dvd_iff.mp (hh ▸ EuclideanDomain.gcd_dvd_left f g))
    · exact hg0 (zero_dvd_iff.mp (hh ▸ EuclideanDomain.gcd_dvd_right f g))
  have hd₀_ne : d₀ ≠ 0 :=
    mt (Polynomial.homogenize_eq_zero_iff (by omega : h.natDegree ≤ n - m + k)).mp hh0
  have hd_ne : d ≠ 0 := fun h0 ↦ hd₀_ne (zero_dvd_iff.mp (h0 ▸ hdvd1))
  have hd₀_deg : d₀.totalDegree = n - m + k :=
    (Polynomial.isHomogeneous_homogenize h).totalDegree hd₀_ne
  obtain ⟨c₁, hc₁⟩ := hdvd1
  obtain ⟨c₂, hc₂⟩ := hdvd2
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hd₀_ne (by rw [hc₁, h0, mul_zero])
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ hd_ne (by rw [hc₂, h0, mul_zero])
  have h1 : d₀.totalDegree = d.totalDegree + c₁.totalDegree := by
    rw [hc₁, MvPolynomial.totalDegree_mul_of_isDomain hd_ne hc₁_ne]
  have h2 : d.totalDegree = d₀.totalDegree + c₂.totalDegree := by
    rw [hc₂, MvPolynomial.totalDegree_mul_of_isDomain hd₀_ne hc₂_ne]
  omega

/-- **Section 5 homogenization formula** (line 401): for any greatest common divisor `d` of
`f̄ = f.homogenize n` and `ḡ = g.homogenize n` in `MvPolynomial (Fin 2) K`,
`dim ker B_n = dim ker R_{2n} = totalDegree d`. -/
theorem generalized_main_theorem_homogenization
    {m n : ℕ} {f g : K[X]} {d : MvPolynomial (Fin 2) K}
    (hne : f ≠ 0 ∨ g ≠ 0) (hm : m = max f.natDegree g.natDegree) (hmn : m ≤ n)
    (hd : IsGreatestCommonDivisor (f.homogenize n) (g.homogenize n) d) :
    matrixNullity (bezoutianMatrix n f g) = d.totalDegree ∧
      matrixNullity (resultantMatrix n f g) = d.totalDegree := by
  classical
  rw [totalDegree_eq_of_isGreatestCommonDivisor_homogenize hne hm hmn hd]
  exact generalized_main_theorem_bezoutian hne hm hmn

/-- **Section 5 homogenization formula via UFD `gcd`**: using the canonical `GCDMonoid` structure
on the UFD `MvPolynomial (Fin 2) K` (`UniqueFactorizationMonoid.toGCDMonoid`),
`dim ker B_n = dim ker R_{2n} = totalDegree (gcd f̄ ḡ)`. -/
theorem generalized_main_theorem_homogenization_gcd
    {m n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hm : m = max f.natDegree g.natDegree) (hmn : m ≤ n) :
    let _ : GCDMonoid (MvPolynomial (Fin 2) K) :=
      UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 2) K)
    matrixNullity (bezoutianMatrix n f g) = (gcd (f.homogenize n) (g.homogenize n)).totalDegree ∧
      matrixNullity (resultantMatrix n f g) =
        (gcd (f.homogenize n) (g.homogenize n)).totalDegree := by
  let _ : GCDMonoid (MvPolynomial (Fin 2) K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 2) K)
  exact generalized_main_theorem_homogenization hne hm hmn
    ⟨gcd_dvd_left _ _, gcd_dvd_right _ _, fun _ hu1 hu2 ↦ dvd_gcd hu1 hu2⟩

/-- **Generalized Main Theorem over `ℂ` (Abstract & Section 5)**: for nonzero `f, g : ℂ[X]` and
`m = max (deg f) (deg g) ≤ n`, `dim ker B_n = dim ker R_{2n}` equals the number of common finite
complex zeros plus the multiplicity `n - m` of the zero at infinity. -/
theorem generalized_main_theorem_bezoutian_complex {m n : ℕ} {f g : ℂ[X]}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hm : m = max f.natDegree g.natDegree) (hmn : m ≤ n) :
    matrixNullity (bezoutianMatrix n f g) = (n - m) + (f.roots ∩ g.roots).card ∧
      matrixNullity (resultantMatrix n f g) = (n - m) + (f.roots ∩ g.roots).card := by
  classical
  have hgen := generalized_main_theorem_bezoutian (Or.inl hf0) hm hmn
  rw [natDegree_gcd_eq_card_roots_inter hf0 hg0] at hgen
  exact hgen

end Homogenization

/-! ### Concrete Non-Vacuity Witnesses over `ℂ` -/

section NonVacuityWitnesses

/-- Non-vacuity witness over `ℂ` for `f(z) = (z - 1)(z - 2)` and `g(z) = (z - 1)(z + 1)`:
both have degree `2`, share the single simple root `z = 1`, and satisfy
`dim ker B_2 = dim ker R_4 = 1` and `dim ker B_3 = dim ker R_6 = 2`. -/
theorem complex_quadratic_nonvacuity_witness :
    let f : ℂ[X] := (X - 1) * (X - C 2)
    let g : ℂ[X] := (X - 1) * (X + 1)
    f ≠ 0 ∧ g ≠ 0 ∧ max f.natDegree g.natDegree = 2 ∧
      matrixNullity (bezoutianMatrix 2 f g) = 1 ∧
      matrixNullity (resultantMatrix 2 f g) = 1 ∧
      matrixNullity (bezoutianMatrix 3 f g) = 2 ∧
      matrixNullity (resultantMatrix 3 f g) = 2 := by
  classical
  intro f g
  have h1c : (X - C (1 : ℂ)) ≠ 0 := X_sub_C_ne_zero 1
  have h1 : (X - 1 : ℂ[X]) ≠ 0 := by simpa using h1c
  have h2 : (X - C (2 : ℂ) : ℂ[X]) ≠ 0 := X_sub_C_ne_zero 2
  have h3 : (X + 1 : ℂ[X]) ≠ 0 := by
    have : (X + 1 : ℂ[X]) = X - C (-1 : ℂ) := by simp [sub_neg_eq_add]
    rw [this]; exact X_sub_C_ne_zero (-1)
  have hf0 : f ≠ 0 := mul_ne_zero h1 h2
  have hg0 : g ≠ 0 := mul_ne_zero h1 h3
  have hf_deg : f.natDegree = 2 := by
    have hf' : f = (X - C (1 : ℂ)) * (X - C (2 : ℂ)) := by simp [f]
    rw [hf', natDegree_mul h1c h2, natDegree_X_sub_C, natDegree_X_sub_C]
  have hg_deg : g.natDegree = 2 := by
    have hg' : g = (X - C (1 : ℂ)) * (X - C (-1 : ℂ)) := by simp [g, sub_neg_eq_add]
    rw [hg', natDegree_mul h1c (X_sub_C_ne_zero (-1)), natDegree_X_sub_C, natDegree_X_sub_C]
  have hmax : max f.natDegree g.natDegree = 2 := by rw [hf_deg, hg_deg, max_self]
  have hcop : IsCoprime (X - C (2 : ℂ)) (X + 1 : ℂ[X]) := by
    refine ⟨C (-1 / 3 : ℂ), C (1 / 3 : ℂ), ?_⟩
    have h13 : C (-1 / 3 : ℂ) + C (1 / 3 : ℂ) = 0 := by rw [← map_add]; norm_num
    have h23 : -(C (-1 / 3 : ℂ) * C (2 : ℂ)) + C (1 / 3 : ℂ) = 1 := by
      rw [← map_mul, ← map_neg, ← map_add]; norm_num
    calc C (-1 / 3 : ℂ) * (X - C 2) + C (1 / 3 : ℂ) * (X + 1)
        = (C (-1 / 3 : ℂ) + C (1 / 3 : ℂ)) * X + (-(C (-1 / 3 : ℂ) * C 2) + C (1 / 3 : ℂ)) := by
            ring
      _ = 1 := by rw [h13, zero_mul, zero_add, h23]
  have hgcd_deg : (EuclideanDomain.gcd f g).natDegree = 1 := by
    have hdvd1 : (X - 1 : ℂ[X]) ∣ EuclideanDomain.gcd f g :=
      EuclideanDomain.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)
    have hdvd2 : EuclideanDomain.gcd f g ∣ (X - 1 : ℂ[X]) := by
      rcases hcop with ⟨a, b, hab⟩
      have hcomb : (X - 1 : ℂ[X]) = f * a + g * b := by
        calc (X - 1 : ℂ[X]) = (X - 1) * (a * (X - C 2) + b * (X + 1)) := by rw [hab, mul_one]
          _ = f * a + g * b := by ring
      rw [hcomb]
      exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left f g) a)
        (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right f g) b)
    have hgcd0 : EuclideanDomain.gcd f g ≠ 0 := fun h0 ↦
      h1 (zero_dvd_iff.mp (h0 ▸ hdvd2))
    have hle1 : (X - 1 : ℂ[X]).natDegree ≤ (EuclideanDomain.gcd f g).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd1 hgcd0
    have hle2 : (EuclideanDomain.gcd f g).natDegree ≤ (X - 1 : ℂ[X]).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd2 h1
    have hdeg1 : (X - 1 : ℂ[X]).natDegree = 1 := by
      simpa using natDegree_X_sub_C (1 : ℂ)
    omega
  have hmain2 := main_theorem_bezoutian (Or.inl hf0) hmax.symm
  have hgen3 := generalized_main_theorem_bezoutian (Or.inl hf0) hmax.symm (by omega : 2 ≤ 3)
  refine ⟨hf0, hg0, hmax, ?_, ?_, ?_, ?_⟩
  · rw [hmain2.1, hmain2.2, hgcd_deg]
  · rw [hmain2.2, hgcd_deg]
  · rw [hgen3.1, hgcd_deg]
  · rw [hgen3.2, hgcd_deg]

/-- Non-vacuity witness over `ℂ` with strictly unequal degrees `deg f = 1 < 2 = deg g`:
`f(z) = z - 1` and `g(z) = (z - 1)^2` satisfy `dim ker B_2 = dim ker R_4 = 1`. -/
theorem complex_unequal_degree_nonvacuity_witness :
    let f : ℂ[X] := X - 1
    let g : ℂ[X] := (X - 1) ^ 2
    f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree < g.natDegree ∧ max f.natDegree g.natDegree = 2 ∧
      matrixNullity (bezoutianMatrix 2 f g) = 1 ∧
      matrixNullity (resultantMatrix 2 f g) = 1 := by
  classical
  intro f g
  have hf0 : f ≠ 0 := X_sub_C_ne_zero 1
  have hg0 : g ≠ 0 := pow_ne_zero 2 hf0
  have hf_deg : f.natDegree = 1 := by simpa [f] using natDegree_X_sub_C (1 : ℂ)
  have hg_deg : g.natDegree = 2 := by rw [show g = f ^ 2 from rfl, natDegree_pow, hf_deg]
  have hmax : max f.natDegree g.natDegree = 2 := by rw [hf_deg, hg_deg]; decide
  have hgcd_deg : (EuclideanDomain.gcd f g).natDegree = 1 := by
    have hdvd1 : f ∣ EuclideanDomain.gcd f g :=
      EuclideanDomain.dvd_gcd dvd_rfl (dvd_pow_self f (by decide : 2 ≠ 0))
    have hdvd2 : EuclideanDomain.gcd f g ∣ f := EuclideanDomain.gcd_dvd_left f g
    have hgcd0 : EuclideanDomain.gcd f g ≠ 0 := fun h0 ↦
      hf0 (zero_dvd_iff.mp (h0 ▸ hdvd2))
    have hle1 : f.natDegree ≤ (EuclideanDomain.gcd f g).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd1 hgcd0
    have hle2 : (EuclideanDomain.gcd f g).natDegree ≤ f.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd2 hf0
    omega
  have hmain := main_theorem_bezoutian (Or.inl hf0) hmax.symm
  refine ⟨hf0, hg0, by omega, hmax, ?_, ?_⟩
  · rw [hmain.1, hmain.2, hgcd_deg]
  · rw [hmain.2, hgcd_deg]

end NonVacuityWitnesses

end Papers.arxiv_1208_2385
