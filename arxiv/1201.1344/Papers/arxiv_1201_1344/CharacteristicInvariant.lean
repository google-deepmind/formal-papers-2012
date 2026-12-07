module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Luo, "An Invariant of Algebraic
   Curves from the Pascal Theorem", arXiv:1201.1344 (v1), https://arxiv.org/abs/1201.1344.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_1201_1344.ProjectiveFoundations

import Mathlib.LinearAlgebra.CrossProduct
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Line-Curve Intersections, Characteristic Ratios, and the Line Invariant

This module formalizes under standard Lean axioms the multiplicity-aware line-curve intersection
machinery, characteristic ratios, cross-ratios, Vieta line-curve ratio formulas, and the
Menelaus/line invariant from Section 3 of Zhongxuan Luo, *"An Invariant of Algebraic Curves from
the Pascal Theorem"*, `arXiv:1201.1344v1`.

## Main declarations

- **Multiplicity-aware line-curve intersections**:
  - `Papers.arxiv_1201_1344.IsLineIntersections`,
    `Papers.arxiv_1201_1344.isLineIntersections_iff_exists_basis`,
    `Papers.arxiv_1201_1344.isLineIntersections_mul`,
    `Papers.arxiv_1201_1344.isLineIntersections_of_pairwise_ne`,
    `Papers.arxiv_1201_1344.exists_isLineIntersections_of_isAlgClosed`.
- **Characteristic ratios and cross-ratios**:
  - `Papers.arxiv_1201_1344.coordRatio`,
    `Papers.arxiv_1201_1344.characteristicRatio`,
    `Papers.arxiv_1201_1344.projectiveCrossRatio`,
    `Papers.arxiv_1201_1344.characteristicRatio_of_isLineIntersections`,
    `Papers.arxiv_1201_1344.triangleCharacteristicProduct`,
    `Papers.arxiv_1201_1344.triangleCharacteristicProduct_eq_of_reps`.
- **Line invariant (Menelaus criterion)**:
  - `Papers.arxiv_1201_1344.line_coordRatio_mul_eq_neg_one`,
    `Papers.arxiv_1201_1344.isCollinear_on_triangle_iff_coordRatio_mul_eq_neg_one`.

## Source correspondence

Citing `Invariant_Luo_Final.tex` (lines 256–305, 397–413, 444–449):

- Proposition 3.1 & converse (lines 277–305): `line_coordRatio_mul_eq_neg_one`,
  `isCollinear_on_triangle_iff_coordRatio_mul_eq_neg_one`.
- Definition 3.4 & Remark 3.5 (lines 397–413): `coordRatio`, `characteristicRatio`,
  `projectiveCrossRatio`, `characteristicRatio_of_isLineIntersections`,
  `triangleCharacteristicProduct`.
- Bézout line intersections (lines 159–165, 444–449): `IsLineIntersections`,
  `exists_isLineIntersections_of_isAlgClosed`.

## Formalization notes

None in the results formalized in this module (note: in Remark 3.5, line 411 prints a minor display
typo `b₁ b₂ / (a₂ b₂)` when recalling Definition 3.4's `b₁ b₂ / (a₁ a₂)`; `characteristicRatio_mk`
formalizes the intended formula `(b₁ * b₂) / (a₁ * a₂)` from Definition 3.4).
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_1201_1344

section LineIntersections

variable {K : Type*} [Field K]

/-- Multiplicity-aware degree-`n` line-curve intersection configuration: a family of `n` points
`p : Fin n → ℙ K (Fin 3 → K)` on `dualLine a` whose homogeneous coordinates yield the exact
linear factorization of `restrictToLine u v F` for every spanning pair `(u, v)` of `dualLine a`.
-/
@[expose] def IsLineIntersections (a : ℙ K (Fin 3 → K)) (F : MvPolynomial (Fin 3) K) {n : ℕ}
    (p : Fin n → ℙ K (Fin 3 → K)) : Prop :=
  (∀ i, p i ∈ dualLine a) ∧
  ∀ (u v : Fin 3 → K) (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv),
    a = joinLine huv →
    ∃ (c : K) (α β : Fin n → K) (hne : ∀ i, α i • u + β i • v ≠ 0), c ≠ 0 ∧
      (∀ i, p i = Projectivization.mk K (α i • u + β i • v) (hne i)) ∧
      restrictToLine u v F = MvPolynomial.C c * ∏ i : Fin n,
        (MvPolynomial.C (β i) * MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1)

/-- Unfolding equation for `IsLineIntersections`. -/
theorem isLineIntersections_def (a : ℙ K (Fin 3 → K)) (F : MvPolynomial (Fin 3) K) {n : ℕ}
    (p : Fin n → ℙ K (Fin 3 → K)) :
    IsLineIntersections a F p =
      ((∀ i, p i ∈ dualLine a) ∧
        ∀ (u v : Fin 3 → K) (hu : u ≠ 0) (hv : v ≠ 0)
          (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv),
          a = joinLine huv →
          ∃ (c : K) (α β : Fin n → K) (hne : ∀ i, α i • u + β i • v ≠ 0), c ≠ 0 ∧
            (∀ i, p i = Projectivization.mk K (α i • u + β i • v) (hne i)) ∧
            restrictToLine u v F = MvPolynomial.C c * ∏ i : Fin n,
              (MvPolynomial.C (β i) * MvPolynomial.X 0 -
                MvPolynomial.C (α i) * MvPolynomial.X 1)) := by
  rfl

private noncomputable def dehomogFinTwo : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![Polynomial.X, 1]

private lemma isHomogeneous_zero_eq_C {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous 0) : P = MvPolynomial.C (P.coeff 0) := by
  classical
  conv_lhs => rw [P.as_sum]
  have hmem : ∀ s ∈ P.support, s = 0 := fun s hs ↦ by
    have hdeg := hP (MvPolynomial.mem_support_iff.mp hs)
    ext i
    by_contra hi
    have hle : s i ≤ s.sum (fun _ e ↦ e) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
    simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hdeg
    change s.sum (fun _ e ↦ e) = 0 at hdeg
    have hsi0 : s i = 0 := by omega
    exact hi (by simpa using hsi0)
  rw [Finset.sum_eq_single 0 (fun s hs hs0 ↦ by simp [hmem s hs] at hs0) (fun h0 ↦ by
    simp [MvPolynomial.notMem_support_iff.mp h0])]
  rw [MvPolynomial.C_apply]

private lemma dehomogFinTwo_homog_injOn (n : ℕ) :
    Set.InjOn (dehomogFinTwo (K := K)) {P | P.IsHomogeneous n} := by
  intro P hP Q hQ hPQ
  have hdeh : TauCeti.dehomogenize (1 : Fin 2) P = TauCeti.dehomogenize (1 : Fin 2) Q := by
    let ι : Polynomial K →ₐ[K] MvPolynomial (Fin 1) K := Polynomial.aeval (MvPolynomial.X 0)
    have hid : ∀ R : MvPolynomial (Fin 2) K,
        TauCeti.dehomogenize (1 : Fin 2) R = ι (dehomogFinTwo R) := by
      intro R
      dsimp only [TauCeti.dehomogenize, dehomogFinTwo]
      rw [← AlgHom.comp_apply]
      congr 1
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      fin_cases j <;> simp [ι]
    rw [hid P, hid Q, hPQ]
  exact TauCeti.dehomogenize_injOn (1 : Fin 2) n hP hQ hdeh

private lemma homog_of_dehomog_factor {P : MvPolynomial (Fin 2) K} {n : ℕ}
    (hP : P.IsHomogeneous n) {c : K} {α β : Fin n → K}
    (heq : dehomogFinTwo P = Polynomial.C c * ∏ i : Fin n,
      (Polynomial.C (β i) * Polynomial.X - Polynomial.C (α i))) :
    P = MvPolynomial.C c * ∏ i : Fin n,
      (MvPolynomial.C (β i) * MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1) := by
  let Q : MvPolynomial (Fin 2) K := MvPolynomial.C c * ∏ i : Fin n,
    (MvPolynomial.C (β i) * MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1)
  have hQ : Q.IsHomogeneous n := by
    have hprod : (∏ i : Fin n, (MvPolynomial.C (β i) * MvPolynomial.X (0 : Fin 2) -
        MvPolynomial.C (α i) * MvPolynomial.X (1 : Fin 2))).IsHomogeneous n := by
      simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun i : Fin n ↦ MvPolynomial.C (β i) * MvPolynomial.X (0 : Fin 2) -
          MvPolynomial.C (α i) * MvPolynomial.X (1 : Fin 2)) (fun _ ↦ 1) (fun i _ ↦
            (MvPolynomial.isHomogeneous_C_mul_X _ _).sub
              (MvPolynomial.isHomogeneous_C_mul_X _ _))
    have hc_hom : (MvPolynomial.C c : MvPolynomial (Fin 2) K).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C (Fin 2) c
    have hmul : Q.IsHomogeneous (0 + n) := hc_hom.mul hprod
    rw [zero_add] at hmul
    exact hmul
  have hQ_deh : dehomogFinTwo Q = dehomogFinTwo P := by
    rw [heq]
    simp [Q, dehomogFinTwo, map_mul, map_prod, map_sub]
  exact (dehomogFinTwo_homog_injOn n hQ hP hQ_deh).symm

private lemma isHomogeneous_finTwo_dvd_X1 {P : MvPolynomial (Fin 2) K} {n : ℕ}
    (hP : P.IsHomogeneous (n + 1)) (h0 : MvPolynomial.eval ![1, 0] P = 0) :
    ∃ Q : MvPolynomial (Fin 2) K, Q.IsHomogeneous n ∧ P = MvPolynomial.X 1 * Q := by
  have hcoeff0 : P.coeff (Finsupp.single 0 (n + 1)) = 0 := by
    rw [hP.coeff_single_eq_eval 0,
      show (Pi.single 0 (1 : K) : Fin 2 → K) = ![1, 0] from by ext i; fin_cases i <;> simp, h0]
  have hs1_ne : ∀ s ∈ P.support, s 1 ≠ 0 := by
    intro s hs h1
    have hdeg := hP (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdeg
    simp only [h1, add_zero, smul_eq_mul, Pi.one_apply, mul_one] at hdeg
    have hseq : s = Finsupp.single 0 (n + 1) := by
      ext i; fin_cases i <;> simp [hdeg, h1]
    exact MvPolynomial.mem_support_iff.mp hs (hseq ▸ hcoeff0)
  have hle : ∀ s ∈ P.support, Finsupp.single (1 : Fin 2) 1 ≤ s := fun s hs i ↦ by
    fin_cases i
    · simp
    · simpa using Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hs1_ne s hs))
  let Q : MvPolynomial (Fin 2) K :=
    ∑ s ∈ P.support, MvPolynomial.monomial (s - Finsupp.single (1 : Fin 2) 1) (P.coeff s)
  refine ⟨Q, ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum P.support _ n fun s hs ↦ ?_
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    have hdeg := hP (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdeg
    simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdeg
    have h1 := hle s hs 1
    simp only [Finsupp.single_eq_same] at h1
    rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by
      simpa using hi), Fin.sum_univ_two]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      tsub_zero, Finsupp.single_eq_same]
    omega
  · conv_lhs => rw [P.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      add_tsub_cancel_of_le (hle s hs)]

private lemma binaryForm_splits_of_isAlgClosed [IsAlgClosed K] :
    ∀ (n : ℕ) (P : MvPolynomial (Fin 2) K), P.IsHomogeneous n → P ≠ 0 →
      ∃ (c : K) (α β : Fin n → K), c ≠ 0 ∧ (∀ i, α i ≠ 0 ∨ β i ≠ 0) ∧
        P = MvPolynomial.C c * ∏ i : Fin n,
          (MvPolynomial.C (β i) * MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1)
  | 0, P, hP, hP0 => by
      have hC := isHomogeneous_zero_eq_C hP
      have hc : P.coeff 0 ≠ 0 := fun h ↦ hP0 (by rw [hC, h, map_zero])
      exact ⟨P.coeff 0, Fin.elim0, Fin.elim0, hc, fun i ↦ i.elim0, by simpa using hC⟩
  | n + 1, P, hP, hP0 => by
      by_cases h10 : MvPolynomial.eval ![1, 0] P = 0
      · obtain ⟨Q, hQ, hPQ⟩ := isHomogeneous_finTwo_dvd_X1 hP h10
        have hQ0 : Q ≠ 0 := fun h ↦ hP0 (by simp [hPQ, h])
        obtain ⟨c, α', β', hc, hne', hQfac⟩ := binaryForm_splits_of_isAlgClosed n Q hQ hQ0
        refine ⟨-c, Fin.cons 1 α', Fin.cons 0 β', neg_ne_zero.mpr hc,
          Fin.cases (Or.inl one_ne_zero) hne', ?_⟩
        rw [hPQ, hQfac, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, map_zero, zero_mul, map_one, one_mul, zero_sub,
          Fin.cons_succ, map_neg]
        ring
      · let f : Polynomial K := dehomogFinTwo P
        have hcoeff : f.coeff (n + 1) = MvPolynomial.eval ![1, 0] P := by
          have hc : f.coeff (n + 1) = P.coeff (Finsupp.single 0 (n + 1)) := by
            change (MvPolynomial.aeval ![Polynomial.X, 1] P).coeff (n + 1) = _
            rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff,
              Finset.sum_eq_single (Finsupp.single 0 (n + 1))]
            · simp [MvPolynomial.aeval_monomial]
            · intro s hs hne
              have hdeg : s 0 + s 1 = n + 1 := by
                have hd := hP (MvPolynomial.mem_support_iff.mp hs)
                rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
                  Fin.sum_univ_two] at hd
                simpa using hd
              have hs0 : s 0 ≠ n + 1 := fun h0 ↦ hne (by
                ext i; fin_cases i <;> simp [h0]; omega)
              rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
                Fin.prod_univ_two]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
                Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
              exact ite_eq_right fun h ↦ hs0 h.symm
            · intro hs
              rw [MvPolynomial.notMem_support_iff.mp hs, map_zero, map_zero, Polynomial.coeff_zero]
          rw [hc, hP.coeff_single_eq_eval 0,
            show (Pi.single 0 (1 : K) : Fin 2 → K) = ![1, 0] from by
              ext i; fin_cases i <;> simp]
        have hf_nat : f.natDegree = n + 1 :=
          Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
            (MvPolynomial.IsHomogeneous.natDegree_aeval_le hP (v := ![Polynomial.X, 1])
              (fun i ↦ by fin_cases i <;> simp))
            (hcoeff ▸ h10)
        obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits f)
        have hm0 : f ≠ 0 := fun h ↦ by simp [h] at hf_nat
        have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hm0
        let lc : K := f.leadingCoeff
        have hm' : f = Polynomial.C lc * (m.map (fun x ↦ Polynomial.X - Polynomial.C x)).prod := hm
        have hcard : Multiset.card m = n + 1 := by
          have hdeg := congrArg Polynomial.natDegree hm'
          rw [hf_nat, Polynomial.natDegree_C_mul hlc,
            Polynomial.natDegree_multiset_prod_X_sub_C_eq_card] at hdeg
          exact hdeg.symm
        let l : List K := m.toList
        have hl : l.length = n + 1 := by simpa [l] using hcard
        let α : Fin (n + 1) → K := fun i ↦ l[i.1]'(hl.symm ▸ i.2)
        let β : Fin (n + 1) → K := fun _ ↦ 1
        refine ⟨lc, α, β, hlc, fun _ ↦ Or.inr one_ne_zero, ?_⟩
        apply homog_of_dehomog_factor hP
        change f = _
        rw [hm']
        congr 1
        have hmap : m = Multiset.ofList l := (Multiset.coe_toList m).symm
        rw [hmap, Multiset.map_coe, Multiset.prod_coe,
          ← Fin.prod_univ_getElem (l.map fun x ↦ Polynomial.X - Polynomial.C x)]
        have hlen : (l.map fun x ↦ Polynomial.X - Polynomial.C x).length = n + 1 := by
          simpa using hl
        refine Finset.prod_bij (fun i _ ↦ Fin.cast hlen i) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ ↦ ⟨Fin.cast hlen.symm j, Finset.mem_univ _, by ext; simp⟩) (fun i _ ↦ ?_)
        simp [β, α]

private lemma isHomogeneous_finTwo_linear_dvd {P : MvPolynomial (Fin 2) K} {n : ℕ}
    (hP : P.IsHomogeneous (n + 1)) {α β : K} (hne : α ≠ 0 ∨ β ≠ 0)
    (hroot : MvPolynomial.eval ![α, β] P = 0) :
    ∃ Q : MvPolynomial (Fin 2) K, Q.IsHomogeneous n ∧
      P = (MvPolynomial.C β * MvPolynomial.X 0 - MvPolynomial.C α * MvPolynomial.X 1) * Q := by
  by_cases hβ : β = 0
  · subst hβ
    have hα : α ≠ 0 := hne.resolve_right (fun h ↦ h rfl)
    have h10 : MvPolynomial.eval ![1, 0] P = 0 := by
      have hev := hP.eval_smul α⁻¹ ![α, 0]
      have hsm : α⁻¹ • ![α, (0 : K)] = ![1, 0] := by
        ext i; fin_cases i <;> simp [inv_mul_cancel₀ hα]
      rw [hsm, hroot, mul_zero] at hev
      exact hev
    obtain ⟨Q, hQ, hPQ⟩ := isHomogeneous_finTwo_dvd_X1 hP h10
    have hmul := (MvPolynomial.isHomogeneous_C (Fin 2) (-α⁻¹)).mul hQ
    rw [zero_add] at hmul
    refine ⟨MvPolynomial.C (-α⁻¹) * Q, hmul, ?_⟩
    rw [hPQ]
    simp only [map_zero, zero_mul, zero_sub, map_neg]
    calc MvPolynomial.X 1 * Q
        = MvPolynomial.X 1 * (MvPolynomial.C (α * α⁻¹) * Q) := by
            rw [mul_inv_cancel₀ hα, map_one, one_mul]
      _ = -(MvPolynomial.C α * MvPolynomial.X 1) * (-MvPolynomial.C α⁻¹ * Q) := by
            rw [map_mul]; ring
  · let M : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![α, 1], ![β, 0]]
    let N : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, β⁻¹], ![1, -α * β⁻¹]]
    have hMN : M * N = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hβ]
    let R := MvPolynomial.linearSubst M P
    have hR_hom : R.IsHomogeneous (n + 1) := hP.linearSubst M
    have hR0 : MvPolynomial.eval ![1, 0] R = 0 := by
      rw [MvPolynomial.eval_linearSubst]
      have hMvec : M *ᵥ ![1, 0] = ![α, β] := by
        ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hMvec, hroot]
    obtain ⟨Q₀, hQ₀, hRQ₀⟩ := isHomogeneous_finTwo_dvd_X1 hR_hom hR0
    let Q := MvPolynomial.linearSubst N Q₀
    have hmul := (MvPolynomial.isHomogeneous_C (Fin 2) β⁻¹).mul (hQ₀.linearSubst N)
    rw [zero_add] at hmul
    refine ⟨MvPolynomial.C β⁻¹ * Q, hmul, ?_⟩
    have hPR : P = MvPolynomial.linearSubst N R := by
      rw [← MvPolynomial.linearSubst_mul_apply, hMN, MvPolynomial.linearSubst_one,
        AlgHom.id_apply]
    have hNX1 : MvPolynomial.linearSubst N (MvPolynomial.X 1) =
        MvPolynomial.C β⁻¹ *
          (MvPolynomial.C β * MvPolynomial.X 0 - MvPolynomial.C α * MvPolynomial.X 1) := by
      simp only [MvPolynomial.linearSubst_X, Fin.sum_univ_two, N, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.C_1, one_mul, map_neg, map_mul]
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hβ,
        mul_comm β⁻¹ α, MvPolynomial.C_1, one_mul, neg_mul, ← MvPolynomial.C_mul]
      ring
    rw [hPR, hRQ₀, map_mul, hNX1]
    ring

private lemma binaryForm_dvd_of_pairwise_ne {P : MvPolynomial (Fin 2) K} :
    ∀ (m n : ℕ), P.IsHomogeneous n → P ≠ 0 →
      ∀ (α β : Fin m → K), (∀ i, α i ≠ 0 ∨ β i ≠ 0) →
      ∀ (hvec : ∀ i, (![α i, β i] : Fin 2 → K) ≠ 0),
      (∀ i, MvPolynomial.eval ![α i, β i] P = 0) →
      (∀ i j, i ≠ j →
        Projectivization.mk K ![α i, β i] (hvec i) ≠
        Projectivization.mk K ![α j, β j] (hvec j)) →
      m ≤ n ∧ ∃ Q : MvPolynomial (Fin 2) K, Q.IsHomogeneous (n - m) ∧
        P = (∏ i : Fin m,
          (MvPolynomial.C (β i) * MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1)) * Q
  | 0, n, hP, _, _, _, _, _, _, _ =>
      ⟨Nat.zero_le n, P, by simpa using hP, by simp⟩
  | m + 1, 0, hP, hP0, α, β, _, _, hroot, _ => by
      have hC := isHomogeneous_zero_eq_C hP
      have hr := hroot 0
      conv at hr => lhs; rw [hC]
      have hc : P.coeff 0 = 0 := by simpa using hr
      exact (hP0 (by rw [hC, hc, map_zero])).elim
  | m + 1, n + 1, hP, hP0, α, β, hne, hvec, hroot, hpair => by
      obtain ⟨Q, hQhom, hPQ⟩ := isHomogeneous_finTwo_linear_dvd hP (hne 0) (hroot 0)
      have hQ0 : Q ≠ 0 := fun h ↦ hP0 (by simp [hPQ, h])
      have hQroot : ∀ i : Fin m, MvPolynomial.eval ![α i.succ, β i.succ] Q = 0 := fun i ↦ by
        have hv := congrArg (MvPolynomial.eval ![α i.succ, β i.succ]) hPQ
        rw [hroot i.succ, map_mul, eq_comm, mul_eq_zero] at hv
        refine hv.resolve_left ?_
        intro hlin
        apply hpair 0 i.succ (Fin.succ_ne_zero i).symm
        rw [Projectivization.mk_eq_mk_iff']
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hlin
        by_cases hα0 : α 0 = 0
        · have hβ0 : β 0 ≠ 0 := (hne 0).resolve_left (not_not.mpr hα0)
          have hαi : α i.succ = 0 := by
            rw [hα0, zero_mul, sub_zero, mul_eq_zero] at hlin
            exact hlin.resolve_left hβ0
          have hβi : β i.succ ≠ 0 := (hne i.succ).resolve_left (not_not.mpr hαi)
          refine ⟨β 0 / β i.succ, ?_⟩
          ext k; fin_cases k <;> simp [hα0, hαi, div_mul_cancel₀ _ hβi]
        · have hβi_eq : β i.succ = (β 0 / α 0) * α i.succ := by
            have hlin' : β 0 * α i.succ = α 0 * β i.succ := sub_eq_zero.mp hlin
            rw [div_mul_eq_mul_div, eq_comm, div_eq_iff hα0]
            exact hlin'.trans (mul_comm _ _)
          have hαi : α i.succ ≠ 0 := by
            intro hi
            rw [hi, mul_zero] at hβi_eq
            rcases hne i.succ with ha | hb
            · exact ha hi
            · exact hb hβi_eq
          refine ⟨α 0 / α i.succ, ?_⟩
          ext k; fin_cases k
          · simp [div_mul_cancel₀ _ hαi]
          · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [hβi_eq]
            field_simp [hα0, hαi]
      have hpair' : ∀ i j : Fin m, i ≠ j → _ := fun i j hij ↦
        hpair i.succ j.succ ((Fin.succ_injective _).ne hij)
      obtain ⟨hle, R, hRhom, hQR⟩ := binaryForm_dvd_of_pairwise_ne m n hQhom hQ0
        (α ∘ Fin.succ) (β ∘ Fin.succ) (fun i ↦ hne i.succ) (fun i ↦ hvec i.succ) hQroot hpair'
      refine ⟨Nat.succ_le_succ hle, R, by simpa [Nat.succ_sub_succ_eq_sub] using hRhom, ?_⟩
      rw [hPQ, hQR, Fin.prod_univ_succ]
      simp only [Function.comp_apply]
      ring

/-- Checking `IsLineIntersections` against a single spanning pair `(u₀, v₀)` of `dualLine a`
suffices to deduce the factorization for all spanning pairs `(u, v)`. -/
theorem isLineIntersections_iff_exists_basis {a : ℙ K (Fin 3 → K)}
    {F : MvPolynomial (Fin 3) K} {n : ℕ} {p : Fin n → ℙ K (Fin 3 → K)} :
    IsLineIntersections a F p ↔
      (∀ i, p i ∈ dualLine a) ∧
      ∃ (u₀ v₀ : Fin 3 → K) (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
        (hu₀v₀ : Projectivization.mk K u₀ hu₀ ≠ Projectivization.mk K v₀ hv₀),
        a = joinLine hu₀v₀ ∧
        ∃ (c : K) (α β : Fin n → K) (hne : ∀ i, α i • u₀ + β i • v₀ ≠ 0), c ≠ 0 ∧
          (∀ i, p i = Projectivization.mk K (α i • u₀ + β i • v₀) (hne i)) ∧
          restrictToLine u₀ v₀ F = MvPolynomial.C c * ∏ i : Fin n,
            (MvPolynomial.C (β i) * MvPolynomial.X 0 -
              MvPolynomial.C (α i) * MvPolynomial.X 1) := by
  refine ⟨fun ⟨hp, hforall⟩ ↦ ?_, fun ⟨hp, u₀, v₀, hu₀, hv₀, hu₀v₀, ha₀, c₀, α₀, β₀, hlin₀, hc₀,
      hp₀, hfac₀⟩ ↦ ⟨hp, fun u v hu hv huv ha ↦ ?_⟩⟩
  · obtain ⟨u₀, v₀, hu₀, hv₀, hu₀v₀, ha₀⟩ := exists_joinLine_eq a
    exact ⟨hp, u₀, v₀, hu₀, hv₀, hu₀v₀, ha₀, hforall u₀ v₀ hu₀ hv₀ hu₀v₀ ha₀⟩
  · have hspan₀ : (dualLine a).submodule = Submodule.span K {u₀, v₀} := by
      have hli₀ : LinearIndependent K ![u₀, v₀] := by
        rw [LinearIndependent.pair_iff' hu₀]
        intro t ht; apply hu₀v₀; rw [eq_comm, Projectivization.mk_eq_mk_iff']; exact ⟨t, ht⟩
      refine Projectivization.line_unique' hu₀ hv₀ hli₀ (dualLine a).submodule
        (finrank_submodule_dualLine a) ?_ ?_
      · simpa [ha₀] using left_mem_dualLine_joinLine hu₀v₀
      · simpa [ha₀] using right_mem_dualLine_joinLine hu₀v₀
    have hmem_u : u ∈ Submodule.span K {u₀, v₀} := by
      rw [← hspan₀, Projectivization.Subspace.mem_submodule_iff _ hu, ha]
      exact left_mem_dualLine_joinLine huv
    have hmem_v : v ∈ Submodule.span K {u₀, v₀} := by
      rw [← hspan₀, Projectivization.Subspace.mem_submodule_iff _ hv, ha]
      exact right_mem_dualLine_joinLine huv
    rw [Submodule.mem_span_pair] at hmem_u hmem_v
    obtain ⟨m₀₀, m₀₁, hm₀⟩ := hmem_u
    obtain ⟨m₁₀, m₁₁, hm₁⟩ := hmem_v
    have hdet_ne : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0 := by
      intro hdet
      have hli : LinearIndependent K ![u, v] := by
        rw [LinearIndependent.pair_iff' hu]
        intro t ht; apply huv; rw [eq_comm, Projectivization.mk_eq_mk_iff']; exact ⟨t, ht⟩
      have hcomb : m₁₁ • u + (-m₀₁) • v = (m₀₀ * m₁₁ - m₀₁ * m₁₀) • u₀ := by
        rw [← hm₀, ← hm₁]; module
      have hcomb2 : (-m₁₀) • u + m₀₀ • v = (m₀₀ * m₁₁ - m₀₁ * m₁₀) • v₀ := by
        rw [← hm₀, ← hm₁]; module
      rw [hdet, zero_smul] at hcomb hcomb2
      have h1 := Fintype.linearIndependent_iff.mp hli ![m₁₁, -m₀₁]
        (by simpa [Fin.sum_univ_two] using hcomb)
      have h2 := Fintype.linearIndependent_iff.mp hli ![-m₁₀, m₀₀]
        (by simpa [Fin.sum_univ_two] using hcomb2)
      have hm₀₁ : m₀₁ = 0 := neg_eq_zero.mp (by simpa using h1 1)
      have hm₀₀ : m₀₀ = 0 := by simpa using h2 1
      apply hu
      rw [← hm₀, hm₀₀, hm₀₁, zero_smul, zero_smul, add_zero]
    let d : K := m₀₀ * m₁₁ - m₀₁ * m₁₀
    have hd : d ≠ 0 := hdet_ne
    let α : Fin n → K := fun i ↦ m₁₁ * α₀ i - m₁₀ * β₀ i
    let β : Fin n → K := fun i ↦ -m₀₁ * α₀ i + m₀₀ * β₀ i
    have hvec : ∀ i, α i • u + β i • v = d • (α₀ i • u₀ + β₀ i • v₀) := fun i ↦ by
      rw [← hm₀, ← hm₁]; simp only [α, β, d]; module
    have hne : ∀ i, α i • u + β i • v ≠ 0 := fun i ↦ hvec i ▸ smul_ne_zero hd (hlin₀ i)
    refine ⟨c₀, α, β, hne, hc₀, fun i ↦ ?_, ?_⟩
    · rw [hp₀ i, eq_comm, Projectivization.mk_eq_mk_iff']; exact ⟨d, (hvec i).symm⟩
    · have hu₀_eq : u₀ = (m₁₁ / d) • u + (-m₀₁ / d) • v := by
        rw [← hm₀, ← hm₁]; ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hd]; simp only [d]; ring
      have hv₀_eq : v₀ = (-m₁₀ / d) • u + (m₀₀ / d) • v := by
        rw [← hm₀, ← hm₁]; ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hd]; simp only [d]; ring
      let M : Matrix (Fin 2) (Fin 2) K :=
        Matrix.of ![![m₁₁ / d, -m₁₀ / d], ![-m₀₁ / d, m₀₀ / d]]
      have hsubst : restrictToLine u₀ v₀ F = MvPolynomial.linearSubst M (restrictToLine u v F) := by
        rw [restrictToLine_def, restrictToLine_def, ← AlgHom.comp_apply]
        refine congrFun (congrArg DFunLike.coe ?_) F
        refine MvPolynomial.algHom_ext fun j ↦ ?_
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
          MvPolynomial.algHom_C, MvPolynomial.linearSubst_X, Fin.sum_univ_two, M,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          MvPolynomial.algebraMap_eq, hu₀_eq, hv₀_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      let N : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![m₀₀, m₁₀], ![m₀₁, m₁₁]]
      have hMN : M * N = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [M, N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
        · simp only [↓reduceIte]
          calc m₁₁ / d * m₀₀ + -m₁₀ / d * m₀₁ = (m₀₀ * m₁₁ - m₀₁ * m₁₀) / d := by ring
            _ = 1 := div_self hd
        · simp
          ring
        · simp
          ring
        · simp only [↓reduceIte]
          calc -m₀₁ / d * m₁₀ + m₀₀ / d * m₁₁ = (m₀₀ * m₁₁ - m₀₁ * m₁₀) / d := by ring
            _ = 1 := div_self hd
      have hlin_lin : ∀ i,
          MvPolynomial.linearSubst N
            (MvPolynomial.C (β₀ i) * MvPolynomial.X 0 -
              MvPolynomial.C (α₀ i) * MvPolynomial.X 1) =
            MvPolynomial.C (β i) * MvPolynomial.X 0 -
              MvPolynomial.C (α i) * MvPolynomial.X 1 := fun i ↦ by
        simp only [map_sub, map_mul, MvPolynomial.algHom_C, MvPolynomial.linearSubst_X,
          Fin.sum_univ_two, N, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, MvPolynomial.algebraMap_eq, α, β, map_add, map_neg]
        ring
      calc restrictToLine u v F
          = MvPolynomial.linearSubst N (MvPolynomial.linearSubst M (restrictToLine u v F)) := by
              rw [← MvPolynomial.linearSubst_mul_apply, hMN, MvPolynomial.linearSubst_one,
                AlgHom.id_apply]
        _ = MvPolynomial.linearSubst N (restrictToLine u₀ v₀ F) := by rw [← hsubst]
        _ = MvPolynomial.C c₀ * ∏ i : Fin n,
              MvPolynomial.linearSubst N (MvPolynomial.C (β₀ i) * MvPolynomial.X 0 -
                MvPolynomial.C (α₀ i) * MvPolynomial.X 1) := by
              rw [hfac₀, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, map_prod]
        _ = MvPolynomial.C c₀ * ∏ i : Fin n,
              (MvPolynomial.C (β i) * MvPolynomial.X 0 -
                MvPolynomial.C (α i) * MvPolynomial.X 1) := by
              simp_rw [hlin_lin]

/-- Every point of a line-curve intersection configuration `IsLineIntersections a F p` lies on
`curveZeroLocus F` when `F` is homogeneous of degree `n`. -/
theorem IsLineIntersections.mem_curveZeroLocus {a : ℙ K (Fin 3 → K)}
    {F : MvPolynomial (Fin 3) K} {n : ℕ} {p : Fin n → ℙ K (Fin 3 → K)}
    (hF : F.IsHomogeneous n) (hp : IsLineIntersections a F p) (i : Fin n) :
    p i ∈ curveZeroLocus F := by
  obtain ⟨u, v, hu, hv, huv, ha⟩ := exists_joinLine_eq a
  obtain ⟨c, α, β, hne, _, hpeq, hfac⟩ := hp.2 u v hu hv huv ha
  rw [hpeq i, mem_curveZeroLocus_mk_iff hF (hne i), ← eval_restrictToLine, hfac]
  simp only [map_mul, map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by ring))

/-- If `a` and `F` satisfy `IsLineIntersections a F p`, then `a` is not a component of `F`. -/
theorem IsLineIntersections.not_isLineComponent {a : ℙ K (Fin 3 → K)}
    {F : MvPolynomial (Fin 3) K} {n : ℕ} {p : Fin n → ℙ K (Fin 3 → K)}
    (hp : IsLineIntersections a F p) :
    ¬ IsLineComponent a F := by
  obtain ⟨u, v, hu, hv, huv, ha⟩ := exists_joinLine_eq a
  obtain ⟨c, α, β, hne, hc, _, hfac⟩ := hp.2 u v hu hv huv ha
  rw [ha, ← restrictToLine_eq_zero_iff_isLineComponent hu hv huv, hfac]
  intro h0
  have hprod0 : (∏ i : Fin n, (MvPolynomial.C (β i) * MvPolynomial.X (0 : Fin 2) -
      MvPolynomial.C (α i) * MvPolynomial.X 1)) = 0 := by
    have := congrArg (MvPolynomial.C c⁻¹ * ·) h0
    simpa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc] using this
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have h10 := congrArg (MvPolynomial.eval ![1, 0]) hi
  have h01 := congrArg (MvPolynomial.eval ![0, 1]) hi
  have hβ : β i = 0 := by simpa using h10
  have hα : α i = 0 := neg_eq_zero.mp (by simpa using h01)
  exact hne i (by simp [hα, hβ])

/-- Line intersections are multiplicative under multiplying defining polynomials: if `F₁` meets `a`
at `p₁` and `F₂` meets `a` at `p₂`, then `F₁ * F₂` meets `a` at `Fin.append p₁ p₂`. -/
theorem isLineIntersections_mul {a : ℙ K (Fin 3 → K)} {F₁ F₂ : MvPolynomial (Fin 3) K}
    {m n : ℕ} {p₁ : Fin m → ℙ K (Fin 3 → K)} {p₂ : Fin n → ℙ K (Fin 3 → K)}
    (hp₁ : IsLineIntersections a F₁ p₁) (hp₂ : IsLineIntersections a F₂ p₂) :
    IsLineIntersections a (F₁ * F₂) (Fin.append p₁ p₂) := by
  refine ⟨fun i ↦ Fin.addCases (fun j ↦ by simpa using hp₁.1 j)
      (fun j ↦ by simpa using hp₂.1 j) i, fun u v hu hv huv ha ↦ ?_⟩
  obtain ⟨c₁, α₁, β₁, hne₁, hc₁, hp₁_eq, hfac₁⟩ := hp₁.2 u v hu hv huv ha
  obtain ⟨c₂, α₂, β₂, hne₂, hc₂, hp₂_eq, hfac₂⟩ := hp₂.2 u v hu hv huv ha
  refine ⟨c₁ * c₂, Fin.append α₁ α₂, Fin.append β₁ β₂,
    Fin.addCases (fun j ↦ by simpa using hne₁ j) (fun j ↦ by simpa using hne₂ j),
    mul_ne_zero hc₁ hc₂,
    Fin.addCases (fun j ↦ by simpa using hp₁_eq j) (fun j ↦ by simpa using hp₂_eq j), ?_⟩
  rw [restrictToLine_mul, hfac₁, hfac₂, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, map_mul]
  ring

/-- If `n` pairwise distinct points on `dualLine a` all lie on `curveZeroLocus F` for a
homogeneous degree-`n` curve `F` without `a` as a component, then they form the complete
multiplicity-counted intersection `IsLineIntersections a F p`. -/
theorem isLineIntersections_of_pairwise_ne {a : ℙ K (Fin 3 → K)} {F : MvPolynomial (Fin 3) K}
    {n : ℕ} (hF : F.IsHomogeneous n) (hna : ¬ IsLineComponent a F)
    {p : Fin n → ℙ K (Fin 3 → K)} (hmem : ∀ i, p i ∈ dualLine a)
    (hcurve : ∀ i, p i ∈ curveZeroLocus F) (hpair : Pairwise (fun i j ↦ p i ≠ p j)) :
    IsLineIntersections a F p := by
  obtain ⟨u, v, hu, hv, huv, ha⟩ := exists_joinLine_eq a
  have hspan : (dualLine a).submodule = Submodule.span K {u, v} := by
    have hli : LinearIndependent K ![u, v] := by
      rw [LinearIndependent.pair_iff' hu]
      intro t ht; apply huv; rw [eq_comm, Projectivization.mk_eq_mk_iff']; exact ⟨t, ht⟩
    refine Projectivization.line_unique' hu hv hli (dualLine a).submodule
      (finrank_submodule_dualLine a) ?_ ?_
    · simpa [ha] using left_mem_dualLine_joinLine huv
    · simpa [ha] using right_mem_dualLine_joinLine huv
  have hcoords : ∀ i : Fin n, ∃ αi βi : K, αi • u + βi • v = (p i).rep := fun i ↦ by
    have hrep : (p i).rep ∈ Submodule.span K {u, v} := by
      rw [← hspan, Projectivization.Subspace.mem_submodule_iff _ (p i).rep_ne_zero,
        Projectivization.mk_rep]
      exact hmem i
    exact Submodule.mem_span_pair.mp hrep
  choose α β hαβ using hcoords
  have hvec_ne : ∀ i, α i • u + β i • v ≠ 0 := fun i ↦ hαβ i ▸ (p i).rep_ne_zero
  have hne_or : ∀ i, α i ≠ 0 ∨ β i ≠ 0 := fun i ↦ by
    by_contra! h0; exact hvec_ne i (by simp [h0.1, h0.2])
  have hvec2_ne : ∀ i, (![α i, β i] : Fin 2 → K) ≠ 0 := fun i h ↦ by
    rcases hne_or i with hi | hi
    · exact hi (by simpa using congrFun h 0)
    · exact hi (by simpa using congrFun h 1)
  have hP0 : restrictToLine u v F ≠ 0 := by
    intro h0; exact hna (ha ▸ (restrictToLine_eq_zero_iff_isLineComponent hu hv huv F).mp h0)
  have hPhom : (restrictToLine u v F).IsHomogeneous n := isHomogeneous_restrictToLine hF
  have hroot : ∀ i, MvPolynomial.eval ![α i, β i] (restrictToLine u v F) = 0 := fun i ↦ by
    rw [eval_restrictToLine, hαβ i]; exact (mem_curveZeroLocus_iff_eval_rep hF).mp (hcurve i)
  have hpair2 : ∀ i j : Fin n, i ≠ j →
      Projectivization.mk K ![α i, β i] (hvec2_ne i) ≠
        Projectivization.mk K ![α j, β j] (hvec2_ne j) := by
    intro i j hij heq
    rw [Projectivization.mk_eq_mk_iff'] at heq
    obtain ⟨t, ht⟩ := heq
    have ht0 : t * α j = α i := by simpa using congrFun ht 0
    have ht1 : t * β j = β i := by simpa using congrFun ht 1
    apply hpair hij
    rw [← (p i).mk_rep, ← (p j).mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨t, ?_⟩
    rw [← hαβ i, ← hαβ j, ← ht0, ← ht1]
    module
  obtain ⟨_, Q, hQhom, hPQ⟩ :=
    binaryForm_dvd_of_pairwise_ne n n hPhom hP0 α β hne_or hvec2_ne hroot hpair2
  simp only [Nat.sub_self] at hQhom
  have hC := isHomogeneous_zero_eq_C hQhom
  let c₀ : K := Q.coeff 0
  have hC' : Q = MvPolynomial.C c₀ := hC
  have hc0 : c₀ ≠ 0 := fun hc ↦ hP0 (by rw [hPQ, hC', hc, map_zero, mul_zero])
  refine isLineIntersections_iff_exists_basis.mpr ⟨hmem, u, v, hu, hv, huv, ha,
    c₀, α, β, hvec_ne, hc0, fun i ↦ ?_, ?_⟩
  · conv_lhs => rw [← (p i).mk_rep]
    exact (Projectivization.mk_eq_mk_iff' K _ _ (p i).rep_ne_zero (hvec_ne i)).mpr
      ⟨1, by rw [one_smul, hαβ i]⟩
  · rw [hPQ, hC', mul_comm]

end LineIntersections

/-- Over an algebraically closed field `K`, any degree-`n` plane curve `F` without `a` as a
component meets `a` in `n` points counted with multiplicity. -/
theorem exists_isLineIntersections_of_isAlgClosed ⦃K : Type*⦄ [Field K] [IsAlgClosed K]
    {a : ℙ K (Fin 3 → K)} {F : MvPolynomial (Fin 3) K} {n : ℕ} (hF : F.IsHomogeneous n)
    (hna : ¬ IsLineComponent a F) :
    ∃ p : Fin n → ℙ K (Fin 3 → K), IsLineIntersections a F p := by
  obtain ⟨u, v, hu, hv, huv, ha⟩ := exists_joinLine_eq a
  have hP0 : restrictToLine u v F ≠ 0 := by
    intro h0; exact hna (ha ▸ (restrictToLine_eq_zero_iff_isLineComponent hu hv huv F).mp h0)
  have hPhom : (restrictToLine u v F).IsHomogeneous n := isHomogeneous_restrictToLine hF
  obtain ⟨c, α, β, hc, hne_or, hfac⟩ := binaryForm_splits_of_isAlgClosed n _ hPhom hP0
  have hli : LinearIndependent K ![u, v] := by
    rw [LinearIndependent.pair_iff' hu]
    intro t ht; apply huv; rw [eq_comm, Projectivization.mk_eq_mk_iff']; exact ⟨t, ht⟩
  have hvec_ne : ∀ i, α i • u + β i • v ≠ 0 := fun i h0 ↦ by
    have hcoeff := Fintype.linearIndependent_iff.mp hli ![α i, β i]
      (by simpa [Fin.sum_univ_two] using h0)
    rcases hne_or i with hα | hβ
    · exact hα (hcoeff 0)
    · exact hβ (hcoeff 1)
  let p : Fin n → ℙ K (Fin 3 → K) :=
    fun i ↦ Projectivization.mk K (α i • u + β i • v) (hvec_ne i)
  refine ⟨p, isLineIntersections_iff_exists_basis.mpr ⟨fun i ↦ ?_, u, v, hu, hv, huv, ha,
    c, α, β, hvec_ne, hc, fun i ↦ rfl, hfac⟩⟩
  have hmem_u : Projectivization.mk K u hu ∈ dualLine a :=
    ha ▸ left_mem_dualLine_joinLine huv
  have hmem_v : Projectivization.mk K v hv ∈ dualLine a :=
    ha ▸ right_mem_dualLine_joinLine huv
  have hv_mem : α i • u + β i • v ∈ (dualLine a).submodule :=
    (dualLine a).submodule.add_mem
      ((dualLine a).submodule.smul_mem _
        ((Projectivization.Subspace.mem_submodule_iff (dualLine a) hu).mpr hmem_u))
      ((dualLine a).submodule.smul_mem _
        ((Projectivization.Subspace.mem_submodule_iff (dualLine a) hv).mpr hmem_v))
  exact (Projectivization.Subspace.mem_submodule_iff (dualLine a) (hvec_ne i)).mp hv_mem

section CharacteristicRatios

variable {K : Type*} [Field K]

private lemma cross3_add_left (x y z : Fin 3 → K) :
    cross3 (x + y) z = cross3 x z + cross3 y z := by
  ext i; fin_cases i <;> simp [cross3_def] <;> ring

private lemma cross3_add_right (x y z : Fin 3 → K) :
    cross3 x (y + z) = cross3 x y + cross3 x z := by
  ext i; fin_cases i <;> simp [cross3_def] <;> ring

private lemma cross3_smul_left (c : K) (x y : Fin 3 → K) :
    cross3 (c • x) y = c • cross3 x y := by
  ext i; fin_cases i <;> simp [cross3_def] <;> ring

private lemma cross3_smul_right (c : K) (x y : Fin 3 → K) :
    cross3 x (c • y) = c • cross3 x y := by
  ext i; fin_cases i <;> simp [cross3_def] <;> ring

private lemma cross3_self (x : Fin 3 → K) : cross3 x x = 0 := by
  ext i; fin_cases i <;> simp [cross3_def] <;> ring

private lemma cross3_linearComb_left (u v : Fin 3 → K) (a b : K) :
    cross3 (a • u + b • v) v = a • cross3 u v := by
  rw [cross3_add_left, cross3_smul_left, cross3_smul_left, cross3_self, smul_zero, add_zero]

private lemma cross3_linearComb_right (u v : Fin 3 → K) (a b : K) :
    cross3 u (a • u + b • v) = b • cross3 u v := by
  rw [cross3_add_right, cross3_smul_right, cross3_smul_right, cross3_self, smul_zero, zero_add]

private lemma linearIndependent_of_mk_ne {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) :
    LinearIndependent K ![u, v] := by
  rw [LinearIndependent.pair_iff' hu]
  intro t ht
  apply huv
  rw [eq_comm, Projectivization.mk_eq_mk_iff']
  exact ⟨t, ht⟩

private lemma cross3_ne_zero_of_mk_ne {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) :
    cross3 u v ≠ 0 :=
  cross3_ne_zero_iff_linearIndependent.mpr (linearIndependent_of_mk_ne hu hv huv)

/-- Coordinate ratio `b / a` of a point `p = [a • u + b • v]` on `(u, v)` with respect to the
basis vectors `u, v : Fin 3 → K`, computed invariantly via `cross3` ratios. -/
noncomputable def coordRatio (u v : Fin 3 → K) (p : ℙ K (Fin 3 → K)) : K :=
  @dite K (∃ k : Fin 3, cross3 u v k ≠ 0) (Classical.propDecidable _)
    (fun h ↦
      let k := Classical.choose h
      cross3 u p.rep k / cross3 p.rep v k)
    (fun _ ↦ 0)

/-- Unfolding equation for `coordRatio`. -/
theorem coordRatio_def (u v : Fin 3 → K) (p : ℙ K (Fin 3 → K)) :
    coordRatio u v p =
      @dite K (∃ k : Fin 3, cross3 u v k ≠ 0) (Classical.propDecidable _)
        (fun h ↦
          let k := Classical.choose h
          cross3 u p.rep k / cross3 p.rep v k)
        (fun _ ↦ 0) := by
  rfl

/-- On `[a • u + b • v]`, the coordinate ratio `coordRatio u v` equals `b / a` for any `a, b : K`
(with `b / 0 = 0` at `[v]`). -/
theorem coordRatio_mk {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) (a b : K)
    (hne : a • u + b • v ≠ 0) :
    coordRatio u v (Projectivization.mk K (a • u + b • v) hne) = b / a := by
  have hcross : cross3 u v ≠ 0 := cross3_ne_zero_of_mk_ne hu hv huv
  have hex : ∃ k : Fin 3, cross3 u v k ≠ 0 := Function.ne_iff.mp hcross
  rw [coordRatio_def]
  split_ifs
  have hk : cross3 u v (Classical.choose hex) ≠ 0 := Classical.choose_spec hex
  obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep K (a • u + b • v) hne
  have hrep : (Projectivization.mk K (a • u + b • v) hne).rep =
      ((t : K) * a) • u + ((t : K) * b) • v := by
    rw [← ht, Units.smul_def, smul_add, smul_smul, smul_smul]
  rw [hrep, cross3_linearComb_right, cross3_linearComb_left]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases ha : a = 0
  · simp [ha]
  · field_simp [t.ne_zero, ha, hk]

/-- The submodule underlying `dualLine (joinLine huv)` for `u, v` is `Submodule.span K {u, v}`. -/
theorem submodule_dualLine_joinLine_mk {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) :
    (dualLine (joinLine huv)).submodule = Submodule.span K {u, v} :=
  Projectivization.line_unique' hu hv (linearIndependent_of_mk_ne hu hv huv)
    (dualLine (joinLine huv)).submodule (finrank_submodule_dualLine (joinLine huv))
    ((Projectivization.Subspace.mem_submodule_iff _ hu).mpr (left_mem_dualLine_joinLine huv))
    ((Projectivization.Subspace.mem_submodule_iff _ hv).mpr (right_mem_dualLine_joinLine huv))

/-- Any point `p` on `dualLine (joinLine huv)` has representative `p.rep = a • u + b • v`. -/
theorem exists_rep_eq_smul_add_smul {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) {p : ℙ K (Fin 3 → K)}
    (hp : p ∈ dualLine (joinLine huv)) :
    ∃ a b : K, a • u + b • v = p.rep := by
  have hmem : p.rep ∈ Submodule.span K {u, v} := by
    rw [← submodule_dualLine_joinLine_mk hu hv huv,
      Projectivization.Subspace.mem_submodule_iff _ p.rep_ne_zero, Projectivization.mk_rep]
    exact hp
  exact Submodule.mem_span_pair.mp hmem

/-- If `p ∈ dualLine (joinLine huv)` is distinct from both `[u]` and `[v]`, then
`coordRatio u v p ≠ 0`. -/
theorem coordRatio_ne_zero {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) {p : ℙ K (Fin 3 → K)}
    (hp : p ∈ dualLine (joinLine huv)) (hpu : p ≠ Projectivization.mk K u hu)
    (hpv : p ≠ Projectivization.mk K v hv) :
    coordRatio u v p ≠ 0 := by
  obtain ⟨a, b, hab⟩ := exists_rep_eq_smul_add_smul hu hv huv hp
  have ha : a ≠ 0 := by
    intro ha0
    apply hpv
    rw [← p.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨b, ?_⟩
    rw [← hab, ha0, zero_smul, zero_add]
  have hb : b ≠ 0 := by
    intro hb0
    apply hpu
    rw [← p.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨a, ?_⟩
    rw [← hab, hb0, zero_smul, add_zero]
  have hne : a • u + b • v ≠ 0 := hab ▸ p.rep_ne_zero
  have hp_eq : p = Projectivization.mk K (a • u + b • v) hne := by
    rw [← p.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, hab]⟩
  rw [hp_eq, coordRatio_mk hu hv huv a b hne]
  exact div_ne_zero hb ha

/-- Scaling the basis vectors `(u, v)` by nonzero constants `(c₁, c₂)` rescales `coordRatio` by
`c₁ / c₂` on `dualLine (joinLine huv)` away from `[v]`. -/
theorem coordRatio_smul {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) {c₁ c₂ : K}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) {p : ℙ K (Fin 3 → K)}
    (hp : p ∈ dualLine (joinLine huv)) (hpv : p ≠ Projectivization.mk K v hv) :
    coordRatio (c₁ • u) (c₂ • v) p = (c₁ / c₂) * coordRatio u v p := by
  obtain ⟨a, b, hab⟩ := exists_rep_eq_smul_add_smul hu hv huv hp
  have hu' : c₁ • u ≠ 0 := smul_ne_zero hc₁ hu
  have hv' : c₂ • v ≠ 0 := smul_ne_zero hc₂ hv
  have huv' : Projectivization.mk K (c₁ • u) hu' ≠ Projectivization.mk K (c₂ • v) hv' := by
    intro h
    apply huv
    rw [Projectivization.mk_eq_mk_iff'] at h ⊢
    obtain ⟨t, ht⟩ := h
    refine ⟨c₁⁻¹ * (t * c₂), ?_⟩
    rw [← smul_smul, ← smul_smul, ht, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
  have hne : a • u + b • v ≠ 0 := hab ▸ p.rep_ne_zero
  have hcomb : (a / c₁) • (c₁ • u) + (b / c₂) • (c₂ • v) = a • u + b • v := by
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ hc₁, div_mul_cancel₀ _ hc₂]
  have hne' : (a / c₁) • (c₁ • u) + (b / c₂) • (c₂ • v) ≠ 0 := hcomb ▸ hne
  have hp1 : p = Projectivization.mk K (a • u + b • v) hne := by
    rw [← p.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, hab]⟩
  have hp2 : p = Projectivization.mk K ((a / c₁) • (c₁ • u) + (b / c₂) • (c₂ • v)) hne' := by
    rw [hp1, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, hcomb]⟩
  have ha : a ≠ 0 := by
    intro ha0
    apply hpv
    rw [hp1, Projectivization.mk_eq_mk_iff']
    exact ⟨b, by simp [ha0]⟩
  conv_lhs => rw [hp2]
  conv_rhs => rw [hp1]
  rw [coordRatio_mk hu' hv' huv', coordRatio_mk hu hv huv]
  field_simp [hc₁, hc₂, ha]

/-- Swapping `u` and `v` inverts `coordRatio` on `dualLine (joinLine huv)` away from `[u]` and
`[v]`. -/
theorem coordRatio_swap {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) {p : ℙ K (Fin 3 → K)}
    (hp : p ∈ dualLine (joinLine huv)) (hpu : p ≠ Projectivization.mk K u hu)
    (hpv : p ≠ Projectivization.mk K v hv) :
    coordRatio v u p = (coordRatio u v p)⁻¹ := by
  obtain ⟨a, b, hab⟩ := exists_rep_eq_smul_add_smul hu hv huv hp
  have hne : a • u + b • v ≠ 0 := hab ▸ p.rep_ne_zero
  have hne' : b • v + a • u ≠ 0 := by rwa [add_comm]
  have hp1 : p = Projectivization.mk K (a • u + b • v) hne := by
    rw [← p.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, hab]⟩
  have hp2 : p = Projectivization.mk K (b • v + a • u) hne' := by
    rw [hp1, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, add_comm]⟩
  have ha : a ≠ 0 := fun ha0 ↦ hpv <| by
    rw [hp1, Projectivization.mk_eq_mk_iff']; exact ⟨b, by simp [ha0]⟩
  have hb : b ≠ 0 := fun hb0 ↦ hpu <| by
    rw [hp1, Projectivization.mk_eq_mk_iff']; exact ⟨a, by simp [hb0]⟩
  conv_lhs => rw [hp2]
  conv_rhs => rw [hp1]
  rw [coordRatio_mk hv hu huv.symm, coordRatio_mk hu hv huv, inv_div]

/-- Characteristic ratio `[u, v; p_0, ..., p_{k-1}]` of a family `p : Fin k → ℙ²`
with respect to basis vectors `u, v : Fin 3 → K`. -/
noncomputable def characteristicRatio (u v : Fin 3 → K) {k : ℕ}
    (p : Fin k → ℙ K (Fin 3 → K)) : K :=
  ∏ i : Fin k, coordRatio u v (p i)

/-- Unfolding equation for `characteristicRatio`. -/
theorem characteristicRatio_def (u v : Fin 3 → K) {k : ℕ} (p : Fin k → ℙ K (Fin 3 → K)) :
    characteristicRatio u v p = ∏ i : Fin k, coordRatio u v (p i) := by
  rfl

/-- Explicit formula for `characteristicRatio` on `p i = [a i • u + b i • v]` away from `[v]`
(`∀ i, a i ≠ 0`). -/
theorem characteristicRatio_mk {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) {k : ℕ}
    (a b : Fin k → K) (_ha : ∀ i, a i ≠ 0) (hne : ∀ i, a i • u + b i • v ≠ 0) :
    characteristicRatio u v (fun i ↦ Projectivization.mk K (a i • u + b i • v) (hne i)) =
      (∏ i : Fin k, b i) / (∏ i : Fin k, a i) := by
  simp only [characteristicRatio_def, coordRatio_mk hu hv huv, Finset.prod_div_distrib]

/-- Concatenating two families multiplies their characteristic ratios. -/
theorem characteristicRatio_append (u v : Fin 3 → K) {m n : ℕ}
    (p : Fin m → ℙ K (Fin 3 → K)) (q : Fin n → ℙ K (Fin 3 → K)) :
    characteristicRatio u v (Fin.append p q) =
      characteristicRatio u v p * characteristicRatio u v q := by
  simp only [characteristicRatio_def, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Rescaling the basis vectors `(u, v)` by `(c₁, c₂)` rescales `characteristicRatio` by
`(c₁ / c₂) ^ k` when no point equals `[v]`. -/
theorem characteristicRatio_smul {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) {c₁ c₂ : K}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) {k : ℕ} {p : Fin k → ℙ K (Fin 3 → K)}
    (hp : ∀ i, p i ∈ dualLine (joinLine huv))
    (hpv : ∀ i, p i ≠ Projectivization.mk K v hv) :
    characteristicRatio (c₁ • u) (c₂ • v) p =
      (c₁ / c₂) ^ k * characteristicRatio u v p := by
  simp only [characteristicRatio_def]
  calc ∏ i : Fin k, coordRatio (c₁ • u) (c₂ • v) (p i)
      = ∏ i : Fin k, ((c₁ / c₂) * coordRatio u v (p i)) :=
          Finset.prod_congr rfl fun i _ ↦ coordRatio_smul hu hv huv hc₁ hc₂ (hp i) (hpv i)
    _ = (c₁ / c₂) ^ k * ∏ i : Fin k, coordRatio u v (p i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Projective cross-ratio of four collinear points `u, v, p₁, p₂`, expressed as the
quotient of their coordinate ratios. -/
noncomputable def projectiveCrossRatio (u v : Fin 3 → K) (p₁ p₂ : ℙ K (Fin 3 → K)) : K :=
  coordRatio u v p₂ / coordRatio u v p₁

/-- Unfolding equation for `projectiveCrossRatio`. -/
theorem projectiveCrossRatio_def (u v : Fin 3 → K) (p₁ p₂ : ℙ K (Fin 3 → K)) :
    projectiveCrossRatio u v p₁ p₂ = coordRatio u v p₂ / coordRatio u v p₁ := by
  rfl

/-- Explicit coordinate formula `(a₁ * b₂) / (a₂ * b₁)` for `projectiveCrossRatio` when `p₁, p₂`
are distinct from `[u]` and `[v]`. -/
theorem projectiveCrossRatio_mk {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    (a₁ b₁ a₂ b₂ : K) (_ha₁ : a₁ ≠ 0) (_hb₁ : b₁ ≠ 0) (_ha₂ : a₂ ≠ 0) (_hb₂ : b₂ ≠ 0)
    (hne₁ : a₁ • u + b₁ • v ≠ 0) (hne₂ : a₂ • u + b₂ • v ≠ 0) :
    projectiveCrossRatio u v
        (Projectivization.mk K (a₁ • u + b₁ • v) hne₁)
        (Projectivization.mk K (a₂ • u + b₂ • v) hne₂) =
      (a₁ * b₂) / (a₂ * b₁) := by
  rw [projectiveCrossRatio_def, coordRatio_mk hu hv huv, coordRatio_mk hu hv huv,
    div_div_div_eq, mul_comm b₂ a₁, mul_comm a₂ b₁]

/-- Vieta's line-curve ratio formula: for a degree-`n` curve `F` meeting line `a = (u, v)` in `p`
with `[v] ∉ curveZeroLocus F`, `characteristicRatio u v p = (-1)^n * (F(u) / F(v))`. -/
theorem characteristicRatio_of_isLineIntersections {a : ℙ K (Fin 3 → K)}
    {F : MvPolynomial (Fin 3) K} {n : ℕ} (hF : F.IsHomogeneous n)
    {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    (ha : a = joinLine huv) (hv_not : Projectivization.mk K v hv ∉ curveZeroLocus F)
    {p : Fin n → ℙ K (Fin 3 → K)} (hp : IsLineIntersections a F p) :
    characteristicRatio u v p = (-1 : K) ^ n * (MvPolynomial.eval u F / MvPolynomial.eval v F) := by
  obtain ⟨c, α, β, hne, hc, hpeq, hfac⟩ := hp.2 u v hu hv huv ha
  have hev_u : MvPolynomial.eval u F = c * ∏ i : Fin n, β i := by
    have h1 := congrArg (MvPolynomial.eval ![1, 0]) hfac
    rw [eval_restrictToLine, one_smul, zero_smul, add_zero] at h1
    simpa [map_mul, map_prod, map_sub] using h1
  have hev_v : MvPolynomial.eval v F = c * (-1 : K) ^ n * ∏ i : Fin n, α i := by
    have h1 := congrArg (MvPolynomial.eval ![0, 1]) hfac
    rw [eval_restrictToLine, zero_smul, one_smul, zero_add] at h1
    simp only [map_mul, map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_sub,
      Finset.prod_neg, Finset.card_univ, Fintype.card_fin] at h1
    rw [h1, mul_assoc]
  have hv_ne : MvPolynomial.eval v F ≠ 0 := by
    rw [ne_eq, ← mem_curveZeroLocus_mk_iff hF hv]
    exact hv_not
  have hprod_α : (∏ i : Fin n, α i) ≠ 0 := by
    intro h0
    apply hv_ne
    rw [hev_v, h0, mul_zero]
  have hα_ne : ∀ i, α i ≠ 0 := fun i ↦ Finset.prod_ne_zero_iff.mp hprod_α i (Finset.mem_univ i)
  have hrat : characteristicRatio u v p = (∏ i : Fin n, β i) / (∏ i : Fin n, α i) := by
    have hp_fun : p = fun i ↦ Projectivization.mk K (α i • u + β i • v) (hne i) := funext hpeq
    rw [hp_fun, characteristicRatio_mk hu hv huv α β hα_ne hne]
  rw [hrat, hev_u, hev_v]
  have hpow_ne : (-1 : K) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)
  field_simp [hc, hprod_α, hpow_ne]

/-- Cyclic triangle characteristic product `[u, v; p_a] * [v, w; p_b] * [w, u; p_c]` for
non-concurrent lines `a, b, c` with vertices `u = <c, a>`, `v = <a, b>`, `w = <b, c>`. -/
noncomputable def triangleCharacteristicProduct {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) {n : ℕ}
    (p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)) : K :=
  let hne := pairwise_ne_of_not_isConcurrent hnc
  let u := meetPoint hne.2.2
  let v := meetPoint hne.1
  let w := meetPoint hne.2.1
  characteristicRatio u.rep v.rep p_a *
    characteristicRatio v.rep w.rep p_b *
    characteristicRatio w.rep u.rep p_c

/-- Unfolding equation for `triangleCharacteristicProduct`. -/
theorem triangleCharacteristicProduct_def {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) {n : ℕ}
    (p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)) :
    triangleCharacteristicProduct hnc p_a p_b p_c =
      let hne := pairwise_ne_of_not_isConcurrent hnc
      let u := meetPoint hne.2.2
      let v := meetPoint hne.1
      let w := meetPoint hne.2.1
      characteristicRatio u.rep v.rep p_a *
        characteristicRatio v.rep w.rep p_b *
        characteristicRatio w.rep u.rep p_c := by
  rfl

private lemma joinLine_reps_eq_sides {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) :
    let hne := pairwise_ne_of_not_isConcurrent hnc
    let u := meetPoint hne.2.2
    let v := meetPoint hne.1
    let w := meetPoint hne.2.1
    ∃ (huv : Projectivization.mk K u.rep u.rep_ne_zero ≠
          Projectivization.mk K v.rep v.rep_ne_zero)
      (hvw : Projectivization.mk K v.rep v.rep_ne_zero ≠
          Projectivization.mk K w.rep w.rep_ne_zero)
      (hwu : Projectivization.mk K w.rep w.rep_ne_zero ≠
          Projectivization.mk K u.rep u.rep_ne_zero),
      a = joinLine huv ∧ b = joinLine hvw ∧ c = joinLine hwu := by
  intro hne u v w
  have hvne := triangle_vertices_pairwise_ne hnc
  have huv : Projectivization.mk K u.rep u.rep_ne_zero ≠
      Projectivization.mk K v.rep v.rep_ne_zero := by
    simpa [Projectivization.mk_rep] using hvne.1
  have hvw : Projectivization.mk K v.rep v.rep_ne_zero ≠
      Projectivization.mk K w.rep w.rep_ne_zero := by
    simpa [Projectivization.mk_rep] using hvne.2.1
  have hwu : Projectivization.mk K w.rep w.rep_ne_zero ≠
      Projectivization.mk K u.rep u.rep_ne_zero := by
    simpa [Projectivization.mk_rep] using hvne.2.2
  refine ⟨huv, hvw, hwu, ?_, ?_, ?_⟩
  · exact eq_joinLine_of_mem huv
      (by simpa [Projectivization.mk_rep] using meetPoint_mem_right hne.2.2)
      (by simpa [Projectivization.mk_rep] using meetPoint_mem_left hne.1)
  · exact eq_joinLine_of_mem hvw
      (by simpa [Projectivization.mk_rep] using meetPoint_mem_right hne.1)
      (by simpa [Projectivization.mk_rep] using meetPoint_mem_left hne.2.1)
  · exact eq_joinLine_of_mem hwu
      (by simpa [Projectivization.mk_rep] using meetPoint_mem_right hne.2.1)
      (by simpa [Projectivization.mk_rep] using meetPoint_mem_left hne.2.2)

/-- Independence of `triangleCharacteristicProduct` from the choice of nonzero homogeneous
representatives `u₀, v₀, w₀` of the triangle vertices, for points avoiding the triangle vertices. -/
theorem triangleCharacteristicProduct_eq_of_reps {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {n : ℕ} {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)}
    (hpa : ∀ i, p_a i ∈ dualLine a) (hpb : ∀ i, p_b i ∈ dualLine b)
    (hpc : ∀ i, p_c i ∈ dualLine c)
    (_hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (_hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (_hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2) :
    characteristicRatio u₀ v₀ p_a *
      characteristicRatio v₀ w₀ p_b *
      characteristicRatio w₀ u₀ p_c =
      triangleCharacteristicProduct hnc p_a p_b p_c := by
  let hne := pairwise_ne_of_not_isConcurrent hnc
  let u := meetPoint hne.2.2
  let v := meetPoint hne.1
  let w := meetPoint hne.2.1
  rw [u.submodule_eq, Submodule.mem_span_singleton] at hu₀_mem
  rw [v.submodule_eq, Submodule.mem_span_singleton] at hv₀_mem
  rw [w.submodule_eq, Submodule.mem_span_singleton] at hw₀_mem
  obtain ⟨c₁, hc₁_eq⟩ := hu₀_mem
  obtain ⟨c₂, hc₂_eq⟩ := hv₀_mem
  obtain ⟨c₃, hc₃_eq⟩ := hw₀_mem
  have hc₁ : c₁ ≠ 0 := fun h ↦ hu₀ (by simp [← hc₁_eq, h])
  have hc₂ : c₂ ≠ 0 := fun h ↦ hv₀ (by simp [← hc₂_eq, h])
  have hc₃ : c₃ ≠ 0 := fun h ↦ hw₀ (by simp [← hc₃_eq, h])
  obtain ⟨huv, hvw, hwu, ha, hb, hc⟩ := joinLine_reps_eq_sides hnc
  rw [← hc₁_eq, ← hc₂_eq, ← hc₃_eq]
  rw [characteristicRatio_smul u.rep_ne_zero v.rep_ne_zero huv hc₁ hc₂
      (fun i ↦ ha ▸ hpa i) (fun i ↦ by simpa [v, Projectivization.mk_rep] using hpa_v i),
    characteristicRatio_smul v.rep_ne_zero w.rep_ne_zero hvw hc₂ hc₃
      (fun i ↦ hb ▸ hpb i) (fun i ↦ by simpa [w, Projectivization.mk_rep] using hpb_w i),
    characteristicRatio_smul w.rep_ne_zero u.rep_ne_zero hwu hc₃ hc₁
      (fun i ↦ hc ▸ hpc i) (fun i ↦ by simpa [u, Projectivization.mk_rep] using hpc_u i)]
  rw [triangleCharacteristicProduct_def]
  have hprod : (c₁ / c₂) ^ n * (c₂ / c₃) ^ n * (c₃ / c₁) ^ n = 1 := by
    rw [← mul_pow, ← mul_pow]
    have h1 : c₁ / c₂ * (c₂ / c₃) * (c₃ / c₁) = 1 := by field_simp [hc₁, hc₂, hc₃]
    rw [h1, one_pow]
  calc ((c₁ / c₂) ^ n * characteristicRatio u.rep v.rep p_a) *
        ((c₂ / c₃) ^ n * characteristicRatio v.rep w.rep p_b) *
        ((c₃ / c₁) ^ n * characteristicRatio w.rep u.rep p_c)
      = ((c₁ / c₂) ^ n * (c₂ / c₃) ^ n * (c₃ / c₁) ^ n) *
          (characteristicRatio u.rep v.rep p_a *
            characteristicRatio v.rep w.rep p_b *
            characteristicRatio w.rep u.rep p_c) := by ring
    _ = _ := by rw [hprod, one_mul]

end CharacteristicRatios

section LineInvariant

variable {K : Type*} [Field K]

private lemma det_of_triangle_comb {u₀ v₀ w₀ : Fin 3 → K}
    (a₁ b₁ a₂ b₂ a₃ b₃ : K) :
    Matrix.det (Matrix.of ![a₁ • u₀ + b₁ • v₀, a₂ • v₀ + b₂ • w₀, a₃ • w₀ + b₃ • u₀]) =
      (a₁ * a₂ * a₃ + b₁ * b₂ * b₃) * Matrix.det (Matrix.of ![u₀, v₀, w₀]) := by
  have hmul : Matrix.of ![a₁ • u₀ + b₁ • v₀, a₂ • v₀ + b₂ • w₀, a₃ • w₀ + b₃ • u₀] =
      Matrix.of ![![a₁, b₁, 0], ![0, a₂, b₂], ![b₃, 0, a₃]] * Matrix.of ![u₀, v₀, w₀] := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_three, add_comm]
  rw [hmul, Matrix.det_mul, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Helper: given non-concurrent `a, b, c` and nonzero vertex reps `u₀, v₀, w₀`, any three
points `P ∈ dualLine a, Q ∈ dualLine b, R ∈ dualLine c` have `{P, Q, R}` collinear if and only if
their coordinate expansion `P = [a₁ u₀ + b₁ v₀], Q = [a₂ v₀ + b₂ w₀], R = [a₃ w₀ + b₃ u₀]`
satisfies `a₁ * a₂ * a₃ + b₁ * b₂ * b₃ = 0`. -/
private lemma isCollinear_triangle_coeffs_iff {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {a₁ b₁ a₂ b₂ a₃ b₃ : K}
    (h₁ : a₁ • u₀ + b₁ • v₀ ≠ 0) (h₂ : a₂ • v₀ + b₂ • w₀ ≠ 0) (h₃ : a₃ • w₀ + b₃ • u₀ ≠ 0) :
    Projectivization.IsCollinear
        ({Projectivization.mk K (a₁ • u₀ + b₁ • v₀) h₁,
          Projectivization.mk K (a₂ • v₀ + b₂ • w₀) h₂,
          Projectivization.mk K (a₃ • w₀ + b₃ • u₀) h₃} : Set (ℙ K (Fin 3 → K))) ↔
      a₁ * a₂ * a₃ + b₁ * b₂ * b₃ = 0 := by
  rw [isCollinear_triple_mk_iff h₁ h₂ h₃, det_of_triangle_comb]
  have hli := linearIndependent_reps_of_not_isConcurrent hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  have hdet_ne : Matrix.det (Matrix.of ![u₀, v₀, w₀]) ≠ 0 := by
    intro h0
    obtain ⟨g, hg0, hmul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have hlin : ∑ i : Fin 3, g i • ![u₀, v₀, w₀] i = 0 := funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hmul j
    have hg' := Fintype.linearIndependent_iff.mp hli g hlin
    exact hg0 (funext hg')
  simp [hdet_ne]

private lemma triangle_rep_mk_ne {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    ∃ (huv : Projectivization.mk K u₀ hu₀ ≠ Projectivization.mk K v₀ hv₀)
      (hvw : Projectivization.mk K v₀ hv₀ ≠ Projectivization.mk K w₀ hw₀)
      (hwu : Projectivization.mk K w₀ hw₀ ≠ Projectivization.mk K u₀ hu₀),
      a = joinLine huv ∧ b = joinLine hvw ∧ c = joinLine hwu := by
  have hvne := triangle_vertices_pairwise_ne hnc
  have hu_eq := mk_eq_of_mem_submodule hu₀ hu₀_mem
  have hv_eq := mk_eq_of_mem_submodule hv₀ hv₀_mem
  have hw_eq := mk_eq_of_mem_submodule hw₀ hw₀_mem
  have huv : Projectivization.mk K u₀ hu₀ ≠ Projectivization.mk K v₀ hv₀ := by
    rw [hu_eq, hv_eq]; exact hvne.1
  have hvw : Projectivization.mk K v₀ hv₀ ≠ Projectivization.mk K w₀ hw₀ := by
    rw [hv_eq, hw_eq]; exact hvne.2.1
  have hwu : Projectivization.mk K w₀ hw₀ ≠ Projectivization.mk K u₀ hu₀ := by
    rw [hw_eq, hu_eq]; exact hvne.2.2
  refine ⟨huv, hvw, hwu, ?_, ?_, ?_⟩
  · exact eq_joinLine_of_mem huv
      (hu_eq ▸ meetPoint_mem_right (pairwise_ne_of_not_isConcurrent hnc).2.2)
      (hv_eq ▸ meetPoint_mem_left (pairwise_ne_of_not_isConcurrent hnc).1)
  · exact eq_joinLine_of_mem hvw
      (hv_eq ▸ meetPoint_mem_right (pairwise_ne_of_not_isConcurrent hnc).1)
      (hw_eq ▸ meetPoint_mem_left (pairwise_ne_of_not_isConcurrent hnc).2.1)
  · exact eq_joinLine_of_mem hwu
      (hw_eq ▸ meetPoint_mem_right (pairwise_ne_of_not_isConcurrent hnc).2.1)
      (hu_eq ▸ meetPoint_mem_left (pairwise_ne_of_not_isConcurrent hnc).2.2)

/-- Helper: decomposing a point `p ∈ dualLine a` on side `a = (u, v)` with `p ≠ v` gives
`a₁ ≠ 0` and `p = [a₁ • u₀ + b₁ • v₀]`. -/
private lemma exists_triangle_side_coords {u₀ v₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (huv : Projectivization.mk K u₀ hu₀ ≠ Projectivization.mk K v₀ hv₀) {p : ℙ K (Fin 3 → K)}
    (hp : p ∈ dualLine (joinLine huv)) :
    ∃ a₁ b₁ : K, ∃ hne : a₁ • u₀ + b₁ • v₀ ≠ 0,
      p = Projectivization.mk K (a₁ • u₀ + b₁ • v₀) hne ∧
      (p ≠ Projectivization.mk K v₀ hv₀ → a₁ ≠ 0) := by
  obtain ⟨a₁, b₁, hab⟩ := exists_rep_eq_smul_add_smul hu₀ hv₀ huv hp
  have hne : a₁ • u₀ + b₁ • v₀ ≠ 0 := hab ▸ p.rep_ne_zero
  have hp_eq : p = Projectivization.mk K (a₁ • u₀ + b₁ • v₀) hne := by
    rw [← p.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, hab]⟩
  refine ⟨a₁, b₁, hne, hp_eq, fun hpv ha0 ↦ hpv ?_⟩
  rw [hp_eq, Projectivization.mk_eq_mk_iff']
  exact ⟨b₁, by rw [ha0, zero_smul, zero_add]⟩

/-- Menelaus / line invariant (coordinate-ratio form): if a line `l` cuts non-concurrent lines
`a, b, c` at `P = <l, a>`, `Q = <l, b>`, `R = <l, c>` without passing through the triangle
vertices `u = <c, a>`, `v = <a, b>`, `w = <b, c>`, then
`coordRatio u₀ v₀ P * coordRatio v₀ w₀ Q * coordRatio w₀ u₀ R = -1`. -/
theorem line_coordRatio_mul_eq_neg_one {a b c l : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    (hla : l ≠ a) (hlb : l ≠ b) (hlc : l ≠ c)
    (hu_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ dualLine l)
    (hv_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ dualLine l)
    (hw_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ dualLine l)
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    coordRatio u₀ v₀ (meetPoint hla) *
      coordRatio v₀ w₀ (meetPoint hlb) *
      coordRatio w₀ u₀ (meetPoint hlc) = -1 := by
  obtain ⟨huv, hvw, hwu, ha, hb, hc⟩ :=
    triangle_rep_mk_ne hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  have hP_ne_v : meetPoint hla ≠ Projectivization.mk K v₀ hv₀ := by
    rw [mk_eq_of_mem_submodule hv₀ hv₀_mem]
    intro h
    exact hv_not (h ▸ meetPoint_mem_left hla)
  have hQ_ne_w : meetPoint hlb ≠ Projectivization.mk K w₀ hw₀ := by
    rw [mk_eq_of_mem_submodule hw₀ hw₀_mem]
    intro h
    exact hw_not (h ▸ meetPoint_mem_left hlb)
  have hR_ne_u : meetPoint hlc ≠ Projectivization.mk K u₀ hu₀ := by
    rw [mk_eq_of_mem_submodule hu₀ hu₀_mem]
    intro h
    exact hu_not (h ▸ meetPoint_mem_left hlc)
  have hPa : meetPoint hla ∈ dualLine (joinLine huv) := ha ▸ meetPoint_mem_right hla
  have hQb : meetPoint hlb ∈ dualLine (joinLine hvw) := hb ▸ meetPoint_mem_right hlb
  have hRc : meetPoint hlc ∈ dualLine (joinLine hwu) := hc ▸ meetPoint_mem_right hlc
  obtain ⟨a₁, b₁, h₁, hP_eq, ha₁_ne⟩ := exists_triangle_side_coords hu₀ hv₀ huv hPa
  obtain ⟨a₂, b₂, h₂, hQ_eq, ha₂_ne⟩ := exists_triangle_side_coords hv₀ hw₀ hvw hQb
  obtain ⟨a₃, b₃, h₃, hR_eq, ha₃_ne⟩ := exists_triangle_side_coords hw₀ hu₀ hwu hRc
  have hcol : Projectivization.IsCollinear
      ({meetPoint hla, meetPoint hlb, meetPoint hlc} : Set (ℙ K (Fin 3 → K))) := by
    refine ⟨dualLine l, inferInstance, (finrank_submodule_dualLine l).le, fun q hq ↦ ?_⟩
    rcases hq with rfl | rfl | rfl
    · exact meetPoint_mem_left hla
    · exact meetPoint_mem_left hlb
    · exact meetPoint_mem_left hlc
  rw [hP_eq, hQ_eq, hR_eq] at hcol
  have hdet0 := (isCollinear_triangle_coeffs_iff hnc hu₀ hv₀ hw₀
    hu₀_mem hv₀_mem hw₀_mem h₁ h₂ h₃).mp hcol
  rw [hP_eq, hQ_eq, hR_eq, coordRatio_mk hu₀ hv₀ huv, coordRatio_mk hv₀ hw₀ hvw,
    coordRatio_mk hw₀ hu₀ hwu]
  have ha₁ : a₁ ≠ 0 := ha₁_ne hP_ne_v
  have ha₂ : a₂ ≠ 0 := ha₂_ne hQ_ne_w
  have ha₃ : a₃ ≠ 0 := ha₃_ne hR_ne_u
  field_simp [ha₁, ha₂, ha₃]
  linear_combination hdet0

/-- Menelaus collinearity criterion on a triangle: three points `P ∈ dualLine a`,
`Q ∈ dualLine b`, `R ∈ dualLine c` (with `P ≠ v`, `Q ≠ w`, `R ≠ u`) are collinear if and only if
`coordRatio u₀ v₀ P * coordRatio v₀ w₀ Q * coordRatio w₀ u₀ R = -1`. -/
theorem isCollinear_on_triangle_iff_coordRatio_mul_eq_neg_one {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {P Q R : ℙ K (Fin 3 → K)}
    (hPa : P ∈ dualLine a) (hQb : Q ∈ dualLine b) (hRc : R ∈ dualLine c)
    (hPv : P ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hQw : Q ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hRu : R ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2) :
    Projectivization.IsCollinear ({P, Q, R} : Set (ℙ K (Fin 3 → K))) ↔
      coordRatio u₀ v₀ P * coordRatio v₀ w₀ Q * coordRatio w₀ u₀ R = -1 := by
  obtain ⟨huv, hvw, hwu, ha, hb, hc⟩ :=
    triangle_rep_mk_ne hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  have hv_eq : Projectivization.mk K v₀ hv₀ = meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 :=
    mk_eq_of_mem_submodule hv₀ hv₀_mem
  have hw_eq : Projectivization.mk K w₀ hw₀ = meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 :=
    mk_eq_of_mem_submodule hw₀ hw₀_mem
  have hu_eq : Projectivization.mk K u₀ hu₀ = meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 :=
    mk_eq_of_mem_submodule hu₀ hu₀_mem
  obtain ⟨a₁, b₁, h₁, hP_eq, ha₁_ne⟩ := exists_triangle_side_coords hu₀ hv₀ huv (ha ▸ hPa)
  obtain ⟨a₂, b₂, h₂, hQ_eq, ha₂_ne⟩ := exists_triangle_side_coords hv₀ hw₀ hvw (hb ▸ hQb)
  obtain ⟨a₃, b₃, h₃, hR_eq, ha₃_ne⟩ := exists_triangle_side_coords hw₀ hu₀ hwu (hc ▸ hRc)
  have ha₁ : a₁ ≠ 0 := ha₁_ne (hv_eq.symm ▸ hPv)
  have ha₂ : a₂ ≠ 0 := ha₂_ne (hw_eq.symm ▸ hQw)
  have ha₃ : a₃ ≠ 0 := ha₃_ne (hu_eq.symm ▸ hRu)
  rw [hP_eq, hQ_eq, hR_eq, isCollinear_triangle_coeffs_iff hnc hu₀ hv₀ hw₀
    hu₀_mem hv₀_mem hw₀_mem h₁ h₂ h₃,
    coordRatio_mk hu₀ hv₀ huv, coordRatio_mk hv₀ hw₀ hvw, coordRatio_mk hw₀ hu₀ hwu]
  constructor
  · intro hdet
    field_simp [ha₁, ha₂, ha₃]
    linear_combination hdet
  · intro hrat
    have hmul : (b₁ / a₁) * (b₂ / a₂) * (b₃ / a₃) * (a₁ * a₂ * a₃) = (-1) * (a₁ * a₂ * a₃) :=
      congrArg (· * (a₁ * a₂ * a₃)) hrat
    have hmul' : b₁ * b₂ * b₃ = -(a₁ * a₂ * a₃) := by
      have : (b₁ / a₁) * (b₂ / a₂) * (b₃ / a₃) * (a₁ * a₂ * a₃) = b₁ * b₂ * b₃ := by
        field_simp [ha₁, ha₂, ha₃]
      rw [this] at hmul
      linear_combination hmul
    linear_combination hmul'

end LineInvariant

end Papers.arxiv_1201_1344
