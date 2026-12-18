/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotyTheorem
public import Papers.arxiv_1210_6437.GammaFunctor
public import Mathlib.Data.Finset.Sort

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quantum Exterior Algebra $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$

The algebra of §4.2 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*
(`arXiv:1210.6437v4`), its monomials, and the combinatorial model of its monomial basis.

* `BZExtAlg K q n m` is the quotient of the free algebra on generators $z_{i,j}$ by the five
  quadratic relations of §4.2 (`BZRel`, `bzGen_sq_zero`, `bzGen_same_col`, `bzGen_same_row`,
  `bzGen_lt_lt`, `bzGen_lt_gt`); `bzTransposeEquiv` is the isomorphism exchanging $n$ and $m$.
* `bzCol q S j` and `bzTuple q S` are the ordered monomials attached to a subset of a column and
  to a tuple of subsets; `bzPrefix` and `bzSuffix` are the two factors of `bzTuple q S` cut at a
  column.
* `QExtNM K n m`, with basis the tuples $(S_1, \ldots, S_m)$ of subsets of $\{1, \ldots, n\}$, is
  the model in which the monomials become a basis (`bzExtAlgEquiv`, in
  `QuantumSkewHoweBasis.lean`); `QExtNMDeg K n m d` is its part of degree `d`, of dimension
  $\binom{mn}{d}$ (`finrank_qExtNMDeg`).
* `sigmaBZPair q i l` is the signed crossing $\sigma(e_i \otimes e_l)$ governing the relations
  between generators of different columns (`bzGen_mul_bzGen_of_lt` in
  `QuantumSkewHoweBasis.lean`).
* `qExtNMWeightProj`, `qExtNMLadderE` and `qExtNMLadderF` are the weight projections and the
  operators $E_p$, $F_p$ on the model, given by the formulas of Lemma 4.2.3.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

/-! ### The algebra, its transpose symmetry and its ordered monomials -/

section BZAlgebra

variable (K : Type u) [Field K] (q : K) (n m : ℕ)

/-- The five quadratic Berenstein–Zwicknagl defining relations of
$\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$: the five relations among the
generators $z_{i,j}$ displayed in §4.2 before Theorem 4.2.2. -/
inductive BZRel : FreeAlgebra K (Fin n × Fin m) → FreeAlgebra K (Fin n × Fin m) → Prop
  | sq_zero (i : Fin n) (j : Fin m) :
      BZRel (FreeAlgebra.ι K (i, j) * FreeAlgebra.ι K (i, j)) 0
  | same_col {i l : Fin n} (hil : i < l) (j : Fin m) :
      BZRel (FreeAlgebra.ι K (i, j) * FreeAlgebra.ι K (l, j))
        ((-q) • (FreeAlgebra.ι K (l, j) * FreeAlgebra.ι K (i, j)))
  | same_row (i : Fin n) {j p : Fin m} (hjp : j < p) :
      BZRel (FreeAlgebra.ι K (i, j) * FreeAlgebra.ι K (i, p))
        ((-q) • (FreeAlgebra.ι K (i, p) * FreeAlgebra.ι K (i, j)))
  | lt_lt {i l : Fin n} {j p : Fin m} (hil : i < l) (hjp : j < p) :
      BZRel (FreeAlgebra.ι K (i, j) * FreeAlgebra.ι K (l, p))
        (-(FreeAlgebra.ι K (l, p) * FreeAlgebra.ι K (i, j)))
  | lt_gt {i l : Fin n} {j p : Fin m} (hil : i < l) (hjp : p < j) :
      BZRel (FreeAlgebra.ι K (i, j) * FreeAlgebra.ι K (l, p))
        (-(FreeAlgebra.ι K (l, p) * FreeAlgebra.ι K (i, j)) +
          (q - q⁻¹) • (FreeAlgebra.ι K (i, p) * FreeAlgebra.ι K (l, j)))

/-- The Berenstein–Zwicknagl quantum exterior algebra
$\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. -/
abbrev BZExtAlg : Type u := RingQuot (BZRel K q n m)

variable {K n m}

/-- Generator $z_{i,j} \in \bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. -/
def bzGen (i : Fin n) (j : Fin m) : BZExtAlg K q n m :=
  RingQuot.mkAlgHom K (BZRel K q n m) (FreeAlgebra.ι K (i, j))

/-- The generator `bzGen q i j` is the class of the free generator `(i, j)`. -/
theorem bzGen_eq (i : Fin n) (j : Fin m) :
    bzGen (K := K) q i j = RingQuot.mkAlgHom K (BZRel K q n m) (FreeAlgebra.ι K (i, j)) := by rfl

/-- Relation $z_{i,j}^2 = 0$ of §4.2. -/
theorem bzGen_sq_zero (i : Fin n) (j : Fin m) :
    bzGen (K := K) q i j * bzGen q i j = 0 := by
  simpa [bzGen] using RingQuot.mkAlgHom_rel K (BZRel.sq_zero (K := K) (q := q) i j)

/-- Relation $z_{i,j} z_{l,j} = -q\, z_{l,j} z_{i,j}$ for $i < l$ (same column) of §4.2. -/
theorem bzGen_same_col {i l : Fin n} (hil : i < l) (j : Fin m) :
    bzGen (K := K) q i j * bzGen q l j = (-q) • (bzGen q l j * bzGen q i j) := by
  simpa [bzGen] using RingQuot.mkAlgHom_rel K (BZRel.same_col (K := K) (q := q) hil j)

/-- Relation $z_{i,j} z_{i,p} = -q\, z_{i,p} z_{i,j}$ for $j < p$ (same row) of §4.2. -/
theorem bzGen_same_row (i : Fin n) {j p : Fin m} (hjp : j < p) :
    bzGen (K := K) q i j * bzGen q i p = (-q) • (bzGen q i p * bzGen q i j) := by
  simpa [bzGen] using RingQuot.mkAlgHom_rel K (BZRel.same_row (K := K) (q := q) i hjp)

/-- Relation $z_{i,j} z_{l,p} = -z_{l,p} z_{i,j}$ for $i < l$, $j < p$ of §4.2. -/
theorem bzGen_lt_lt {i l : Fin n} {j p : Fin m} (hil : i < l) (hjp : j < p) :
    bzGen (K := K) q i j * bzGen q l p = -(bzGen q l p * bzGen q i j) := by
  simpa [bzGen] using RingQuot.mkAlgHom_rel K (BZRel.lt_lt (K := K) (q := q) hil hjp)

/-- Relation $z_{i,j} z_{l,p} = -z_{l,p} z_{i,j} + (q - q^{-1}) z_{i,p} z_{l,j}$ of §4.2, for
$i < l$ and $p < j$. -/
theorem bzGen_lt_gt {i l : Fin n} {j p : Fin m} (hil : i < l) (hjp : p < j) :
    bzGen (K := K) q i j * bzGen q l p =
      -(bzGen q l p * bzGen q i j) + (q - q⁻¹) • (bzGen q i p * bzGen q l j) := by
  simpa [bzGen] using RingQuot.mkAlgHom_rel K (BZRel.lt_gt (K := K) (q := q) hil hjp)

/-- Induction principle for `BZExtAlg K q n m`: a property holds for all elements if it holds for
scalars and generators and is preserved by sums and products. -/
theorem bzExtAlg_induction {q : K} {P : BZExtAlg K q n m → Prop}
    (algebraMap : ∀ c : K, P (algebraMap K _ c)) (gen : ∀ i j, P (bzGen q i j))
    (add : ∀ x y, P x → P y → P (x + y)) (mul : ∀ x y, P x → P y → P (x * y))
    (x : BZExtAlg K q n m) : P x := by
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K (BZRel K q n m) x
  induction z using FreeAlgebra.induction with
  | grade0 c => simpa using algebraMap c
  | grade1 ij => simpa [bzGen_eq] using gen ij.fst ij.snd
  | add z₁ z₂ h₁ h₂ => simpa using add _ _ h₁ h₂
  | mul z₁ z₂ h₁ h₂ => simpa using mul _ _ h₁ h₂

/-- Transpose $K$-algebra homomorphism `BZExtAlg K q n m →ₐ[K] BZExtAlg K q m n` sending
$z_{i,j} \mapsto z_{j,i}$. -/
private def bzTransposeHom (q : K) (n m : ℕ) : BZExtAlg K q n m →ₐ[K] BZExtAlg K q m n :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun p : Fin n × Fin m ↦ bzGen q p.snd p.fst, by
    intro a b hr
    cases hr with
    | sq_zero i j =>
      simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, bzGen_sq_zero]
    | same_col hil j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      exact bzGen_same_row q j hil
    | same_row i hjp =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      exact bzGen_same_col q hjp i
    | lt_lt hil hjp =>
      simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply]
      exact bzGen_lt_lt q hjp hil
    | @lt_gt i l j p hil hjp =>
      simp only [map_add, map_neg, map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      have h := bzGen_lt_gt (K := K) q hjp hil
      calc bzGen (K := K) q j i * bzGen q p l
          = -(bzGen q p l * bzGen q j i) +
              (bzGen q p l * bzGen q j i + bzGen q j i * bzGen q p l) := by abel
        _ = -(bzGen q p l * bzGen q j i) + (q - q⁻¹) • (bzGen q p i * bzGen q j l) := by
            rw [h]; abel⟩

@[simp] private theorem bzTransposeHom_bzGen (q : K) (i : Fin n) (j : Fin m) :
    bzTransposeHom q n m (bzGen (K := K) q i j) = bzGen q j i := by
  simp [bzTransposeHom, bzGen]

/-- Exact transpose $K$-algebra isomorphism `BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q m n`. -/
def bzTransposeEquiv (q : K) (n m : ℕ) : BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q m n :=
  AlgEquiv.ofAlgHom (bzTransposeHom q n m) (bzTransposeHom q m n)
    (by
      apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨j, i⟩
      simp [bzTransposeHom, bzGen])
    (by
      apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨i, j⟩
      simp [bzTransposeHom, bzGen])

/-- The transpose sends $z_{i,j}$ to $z_{j,i}$. -/
@[simp] theorem bzTransposeEquiv_bzGen (q : K) (i : Fin n) (j : Fin m) :
    bzTransposeEquiv q n m (bzGen (K := K) q i j) = bzGen q j i := by
  simp [bzTransposeEquiv]

/-- The inverse of the transpose sends $z_{j,i}$ to $z_{i,j}$. -/
theorem bzTransposeEquiv_symm_bzGen (q : K) (j : Fin m) (i : Fin n) :
    (bzTransposeEquiv q n m).symm (bzGen (K := K) q j i) = bzGen q i j := by
  simp [bzTransposeEquiv]

/-- The inverse of the transpose is the transpose in the other direction. -/
@[simp] theorem bzTransposeEquiv_symm (q : K) (n m : ℕ) :
    (bzTransposeEquiv (K := K) q n m).symm = bzTransposeEquiv q m n := by
  rfl

/-- Ordered column monomial $z_{S, j} = z_{k_1, j} \wedge_q \cdots \wedge_q z_{k_a, j}$ for
$S = \{k_1 > \cdots > k_a\} \subseteq \mathrm{Fin}\,n$. -/
def bzCol (q : K) (S : Finset (Fin n)) (j : Fin m) : BZExtAlg K q n m :=
  ((S.sort (· ≥ ·)).map fun i ↦ bzGen q i j).prod

/-- The column monomial `bzCol q S j` is the product of the generators $z_{i,j}$, $i \in S$, in
decreasing order of $i$. -/
theorem bzCol_eq (q : K) (S : Finset (Fin n)) (j : Fin m) :
    bzCol (K := K) q S j = ((S.sort (· ≥ ·)).map fun i ↦ bzGen q i j).prod := by rfl

/-- Ordered tuple monomial $z_{S_1, 1} \wedge_q \cdots \wedge_q z_{S_m, m}$. -/
def bzTuple (q : K) (S : Fin m → Finset (Fin n)) : BZExtAlg K q n m :=
  ((List.finRange m).map fun j ↦ bzCol q (S j) j).prod

/-- The monomial `bzTuple q S` is the product of the column monomials in increasing order of
columns. -/
theorem bzTuple_eq (q : K) (S : Fin m → Finset (Fin n)) :
    bzTuple (K := K) q S = ((List.finRange m).map fun j ↦ bzCol q (S j) j).prod := by rfl

/-- The column monomial of the empty set is $1$. -/
@[simp] theorem bzCol_empty (q : K) (j : Fin m) :
    bzCol (K := K) (n := n) q ∅ j = 1 := by
  simp [bzCol]

/-- The monomial of the tuple of empty sets is $1$. -/
@[simp] theorem bzTuple_empty (q : K) :
    bzTuple (K := K) (n := n) (m := m) q (fun _ ↦ ∅) = 1 := by
  simp [bzTuple, List.prod_eq_one]

/-- The product of the column monomials of `S` in the columns before `p`. -/
def bzPrefix (q : K) (S : Fin m → Finset (Fin n)) (p : ℕ) : BZExtAlg K q n m :=
  (((List.finRange m).take p).map fun c ↦ bzCol q (S c) c).prod

/-- The product of the column monomials of `S` in the columns from `p` on. -/
def bzSuffix (q : K) (S : Fin m → Finset (Fin n)) (p : ℕ) : BZExtAlg K q n m :=
  (((List.finRange m).drop p).map fun c ↦ bzCol q (S c) c).prod

/-- The monomial of a tuple is the product of its parts before and from column `p`. -/
theorem bzPrefix_mul_bzSuffix (q : K) (S : Fin m → Finset (Fin n)) (p : ℕ) :
    bzPrefix q S p * bzSuffix q S p = bzTuple q S := by
  rw [bzPrefix, bzSuffix, ← List.prod_append, ← List.map_append, List.take_append_drop,
    bzTuple_eq]

/-- The part of a monomial before column `0` is `1`. -/
@[simp] theorem bzPrefix_zero (q : K) (S : Fin m → Finset (Fin n)) : bzPrefix q S 0 = 1 := by
  simp [bzPrefix]

/-- The part of a monomial from column `0` on is the whole monomial. -/
@[simp] theorem bzSuffix_zero (q : K) (S : Fin m → Finset (Fin n)) :
    bzSuffix q S 0 = bzTuple q S := by
  simp [bzSuffix, bzTuple]

/-- The part of a monomial from a column past the last one is `1`. -/
theorem bzSuffix_of_le (q : K) (S : Fin m → Finset (Fin n)) {p : ℕ} (hp : m ≤ p) :
    bzSuffix q S p = 1 := by
  simp [bzSuffix, List.drop_of_length_le, hp]

/-- The part of a monomial from column `p` on starts with the column monomial of column `p`. -/
theorem bzSuffix_eq_mul (q : K) (S : Fin m → Finset (Fin n)) {p : ℕ} (hp : p < m) :
    bzSuffix q S p = bzCol q (S ⟨p, hp⟩) ⟨p, hp⟩ * bzSuffix q S (p + 1) := by
  have h : p < (List.finRange m).length := by simpa using hp
  rw [bzSuffix, bzSuffix, ← List.cons_getElem_drop_succ (h := h)]
  simp

/-- The part of a monomial before column `p + 1` ends with the column monomial of column `p`. -/
theorem bzPrefix_succ (q : K) (S : Fin m → Finset (Fin n)) {p : ℕ} (hp : p < m) :
    bzPrefix q S (p + 1) = bzPrefix q S p * bzCol q (S ⟨p, hp⟩) ⟨p, hp⟩ := by
  have h : p < (List.finRange m).length := by simpa using hp
  rw [bzPrefix, bzPrefix, List.take_succ_eq_append_getElem h]
  simp

/-- The part of a monomial before column `p` does not depend on the columns from `p` on. -/
theorem bzPrefix_update (q : K) (S : Fin m → Finset (Fin n)) {p : ℕ} {c : Fin m}
    (hc : p ≤ c.val) (T : Finset (Fin n)) :
    bzPrefix q (Function.update S c T) p = bzPrefix q S p := by
  refine congrArg List.prod (List.map_congr_left fun x hx ↦ ?_)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < p := by rw [List.length_take] at hi; omega
  rw [Function.update_of_ne]
  rintro rfl
  rw [List.getElem_take, List.getElem_finRange] at hc
  exact absurd hi' (not_lt.mpr hc)

/-- The part of a monomial from column `p` on does not depend on the columns before `p`. -/
theorem bzSuffix_update (q : K) (S : Fin m → Finset (Fin n)) {p : ℕ} {c : Fin m}
    (hc : c.val < p) (T : Finset (Fin n)) :
    bzSuffix q (Function.update S c T) p = bzSuffix q S p := by
  refine congrArg List.prod (List.map_congr_left fun x hx ↦ ?_)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [Function.update_of_ne]
  rintro rfl
  simp at hc

/-- Inserting an element `a` strictly larger than every element of `S` into `bzCol` multiplies on
the left by `bzGen q a j`. -/
theorem bzCol_insert_max (q : K) {S : Finset (Fin n)} {a : Fin n} (hmax : ∀ x ∈ S, x < a)
    (j : Fin m) :
    bzCol (K := K) q (insert a S) j = bzGen q a j * bzCol q S j := by
  have hnot : a ∉ S := fun h ↦ lt_irrefl a (hmax a h)
  rw [bzCol_eq, bzCol_eq, Finset.sort_insert (· ≥ ·) (fun b hb ↦ (hmax b hb).le) hnot,
    List.map_cons, List.prod_cons]

/-- Multiplying `bzGen q i j` on the left onto `bzCol q S j` gives `0` if `i ∈ S`, else
`(-q)^(#{s ∈ S | i < s}) • bzCol q (insert i S) j`. -/
theorem bzGen_mul_bzCol (q : K) (i : Fin n) (S : Finset (Fin n)) (j : Fin m) :
    bzGen (K := K) q i j * bzCol q S j =
      if i ∈ S then 0
      else (-q) ^ (S.filter (i < ·)).card • bzCol q (insert i S) j := by
  induction S using Finset.induction_on_max with
  | empty => simp [bzCol_eq]
  | insert a S hmax ih =>
    have hanot : a ∉ S := fun h ↦ lt_irrefl a (hmax a h)
    rcases lt_trichotomy i a with hlt | rfl | hgt
    · have hmem : i ∈ insert a S ↔ i ∈ S := by simp [hlt.ne]
      have hmax' : ∀ x ∈ insert i S, x < a := fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hlt) (hmax x)
      have hfilt : ((insert a S).filter (i < ·)).card = (S.filter (i < ·)).card + 1 := by
        simp only [Finset.filter_insert, hlt, ↓reduceIte]
        exact Finset.card_insert_of_notMem fun h ↦ hanot (Finset.mem_filter.mp h).left
      rw [bzCol_insert_max q hmax j, ← mul_assoc, bzGen_same_col q hlt j, smul_mul_assoc,
        mul_assoc, ih]
      simp only [hmem]
      split_ifs with hi
      · simp
      · rw [mul_smul_comm, smul_smul, Finset.insert_comm i a, bzCol_insert_max q hmax' j, hfilt,
          pow_succ']
    · rw [bzCol_insert_max q hmax j, ← mul_assoc, bzGen_sq_zero, zero_mul]
      simp
    · have hall : ∀ x ∈ insert a S, x < i := fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hgt) fun h ↦ (hmax x h).trans hgt
      have hi : i ∉ insert a S := fun h ↦ lt_irrefl i (hall i h)
      have hfilt : (insert a S).filter (i < ·) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun x hx ↦ lt_asymm (hall x hx)
      simp [hi, hfilt, bzCol_insert_max q hall j]

end BZAlgebra

/-! ### The model `QExtNM` and left multiplication by a generator -/

section ConcreteModel

variable {K : Type u} [Field K]

/-- Concrete $2^{nm}$-dimensional basis model for $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes
\mathbb{C}_q^m)$, with basis vectors `zTuple S` indexed by `S : Fin m → Finset (Fin n)`. -/
abbrev QExtNM (K : Type u) [Field K] (n m : ℕ) : Type u :=
  (Fin m → Finset (Fin n)) →₀ K

/-- Basis element $z_{S_1, 1} \wedge_q \cdots \wedge_q z_{S_m, m}$ in `QExtNM K n m`. -/
def zTuple {n m : ℕ} (S : Fin m → Finset (Fin n)) : QExtNM K n m :=
  Finsupp.single S 1

/-- The basis vector `zTuple S` of the model `QExtNM K n m` is `Finsupp.single S 1`. -/
theorem zTuple_eq {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    zTuple (K := K) S = Finsupp.single S 1 := by rfl

/-- Degree-$K_{\deg}$ homogeneous component of `QExtNM K n m`. -/
abbrev QExtNMDeg (K : Type u) [Field K] (n m K_deg : ℕ) : Type u :=
  {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg} →₀ K

/-- Exact dimension of `QExtNMDeg K n m K_deg` is $\binom{mn}{K_{\deg}}$. -/
theorem finrank_qExtNMDeg (n m K_deg : ℕ) :
    Module.finrank K (QExtNMDeg K n m K_deg) = (m * n).choose K_deg := by
  let e : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg} ≃
      Finset.powersetCard K_deg (Finset.univ : Finset (Σ _ : Fin m, Fin n)) :=
    { toFun := fun S ↦ ⟨Finset.univ.sigma S.val, by
        simp [Finset.mem_powersetCard, Finset.card_sigma, S.property]⟩
      invFun := fun A ↦ ⟨fun j ↦ Finset.univ.filter fun i ↦ ⟨j, i⟩ ∈ A.val, by
        refine Eq.trans ?_ (Finset.mem_powersetCard.mp A.property).right
        rw [← Finset.card_sigma]
        congr 1
        ext ⟨j, i⟩
        simp⟩
      left_inv := fun S ↦ Subtype.ext <| funext fun j ↦ by ext i; simp
      right_inv := fun A ↦ Subtype.ext <| by ext ⟨j, i⟩; simp }
  rw [Module.finrank_finsupp_self, Fintype.card_congr e, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ]
  simp

/-- Replacing column `c` of a tuple of subsets by `T` changes the total cardinality by
`T.card - (S c).card`. -/
theorem sum_card_update {n m : ℕ} (S : Fin m → Finset (Fin n)) (c : Fin m)
    (T : Finset (Fin n)) :
    (∑ j : Fin m, (Function.update S c T j).card) + (S c).card =
      (∑ j : Fin m, (S j).card) + T.card := by
  have hc : c ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ c
  rw [← Finset.add_sum_erase _ _ hc, ← Finset.add_sum_erase _ _ hc,
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).left],
    Function.update_self]
  omega

/-- The signed crossing $\sigma(e_i \otimes e_l) \in K^n \otimes K^n$, minus the inverse of the
Jimbo $R$-matrix, as a vector of `(Fin n × Fin n) →₀ K`. It encodes the relations between
generators of different columns: $z_{i,j} z_{l,p} = \sum_{x,y} \sigma(e_i \otimes e_l)_{x,y}\,
z_{x,p} z_{y,j}$ for $p < j$. Its eigenvalues are $q$ and $-q^{-1}$, and the exterior square of a
column is the quotient by the $-q^{-1}$-eigenspace. -/
def sigmaBZPair (q : K) {n : ℕ} (i l : Fin n) : (Fin n × Fin n) →₀ K :=
  if i = l then (-q⁻¹) • Finsupp.single (i, i) 1
  else if i < l then -Finsupp.single (l, i) 1 + (q - q⁻¹) • Finsupp.single (i, l) 1
  else -Finsupp.single (l, i) 1

/-- The crossing on $e_i \otimes e_i$ is multiplication by $-q^{-1}$. -/
theorem sigmaBZPair_eq (q : K) {n : ℕ} (i : Fin n) :
    sigmaBZPair q i i = (-q⁻¹) • Finsupp.single (i, i) 1 := by
  simp [sigmaBZPair]

/-- The crossing on $e_i \otimes e_l$ for $i < l$. -/
theorem sigmaBZPair_lt (q : K) {n : ℕ} {i l : Fin n} (h : i < l) :
    sigmaBZPair q i l = -Finsupp.single (l, i) 1 + (q - q⁻¹) • Finsupp.single (i, l) 1 := by
  simp [sigmaBZPair, ne_of_lt h, h]

/-- The crossing on $e_i \otimes e_l$ for $l < i$. -/
theorem sigmaBZPair_gt (q : K) {n : ℕ} {i l : Fin n} (h : l < i) :
    sigmaBZPair q i l = -Finsupp.single (l, i) 1 := by
  simp [sigmaBZPair, ne_of_gt h, not_lt.mpr (le_of_lt h)]

end ConcreteModel

/-! ### Weight projections and the operators $E_p$, $F_p$ on the model -/

section QuantumActions

variable {K : Type u} [Field K]

/-- Weight-tuple projection `idemp` on `QExtNMDeg K n m K_deg`. -/
def qExtNMWeightProj {n m K_deg : ℕ} (ν : GlWeight m) :
    Module.End K (QExtNMDeg K n m K_deg) :=
  Finsupp.lsum K fun S ↦ LinearMap.toSpanSingleton K _ <|
    if (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν then Finsupp.single S 1 else 0

/-- Moving an element `r` from column `b` to a different column `a` of a tuple of subsets
preserves the total cardinality. -/
theorem sum_card_update_insert_erase {n m : ℕ} (S : Fin m → Finset (Fin n)) {a b : Fin m}
    (hab : a ≠ b) {r : Fin n} (hra : r ∉ S a) (hrb : r ∈ S b) :
    ∑ j, (Function.update (Function.update S a (insert r (S a))) b ((S b).erase r) j).card =
      ∑ j, (S j).card := by
  have hsplit : ∀ f : Fin m → ℕ, ∑ j, f j = f a + f b + ∑ j ∈ (univ.erase a).erase b, f j :=
    fun f ↦ by
      rw [← add_sum_erase _ _ (mem_univ a),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), add_assoc]
  have hrest : ∀ j ∈ (univ.erase a).erase b,
      (Function.update (Function.update S a (insert r (S a))) b ((S b).erase r) j).card =
        (S j).card := fun j hj ↦ by
    rw [Function.update_of_ne (mem_erase.mp hj).left,
      Function.update_of_ne (mem_erase.mp (mem_erase.mp hj).right).left]
  have hpos : 1 ≤ (S b).card := card_pos.mpr ⟨r, hrb⟩
  rw [hsplit, hsplit fun j ↦ (S j).card, sum_congr rfl hrest, Function.update_of_ne hab,
    Function.update_self, Function.update_self, card_insert_of_notMem hra,
    card_erase_of_mem hrb]
  omega

/-- Moving an element `r` from column `a` to a different column `b` of a tuple of subsets
preserves the total cardinality. -/
theorem sum_card_update_erase_insert {n m : ℕ} (S : Fin m → Finset (Fin n)) {a b : Fin m}
    (hab : a ≠ b) {r : Fin n} (hra : r ∈ S a) (hrb : r ∉ S b) :
    ∑ j, (Function.update (Function.update S a ((S a).erase r)) b (insert r (S b)) j).card =
      ∑ j, (S j).card := by
  rw [Function.update_comm hab]
  exact sum_card_update_insert_erase S hab.symm hrb hra

/-- Columns `p` and `p + 1` are distinct. -/
theorem fin_castSucc_ne_succ {m : ℕ} (p : Fin (m - 1)) :
    (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ :=
  fun h ↦ by simp [Fin.ext_iff] at h

/-- Raising operator $E_p$ (first formula of Lemma 4.2.3, `lem:Eaction`) directly on `QExtNMDeg`:
moves one element $r \in S_{p+1}$ into $S_p$ with the exact CKM quantum sign. -/
def qExtNMLadderE (q : K) {n m K_deg : ℕ} (p : Fin (m - 1)) :
    Module.End K (QExtNMDeg K n m K_deg) :=
  let p0 : Fin m := ⟨p.val, by omega⟩
  let p1 : Fin m := ⟨p.val + 1, by omega⟩
  Finsupp.lsum K fun S ↦ LinearMap.toSpanSingleton K _ <|
    ((-1 : K) ^ ((S.val p1).card + 1)) •
      ∑ r ∈ (S.val p1).attach,
        if hr : r.val ∈ S.val p0 then 0
        else
          ((-q) ^ (-(((S.val p1).filter (· < r.val)).card : ℤ)) *
            (-q) ^ (invCount (S.val p0) {r.val})) •
            Finsupp.single
              ⟨Function.update (Function.update S.val p0 (insert r.val (S.val p0)))
                  p1 ((S.val p1).erase r.val),
                (sum_card_update_insert_erase S.val (fin_castSucc_ne_succ p) hr
                  r.property).trans S.property⟩ 1

/-- Lowering operator $F_p$ (second formula of Lemma 4.2.3, `lem:Eaction`) directly on `QExtNMDeg`:
moves one element $r \in S_p$ into $S_{p+1}$ with the exact CKM quantum sign. -/
def qExtNMLadderF (q : K) {n m K_deg : ℕ} (p : Fin (m - 1)) :
    Module.End K (QExtNMDeg K n m K_deg) :=
  let p0 : Fin m := ⟨p.val, by omega⟩
  let p1 : Fin m := ⟨p.val + 1, by omega⟩
  Finsupp.lsum K fun S ↦ LinearMap.toSpanSingleton K _ <|
    ((-1 : K) ^ ((S.val p0).card + 1)) •
      ∑ r ∈ (S.val p0).attach,
        if hr : r.val ∈ S.val p1 then 0
        else
          ((-q) ^ (-(((S.val p0).filter (r.val < ·)).card : ℤ)) *
            (-q) ^ (invCount {r.val} (S.val p1))) •
            Finsupp.single
              ⟨Function.update (Function.update S.val p0 ((S.val p0).erase r.val))
                  p1 (insert r.val (S.val p1)),
                (sum_card_update_erase_insert S.val (fin_castSucc_ne_succ p) r.property
                  hr).trans S.property⟩ 1

/-- The weight projection fixes a basis vector of weight `μ` and kills the others. -/
theorem qExtNMWeightProj_single {n m K_deg : ℕ} (ν : GlWeight m)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    qExtNMWeightProj (K := K) ν (Finsupp.single S (1 : K)) =
      if (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν then Finsupp.single S 1 else 0 := by
  simp [qExtNMWeightProj]

/-- Formula of Lemma 4.2.3 for `qExtNMLadderE` on a basis vector. -/
theorem qExtNMLadderE_single (q : K) {n m K_deg : ℕ} (p : Fin (m - 1)) {p0 p1 : Fin m}
    (h0 : p0.val = p.val) (h1 : p1.val = p.val + 1)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    qExtNMLadderE (K := K) q p (Finsupp.single S (1 : K)) =
      ((-1 : K) ^ ((S.val p1).card + 1)) •
        ∑ r ∈ (S.val p1).attach,
          if hr : r.val ∈ S.val p0 then 0
          else
            ((-q) ^ (-(((S.val p1).filter (· < r.val)).card : ℤ)) *
              (-q) ^ (invCount (S.val p0) {r.val})) •
              Finsupp.single
                ⟨Function.update (Function.update S.val p0 (insert r.val (S.val p0)))
                    p1 ((S.val p1).erase r.val),
                  (sum_card_update_insert_erase S.val (Fin.ne_of_val_ne (by omega)) hr
                    r.property).trans S.property⟩ 1 := by
  obtain ⟨a, ha⟩ := p0
  obtain ⟨b, hb⟩ := p1
  obtain rfl : a = p.val := h0
  obtain rfl : b = p.val + 1 := h1
  simp [qExtNMLadderE]

/-- Formula of Lemma 4.2.3 for `qExtNMLadderF` on a basis vector. -/
theorem qExtNMLadderF_single (q : K) {n m K_deg : ℕ} (p : Fin (m - 1)) {p0 p1 : Fin m}
    (h0 : p0.val = p.val) (h1 : p1.val = p.val + 1)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    qExtNMLadderF (K := K) q p (Finsupp.single S (1 : K)) =
      ((-1 : K) ^ ((S.val p0).card + 1)) •
        ∑ r ∈ (S.val p0).attach,
          if hr : r.val ∈ S.val p1 then 0
          else
            ((-q) ^ (-(((S.val p0).filter (r.val < ·)).card : ℤ)) *
              (-q) ^ (invCount {r.val} (S.val p1))) •
              Finsupp.single
                ⟨Function.update (Function.update S.val p0 ((S.val p0).erase r.val))
                    p1 (insert r.val (S.val p1)),
                  (sum_card_update_erase_insert S.val (Fin.ne_of_val_ne (by omega)) r.property
                    hr).trans S.property⟩ 1 := by
  obtain ⟨a, ha⟩ := p0
  obtain ⟨b, hb⟩ := p1
  obtain rfl : a = p.val := h0
  obtain rfl : b = p.val + 1 := h1
  simp [qExtNMLadderF]

end QuantumActions

end Papers.arxiv_1210_6437
