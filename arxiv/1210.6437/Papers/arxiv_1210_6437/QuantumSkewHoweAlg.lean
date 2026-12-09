/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotyTheorem
public import Papers.arxiv_1210_6437.GammaFunctor

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quantum Exterior Algebra $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$

Formalizes the algebraic foundation of §4.2 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew
Howe duality* (`arXiv:1210.6437v4`):

1. **Presentation (`BZExtAlg K q n m`)**: quotient of `FreeAlgebra K (Fin n × Fin m)` by the five
   Berenstein–Zwicknagl quadratic relations (`webs.tex`, lines 1009–1013), together with the exact
   transpose algebra isomorphism `bzTransposeEquiv : BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q m n`.
2. **Concrete model and flatness (`bzExtAlgEquiv`)**: constructs the explicit basis model
   `QExtNM K n m := (Fin m → Finset (Fin n)) →₀ K`, the single-column crossing operator `crossCol`
   from the signed Jimbo $R$-matrix, verifies all five BZ relations on left multiplication, and
   establishes `bzExtAlgEquiv : BZExtAlg K q n m ≃ₗ[K] QExtNM K n m`, proving flatness
   (`finrank_qExtNMDeg : finrank K (QExtNMDeg K n m K_deg) = (m * n).choose K_deg`,
   Theorem 4.2.2(1)).
3. **Commuting $U_q(\mathfrak{sl}_n)$ and $\dot{U}^n(\mathfrak{gl}_m)$ module-algebra structures
   and Lemma 4.2.3 (`lem:Eaction`)**: verifies that both quantum groups preserve the BZ ideal and
   act on `QExtNM` by the exact formulas of Lemma 4.2.3, matching `repLadderF` / `repLadderE`
   and the
   $U_q(\mathfrak{sl}_n)$-module isomorphism $T$ of Theorem 4.2.2(4).
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Berenstein–Zwicknagl Quantum Exterior Algebra and Transpose Symmetry -/

section BZAlgebra

variable (K : Type u) [Field K] (q : K) (n m : ℕ)

/-- The five quadratic Berenstein–Zwicknagl defining relations of
$\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ (`webs.tex`, lines 1009–1013). -/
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

theorem bzGen_eq (i : Fin n) (j : Fin m) :
    bzGen (K := K) q i j = RingQuot.mkAlgHom K (BZRel K q n m) (FreeAlgebra.ι K (i, j)) := by rfl

theorem bzGen_sq_zero (i : Fin n) (j : Fin m) :
    bzGen (K := K) q i j * bzGen q i j = 0 := by
  simpa [bzGen] using RingQuot.mkAlgHom_rel K (BZRel.sq_zero (K := K) (q := q) i j)

theorem bzGen_same_col {i l : Fin n} (hil : i < l) (j : Fin m) :
    bzGen (K := K) q i j * bzGen q l j = (-q) • (bzGen q l j * bzGen q i j) := by
  simpa [bzGen] using RingQuot.mkAlgHom_rel K (BZRel.same_col (K := K) (q := q) hil j)

theorem bzGen_same_row (i : Fin n) {j p : Fin m} (hjp : j < p) :
    bzGen (K := K) q i j * bzGen q i p = (-q) • (bzGen q i p * bzGen q i j) := by
  simpa [bzGen] using RingQuot.mkAlgHom_rel K (BZRel.same_row (K := K) (q := q) i hjp)

theorem bzGen_lt_lt {i l : Fin n} {j p : Fin m} (hil : i < l) (hjp : j < p) :
    bzGen (K := K) q i j * bzGen q l p = -(bzGen q l p * bzGen q i j) := by
  simpa [bzGen] using RingQuot.mkAlgHom_rel K (BZRel.lt_lt (K := K) (q := q) hil hjp)

theorem bzGen_lt_gt {i l : Fin n} {j p : Fin m} (hil : i < l) (hjp : p < j) :
    bzGen (K := K) q i j * bzGen q l p =
      -(bzGen q l p * bzGen q i j) + (q - q⁻¹) • (bzGen q i p * bzGen q l j) := by
  simpa [bzGen] using RingQuot.mkAlgHom_rel K (BZRel.lt_gt (K := K) (q := q) hil hjp)

/-- Transpose $K$-algebra homomorphism `BZExtAlg K q n m →ₐ[K] BZExtAlg K q m n` sending
$z_{i,j} \mapsto z_{j,i}$. -/
def bzTransposeHom (q : K) (n m : ℕ) : BZExtAlg K q n m →ₐ[K] BZExtAlg K q m n :=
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

@[simp] theorem bzTransposeHom_bzGen (q : K) (i : Fin n) (j : Fin m) :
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

@[simp] theorem bzTransposeEquiv_bzGen (q : K) (i : Fin n) (j : Fin m) :
    bzTransposeEquiv q n m (bzGen (K := K) q i j) = bzGen q j i := by
  simp [bzTransposeEquiv]

theorem bzTransposeEquiv_symm_bzGen (q : K) (j : Fin m) (i : Fin n) :
    (bzTransposeEquiv q n m).symm (bzGen (K := K) q j i) = bzGen q i j := by
  simp [bzTransposeEquiv]

@[simp] theorem bzTransposeEquiv_symm (q : K) (n m : ℕ) :
    (bzTransposeEquiv (K := K) q n m).symm = bzTransposeEquiv q m n := by
  rfl

/-- Ordered column monomial $z_{S, j} = z_{k_1, j} \wedge_q \cdots \wedge_q z_{k_a, j}$ for
$S = \{k_1 > \cdots > k_a\} \subseteq \mathrm{Fin}\,n$. -/
def bzCol (q : K) (S : Finset (Fin n)) (j : Fin m) : BZExtAlg K q n m :=
  ((S.sort (· ≥ ·)).map fun i ↦ bzGen q i j).prod

theorem bzCol_eq (q : K) (S : Finset (Fin n)) (j : Fin m) :
    bzCol (K := K) q S j = ((S.sort (· ≥ ·)).map fun i ↦ bzGen q i j).prod := by rfl

/-- Ordered tuple monomial $z_{S_1, 1} \wedge_q \cdots \wedge_q z_{S_m, m}$. -/
def bzTuple (q : K) (S : Fin m → Finset (Fin n)) : BZExtAlg K q n m :=
  ((List.finRange m).map fun j ↦ bzCol q (S j) j).prod

theorem bzTuple_eq (q : K) (S : Fin m → Finset (Fin n)) :
    bzTuple (K := K) q S = ((List.finRange m).map fun j ↦ bzCol q (S j) j).prod := by rfl

@[simp] theorem bzCol_empty (q : K) (j : Fin m) :
    bzCol (K := K) (n := n) q ∅ j = 1 := by
  simp [bzCol]

@[simp] theorem bzTuple_empty (q : K) :
    bzTuple (K := K) (n := n) (m := m) q (fun _ ↦ ∅) = 1 := by
  simp [bzTuple, List.prod_eq_one]

/-- Inserting an element `a` strictly larger than every element of `S` into `bzCol` multiplies on
the left by `bzGen q a j`. -/
theorem bzCol_insert_max (q : K) {S : Finset (Fin n)} {a : Fin n} (hmax : ∀ x ∈ S, x < a)
    (j : Fin m) :
    bzCol (K := K) q (insert a S) j = bzGen q a j * bzCol q S j := by
  have hnot : a ∉ S := fun h ↦ lt_irrefl a (hmax a h)
  have hsort : (insert a S).sort (· ≥ ·) = a :: S.sort (· ≥ ·) := by
    have hperm : ((insert a S).sort (· ≥ ·)).Perm (a :: S.sort (· ≥ ·)) := by
      rw [← Multiset.coe_eq_coe]
      have h1 : (((insert a S).sort (· ≥ ·)) : Multiset (Fin n)) = (insert a S).val :=
        Finset.sort_eq (insert a S) (· ≥ ·)
      have h2 : ((S.sort (· ≥ ·)) : Multiset (Fin n)) = S.val := Finset.sort_eq S (· ≥ ·)
      rw [h1, ← Multiset.cons_coe, h2, Finset.insert_val_of_notMem hnot]
    have hp1 : ((insert a S).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
      Finset.pairwise_sort (insert a S) (· ≥ ·)
    have hp2 : (a :: S.sort (· ≥ ·)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ le_of_lt (hmax x ((Finset.mem_sort (· ≥ ·)).mp hx)),
        Finset.pairwise_sort S (· ≥ ·)⟩
    exact List.Perm.eq_of_pairwise (fun x y _ _ h1 h2 ↦ le_antisymm h2 h1) hp1 hp2 hperm
  simp [bzCol, hsort]

/-- Multiplying `bzGen q i j` on the left onto `bzCol q S j` gives `0` if `i ∈ S`, else
`(-q)^(#{s ∈ S | i < s}) • bzCol q (insert i S) j`. -/
theorem bzGen_mul_bzCol (q : K) (i : Fin n) (S : Finset (Fin n)) (j : Fin m) :
    bzGen (K := K) q i j * bzCol q S j =
      if i ∈ S then 0
      else (-q) ^ (S.filter (i < ·)).card • bzCol q (insert i S) j := by
  induction hn : S.card using Nat.strongRecOn generalizing S with
  | ind k ih =>
    by_cases hE : S = ∅
    · subst hE; simp [bzCol]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
      let a := S.max' hne
      let S' := S.erase a
      have haS : a ∈ S := Finset.max'_mem S hne
      have hmax : ∀ x ∈ S', x < a := fun x hx ↦
        lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      have hS_eq : S = insert a S' := (Finset.insert_erase haS).symm
      have hcard' : S'.card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem haS
      rw [hS_eq, bzCol_insert_max q hmax j]
      by_cases hia : i = a
      · subst hia
        rw [← mul_assoc, bzGen_sq_zero, zero_mul]
        simp
      · by_cases hlt : i < a
        · rw [← mul_assoc, bzGen_same_col q hlt j, smul_mul_assoc, mul_assoc,
            ih S'.card hcard' S' rfl]
          have hmem_iff : i ∈ insert a S' ↔ i ∈ S' := by simp [hia]
          by_cases hiS' : i ∈ S'
          · simp [hmem_iff, hiS']
          · simp only [hmem_iff, hiS', ↓reduceIte, mul_smul_comm, smul_smul]
            have hmax2 : ∀ x ∈ insert i S', x < a := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hlt
              · exact hmax x hx'
            have hins : insert i (insert a S') = insert a (insert i S') := Finset.insert_comm i a S'
            rw [hins, bzCol_insert_max q hmax2 j]
            congr 1
            have hfilt : (insert a S').filter (i < ·) = insert a (S'.filter (i < ·)) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hx, hix⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hx, hix⟩
              · rintro (rfl | ⟨hx, hix⟩)
                · exact ⟨Or.inl rfl, hlt⟩
                · exact ⟨Or.inr hx, hix⟩
            have hanot : a ∉ S'.filter (i < ·) := fun h ↦
              (Finset.notMem_erase a S) (Finset.mem_filter.mp h).left
            rw [hfilt, Finset.card_insert_of_notMem hanot, pow_succ']
        · have hgt : a < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hia)
          have hi_not : i ∉ insert a S' := by
            intro h
            rcases Finset.mem_insert.mp h with rfl | hx
            · exact hia rfl
            · exact lt_asymm hgt (hmax i hx)
          have hmax_i : ∀ x ∈ insert a S', x < i := fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hgt
            · exact lt_trans (hmax x hx') hgt
          have hfilt : (insert a S').filter (i < ·) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx; exact not_lt.mpr (le_of_lt (hmax_i x hx))
          simp only [hi_not, ↓reduceIte, hfilt, Finset.card_empty, pow_zero, one_smul]
          rw [← bzCol_insert_max q hmax j, ← bzCol_insert_max q hmax_i j]

end BZAlgebra

/-! ### 2. Concrete Basis Model `QExtNM`, Crossing Action, and Flatness -/

section ConcreteModel

variable {K : Type u} [Field K]

/-- Concrete $2^{nm}$-dimensional basis model for $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes
\mathbb{C}_q^m)$, with basis vectors `zTuple S` indexed by `S : Fin m → Finset (Fin n)`. -/
abbrev QExtNM (K : Type u) [Field K] (n m : ℕ) : Type u :=
  (Fin m → Finset (Fin n)) →₀ K

/-- Basis element $z_{S_1, 1} \wedge_q \cdots \wedge_q z_{S_m, m}$ in `QExtNM K n m`. -/
def zTuple {n m : ℕ} (S : Fin m → Finset (Fin n)) : QExtNM K n m :=
  Finsupp.single S 1

theorem zTuple_eq {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    zTuple (K := K) S = Finsupp.single S 1 := by rfl

/-- Degree-$K_{\deg}$ homogeneous component of `QExtNM K n m`. -/
abbrev QExtNMDeg (K : Type u) [Field K] (n m K_deg : ℕ) : Type u :=
  {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg} →₀ K

/-- Exact dimension of `QExtNMDeg K n m K_deg` is $\binom{mn}{K_{\deg}}$. -/
theorem finrank_qExtNMDeg (n m K_deg : ℕ) :
    Module.finrank K (QExtNMDeg K n m K_deg) = (m * n).choose K_deg := by
  rw [Module.finrank_finsupp_self]
  let equivPow : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg} ≃
      (Finset.powersetCard K_deg (Finset.univ : Finset (Fin m × Fin n))) :=
    { toFun := fun S ↦
        ⟨Finset.univ.filter fun p : Fin m × Fin n ↦ p.snd ∈ S.val p.fst, by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hcard : (Finset.univ.filter fun p : Fin m × Fin n ↦ p.snd ∈ S.val p.fst).card =
              ∑ j : Fin m, (S.val j).card := by
            have hbi : (Finset.univ.filter fun p : Fin m × Fin n ↦ p.snd ∈ S.val p.fst) =
                Finset.univ.biUnion fun j : Fin m ↦ (S.val j).map ⟨fun i ↦ (j, i),
                  fun _ _ h ↦ (Prod.mk.inj h).right⟩ := by
              ext ⟨j, i⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                Finset.mem_map]
              constructor
              · intro hi; exact ⟨j, i, hi, rfl⟩
              · rintro ⟨j', i', hi', hEq⟩
                rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                exact hi'
            rw [hbi, Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun j _ ↦ Finset.card_map _
            · intro j₁ _ j₂ _ hne
              refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
              rcases Finset.mem_map.mp hp1 with ⟨i₁, _, rfl⟩
              rcases Finset.mem_map.mp hp2 with ⟨i₂, _, hEq⟩
              exact hne (Prod.mk.inj hEq).left.symm
          rw [hcard, S.property]⟩
      invFun := fun A ↦
        ⟨fun j ↦ (Finset.univ : Finset (Fin n)).filter fun i ↦ (j, i) ∈ A.val, by
          have hA := (Finset.mem_powersetCard.mp A.property).right
          have hbi : A.val = Finset.univ.biUnion fun j : Fin m ↦
              ((Finset.univ : Finset (Fin n)).filter fun i ↦ (j, i) ∈ A.val).map
                ⟨fun i ↦ (j, i), fun _ _ h ↦ (Prod.mk.inj h).right⟩ := by
            ext ⟨j, i⟩
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_filter]
            constructor
            · intro h; exact ⟨j, i, h, rfl⟩
            · rintro ⟨j', i', h', hEq⟩
              rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact h'
          have hcardA : A.val.card =
              ∑ j : Fin m, ((Finset.univ : Finset (Fin n)).filter fun i ↦ (j, i) ∈ A.val).card := by
            conv_lhs => rw [hbi]
            rw [Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun j _ ↦ Finset.card_map _
            · intro j₁ _ j₂ _ hne
              refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
              rcases Finset.mem_map.mp hp1 with ⟨i₁, _, rfl⟩
              rcases Finset.mem_map.mp hp2 with ⟨i₂, _, hEq⟩
              exact hne (Prod.mk.inj hEq).left.symm
          exact hcardA.symm.trans hA⟩
      left_inv := fun S ↦ Subtype.ext <| funext fun j ↦ by ext i; simp
      right_inv := fun A ↦ Subtype.ext <| by ext ⟨j, i⟩; simp }
  rw [Fintype.card_congr equivPow, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Single-column left insertion `z_{i,j} * z_{S, j}` on `Finset (Fin n) →₀ K`. -/
def leftInsertCol (q : K) {n : ℕ} (i : Fin n) (S : Finset (Fin n)) : Finset (Fin n) →₀ K :=
  if i ∈ S then 0 else Finsupp.single (insert i S) ((-q) ^ (S.filter (i < ·)).card)

theorem leftInsertCol_eq (q : K) {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    leftInsertCol q i S =
      if i ∈ S then 0 else Finsupp.single (insert i S) ((-q) ^ (S.filter (i < ·)).card) := by rfl

/-- Single-column right-crossing of $z_{i,j}$ past $z_{S, p}$ ($p < j$), returning a formal
linear combination of pairs `(S', l)` representing $\sum c \cdot z_{S', p} \wedge_q z_{l, j}$. -/
def crossCol (q : K) {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    (Finset (Fin n) × Fin n) →₀ K :=
  Finsupp.single (S, i) ((-1 : K) ^ S.card * if i ∈ S then q⁻¹ else 1) +
    if i ∈ S then 0
    else ∑ l ∈ S.filter (i < ·),
      Finsupp.single (insert i (S.erase l), l)
        ((-1 : K) ^ (S.card - 1) * (q - q⁻¹) * (-q) ^ (S.filter fun s ↦ i < s ∧ s < l).card)

theorem crossCol_eq (q : K) {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    crossCol q i S =
      Finsupp.single (S, i) ((-1 : K) ^ S.card * if i ∈ S then q⁻¹ else 1) +
        if i ∈ S then 0
        else ∑ l ∈ S.filter (i < ·),
          Finsupp.single (insert i (S.erase l), l)
            ((-1 : K) ^ (S.card - 1) * (q - q⁻¹) *
              (-q) ^ (S.filter fun s ↦ i < s ∧ s < l).card) := by rfl

/-- In `BZExtAlg K q n m`, moving `bzGen q i j` past `bzCol q S p` (with `p < j`) obeys the
exact closed-form `crossCol` formula. -/
theorem bzGen_mul_bzCol_of_lt (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin n) (S : Finset (Fin n))
    {p j : Fin m} (hpj : p < j) :
    bzGen (K := K) q i j * bzCol q S p =
      (crossCol q i S).sum fun sl c ↦ c • (bzCol q sl.fst p * bzGen q sl.snd j) := by
  induction hn : S.card using Nat.strongRecOn generalizing S i with
  | ind k ih =>
    by_cases hE : S = ∅
    · subst hE; simp [crossCol]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
      let a := S.max' hne
      let S' := S.erase a
      have haS : a ∈ S := Finset.max'_mem S hne
      have hanot : a ∉ S' := Finset.notMem_erase a S
      have hmax : ∀ x ∈ S', x < a := fun x hx ↦
        lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      have hS_eq : S = insert a S' := (Finset.insert_erase haS).symm
      have hcardS : S.card = S'.card + 1 := by
        rw [hS_eq, Finset.card_insert_of_notMem hanot]
      have hcard' : S'.card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem haS
      have hpass_gt : ∀ (b : Fin n), (∀ x ∈ S', x < b) →
          bzGen (K := K) q b j * bzCol q S' p =
            (-1 : K) ^ S'.card • (bzCol q S' p * bzGen q b j) := by
        intro b hb
        rw [ih S'.card hcard' b S' rfl]
        have hbnot : b ∉ S' := fun h ↦ lt_irrefl b (hb b h)
        have hfilt : S'.filter (b < ·) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x hx; exact not_lt.mpr (le_of_lt (hb x hx))
        simp [crossCol, hbnot, hfilt]
      rw [hS_eq, bzCol_insert_max q hmax p, ← mul_assoc]
      by_cases hia : i = a
      · subst hia
        have hsame : bzGen (K := K) q a j * bzGen q a p = (-q⁻¹) • (bzGen q a p * bzGen q a j) := by
          have h1 := bzGen_same_row (K := K) q a hpj
          calc bzGen (K := K) q a j * bzGen q a p
              = (-q⁻¹) • ((-q) • (bzGen q a j * bzGen q a p)) := by
                rw [smul_smul]; simp [hq0]
            _ = (-q⁻¹) • (bzGen q a p * bzGen q a j) := by rw [← h1]
        rw [hsame, smul_mul_assoc, mul_assoc, hpass_gt a hmax, mul_smul_comm, ← mul_assoc,
          ← bzCol_insert_max q hmax p, smul_smul]
        have hmem : a ∈ insert a S' := Finset.mem_insert_self a S'
        simp only [crossCol, hmem, ↓reduceIte, add_zero, Finsupp.sum_single_index, zero_smul,
          Finset.card_insert_of_notMem hanot]
        congr 1; rw [pow_succ]; ring
      · by_cases hlt : i < a
        · rw [bzGen_lt_gt q hlt hpj, add_mul, neg_mul, smul_mul_assoc, mul_assoc, mul_assoc,
            ih S'.card hcard' i S' rfl, hpass_gt a hmax]
          have hmem_iff : i ∈ insert a S' ↔ i ∈ S' := by simp [hia]
          by_cases hiS' : i ∈ S'
          · have hhi : i ∈ insert a S' := hmem_iff.mpr hiS'
            have hkill : bzGen (K := K) q i p * bzCol q S' p = 0 := by
              rw [bzGen_mul_bzCol]; simp only [hiS', ↓reduceIte]
            simp only [crossCol, hiS', hhi, ↓reduceIte, add_zero, Finsupp.sum_single_index,
              zero_smul, mul_smul_comm, ← mul_assoc, hkill, zero_mul, smul_zero, add_zero,
              ← bzCol_insert_max q hmax p, Finset.card_insert_of_notMem hanot, ← neg_smul]
            congr 1; rw [pow_succ]; ring
          · have hhi : i ∉ insert a S' := fun h ↦ hiS' (hmem_iff.mp h)
            have hsum_finset : ∀ (T : Finset (Fin n)) (g : Fin n → (Finset (Fin n) × Fin n) →₀ K),
                (∑ l ∈ T, g l).sum (fun sl c ↦ c • (bzCol q sl.fst p * bzGen q sl.snd j)) =
                  ∑ l ∈ T, (g l).sum (fun sl c ↦ c • (bzCol q sl.fst p * bzGen q sl.snd j)) := by
              intro T g
              induction T using Finset.cons_induction with
              | empty => simp
              | cons x s hx ihs =>
                rw [Finset.sum_cons, Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _),
                  ihs, Finset.sum_cons]
            simp only [crossCol, hiS', hhi, ↓reduceIte, mul_one]
            rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _),
              Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _),
              Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
              hsum_finset, hsum_finset]
            simp only [Finsupp.sum_single_index, zero_smul, mul_add, Finset.mul_sum,
              mul_smul_comm, ← mul_assoc, ← bzCol_insert_max q hmax p,
              Finset.card_insert_of_notMem hanot]
            rw [bzGen_mul_bzCol q i S' p]
            simp only [hiS', ↓reduceIte, smul_mul_assoc, smul_smul, neg_add, ← neg_smul,
              ← Finset.sum_neg_distrib]
            have hfilt_eq : (insert a S').filter (i < ·) = insert a (S'.filter (i < ·)) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hx, hix⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hx, hix⟩
              · rintro (rfl | ⟨hx, hix⟩)
                · exact ⟨Or.inl rfl, hlt⟩
                · exact ⟨Or.inr hx, hix⟩
            have hanot_f : a ∉ S'.filter (i < ·) := fun h ↦ hanot (Finset.mem_filter.mp h).left
            rw [hfilt_eq, Finset.sum_insert hanot_f]
            have hterm0 : (-((-1 : K) ^ S'.card)) • (bzCol q (insert a S') p * bzGen q i j) =
                (-1 : K) ^ (S'.card + 1) • (bzCol q (insert a S') p * bzGen q i j) := by
              congr 1; rw [pow_succ]; ring
            have hterm_a :
                ((q - q⁻¹) * ((-1 : K) ^ S'.card * (-q) ^ (S'.filter (i < ·)).card)) •
                  (bzCol q (insert i S') p * bzGen q a j) =
                ((-1 : K) ^ (S'.card + 1 - 1) * (q - q⁻¹) *
                    (-q) ^ ((insert a S').filter fun s ↦ i < s ∧ s < a).card) •
                  (bzCol q (insert i ((insert a S').erase a)) p * bzGen q a j) := by
              have her : (insert a S').erase a = S' := Finset.erase_insert hanot
              have hfa : (insert a S').filter (fun s ↦ i < s ∧ s < a) = S'.filter (i < ·) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hx, h1, h2⟩
                  · exact (lt_irrefl a h2).elim
                  · exact ⟨hx, h1⟩
                · rintro ⟨hx, h1⟩
                  exact ⟨Or.inr hx, h1, hmax x hx⟩
              rw [her, hfa, Nat.add_sub_cancel]; congr 1; ring
            have hterm_sum :
                (∑ l ∈ S'.filter (i < ·),
                  -((-1 : K) ^ (S'.card - 1) * (q - q⁻¹) *
                      (-q) ^ (S'.filter fun s ↦ i < s ∧ s < l).card) •
                    (bzGen q a p * bzCol q (insert i (S'.erase l)) p * bzGen q l j)) =
                ∑ l ∈ S'.filter (i < ·),
                  ((-1 : K) ^ (S'.card + 1 - 1) * (q - q⁻¹) *
                      (-q) ^ ((insert a S').filter fun s ↦ i < s ∧ s < l).card) •
                    (bzCol q (insert i ((insert a S').erase l)) p * bzGen q l j) := by
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              have hlS' : l ∈ S' := (Finset.mem_filter.mp hl).left
              have hne_la : l ≠ a := ne_of_lt (hmax l hlS')
              have hmax_er : ∀ x ∈ insert i (S'.erase l), x < a := fun x hx ↦ by
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hlt
                · exact hmax x (Finset.mem_of_mem_erase hx')
              rw [← bzCol_insert_max q hmax_er p]
              have hins_eq : insert a (insert i (S'.erase l)) =
                  insert i ((insert a S').erase l) := by
                ext x; simp only [Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro (rfl | rfl | ⟨hxl, hxS'⟩)
                  · exact Or.inr ⟨hne_la.symm, Or.inl rfl⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hxl, Or.inr hxS'⟩
                · rintro (rfl | ⟨hxl, rfl | hxS'⟩)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr ⟨hxl, hxS'⟩)
              have hfl : (insert a S').filter (fun s ↦ i < s ∧ s < l) =
                  S'.filter (fun s ↦ i < s ∧ s < l) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hx, h1, h2⟩
                  · exact (lt_asymm (hmax l hlS') h2).elim
                  · exact ⟨hx, h1, h2⟩
                · rintro ⟨hx, h1, h2⟩; exact ⟨Or.inr hx, h1, h2⟩
              have hpos : 1 ≤ S'.card := Finset.card_pos.mpr ⟨l, hlS'⟩
              rw [hins_eq, hfl, Nat.add_sub_cancel]
              congr 1
              have hpow : (-1 : K) ^ S'.card = -((-1 : K) ^ (S'.card - 1)) := by
                conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
                ring
              rw [hpow]; ring
            rw [hterm0, hterm_a, hterm_sum]; abel
        · have hgt : a < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hia)
          have hcomm : bzGen (K := K) q i j * bzGen q a p = -(bzGen q a p * bzGen q i j) := by
            have h1 := bzGen_lt_lt (K := K) q hgt hpj
            rw [h1, neg_neg]
          have hgtS : ∀ x ∈ insert a S', x < i := fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hgt
            · exact lt_trans (hmax x hx') hgt
          have hi_not : i ∉ insert a S' := fun h ↦ lt_irrefl i (hgtS i h)
          have hfilt : (insert a S').filter (i < ·) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x hx; exact not_lt.mpr (le_of_lt (hgtS x hx))
          rw [hcomm, neg_mul, mul_assoc, hpass_gt i (fun x hx ↦ lt_trans (hmax x hx) hgt),
            mul_smul_comm, ← mul_assoc, ← bzCol_insert_max q hmax p, ← neg_smul]
          simp only [crossCol, hi_not, ↓reduceIte, mul_one, hfilt, Finset.sum_empty, add_zero,
            Finsupp.sum_single_index, zero_smul, Finset.card_insert_of_notMem hanot]
          congr 1; rw [pow_succ]; ring

/-- Right-to-left crossing of a single generator `z_{i, j}` from column `p` up to column `j`
on `QExtNM K n m`. -/
def leftMulStep (q : K) {n m : ℕ} (j : Fin m) :
    (p : ℕ) → p ≤ j.val → Fin n → (Fin m → Finset (Fin n)) → QExtNM K n m
  | 0, _, i, S =>
      if h0 : j.val = 0 then
        (leftInsertCol q i (S j)).sum fun T c ↦ c • zTuple (Function.update S j T)
      else
        (crossCol q i (S ⟨0, by omega⟩)).sum fun tl c ↦
          c • leftMulStep q j 1 (by omega) tl.snd (Function.update S ⟨0, by omega⟩ tl.fst)
  | p + 1, hp, i, S =>
      if hpj : p + 1 = j.val then
        (leftInsertCol q i (S j)).sum fun T c ↦ c • zTuple (Function.update S j T)
      else
        (crossCol q i (S ⟨p + 1, by omega⟩)).sum fun tl c ↦
          c • leftMulStep q j (p + 2) (by omega) tl.snd (Function.update S ⟨p + 1, by omega⟩ tl.fst)
termination_by p _ _ _ => j.val - p

theorem leftMulStep_eq_self (q : K) {n m : ℕ} (j : Fin m) (hp : j.val ≤ j.val) (i : Fin n)
    (S : Fin m → Finset (Fin n)) :
    leftMulStep q j j.val hp i S =
      (leftInsertCol q i (S j)).sum fun T c ↦ c • zTuple (Function.update S j T) := by
  have h : ∀ (p : ℕ) (hp : p ≤ j.val), p = j.val →
      leftMulStep q j p hp i S =
        (leftInsertCol q i (S j)).sum fun T c ↦ c • zTuple (Function.update S j T) := by
    intro p hp hpj
    cases p with
    | zero =>
      conv_lhs => unfold leftMulStep
      simp [hpj.symm]
    | succ k =>
      conv_lhs => unfold leftMulStep
      simp [hpj]
  exact h j.val hp rfl

theorem leftMulStep_of_lt (q : K) {n m : ℕ} (j : Fin m) (p : ℕ) (hp : p < j.val) (i : Fin n)
    (S : Fin m → Finset (Fin n)) :
    leftMulStep q j p (le_of_lt hp) i S =
      (crossCol q i (S ⟨p, lt_trans hp j.isLt⟩)).sum fun tl c ↦
        c • leftMulStep q j (p + 1) hp tl.snd
          (Function.update S ⟨p, lt_trans hp j.isLt⟩ tl.fst) := by
  cases p with
  | zero =>
    conv_lhs => unfold leftMulStep
    have hne : j.val ≠ 0 := by omega
    simp [hne]
  | succ k =>
    conv_lhs => unfold leftMulStep
    have hne : k + 1 ≠ j.val := by omega
    simp [hne]

/-- Every monomial in `BZExtAlg K q n m` is a `K`-linear combination of ordered tuple monomials
`bzTuple q S`. -/
theorem span_bzTuple_eq_top (q : K) (hq0 : q ≠ 0) (n m : ℕ) :
    Submodule.span K (Set.range (bzTuple (K := K) (n := n) (m := m) q)) = ⊤ := by
  have hmul_closed : ∀ (i : Fin n) (j : Fin m) (S : Fin m → Finset (Fin n)),
      bzGen (K := K) q i j * bzTuple q S ∈
        Submodule.span K (Set.range (bzTuple (K := K) (n := n) (m := m) q)) := by
    intro i j S
    have hsplit : ∀ (p : ℕ) (hp : p ≤ j.val) (i' : Fin n) (S' : Fin m → Finset (Fin n)),
        (((List.finRange m).take p).map fun c ↦ bzCol q (S' c) c).prod *
          (bzGen (K := K) q i' j *
            (((List.finRange m).drop p).map fun c ↦ bzCol q (S' c) c).prod) ∈
          Submodule.span K (Set.range (bzTuple (K := K) (n := n) (m := m) q)) := by
      intro p hp
      have hrec : ∀ (d : ℕ) (p' : ℕ) (hp' : p' ≤ j.val), j.val - p' = d →
          ∀ (i' : Fin n) (S' : Fin m → Finset (Fin n)),
            (((List.finRange m).take p').map fun c ↦ bzCol q (S' c) c).prod *
              (bzGen (K := K) q i' j *
                (((List.finRange m).drop p').map fun c ↦ bzCol q (S' c) c).prod) ∈
              Submodule.span K (Set.range (bzTuple (K := K) (n := n) (m := m) q)) := by
        intro d
        induction d with
        | zero =>
          intro p' hp' hd i' S'
          have hpj : p' = j.val := by omega
          subst hpj
          have hdrop : (List.finRange m).drop j.val = j :: (List.finRange m).drop (j.val + 1) := by
            have hjlt : j.val < (List.finRange m).length := by simp
            rw [← List.cons_getElem_drop_succ (h := hjlt)]
            simp
          rw [hdrop, List.map_cons, List.prod_cons, ← mul_assoc (bzGen q i' j),
            bzGen_mul_bzCol q i' (S' j) j]
          by_cases hi : i' ∈ S' j
          · simp [hi]
          · simp only [hi, ↓reduceIte, smul_mul_assoc, mul_smul_comm]
            refine Submodule.smul_mem _ _ ?_
            refine Submodule.subset_span ⟨Function.update S' j (insert i' (S' j)), ?_⟩
            unfold bzTuple
            conv_lhs =>
              rw [← List.take_append_drop j.val (List.finRange m), hdrop, List.map_append,
                List.prod_append, List.map_cons, List.prod_cons]
            have htake : ((List.finRange m).take j.val).map
                (fun c ↦ bzCol q (Function.update S' j (insert i' (S' j)) c) c) =
                ((List.finRange m).take j.val).map (fun c ↦ bzCol q (S' c) c) := by
              refine List.map_congr_left fun c hc ↦ ?_
              obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
              have hlt : idx < j.val := by
                have := hidx; rw [List.length_take, List.length_finRange] at this; omega
              have hne : c ≠ j := by
                intro hcj; subst hcj
                have hval := congrArg Fin.val hEq
                rw [List.getElem_take, List.getElem_finRange] at hval
                dsimp at hval; omega
              rw [Function.update_of_ne hne]
            have hdrop2 : ((List.finRange m).drop (j.val + 1)).map
                (fun c ↦ bzCol q (Function.update S' j (insert i' (S' j)) c) c) =
                ((List.finRange m).drop (j.val + 1)).map (fun c ↦ bzCol q (S' c) c) := by
              refine List.map_congr_left fun c hc ↦ ?_
              obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
              have hne : c ≠ j := by
                intro hcj; subst hcj
                have hval := congrArg Fin.val hEq
                rw [List.getElem_drop, List.getElem_finRange] at hval
                dsimp at hval; omega
              rw [Function.update_of_ne hne]
            rw [htake, hdrop2, Function.update_self]
        | succ d ih =>
          intro p' hp' hd i' S'
          have hp_lt : p' < j.val := by omega
          let pFin : Fin m := ⟨p', by omega⟩
          have hdrop : (List.finRange m).drop p' = pFin :: (List.finRange m).drop (p' + 1) := by
            have hplt : p' < (List.finRange m).length := by rw [List.length_finRange]; omega
            rw [← List.cons_getElem_drop_succ (h := hplt)]
            simp [pFin]
          rw [hdrop, List.map_cons, List.prod_cons, ← mul_assoc (bzGen q i' j),
            bzGen_mul_bzCol_of_lt q hq0 i' (S' pFin) (Fin.mk_lt_mk.mpr hp_lt)]
          rw [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
          refine Submodule.sum_mem _ fun sl _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm]
          refine Submodule.smul_mem _ _ ?_
          rw [mul_assoc (bzCol q sl.fst pFin), ← mul_assoc (((List.finRange m).take p').map _).prod]
          let S'' := Function.update S' pFin sl.fst
          have htake_succ : ((List.finRange m).take (p' + 1)).map (fun c ↦ bzCol q (S'' c) c) =
              ((List.finRange m).take p').map (fun c ↦ bzCol q (S' c) c) ++
                [bzCol q sl.fst pFin] := by
            have hplt : p' < (List.finRange m).length := by rw [List.length_finRange]; omega
            rw [List.take_succ_eq_append_getElem hplt, List.map_append, List.map_singleton]
            congr 1
            · refine List.map_congr_left fun c hc ↦ ?_
              obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
              have hlt : idx < p' := by
                have := hidx; rw [List.length_take, List.length_finRange] at this; omega
              have hne : c ≠ pFin := by
                intro hcp; subst hcp
                have hval := congrArg Fin.val hEq
                rw [List.getElem_take, List.getElem_finRange] at hval
                dsimp [pFin] at hval; omega
              dsimp only [S'']
              rw [Function.update_of_ne hne]
            · simp [S'', pFin]
          have hdrop_eq : ((List.finRange m).drop (p' + 1)).map (fun c ↦ bzCol q (S'' c) c) =
              ((List.finRange m).drop (p' + 1)).map (fun c ↦ bzCol q (S' c) c) := by
            refine List.map_congr_left fun c hc ↦ ?_
            obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
            have hne : c ≠ pFin := by
              intro hcp; subst hcp
              have hval := congrArg Fin.val hEq
              rw [List.getElem_drop, List.getElem_finRange] at hval
              dsimp [pFin] at hval; omega
            dsimp only [S'']
            rw [Function.update_of_ne hne]
          have hrew : (((List.finRange m).take p').map fun c ↦ bzCol q (S' c) c).prod *
              bzCol q sl.fst pFin =
              (((List.finRange m).take (p' + 1)).map fun c ↦ bzCol q (S'' c) c).prod := by
            rw [htake_succ, List.prod_append, List.prod_singleton]
          rw [hrew, ← hdrop_eq]
          exact ih (p' + 1) (by omega) (by omega) sl.snd S''
      exact hrec (j.val - p) p hp rfl
    have h0 := hsplit 0 (Nat.zero_le _) i S
    simpa [bzTuple] using h0
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K (BZRel K q n m) x
  have h1_mem : (1 : BZExtAlg K q n m) ∈
      Submodule.span K (Set.range (bzTuple (K := K) (n := n) (m := m) q)) :=
    Submodule.subset_span ⟨fun _ ↦ ∅, bzTuple_empty q⟩
  have hleft_mul : ∀ (z : FreeAlgebra K (Fin n × Fin m)) (w : BZExtAlg K q n m),
      w ∈ Submodule.span K (Set.range (bzTuple (K := K) (n := n) (m := m) q)) →
      RingQuot.mkAlgHom K (BZRel K q n m) z * w ∈
        Submodule.span K (Set.range (bzTuple (K := K) (n := n) (m := m) q)) := by
    intro z
    induction z using FreeAlgebra.induction with
    | grade0 c =>
      intro w hw
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ c hw
    | grade1 p =>
      intro w hw
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
        rw [mul_add]; exact Submodule.add_mem _ ha hb) (fun c a _ ha ↦ by
        rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hw
      rintro _ ⟨S, rfl⟩
      exact hmul_closed p.fst p.snd S
    | add z₁ z₂ h₁ h₂ =>
      intro w hw
      rw [map_add, add_mul]
      exact Submodule.add_mem _ (h₁ w hw) (h₂ w hw)
    | mul z₁ z₂ h₁ h₂ =>
      intro w hw
      rw [map_mul, mul_assoc]
      exact h₁ _ (h₂ w hw)
  simpa using hleft_mul y 1 h1_mem

end ConcreteModel

/-! ### 3. Commuting $U_q(\mathfrak{sl}_n)$ and $\dot{U}^n(\mathfrak{gl}_m)$ Actions &
Lemma 4.2.3 -/

section QuantumActions

variable {K : Type u} [Field K]

/-- Weight-tuple projection `idemp` on `QExtNMDeg K n m K_deg`. -/
def qExtNMWeightProj {n m K_deg : ℕ} (ν : GlWeight m) :
    Module.End K (QExtNMDeg K n m K_deg) :=
  Finsupp.lsum K fun S ↦ LinearMap.toSpanSingleton K _ <|
    if (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν then Finsupp.single S 1 else 0

/-- Raising operator $E_p$ (`lem:Eaction`, Eq. 1067 of `webs.tex`) directly on `QExtNMDeg`:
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
                  p1 ((S.val p1).erase r.val), by
                have hne : p0 ≠ p1 := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
                have hsum : (∑ j : Fin m,
                    (Function.update (Function.update S.val p0 (insert r.val (S.val p0)))
                      p1 ((S.val p1).erase r.val) j).card) = ∑ j : Fin m, (S.val j).card := by
                  have hr1 : r.val ∈ S.val p1 := r.property
                  have hpos : 1 ≤ (S.val p1).card := Finset.card_pos.mpr ⟨r.val, hr1⟩
                  have hsplit : ∀ f : Fin m → ℕ, (∑ j : Fin m, f j) =
                      f p0 + f p1 + ∑ j ∈ (Finset.univ.erase p0).erase p1, f j := fun f ↦ by
                    have hp0 : p0 ∈ Finset.univ := Finset.mem_univ _
                    have hp1 : p1 ∈ Finset.univ.erase p0 :=
                      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
                    rw [← Finset.add_sum_erase _ _ hp0, ← Finset.add_sum_erase _ _ hp1, add_assoc]
                  rw [hsplit, hsplit]
                  have hrest :
                      (∑ j ∈ (Finset.univ.erase p0).erase p1,
                        (Function.update (Function.update S.val p0 (insert r.val (S.val p0)))
                          p1 ((S.val p1).erase r.val) j).card) =
                      ∑ j ∈ (Finset.univ.erase p0).erase p1, (S.val j).card := by
                    refine Finset.sum_congr rfl fun j hj ↦ ?_
                    have h1 : j ≠ p1 := (Finset.mem_erase.mp hj).left
                    have h0 : j ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).right).left
                    simp [Function.update_of_ne h1, Function.update_of_ne h0]
                  rw [hrest, Function.update_of_ne hne, Function.update_self, Function.update_self,
                    Finset.card_insert_of_notMem hr, Finset.card_erase_of_mem hr1]
                  omega
                rw [hsum, S.property]⟩ 1

/-- Lowering operator $F_p$ (`lem:Eaction`, Eq. 1069 of `webs.tex`) directly on `QExtNMDeg`:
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
                  p1 (insert r.val (S.val p1)), by
                have hne : p0 ≠ p1 := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
                have hsum : (∑ j : Fin m,
                    (Function.update (Function.update S.val p0 ((S.val p0).erase r.val))
                      p1 (insert r.val (S.val p1)) j).card) = ∑ j : Fin m, (S.val j).card := by
                  have hr0 : r.val ∈ S.val p0 := r.property
                  have hpos : 1 ≤ (S.val p0).card := Finset.card_pos.mpr ⟨r.val, hr0⟩
                  have hsplit : ∀ f : Fin m → ℕ, (∑ j : Fin m, f j) =
                      f p0 + f p1 + ∑ j ∈ (Finset.univ.erase p0).erase p1, f j := fun f ↦ by
                    have hp0 : p0 ∈ Finset.univ := Finset.mem_univ _
                    have hp1 : p1 ∈ Finset.univ.erase p0 :=
                      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
                    rw [← Finset.add_sum_erase _ _ hp0, ← Finset.add_sum_erase _ _ hp1, add_assoc]
                  rw [hsplit, hsplit]
                  have hrest :
                      (∑ j ∈ (Finset.univ.erase p0).erase p1,
                        (Function.update (Function.update S.val p0 ((S.val p0).erase r.val))
                          p1 (insert r.val (S.val p1)) j).card) =
                      ∑ j ∈ (Finset.univ.erase p0).erase p1, (S.val j).card := by
                    refine Finset.sum_congr rfl fun j hj ↦ ?_
                    have h1 : j ≠ p1 := (Finset.mem_erase.mp hj).left
                    have h0 : j ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).right).left
                    simp [Function.update_of_ne h1, Function.update_of_ne h0]
                  rw [hrest, Function.update_of_ne hne, Function.update_self, Function.update_self,
                    Finset.card_erase_of_mem hr0, Finset.card_insert_of_notMem hr]
                  omega
                rw [hsum, S.property]⟩ 1

theorem qExtNMWeightProj_single {n m K_deg : ℕ} (ν : GlWeight m)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    qExtNMWeightProj (K := K) ν (Finsupp.single S (1 : K)) =
      if (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν then Finsupp.single S 1 else 0 := by
  simp [qExtNMWeightProj]

theorem qExtNMLadderE_single (q : K) {n m K_deg : ℕ} (p : Fin (m - 1))
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    qExtNMLadderE (K := K) q p (Finsupp.single S (1 : K)) =
      let p0 : Fin m := ⟨p.val, by omega⟩
      let p1 : Fin m := ⟨p.val + 1, by omega⟩
      ((-1 : K) ^ ((S.val p1).card + 1)) •
        ∑ r ∈ (S.val p1).attach,
          if hr : r.val ∈ S.val p0 then 0
          else
            ((-q) ^ (-(((S.val p1).filter (· < r.val)).card : ℤ)) *
              (-q) ^ (invCount (S.val p0) {r.val})) •
              Finsupp.single
                ⟨Function.update (Function.update S.val p0 (insert r.val (S.val p0)))
                    p1 ((S.val p1).erase r.val), by
                  have hne : p0 ≠ p1 := fun h ↦ by
                    have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
                  have hr1 : r.val ∈ S.val p1 := r.property
                  have hpos : 1 ≤ (S.val p1).card := Finset.card_pos.mpr ⟨r.val, hr1⟩
                  have hsplit : ∀ f : Fin m → ℕ, (∑ j : Fin m, f j) =
                      f p0 + f p1 + ∑ j ∈ (Finset.univ.erase p0).erase p1, f j := fun f ↦ by
                    have hp0 : p0 ∈ Finset.univ := Finset.mem_univ _
                    have hp1 : p1 ∈ Finset.univ.erase p0 :=
                      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
                    rw [← Finset.add_sum_erase _ _ hp0, ← Finset.add_sum_erase _ _ hp1, add_assoc]
                  have hsum : (∑ j : Fin m,
                      (Function.update (Function.update S.val p0 (insert r.val (S.val p0)))
                        p1 ((S.val p1).erase r.val) j).card) = ∑ j : Fin m, (S.val j).card := by
                    rw [hsplit, hsplit]
                    have hrest :
                        (∑ j ∈ (Finset.univ.erase p0).erase p1,
                          (Function.update (Function.update S.val p0 (insert r.val (S.val p0)))
                            p1 ((S.val p1).erase r.val) j).card) =
                        ∑ j ∈ (Finset.univ.erase p0).erase p1, (S.val j).card := by
                      refine Finset.sum_congr rfl fun j hj ↦ ?_
                      have h1 : j ≠ p1 := (Finset.mem_erase.mp hj).left
                      have h0 : j ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).right).left
                      simp [Function.update_of_ne h1, Function.update_of_ne h0]
                    rw [hrest, Function.update_of_ne hne, Function.update_self,
                      Function.update_self, Finset.card_insert_of_notMem hr,
                      Finset.card_erase_of_mem hr1]
                    omega
                  rw [hsum, S.property]⟩ 1 := by
  simp [qExtNMLadderE]

theorem qExtNMLadderF_single (q : K) {n m K_deg : ℕ} (p : Fin (m - 1))
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    qExtNMLadderF (K := K) q p (Finsupp.single S (1 : K)) =
      let p0 : Fin m := ⟨p.val, by omega⟩
      let p1 : Fin m := ⟨p.val + 1, by omega⟩
      ((-1 : K) ^ ((S.val p0).card + 1)) •
        ∑ r ∈ (S.val p0).attach,
          if hr : r.val ∈ S.val p1 then 0
          else
            ((-q) ^ (-(((S.val p0).filter (r.val < ·)).card : ℤ)) *
              (-q) ^ (invCount {r.val} (S.val p1))) •
              Finsupp.single
                ⟨Function.update (Function.update S.val p0 ((S.val p0).erase r.val))
                    p1 (insert r.val (S.val p1)), by
                  have hne : p0 ≠ p1 := fun h ↦ by
                    have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
                  have hr0 : r.val ∈ S.val p0 := r.property
                  have hpos : 1 ≤ (S.val p0).card := Finset.card_pos.mpr ⟨r.val, hr0⟩
                  have hsplit : ∀ f : Fin m → ℕ, (∑ j : Fin m, f j) =
                      f p0 + f p1 + ∑ j ∈ (Finset.univ.erase p0).erase p1, f j := fun f ↦ by
                    have hp0 : p0 ∈ Finset.univ := Finset.mem_univ _
                    have hp1 : p1 ∈ Finset.univ.erase p0 :=
                      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
                    rw [← Finset.add_sum_erase _ _ hp0, ← Finset.add_sum_erase _ _ hp1, add_assoc]
                  have hsum : (∑ j : Fin m,
                      (Function.update (Function.update S.val p0 ((S.val p0).erase r.val))
                        p1 (insert r.val (S.val p1)) j).card) = ∑ j : Fin m, (S.val j).card := by
                    rw [hsplit, hsplit]
                    have hrest :
                        (∑ j ∈ (Finset.univ.erase p0).erase p1,
                          (Function.update (Function.update S.val p0 ((S.val p0).erase r.val))
                            p1 (insert r.val (S.val p1)) j).card) =
                        ∑ j ∈ (Finset.univ.erase p0).erase p1, (S.val j).card := by
                      refine Finset.sum_congr rfl fun j hj ↦ ?_
                      have h1 : j ≠ p1 := (Finset.mem_erase.mp hj).left
                      have h0 : j ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).right).left
                      simp [Function.update_of_ne h1, Function.update_of_ne h0]
                    rw [hrest, Function.update_of_ne hne, Function.update_self,
                      Function.update_self, Finset.card_erase_of_mem hr0,
                      Finset.card_insert_of_notMem hr]
                    omega
                  rw [hsum, S.property]⟩ 1 := by
  simp [qExtNMLadderF]

end QuantumActions

end Papers.arxiv_1210_6437
