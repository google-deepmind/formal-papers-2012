module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuchao Li, Shujing Wang, "Further analysis on the total number of subtrees of trees",
arXiv:1204.6152 (v1), https://arxiv.org/abs/1204.6152. Original paper copyright (c) 2012 the
author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1204_6152.BranchDecomp
public import Papers.arxiv_1204_6152.TreeFamilies
public import PaperLib.Combinatorics.DistanceSpectrum.Starlike

/-!
# Path Minimality and Tree Family Classifications

This module establishes the leaf-deletion subtree formulas, the Székely--Wang path minimality
theorem (`Papers.arxiv_1204_6152.IsTree.choose_le_subtreeCount` and
`Papers.arxiv_1204_6152.IsTree.subtreeCount_eq_choose_iff_iso_pathGraph`), and the boundary
tree-family classifications used in the extremal characterizations for trees with prescribed leaf
counts or bipartition sizes.

## Main declarations

- **Leaf-deletion subtree lemmas**:
  - `IsTree.branchSet_eq_compl_of_isLeaf`
  - `IsTree.isTree_induce_compl_of_isLeaf`
  - `IsTree.subtreeCountAt_of_isLeaf`
  - `IsTree.subtreeCount_of_isLeaf`
- **Path minimality**:
  - `IsTree.choose_le_subtreeCount`
  - `IsTree.subtreeCount_eq_choose_iff_iso_pathGraph`
  - `IsTree.choose_lt_subtreeCount_of_not_iso_pathGraph`
  - `IsTree.subtreeCount_pathGraph_le`
  - `IsTree.subtreeCount_eq_subtreeCount_pathGraph_iff`
  - `IsTree.subtreeCount_pathGraph_lt_of_not_iso`
- **Boundary classifications and partition sums**:
  - `IsTree.nonempty_iso_pathGraph_of_card_leafFinset_eq_two`
  - `IsTree.exists_iso_starGraph_of_card_leafFinset_eq_pred`
  - `subtreeCount_sum_of_isCompl_no_edges`
  - `IsTree.subtreeCount_eq_of_card_leafFinset_eq_two`
  - `IsTree.subtreeCount_eq_of_card_leafFinset_eq_pred`

## Source correspondence

Corresponds to Lemma 2.1 in Section 2 and the boundary tree-family
classifications used in Theorems 1.1 and 1.3 in Section 1 of `MS.tex`
(`arXiv:1204.6152v1`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 1. Leaf-Deletion Subtree Formulas -/

section LeafDeletion

variable {V : Type*}

/-- In a tree `T`, if `u` is a leaf with neighbor `w`, then the branch `branchSet T u w` equals
the complement `{u}ᶜ`. -/
theorem IsTree.branchSet_eq_compl_of_isLeaf {T : SimpleGraph V} (hT : T.IsTree)
    {u w : V} (hu : T.IsLeaf u) (huw : T.Adj u w) :
    branchSet T u w = ({u}ᶜ : Set V) := by
  ext v
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hvu, _, _⟩
    exact hvu
  · intro hvu
    obtain ⟨w', hw', _⟩ := IsTree.existsUnique_neighbor_mem_branchSet hT hvu
    have hweq : w'.1 = w := hu.eq_of_adj w'.2 huw
    exact hweq ▸ hw'

/-- Deleting a leaf `u` from a tree `T` leaves a tree `T.induce ({u}ᶜ : Set V)`. -/
theorem IsTree.isTree_induce_compl_of_isLeaf {T : SimpleGraph V} (hT : T.IsTree)
    {u : V} (hu : T.IsLeaf u) :
    (T.induce ({u}ᶜ : Set V)).IsTree := by
  obtain ⟨w, huw⟩ := hu.nonempty_neighborSet
  rw [← IsTree.branchSet_eq_compl_of_isLeaf hT hu huw]
  exact IsTree.isTree_induce_branchSet hT huw

/-- In a finite tree `T`, if `u` is a leaf adjacent to `w`, then the number of subtrees containing
`u` satisfies `f_T(u) = f_{T - u}(w) + 1`. -/
theorem IsTree.subtreeCountAt_of_isLeaf [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u w : V} (hu : T.IsLeaf u) (huw : T.Adj u w) [Fintype ({u}ᶜ : Set V)] :
    subtreeCountAt T u = subtreeCountAt (T.induce ({u}ᶜ : Set V)) ⟨w, huw.ne.symm⟩ + 1 := by
  classical
  rw [IsTree.subtreeCountAt_eq_prod_branches hT u]
  have huniq : ∀ v : T.neighborSet u, v = ⟨w, huw⟩ := fun v ↦
    Subtype.ext (hu.eq_of_adj v.2 huw)
  let _ : Unique (T.neighborSet u) :=
    { default := ⟨w, huw⟩
      uniq := huniq }
  have hprod :
      (∏ v : T.neighborSet u,
        (@subtreeCountAt _ (T.induce (branchSet T u v.1)) (Fintype.ofFinite _)
          ⟨v.1, mem_branchSet_self v.2⟩ + 1)) =
      @subtreeCountAt _ (T.induce (branchSet T u w)) (Fintype.ofFinite _)
        ⟨w, mem_branchSet_self huw⟩ + 1 := by
    convert Fintype.prod_unique
      (fun v : T.neighborSet u ↦
        @subtreeCountAt _ (T.induce (branchSet T u v.1)) (Fintype.ofFinite _)
          ⟨v.1, mem_branchSet_self v.2⟩ + 1)
  rw [hprod]
  have hbr := IsTree.branchSet_eq_compl_of_isLeaf hT hu huw
  let e : T.induce (branchSet T u w) ≃g T.induce ({u}ᶜ : Set V) :=
    { toEquiv :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hbr ▸ hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, hbr.symm ▸ hx⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  have hiso := @Iso.subtreeCountAt_eq _ _ (Fintype.ofFinite _) ‹Fintype ({u}ᶜ : Set V)› _ _ e
    ⟨w, mem_branchSet_self huw⟩
  change @subtreeCountAt _ (T.induce (branchSet T u w)) (Fintype.ofFinite _)
      ⟨w, mem_branchSet_self huw⟩ =
    subtreeCountAt (T.induce ({u}ᶜ : Set V)) ⟨w, huw.ne.symm⟩ at hiso
  rw [hiso]

/-- Leaf-deletion subtree-count identity: for a leaf `u` adjacent to `w` in a finite tree `T`,
`F(T) = f_{T - u}(w) + 1 + F(T - u)`. -/
theorem IsTree.subtreeCount_of_isLeaf [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u w : V} (hu : T.IsLeaf u) (huw : T.Adj u w) [Fintype ({u}ᶜ : Set V)] :
    subtreeCount T =
      subtreeCountAt (T.induce ({u}ᶜ : Set V)) ⟨w, huw.ne.symm⟩ + 1 +
        subtreeCount (T.induce ({u}ᶜ : Set V)) := by
  rw [subtreeCount_eq_at_add_delete T u, IsTree.subtreeCountAt_of_isLeaf hT hu huw]

end LeafDeletion

/-! ### 2. Path Minimality -/

section PathMinimality

variable {V : Type*}

private lemma eq_zero_or_add_one_eq_of_prod_eq {m : ℕ} (k : Fin m)
    (h : (k.val + 1) * (m - k.val) = m) :
    k.val = 0 ∨ k.val + 1 = m := by
  have hk : k.val < m := k.isLt
  set y : ℕ := m - k.val - 1
  have hy : m - k.val = y + 1 := by omega
  have hm : k.val + y + 1 = m := by omega
  rw [hy] at h
  rw [add_mul, mul_add, mul_one, one_mul] at h
  have hzero : k.val * y = 0 := by omega
  rcases Nat.mul_eq_zero.mp hzero with h0 | hy0
  · exact Or.inl h0
  · exact Or.inr (by omega)

private lemma isTree_iso_pathGraph_extend_of_isLeaf {m : ℕ} {T : SimpleGraph V}
    {u w : V} (hu : T.IsLeaf u) (huw : T.Adj u w)
    (e₀ : T.induce ({u}ᶜ : Set V) ≃g pathGraph m)
    (h0 : (e₀ ⟨w, Set.mem_compl_singleton_iff.mpr huw.ne.symm⟩).val = 0) :
    Nonempty (T ≃g pathGraph (m + 1)) := by
  classical
  let toF : V → Fin (m + 1) := fun v ↦
    if hv : v = u then 0 else (e₀ ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩).succ
  let invF : Fin (m + 1) → V := fun j ↦
    if hj : j.val = 0 then u else (e₀.symm ⟨j.val - 1, by omega⟩).1
  let f : V ≃ Fin (m + 1) :=
    { toFun := toF
      invFun := invF
      left_inv := fun v ↦ by
        by_cases hv : v = u
        · subst hv
          simp [toF, invF]
        · simp only [toF, invF, hv, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, Nat.add_sub_cancel]
          have heq : (⟨(e₀ ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩).val,
              (e₀ ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩).isLt⟩ : Fin m) =
              e₀ ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩ := Fin.eta _ _
          rw [heq, e₀.symm_apply_apply]
      right_inv := fun j ↦ by
        by_cases hj : j.val = 0
        · simp only [toF, invF, hj, ↓reduceDIte]
          exact Fin.ext hj.symm
        · simp only [toF, invF, hj, ↓reduceDIte]
          have hne : (e₀.symm ⟨j.val - 1, by omega⟩).1 ≠ u :=
            Set.mem_compl_singleton_iff.mp (e₀.symm ⟨j.val - 1, by omega⟩).2
          simp only [hne, ↓reduceDIte]
          have hsub : (⟨(e₀.symm ⟨j.val - 1, by omega⟩).1,
              Set.mem_compl_singleton_iff.mpr hne⟩ : ({u}ᶜ : Set V)) =
              e₀.symm ⟨j.val - 1, by omega⟩ := Subtype.ext rfl
          rw [hsub, e₀.apply_symm_apply]
          apply Fin.ext
          dsimp
          omega }
  refine ⟨{
    toEquiv := f
    map_rel_iff' := fun {a b} ↦ by
      change (pathGraph (m + 1)).Adj (toF a) (toF b) ↔ T.Adj a b
      by_cases ha : a = u <;> by_cases hb : b = u
      · subst a; subst b
        simp [toF]
      · subst a
        simp only [toF, ↓reduceDIte, hb, pathGraph_adj, Fin.val_zero, zero_add, Fin.val_succ]
        have hiff : (1 = (e₀ ⟨b, Set.mem_compl_singleton_iff.mpr hb⟩).val + 1 ∨
            (e₀ ⟨b, Set.mem_compl_singleton_iff.mpr hb⟩).val + 1 + 1 = 0) ↔
            (e₀ ⟨b, Set.mem_compl_singleton_iff.mpr hb⟩).val = 0 := by omega
        rw [hiff]
        constructor
        · intro hb0
          have hfin : e₀ ⟨b, Set.mem_compl_singleton_iff.mpr hb⟩ =
              e₀ ⟨w, Set.mem_compl_singleton_iff.mpr huw.ne.symm⟩ := Fin.ext (hb0.trans h0.symm)
          have hsub : (⟨b, Set.mem_compl_singleton_iff.mpr hb⟩ : ({u}ᶜ : Set V)) =
              ⟨w, Set.mem_compl_singleton_iff.mpr huw.ne.symm⟩ := e₀.injective hfin
          have hbw : b = w := congrArg Subtype.val hsub
          exact hbw ▸ huw
        · intro hab
          have hbw : b = w := hu.eq_of_adj hab huw
          have hsub : (⟨b, Set.mem_compl_singleton_iff.mpr hb⟩ : ({u}ᶜ : Set V)) =
              ⟨w, Set.mem_compl_singleton_iff.mpr huw.ne.symm⟩ := Subtype.ext hbw
          rw [hsub]
          exact h0
      · subst b
        simp only [toF, ha, ↓reduceDIte, pathGraph_adj, Fin.val_zero, zero_add, Fin.val_succ]
        have hiff : ((e₀ ⟨a, Set.mem_compl_singleton_iff.mpr ha⟩).val + 1 + 1 = 0 ∨
            1 = (e₀ ⟨a, Set.mem_compl_singleton_iff.mpr ha⟩).val + 1) ↔
            (e₀ ⟨a, Set.mem_compl_singleton_iff.mpr ha⟩).val = 0 := by omega
        rw [hiff]
        constructor
        · intro ha0
          have hfin : e₀ ⟨a, Set.mem_compl_singleton_iff.mpr ha⟩ =
              e₀ ⟨w, Set.mem_compl_singleton_iff.mpr huw.ne.symm⟩ := Fin.ext (ha0.trans h0.symm)
          have hsub : (⟨a, Set.mem_compl_singleton_iff.mpr ha⟩ : ({u}ᶜ : Set V)) =
              ⟨w, Set.mem_compl_singleton_iff.mpr huw.ne.symm⟩ := e₀.injective hfin
          have haw : a = w := congrArg Subtype.val hsub
          exact (haw ▸ huw).symm
        · intro hab
          have haw : a = w := hu.eq_of_adj hab.symm huw
          have hsub : (⟨a, Set.mem_compl_singleton_iff.mpr ha⟩ : ({u}ᶜ : Set V)) =
              ⟨w, Set.mem_compl_singleton_iff.mpr huw.ne.symm⟩ := Subtype.ext haw
          rw [hsub]
          exact h0
      · simp only [toF, ha, hb, ↓reduceDIte, pathGraph_adj, Fin.val_succ]
        have hiff : ((e₀ ⟨a, Set.mem_compl_singleton_iff.mpr ha⟩).val + 1 + 1 =
            (e₀ ⟨b, Set.mem_compl_singleton_iff.mpr hb⟩).val + 1 ∨
            (e₀ ⟨b, Set.mem_compl_singleton_iff.mpr hb⟩).val + 1 + 1 =
            (e₀ ⟨a, Set.mem_compl_singleton_iff.mpr ha⟩).val + 1) ↔
            (pathGraph m).Adj (e₀ ⟨a, Set.mem_compl_singleton_iff.mpr ha⟩)
              (e₀ ⟨b, Set.mem_compl_singleton_iff.mpr hb⟩) := by
          rw [pathGraph_adj]
          omega
        rw [hiff, e₀.map_adj_iff]
        rfl }⟩

private lemma isTree_choose_le_and_eq_iff :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {T : SimpleGraph V},
      Fintype.card V = n → T.IsTree →
        (n + 1).choose 2 ≤ subtreeCount T ∧
          (subtreeCount T = (n + 1).choose 2 ↔ Nonempty (T ≃g pathGraph n)) := by
  intro n
  induction n with
  | zero =>
    intro V _ T hcard hT
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
    omega
  | succ m ih =>
    intro V _ T hcard hT
    classical
    by_cases hm : m = 0
    · subst hm
      have : Nonempty V := hT.connected.nonempty
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hsub : subtreeCount T = 1 := subtreeCount_of_subsingleton T
      have hch : (0 + 1 + 1).choose 2 = 1 := by decide
      refine ⟨by omega, ?_⟩
      rw [hsub, hch]
      refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      let e₀ : V ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
      exact ⟨{ toEquiv := e₀
               map_rel_iff' := fun {a b} ↦ by rw [Subsingleton.elim a b]; simp }⟩
    · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
      have hu : T.IsLeaf u := isLeaf_iff_degree_eq_one.mpr hdeg
      obtain ⟨w, huw⟩ := hu.nonempty_neighborSet
      have hcard' : Fintype.card ({u}ᶜ : Set V) = m := by
        change Fintype.card {x : V // ¬ x = u} = m
        rw [Fintype.card_subtype_compl,
          show Fintype.card {x : V // x = u} = 1 from Fintype.card_unique]
        omega
      have hT' : (T.induce ({u}ᶜ : Set V)).IsTree := IsTree.isTree_induce_compl_of_isLeaf hT hu
      obtain ⟨ih_le, ih_iff⟩ := ih hcard' hT'
      have hdel := subtreeCount_eq_at_add_delete T u
      have hat := IsTree.subtreeCountAt_of_isLeaf hT hu huw
      have hcard_at := IsTree.card_le_subtreeCountAt hT'
        ⟨w, Set.mem_compl_singleton_iff.mpr huw.ne.symm⟩
      rw [hcard'] at hcard_at
      have hchoose : (m + 1 + 1).choose 2 = (m + 1) + (m + 1).choose 2 := by
        change (m + 2).choose 2 = (m + 1) + (m + 1).choose 2
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      refine ⟨by omega, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
      · have hT'_eq : subtreeCount (T.induce ({u}ᶜ : Set V)) = (m + 1).choose 2 := by omega
        have hat'_eq : subtreeCountAt (T.induce ({u}ᶜ : Set V))
            ⟨w, Set.mem_compl_singleton_iff.mpr huw.ne.symm⟩ = m := by omega
        obtain ⟨e'⟩ := ih_iff.mp hT'_eq
        have hpath_at : subtreeCountAt (pathGraph m)
            (e' ⟨w, Set.mem_compl_singleton_iff.mpr huw.ne.symm⟩) = m := by
          rw [← Iso.subtreeCountAt_eq e', hat'_eq]
        rw [subtreeCountAt_pathGraph] at hpath_at
        rcases eq_zero_or_add_one_eq_of_prod_eq _ hpath_at with hk0 | hkm
        · exact isTree_iso_pathGraph_extend_of_isLeaf hu huw e' hk0
        · let e₀ := e'.trans (TauCeti.pathGraphRevIso m)
          have hrev0 : (e₀ ⟨w, Set.mem_compl_singleton_iff.mpr huw.ne.symm⟩).val = 0 := by
            change ((TauCeti.pathGraphRevIso m)
              (e' ⟨w, Set.mem_compl_singleton_iff.mpr huw.ne.symm⟩)).val = 0
            rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev]
            omega
          exact isTree_iso_pathGraph_extend_of_isLeaf hu huw e₀ hrev0
      · rw [Iso.subtreeCount_eq e, subtreeCount_pathGraph]

/-- Every finite tree on `n` vertices has at least `(n + 1).choose 2` subtrees. -/
theorem IsTree.choose_le_subtreeCount [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    (Fintype.card V + 1).choose 2 ≤ subtreeCount T :=
  (isTree_choose_le_and_eq_iff (Fintype.card V) rfl hT).1

/-- A finite tree on `n` vertices achieves the minimum subtree count `(n + 1).choose 2` if and
only if it is isomorphic to the path graph `pathGraph n`. -/
theorem IsTree.subtreeCount_eq_choose_iff_iso_pathGraph [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    subtreeCount T = (Fintype.card V + 1).choose 2 ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) :=
  (isTree_choose_le_and_eq_iff (Fintype.card V) rfl hT).2

/-- Every finite tree on `n` vertices not isomorphic to `pathGraph n` has strictly more than
`(n + 1).choose 2` subtrees. -/
theorem IsTree.choose_lt_subtreeCount_of_not_iso_pathGraph [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hnot : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    (Fintype.card V + 1).choose 2 < subtreeCount T := by
  have hle := IsTree.choose_le_subtreeCount hT
  have hne : subtreeCount T ≠ (Fintype.card V + 1).choose 2 :=
    mt (IsTree.subtreeCount_eq_choose_iff_iso_pathGraph hT).mp hnot
  omega

/-- Path-graph comparison form of subtree minimality: `F(P_n) ≤ F(T)` for any `n`-vertex tree
`T`. -/
theorem IsTree.subtreeCount_pathGraph_le [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    subtreeCount (pathGraph (Fintype.card V)) ≤ subtreeCount T := by
  rw [subtreeCount_pathGraph]
  exact IsTree.choose_le_subtreeCount hT

/-- A finite tree `T` has `F(T) = F(P_n)` iff `T` is isomorphic to `P_n`. -/
theorem IsTree.subtreeCount_eq_subtreeCount_pathGraph_iff [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    subtreeCount T = subtreeCount (pathGraph (Fintype.card V)) ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  rw [subtreeCount_pathGraph]
  exact IsTree.subtreeCount_eq_choose_iff_iso_pathGraph hT

/-- Any finite tree `T` not isomorphic to `P_n` satisfies `F(P_n) < F(T)`. -/
theorem IsTree.subtreeCount_pathGraph_lt_of_not_iso [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hnot : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    subtreeCount (pathGraph (Fintype.card V)) < subtreeCount T := by
  rw [subtreeCount_pathGraph]
  exact IsTree.choose_lt_subtreeCount_of_not_iso_pathGraph hT hnot

end PathMinimality

/-! ### 3. Boundary Tree-Family Classifications and Disjoint Partition Sum -/

section BoundaryClassifications

variable {V : Type*}

/-- Every finite tree on `n ≥ 2` vertices with exactly `2` leaves is isomorphic to
`pathGraph n`. -/
theorem IsTree.nonempty_iso_pathGraph_of_card_leafFinset_eq_two [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (hl : T.leafFinset.card = 2) :
    Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hshake := hT.sum_degree_sub_two_eq_card_leafFinset
  rw [hl] at hshake
  have hsum_zero : ∑ v ∈ T.branchVertexFinset, (T.degree v - 2) = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at hsum_zero
  have hdeg : ∀ v : V, T.degree v ≤ 2 := by
    intro v
    by_contra hgt
    push Not at hgt
    have hv_br : v ∈ T.branchVertexFinset :=
      mem_branchVertexFinset.mpr (isBranchVertex_iff_three_le_degree.mpr hgt)
    have h0 := hsum_zero v hv_br
    omega
  exact hT.nonempty_iso_pathGraph_of_degree_le_two hdeg

/-- Every finite tree on `n ≥ 2` vertices with `n - 1` leaves is isomorphic to a star graph
`starGraph r` for some center `r : V`. -/
theorem IsTree.exists_iso_starGraph_of_card_leafFinset_eq_pred [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (hl : T.leafFinset.card = Fintype.card V - 1) :
    ∃ r : V, Nonempty (T ≃g starGraph r) := by
  have hpart := IsTree.card_leafFinset_add_card_nonLeafFinset hT hcard
  have hnl_card : (nonLeafFinset T).card = 1 := by omega
  have hcoe : (nonLeafFinset T : Set V) = {u : V | T.IsNonLeaf u} := by
    ext u
    simp [mem_nonLeafFinset]
  have hncard : {u : V | T.IsNonLeaf u}.ncard = 1 := by
    rw [← hcoe, Set.ncard_coe_finset, hnl_card]
  obtain ⟨r, _, heq, _, _⟩ := hT.eq_starGraph_of_ncard_isNonLeaf_eq_one hncard
  refine ⟨r, ⟨?_⟩⟩
  rw [heq]

/-- A finite tree on `n ≥ 2` vertices with `2` leaves has `(n + 1).choose 2` subtrees. -/
theorem IsTree.subtreeCount_eq_of_card_leafFinset_eq_two [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (hl : T.leafFinset.card = 2) :
    subtreeCount T = (Fintype.card V + 1).choose 2 := by
  obtain ⟨e⟩ := IsTree.nonempty_iso_pathGraph_of_card_leafFinset_eq_two hT hcard hl
  rw [Iso.subtreeCount_eq e, subtreeCount_pathGraph]

/-- A finite tree on `n ≥ 2` vertices with `n - 1` leaves has `2 ^ (n - 1) + (n - 1)` subtrees. -/
theorem IsTree.subtreeCount_eq_of_card_leafFinset_eq_pred [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (hl : T.leafFinset.card = Fintype.card V - 1) :
    subtreeCount T = 2 ^ (Fintype.card V - 1) + (Fintype.card V - 1) := by
  obtain ⟨r, ⟨e⟩⟩ := IsTree.exists_iso_starGraph_of_card_leafFinset_eq_pred hT hcard hl
  rw [Iso.subtreeCount_eq e, subtreeCount_starGraph]

/-- For a finite graph partitioned into complementary subsets `A` and `B` with no edges between
them, `F(G) = F(G[A]) + F(G[B])`. -/
theorem subtreeCount_sum_of_isCompl_no_edges [Fintype V] (G : SimpleGraph V)
    (A B : Set V) [Fintype A] [Fintype B]
    (hdisj : Disjoint A B) (hcov : A ∪ B = Set.univ)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    subtreeCount G = subtreeCount (G.induce A) + subtreeCount (G.induce B) :=
  subtreeCount_eq_add_of_disjoint_no_edges G A B hdisj hcov hno

end BoundaryClassifications

end Papers.arxiv_1204_6152
