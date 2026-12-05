module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuchao Li, Shujing Wang, "Further analysis on the total number of subtrees of trees",
arXiv:1204.6152 (v1), https://arxiv.org/abs/1204.6152. Original paper copyright (c) 2012 the
author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1204_6152.PathMinimality
public import Papers.arxiv_1204_6152.Switching

/-!
# Bipartition Subtree Maximization (`D(p, q)`, `B(p, q)`) and Star Maximality

Formalizes Section 5 (`Theorem 1.3(i)`, `Theorem 1.3(ii)`, `Claim 1`, `Claim 2`, `Remark 1`, and
`Corollary 5.1`) of Li and Wang, *Further analysis on the total number of subtrees of trees*
(`arXiv:1204.6152v1`):

- Exact subtree counts of the double star `D(p, q)` (`doubleStarTree p q`), the
  three-internal-vertex tree `T(x, y, z)` (`threeInternalTree x y z`), and the second-extremal
  tree `B(p, q)` (`secondDoubleStarTree p q`).
- Strict leaf-consolidation inequality (`Claim 1`):
  `F(T(a, y, b)) < F(T(a + b - 1, y, 1))` for `2 ≤ a` and `2 ≤ b`.
- Extremal maximization and uniqueness of `D(p, q)` among `\mathscr{P}_n^{p,q}` (`Theorem 1.3(i)`).
- Second-extremal maximization and uniqueness of `B(p, q)` among `\mathscr{P}_n^{p,q} \setminus
  \{D(p, q)\}` (`Theorem 1.3(ii)`).
- Monotonicity along `(p, q)` (`Remark 1`) and global star maximality `F(T) ≤ 2^{n - 1} + n - 1`
  (`Corollary 5.1`).

## Main declarations

- `subtreeCount_doubleStarTree`, `subtreeCount_threeInternalTree`,
  `subtreeCount_secondDoubleStarTree`
- `subtreeCount_threeInternalTree_lt_of_two_le`
- `IsTree.subtreeCount_le_doubleStarTree`, `IsTree.subtreeCount_eq_doubleStarTree_iff`
- `IsTree.subtreeCount_le_secondDoubleStarTree`, `IsTree.subtreeCount_eq_secondDoubleStarTree_iff`
- `subtreeCount_doubleStarTree_lt_of_two_le_p`, `IsTree.subtreeCount_le_starGraph`,
  `IsTree.subtreeCount_eq_starGraph_iff`

## Source correspondence

Corresponds to Theorem 1.3(i)–(ii), Claim 1, Claim 2, Remark 1, and Corollary 5.1 in Section 1
and Section 5 of `MS.tex` (`arXiv:1204.6152v1`).

## Formalization notes

At `(p, q) = (2, 2)` (`n = 4`), `B(2, 2) ≃g P_4 ≃g D(2, 2)` and `\mathscr{P}_4^{2,2} \setminus
\{D(2, 2)\} = ∅` (`erratum_thm1_3_ii_p_eq_q_eq_two` in `Errata.lean`);
Theorem 1.3(ii) holds sharply for `2 ≤ p ≤ q` with `3 ≤ q`.
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 1. Exact Subtree Counts of `D(p, q)`, `T(x, y, z)`, and `B(p, q)` -/

section BipartiteCounts

private lemma doubleStarTree_adj_iff (p q : ℕ) (u v : DumbbellVert 2 (p - 1) (q - 1)) :
    (doubleStarTree p q).Adj u v ↔
      match u, v with
      | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
      | Sum.inl i, Sum.inr (Sum.inl _) => i.val = 0
      | Sum.inr (Sum.inl _), Sum.inl i => i.val = 0
      | Sum.inl i, Sum.inr (Sum.inr _) => i.val + 1 = 2
      | Sum.inr (Sum.inr _), Sum.inl i => i.val + 1 = 2
      | Sum.inr _, Sum.inr _ => False := by
  rw [dumbbellTree_adj]
  rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> simp
private lemma threeInternalTree_adj_iff (x y z : ℕ) (u v : ThreeInternalVert x y z) :
    (threeInternalTree x y z).Adj u v ↔
      match u, v with
      | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
      | Sum.inl i, Sum.inr (Sum.inl _) => i = 0
      | Sum.inr (Sum.inl _), Sum.inl i => i = 0
      | Sum.inl i, Sum.inr (Sum.inr (Sum.inl _)) => i = 1
      | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl i => i = 1
      | Sum.inl i, Sum.inr (Sum.inr (Sum.inr _)) => i = 2
      | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl i => i = 2
      | Sum.inr _, Sum.inr _ => False := by
  rcases u with _ | (_ | (_ | _)) <;> rcases v with _ | (_ | (_ | _)) <;> exact Iff.rfl
private lemma secondDoubleStarTree_eq (p q : ℕ) :
    secondDoubleStarTree p q =
      threeInternalTree (if p = 2 then q - 2 else p - 2) (if p = 2 then 0 else q - 2) 1 := rfl
private lemma subsingleton_branchSet_of_isLeaf {V : Type*} {T : SimpleGraph V}
    {u w : V} (huw : T.Adj u w) (hw : T.IsLeaf w) : Subsingleton (branchSet T u w) := by
  have hpt : ∀ x ∈ branchSet T u w, x = w := by
    rintro x ⟨_, _, ⟨rx⟩⟩
    cases rx with
    | nil => rfl
    | @cons _ z _ hadj _ => exact (z.2 (hw.eq_of_adj hadj huw.symm)).elim
  exact ⟨fun a b ↦ Subtype.ext ((hpt a.1 a.2).trans (hpt b.1 b.2).symm)⟩
private lemma subtreeCountAt_branchSet_of_isLeaf {V : Type*} [Finite V] {T : SimpleGraph V}
    {u w : V} (huw : T.Adj u w) (hw : T.IsLeaf w) :
    @subtreeCountAt _ (T.induce (branchSet T u w)) (Fintype.ofFinite _)
      ⟨w, mem_branchSet_self huw⟩ = 1 := by
  let _ : Fintype (branchSet T u w) := Fintype.ofFinite _
  have := subsingleton_branchSet_of_isLeaf huw hw
  have : Nonempty (branchSet T u w) := ⟨⟨w, mem_branchSet_self huw⟩⟩
  exact subtreeCountAt_of_subsingleton (G := T.induce (branchSet T u w)) _
private lemma subtreeCount_branchSet_of_isLeaf {V : Type*} [Finite V] {T : SimpleGraph V}
    {u w : V} (huw : T.Adj u w) (hw : T.IsLeaf w) :
    @subtreeCount _ (T.induce (branchSet T u w)) (Fintype.ofFinite _) = 1 := by
  let _ : Fintype (branchSet T u w) := Fintype.ofFinite _
  have := subsingleton_branchSet_of_isLeaf huw hw
  have : Nonempty (branchSet T u w) := ⟨⟨w, mem_branchSet_self huw⟩⟩
  exact subtreeCount_of_subsingleton (T.induce (branchSet T u w))

private lemma subtreeCountAt_eq_prod_neighborFinset {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (u : V) :
    subtreeCountAt T u =
      ∏ w ∈ T.neighborFinset u,
        if hw : T.Adj u w then
          @subtreeCountAt _ (T.induce (branchSet T u w))
            (Fintype.ofFinite _) ⟨w, mem_branchSet_self hw⟩ + 1
        else 1 := by
  rw [IsTree.subtreeCountAt_eq_prod_branches hT u]
  refine Finset.prod_bij (fun w _ ↦ w.1)
    (fun w _ ↦ (mem_neighborFinset _ _ _).mpr ((mem_neighborSet _ _ _).mp w.2))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (mem_neighborSet _ _ _).mpr ((mem_neighborFinset _ _ _).mp hw)⟩,
      by simp, rfl⟩)
    (fun w _ ↦ by
      have hw' : T.Adj u w.1 := (mem_neighborSet _ _ _).mp w.2
      simp only [hw', ↓reduceDIte])

private lemma subtreeCount_deleteVertex_eq_sum_neighborFinset {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (u : V) [Fintype ({u}ᶜ : Set V)] :
    subtreeCount (T.induce ({u}ᶜ : Set V)) =
      ∑ w ∈ T.neighborFinset u,
        if _hw : T.Adj u w then
          @subtreeCount _ (T.induce (branchSet T u w)) (Fintype.ofFinite _)
        else 0 := by
  rw [IsTree.subtreeCount_deleteVertex_eq_sum_branches hT u]
  refine Finset.sum_bij (fun w _ ↦ w.1)
    (fun w _ ↦ (mem_neighborFinset _ _ _).mpr ((mem_neighborSet _ _ _).mp w.2))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (mem_neighborSet _ _ _).mpr ((mem_neighborFinset _ _ _).mp hw)⟩,
      by simp, rfl⟩)
    (fun w _ ↦ by
      have hw' : T.Adj u w.1 := (mem_neighborSet _ _ _).mp w.2
      simp only [hw', ↓reduceDIte])

private lemma mem_branchSet_doubleStar_one_iff (p q : ℕ)
    (x : DumbbellVert 2 (p - 1) (q - 1)) :
    x ∈ branchSet (doubleStarTree p q) (Sum.inl 0) (Sum.inl 1) ↔
      x = Sum.inl 1 ∨ ∃ b : Fin (q - 1), x = Sum.inr (Sum.inr b) := by
  have hT := isTree_doubleStarTree p q
  have h01 : (doubleStarTree p q).Adj (Sum.inl 0) (Sum.inl 1) := Or.inl rfl
  constructor
  · intro hx
    rcases x with i | (a | b)
    · fin_cases i
      · exact absurd hx (notMem_branchSet_self _ _)
      · exact Or.inl rfl
    · exfalso
      have h0a : (doubleStarTree p q).Adj (Sum.inl 0) (Sum.inr (Sum.inl a)) := rfl
      exact Set.disjoint_left.mp (IsTree.disjoint_branchSet hT h01 h0a (by simp))
        hx (mem_branchSet_self h0a)
    · exact Or.inr ⟨b, rfl⟩
  · rintro (rfl | ⟨b, rfl⟩)
    · exact mem_branchSet_self h01
    · exact mem_branchSet_of_adj (mem_branchSet_self h01)
        (rfl : (doubleStarTree p q).Adj (Sum.inl 1) (Sum.inr (Sum.inr b))) Sum.inr_ne_inl

/-- Branch isomorphism for the neighbor `Sum.inl 1` of `Sum.inl 0` in `doubleStarTree p q`. -/
private def doubleStarBranchOneIso (p q : ℕ) :
    (doubleStarTree p q).induce (branchSet (doubleStarTree p q) (Sum.inl 0) (Sum.inl 1)) ≃g
      starGraph (none : Option (Fin (q - 1))) where
  toEquiv :=
    { toFun := fun
        | ⟨Sum.inl 1, _⟩ => none
        | ⟨Sum.inr (Sum.inr b), _⟩ => some b
        | ⟨Sum.inl 0, hx⟩ | ⟨Sum.inr (Sum.inl _), hx⟩ => False.elim (by
            rcases (mem_branchSet_doubleStar_one_iff p q _).mp hx with h | ⟨_, h⟩ <;> cases h)
      invFun := fun
        | none => ⟨Sum.inl 1, mem_branchSet_self (Or.inl rfl)⟩
        | some b => ⟨Sum.inr (Sum.inr b),
            (mem_branchSet_doubleStar_one_iff p q _).mpr (Or.inr ⟨b, rfl⟩)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases (mem_branchSet_doubleStar_one_iff p q x).mp hx with rfl | ⟨b, rfl⟩ <;> rfl
      right_inv := fun | none => rfl | some _ => rfl }
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rcases (mem_branchSet_doubleStar_one_iff p q x).mp hx with rfl | ⟨b, rfl⟩ <;>
      rcases (mem_branchSet_doubleStar_one_iff p q y).mp hy with rfl | ⟨b', rfl⟩ <;>
      (rw [starGraph_adj, comap_adj, Function.Embedding.coe_subtype, doubleStarTree_adj_iff];
       simp)

/-- Exact subtree count of the double star `D(p, q)` (`1 ≤ p`, `1 ≤ q`, `n = p + q`):
`F(D(p, q)) = 2^{n - 2} + 2^{p - 1} + 2^{q - 1} + n - 2`. -/
theorem subtreeCount_doubleStarTree {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    subtreeCount (doubleStarTree p q) =
      2 ^ (p + q - 2) + 2 ^ (p - 1) + 2 ^ (q - 1) + (p + q - 2) := by
  classical
  have hT := isTree_doubleStarTree p q
  let u : DumbbellVert 2 (p - 1) (q - 1) := Sum.inl 0
  have htot := subtreeCount_eq_at_add_delete (doubleStarTree p q) u
  have hat' := subtreeCountAt_eq_prod_neighborFinset hT u
  have hdel' := subtreeCount_deleteVertex_eq_sum_neighborFinset hT u
  have hnb : (doubleStarTree p q).neighborFinset u =
      insert (Sum.inl 1) (Finset.univ.image fun a : Fin (p - 1) ↦ Sum.inr (Sum.inl a)) := by
    ext z
    simp only [mem_neighborFinset, u, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and]
    rcases z with j | (a | b)
    · fin_cases j <;> simp [doubleStarTree_adj_iff]
    all_goals simp [doubleStarTree_adj_iff]
  have hnotmem : (Sum.inl 1 : DumbbellVert 2 (p - 1) (q - 1)) ∉
      Finset.univ.image (fun a : Fin (p - 1) ↦ Sum.inr (Sum.inl a)) := by simp
  have hinj : Function.Injective
      (fun a : Fin (p - 1) ↦ (Sum.inr (Sum.inl a) : DumbbellVert 2 (p - 1) (q - 1))) :=
    fun _ _ h ↦ Sum.inl_injective (Sum.inr_injective h)
  have hleaf : ∀ a : Fin (p - 1), (doubleStarTree p q).IsLeaf (Sum.inr (Sum.inl a)) := fun a ↦
    ⟨u, rfl, fun w hw ↦ by
      rcases w with j | (_ | _)
      · fin_cases j <;> simp [u, doubleStarTree_adj_iff] at hw ⊢
      all_goals exact hw.elim⟩
  have hbr1_at :
      @subtreeCountAt _
        ((doubleStarTree p q).induce (branchSet (doubleStarTree p q) u (Sum.inl 1)))
        (Fintype.ofFinite _) ⟨Sum.inl 1, mem_branchSet_self (Or.inl rfl)⟩ = 2 ^ (q - 1) := by
    rw [@Iso.subtreeCountAt_eq _ _ (Fintype.ofFinite _) _ _ _ (doubleStarBranchOneIso p q) _]
    change subtreeCountAt (starGraph (none : Option (Fin (q - 1)))) none = 2 ^ (q - 1)
    rw [subtreeCountAt_starGraph_center]; simp
  have hbr1_tot :
      @subtreeCount _
        ((doubleStarTree p q).induce (branchSet (doubleStarTree p q) u (Sum.inl 1)))
        (Fintype.ofFinite _) = 2 ^ (q - 1) + (q - 1) := by
    rw [@Iso.subtreeCount_eq _ _ (Fintype.ofFinite _) _ _ _ (doubleStarBranchOneIso p q),
      subtreeCount_starGraph]; simp
  have hadj1 : (doubleStarTree p q).Adj u (Sum.inl 1) := Or.inl rfl
  have hadja : ∀ a : Fin (p - 1), (doubleStarTree p q).Adj u (Sum.inr (Sum.inl a)) := fun _ ↦ rfl
  have hbr_leaf_at := fun a ↦ subtreeCountAt_branchSet_of_isLeaf (hadja a) (hleaf a)
  have hbr_leaf_tot := fun a ↦ subtreeCount_branchSet_of_isLeaf (hadja a) (hleaf a)
  rw [hnb, Finset.prod_insert hnotmem, Finset.prod_image (fun _ _ _ _ h ↦ hinj h)] at hat'
  simp only [hadj1, hadja, ↓reduceDIte, hbr1_at, hbr_leaf_at, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hat'
  rw [hnb, Finset.sum_insert hnotmem, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)] at hdel'
  simp only [hadj1, hadja, ↓reduceDIte, hbr1_tot, hbr_leaf_tot, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hdel'
  have hpow : (2 ^ (q - 1) + 1) * (1 + 1) ^ (p - 1) = 2 ^ (p + q - 2) + 2 ^ (p - 1) := by
    have h2 : (1 + 1 : ℕ) = 2 := rfl
    rw [h2, add_mul, one_mul, ← pow_add, show q - 1 + (p - 1) = p + q - 2 by omega]
  omega

private lemma mem_branchSet_threeInternal_zero_iff (x y z : ℕ)
    (v : ThreeInternalVert x y z) :
    v ∈ branchSet (threeInternalTree x y z) (Sum.inl 1) (Sum.inl 0) ↔
      v = Sum.inl 0 ∨ ∃ a : Fin x, v = Sum.inr (Sum.inl a) := by
  have hT := isTree_threeInternalTree x y z
  have h10 : (threeInternalTree x y z).Adj (Sum.inl 1) (Sum.inl 0) := Or.inr rfl
  have h12 : (threeInternalTree x y z).Adj (Sum.inl 1) (Sum.inl 2) := Or.inl rfl
  constructor
  · intro hv
    rcases v with i | (a | (b | c))
    · fin_cases i
      · exact Or.inl rfl
      · exact absurd hv (notMem_branchSet_self _ _)
      · exact (Set.disjoint_left.mp (IsTree.disjoint_branchSet hT h10 h12 (by simp))
          hv (mem_branchSet_self h12)).elim
    · exact Or.inr ⟨a, rfl⟩
    · have h1b : (threeInternalTree x y z).Adj (Sum.inl 1) (Sum.inr (Sum.inr (Sum.inl b))) := rfl
      exact (Set.disjoint_left.mp (IsTree.disjoint_branchSet hT h10 h1b (by simp))
        hv (mem_branchSet_self h1b)).elim
    · have hc : (Sum.inr (Sum.inr (Sum.inr c)) : ThreeInternalVert x y z) ∈
          branchSet (threeInternalTree x y z) (Sum.inl 1) (Sum.inl 2) :=
        mem_branchSet_of_adj (mem_branchSet_self h12)
          (rfl : (threeInternalTree x y z).Adj (Sum.inl 2) (Sum.inr (Sum.inr (Sum.inr c))))
          Sum.inr_ne_inl
      exact (Set.disjoint_left.mp (IsTree.disjoint_branchSet hT h10 h12 (by simp)) hv hc).elim
  · rintro (rfl | ⟨a, rfl⟩)
    · exact mem_branchSet_self h10
    · exact mem_branchSet_of_adj (mem_branchSet_self h10)
        (rfl : (threeInternalTree x y z).Adj (Sum.inl 0) (Sum.inr (Sum.inl a))) Sum.inr_ne_inl

/-- Branch isomorphism for `Sum.inl 0` at `Sum.inl 1` in `threeInternalTree x y z`. -/
private def threeInternalLeftBranchIso (x y z : ℕ) :
    (threeInternalTree x y z).induce
      (branchSet (threeInternalTree x y z) (Sum.inl 1) (Sum.inl 0)) ≃g
      starGraph (none : Option (Fin x)) where
  toEquiv :=
    { toFun := fun
        | ⟨Sum.inl 0, _⟩ => none
        | ⟨Sum.inr (Sum.inl a), _⟩ => some a
        | ⟨Sum.inl 1, hv⟩ | ⟨Sum.inl 2, hv⟩ | ⟨Sum.inr (Sum.inr _), hv⟩ => False.elim (by
            rcases (mem_branchSet_threeInternal_zero_iff x y z _).mp hv with h | ⟨_, h⟩ <;> cases h)
      invFun := fun
        | none => ⟨Sum.inl 0, mem_branchSet_self (Or.inr rfl)⟩
        | some a => ⟨Sum.inr (Sum.inl a),
            (mem_branchSet_threeInternal_zero_iff x y z _).mpr (Or.inr ⟨a, rfl⟩)⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases (mem_branchSet_threeInternal_zero_iff x y z v).mp hv with rfl | ⟨a, rfl⟩ <;> rfl
      right_inv := fun | none => rfl | some _ => rfl }
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rcases (mem_branchSet_threeInternal_zero_iff x y z u).mp hu with rfl | ⟨a, rfl⟩ <;>
      rcases (mem_branchSet_threeInternal_zero_iff x y z v).mp hv with rfl | ⟨a', rfl⟩ <;>
      (rw [starGraph_adj, comap_adj, Function.Embedding.coe_subtype, threeInternalTree_adj_iff];
       simp)

/-- Spine reversal isomorphism `T(x, y, z) ≃g T(z, y, x)`. -/
def threeInternalTreeSymmIso (x y z : ℕ) :
    threeInternalTree x y z ≃g threeInternalTree z y x where
  toEquiv :=
    { toFun := fun
        | Sum.inl i => Sum.inl (Fin.rev i)
        | Sum.inr (Sum.inl a) => Sum.inr (Sum.inr (Sum.inr a))
        | Sum.inr (Sum.inr (Sum.inl b)) => Sum.inr (Sum.inr (Sum.inl b))
        | Sum.inr (Sum.inr (Sum.inr c)) => Sum.inr (Sum.inl c)
      invFun := fun
        | Sum.inl i => Sum.inl (Fin.rev i)
        | Sum.inr (Sum.inl c) => Sum.inr (Sum.inr (Sum.inr c))
        | Sum.inr (Sum.inr (Sum.inl b)) => Sum.inr (Sum.inr (Sum.inl b))
        | Sum.inr (Sum.inr (Sum.inr a)) => Sum.inr (Sum.inl a)
      left_inv := fun
        | Sum.inl _ => by simp
        | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr (Sum.inl _))
        | Sum.inr (Sum.inr (Sum.inr _)) => rfl
      right_inv := fun
        | Sum.inl _ => by simp
        | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr (Sum.inl _))
        | Sum.inr (Sum.inr (Sum.inr _)) => rfl }
  map_rel_iff' {u v} := by
    rw [threeInternalTree_adj_iff, threeInternalTree_adj_iff]
    rcases u with i | (_ | (_ | _)) <;> rcases v with j | (_ | (_ | _)) <;> dsimp only
    · fin_cases i <;> fin_cases j <;> simp [Fin.rev]
    · fin_cases i <;> simp [Fin.rev]
    · fin_cases i <;> simp [Fin.rev]
    · fin_cases i <;> simp [Fin.rev]
    · fin_cases j <;> simp [Fin.rev]
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> simp [Fin.rev]
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> simp [Fin.rev]
    · rfl
    · rfl
    · rfl

private lemma threeInternalTreeSymmIso_inl (x y z : ℕ) (i : Fin 3) :
    threeInternalTreeSymmIso x y z (Sum.inl i) = Sum.inl i.rev := rfl

private lemma threeInternalTreeSymmIso_symm_inl (x y z : ℕ) (i : Fin 3) :
    (threeInternalTreeSymmIso x y z).symm (Sum.inl i) = Sum.inl i.rev := rfl

/-- Branch isomorphism for `Sum.inl 2` at `Sum.inl 1` in `threeInternalTree x y z`, obtained by
spine reversal from `threeInternalLeftBranchIso z y x`. -/
private def threeInternalRightBranchIso (x y z : ℕ) :
    (threeInternalTree x y z).induce
      (branchSet (threeInternalTree x y z) (Sum.inl 1) (Sum.inl 2)) ≃g
      starGraph (none : Option (Fin z)) := by
  set eRev := threeInternalTreeSymmIso x y z
  have heRev1 : eRev (Sum.inl 1) = Sum.inl 1 := by
    rw [show eRev = threeInternalTreeSymmIso x y z from rfl, threeInternalTreeSymmIso_inl]; rfl
  have heRev1' : eRev.symm (Sum.inl 1) = Sum.inl 1 := by
    rw [show eRev = threeInternalTreeSymmIso x y z from rfl, threeInternalTreeSymmIso_symm_inl]; rfl
  let eBr : (threeInternalTree x y z).induce
      (branchSet (threeInternalTree x y z) (Sum.inl 1) (Sum.inl 2)) ≃g
      (threeInternalTree z y x).induce
        (branchSet (threeInternalTree z y x) (Sum.inl 1) (Sum.inl 0)) :=
    { toEquiv :=
        { toFun := fun ⟨v, hv⟩ ↦
            ⟨eRev v, by
              obtain ⟨hv1, _, ⟨r⟩⟩ := hv
              refine ⟨fun h ↦ hv1 (eRev.injective (h.trans heRev1.symm)), by simp, ?_⟩
              let f : (threeInternalTree x y z).induce ({Sum.inl 1}ᶜ : Set _) →g
                  (threeInternalTree z y x).induce ({Sum.inl 1}ᶜ : Set _) :=
                { toFun := fun q ↦ ⟨eRev q.1, fun h ↦ q.2 (eRev.injective (h.trans heRev1.symm))⟩
                  map_rel' := fun h ↦ eRev.map_rel_iff.mpr h }
              have hcopy : f ⟨Sum.inl 2, by simp⟩ =
                  ⟨Sum.inl 0, by simp⟩ := Subtype.ext (by
                change eRev (Sum.inl 2) = Sum.inl 0
                rw [show eRev = threeInternalTreeSymmIso x y z from rfl,
                  threeInternalTreeSymmIso_inl]; rfl)
              exact ⟨(r.map f).copy hcopy rfl⟩⟩
          invFun := fun ⟨v, hv⟩ ↦
            ⟨eRev.symm v, by
              obtain ⟨hv1, _, ⟨r⟩⟩ := hv
              refine ⟨fun h ↦ hv1 (eRev.symm.injective (h.trans heRev1'.symm)), by simp, ?_⟩
              let f : (threeInternalTree z y x).induce ({Sum.inl 1}ᶜ : Set _) →g
                  (threeInternalTree x y z).induce ({Sum.inl 1}ᶜ : Set _) :=
                { toFun := fun q ↦ ⟨eRev.symm q.1, fun h ↦ q.2 (eRev.symm.injective
                    (h.trans heRev1'.symm))⟩
                  map_rel' := fun h ↦ eRev.symm.map_rel_iff.mpr h }
              have hcopy : f ⟨Sum.inl 0, by simp⟩ =
                  ⟨Sum.inl 2, by simp⟩ := Subtype.ext (by
                change eRev.symm (Sum.inl 0) = Sum.inl 2
                rw [show eRev = threeInternalTreeSymmIso x y z from rfl,
                  threeInternalTreeSymmIso_symm_inl]; rfl)
              exact ⟨(r.map f).copy hcopy rfl⟩⟩
          left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (eRev.symm_apply_apply v)
          right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (eRev.apply_symm_apply v) }
      map_rel_iff' := eRev.map_rel_iff }
  exact eBr.trans (threeInternalLeftBranchIso z y x)

/-- Exact subtree count of `T(x, y, z)`:
`F(T(x, y, z)) = (2^x + 1) * (2^z + 1) * 2^y + 2^x + 2^z + x + y + z`. -/
theorem subtreeCount_threeInternalTree (x y z : ℕ) :
    subtreeCount (threeInternalTree x y z) =
      (2 ^ x + 1) * (2 ^ z + 1) * 2 ^ y + 2 ^ x + 2 ^ z + x + y + z := by
  classical
  have hT := isTree_threeInternalTree x y z
  let u : ThreeInternalVert x y z := Sum.inl 1
  have htot := subtreeCount_eq_at_add_delete (threeInternalTree x y z) u
  have hat' := subtreeCountAt_eq_prod_neighborFinset hT u
  have hdel' := subtreeCount_deleteVertex_eq_sum_neighborFinset hT u
  have hnb : (threeInternalTree x y z).neighborFinset u =
      insert (Sum.inl 0) (insert (Sum.inl 2)
        (Finset.univ.image fun b : Fin y ↦ Sum.inr (Sum.inr (Sum.inl b)))) := by
    ext w
    simp only [mem_neighborFinset, u, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and]
    rcases w with j | (a | (b | c))
    · fin_cases j <;> simp [threeInternalTree_adj_iff]
    all_goals simp [threeInternalTree_adj_iff]
  have h0_not : (Sum.inl 0 : ThreeInternalVert x y z) ∉
      insert (Sum.inl 2)
        (Finset.univ.image fun b : Fin y ↦ Sum.inr (Sum.inr (Sum.inl b))) := by simp
  have h2_not : (Sum.inl 2 : ThreeInternalVert x y z) ∉
      Finset.univ.image (fun b : Fin y ↦ Sum.inr (Sum.inr (Sum.inl b))) := by simp
  have hinj : Function.Injective
      (fun b : Fin y ↦ (Sum.inr (Sum.inr (Sum.inl b)) : ThreeInternalVert x y z)) :=
    fun _ _ h ↦ Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))
  have hadj0 : (threeInternalTree x y z).Adj u (Sum.inl 0) := Or.inr rfl
  have hadj2 : (threeInternalTree x y z).Adj u (Sum.inl 2) := Or.inl rfl
  have hadjb : ∀ b : Fin y,
      (threeInternalTree x y z).Adj u (Sum.inr (Sum.inr (Sum.inl b))) := fun _ ↦ rfl
  have hbr0_at :
      @subtreeCountAt _
        ((threeInternalTree x y z).induce (branchSet (threeInternalTree x y z) u (Sum.inl 0)))
        (Fintype.ofFinite _) ⟨Sum.inl 0, mem_branchSet_self hadj0⟩ = 2 ^ x := by
    rw [@Iso.subtreeCountAt_eq _ _ (Fintype.ofFinite _) _ _ _
      (threeInternalLeftBranchIso x y z) _]
    change subtreeCountAt (starGraph (none : Option (Fin x))) none = 2 ^ x
    rw [subtreeCountAt_starGraph_center]; simp
  have hbr0_tot :
      @subtreeCount _
        ((threeInternalTree x y z).induce (branchSet (threeInternalTree x y z) u (Sum.inl 0)))
        (Fintype.ofFinite _) = 2 ^ x + x := by
    rw [@Iso.subtreeCount_eq _ _ (Fintype.ofFinite _) _ _ _ (threeInternalLeftBranchIso x y z),
      subtreeCount_starGraph]; simp
  have hbr2_at :
      @subtreeCountAt _
        ((threeInternalTree x y z).induce (branchSet (threeInternalTree x y z) u (Sum.inl 2)))
        (Fintype.ofFinite _) ⟨Sum.inl 2, mem_branchSet_self hadj2⟩ = 2 ^ z := by
    rw [@Iso.subtreeCountAt_eq _ _ (Fintype.ofFinite _) _ _ _
      (threeInternalRightBranchIso x y z) _]
    rw [show (threeInternalRightBranchIso x y z) ⟨Sum.inl 2, mem_branchSet_self hadj2⟩ = none
      from rfl]
    rw [subtreeCountAt_starGraph_center]; simp
  have hbr2_tot :
      @subtreeCount _
        ((threeInternalTree x y z).induce (branchSet (threeInternalTree x y z) u (Sum.inl 2)))
        (Fintype.ofFinite _) = 2 ^ z + z := by
    rw [@Iso.subtreeCount_eq _ _ (Fintype.ofFinite _) _ _ _ (threeInternalRightBranchIso x y z),
      subtreeCount_starGraph]; simp
  have hleaf : ∀ b : Fin y, (threeInternalTree x y z).IsLeaf (Sum.inr (Sum.inr (Sum.inl b))) :=
    fun b ↦ ⟨u, rfl, fun w hw ↦ by
      rcases w with j | (_ | (_ | _))
      · fin_cases j <;> simp [u, threeInternalTree_adj_iff] at hw ⊢
      all_goals exact hw.elim⟩
  have hbr_leaf_at := fun b ↦ subtreeCountAt_branchSet_of_isLeaf (hadjb b) (hleaf b)
  have hbr_leaf_tot := fun b ↦ subtreeCount_branchSet_of_isLeaf (hadjb b) (hleaf b)
  rw [hnb, Finset.prod_insert h0_not, Finset.prod_insert h2_not,
    Finset.prod_image (fun _ _ _ _ h ↦ hinj h)] at hat'
  simp only [hadj0, hadj2, hadjb, ↓reduceDIte, hbr0_at, hbr2_at, hbr_leaf_at,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hat'
  rw [hnb, Finset.sum_insert h0_not, Finset.sum_insert h2_not,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)] at hdel'
  simp only [hadj0, hadj2, hadjb, ↓reduceDIte, hbr0_tot, hbr2_tot, hbr_leaf_tot,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hdel'
  have hpow : (2 ^ x + 1) * ((2 ^ z + 1) * (1 + 1) ^ y) =
      (2 ^ x + 1) * (2 ^ z + 1) * 2 ^ y := by
    have h2 : (1 + 1 : ℕ) = 2 := rfl; rw [h2]; ring
  have hmul : (2 ^ x + 1) * (2 ^ z + 1) * 2 ^ y =
      2 ^ x * (2 ^ z * 2 ^ y) + (2 ^ x * 2 ^ y + 2 ^ z * 2 ^ y + 2 ^ y) := by ring
  omega

/-- Exact subtree count of `B(p, q)` (`2 ≤ p`, `2 ≤ q`, `n = p + q`):
`3 * 2^{n - 4} + 3 * 2^{q - 2} + 2^{p - 2} + n - 1` if `p > 2`, and `2^{n - 2} + n + 2` if `p = 2`.
-/
theorem subtreeCount_secondDoubleStarTree {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    subtreeCount (secondDoubleStarTree p q) =
      if p = 2 then 2 ^ (p + q - 2) + (p + q) + 2
      else 3 * 2 ^ (p + q - 4) + 3 * 2 ^ (q - 2) + 2 ^ (p - 2) + (p + q - 1) := by
  by_cases hp2 : p = 2
  · subst hp2
    simp only [secondDoubleStarTree_eq, ↓reduceIte, subtreeCount_threeInternalTree, pow_one,
      pow_zero, mul_one, add_zero]
    have hpow : (2 ^ (q - 2) + 1) * (2 + 1) + 2 ^ (q - 2) = 2 ^ (2 + q - 2) + 3 := by
      have h1 : 2 + q - 2 = (q - 2) + 2 := by omega
      rw [h1, pow_add]; ring
    omega
  · simp only [secondDoubleStarTree_eq, hp2, ↓reduceIte, subtreeCount_threeInternalTree, pow_one]
    have hpow : (2 ^ (p - 2) + 1) * (2 + 1) * 2 ^ (q - 2) =
        3 * 2 ^ (p + q - 4) + 3 * 2 ^ (q - 2) := by
      have h1 : p + q - 4 = (p - 2) + (q - 2) := by omega
      rw [h1, pow_add]; ring
    omega

/-- **Claim 1 (Section 5)**: for `2 ≤ a` and `2 ≤ b`,
`F(T(a, y, b)) < F(T(a + b - 1, y, 1))`. -/
theorem subtreeCount_threeInternalTree_lt_of_two_le {a y b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    subtreeCount (threeInternalTree a y b) < subtreeCount (threeInternalTree (a + b - 1) y 1) := by
  rw [subtreeCount_threeInternalTree, subtreeCount_threeInternalTree]
  have ha_pow : 2 ^ a = 2 * 2 ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega]
    rw [pow_succ', mul_comm]
  have hb_pow : 2 ^ b = 2 * 2 ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega]
    rw [pow_succ', mul_comm]
  have hab_pow : 2 ^ (a + b - 1) = 2 * 2 ^ (a - 1) * 2 ^ (b - 1) := by
    have h1 : a + b - 1 = (a - 1) + (b - 1) + 1 := by omega
    rw [h1, pow_succ', pow_add]; ring
  have ha1 : 2 ≤ 2 ^ (a - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ a - 1)
  have hb1 : 2 ≤ 2 ^ (b - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ b - 1)
  have hy1 : 1 ≤ 2 ^ y := Nat.one_le_pow y 2 (by omega)
  set A := 2 ^ (a - 1)
  set B := 2 ^ (b - 1)
  set Y := 2 ^ y
  have hAB : 2 * A + 2 * B ≤ 2 * A * B := by nlinarith
  have hABY : 2 * A * Y + 2 * B * Y ≤ 2 * A * B * Y + 2 * Y := by nlinarith
  rw [ha_pow, hb_pow, hab_pow]
  zify [show 1 ≤ a + b by omega] at ha1 hb1 hy1 hAB hABY ⊢
  linarith

/-- For `3 ≤ p < q`, `F(T(q - 2, p - 2, 1)) < F(B(p, q))`. -/
private lemma subtreeCount_threeInternalTree_swap_lt {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q) :
    subtreeCount (threeInternalTree (q - 2) (p - 2) 1) <
      subtreeCount (secondDoubleStarTree p q) := by
  rw [subtreeCount_secondDoubleStarTree (by omega) (by omega), subtreeCount_threeInternalTree]
  simp only [show p ≠ 2 by omega, ↓reduceIte, pow_one]
  have hpow : (2 ^ (q - 2) + 1) * (2 + 1) * 2 ^ (p - 2) =
      3 * 2 ^ (p + q - 4) + 3 * 2 ^ (p - 2) := by
    have h1 : p + q - 4 = (q - 2) + (p - 2) := by omega
    rw [h1, pow_add]; ring
  have hlt : 2 ^ (p - 2) < 2 ^ (q - 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

end BipartiteCounts

/-! ### 2. Star/Double-Star Isomorphisms and Non-Leaf Classifications (`≤ 1`, `= 2`, `= 3`) -/

section BipartiteClassifications

/-- Reversing the spine of `D(p, q)` gives an isomorphism `D(p, q) ≃g D(q, p)`. -/
private def doubleStarTreeSymmIso (p q : ℕ) : doubleStarTree p q ≃g doubleStarTree q p where
  toEquiv :=
    { toFun := fun
        | Sum.inl i => Sum.inl (Fin.rev i)
        | Sum.inr (Sum.inl a) => Sum.inr (Sum.inr a)
        | Sum.inr (Sum.inr b) => Sum.inr (Sum.inl b)
      invFun := fun
        | Sum.inl i => Sum.inl (Fin.rev i)
        | Sum.inr (Sum.inl b) => Sum.inr (Sum.inr b)
        | Sum.inr (Sum.inr a) => Sum.inr (Sum.inl a)
      left_inv := fun | Sum.inl _ => by simp | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl
      right_inv := fun | Sum.inl _ => by simp | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl }
  map_rel_iff' {x y} := by
    rcases x with i | (_ | _) <;> rcases y with j | (_ | _)
    all_goals first
      | (simp only [Equiv.coe_fn_mk, doubleStarTree_adj_iff, Fin.val_rev];
         have := i.isLt; have := j.isLt; omega)
      | (simp only [Equiv.coe_fn_mk, doubleStarTree_adj_iff, Fin.val_rev];
         have := i.isLt; omega)
      | (simp only [Equiv.coe_fn_mk, doubleStarTree_adj_iff, Fin.val_rev];
         have := j.isLt; omega)
      | simp [doubleStarTree_adj_iff]

/-- Any two star graphs on equal-cardinality finite types are isomorphic. -/
private noncomputable def starGraphIsoOfCardEq {V W : Type*} [Fintype V] [Fintype W]
    (hcard : Fintype.card V = Fintype.card W) (c₁ : V) (c₂ : W) :
    starGraph c₁ ≃g starGraph c₂ := by
  classical
  have hc_compl : Fintype.card {x : V // x ≠ c₁} = Fintype.card {y : W // y ≠ c₂} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_unique]; omega
  let ec := Fintype.equivOfCardEq hc_compl
  let f : V ≃ W :=
    { toFun := fun x ↦ if hx : x = c₁ then c₂ else (ec ⟨x, hx⟩).1
      invFun := fun y ↦ if hy : y = c₂ then c₁ else (ec.symm ⟨y, hy⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x = c₁ <;> simp [hx, (ec ⟨x, _⟩).2]
      right_inv := fun y ↦ by
        by_cases hy : y = c₂ <;> simp [hy, (ec.symm ⟨y, _⟩).2] }
  have hf_r : ∀ x : V, f x = c₂ ↔ x = c₁ := fun x ↦ by
    dsimp [f]; split_ifs with hx <;> simp [hx, (ec ⟨x, _⟩).2]
  exact
    { toEquiv := f
      map_rel_iff' := fun {a b} ↦ by simp only [starGraph_adj, f.injective.ne_iff, hf_r] }

/-- `D(1, q)` (`1 ≤ q`) is isomorphic to the star graph `starGraph (none : Option (Fin q))`. -/
private def doubleStarTreeOneIsoStarGraph {q : ℕ} (hq : 1 ≤ q) :
    doubleStarTree 1 q ≃g starGraph (none : Option (Fin q)) where
  toEquiv :=
    { toFun := fun
        | Sum.inl 0 => some ⟨0, hq⟩
        | Sum.inl 1 => none
        | Sum.inr (Sum.inl a) => a.elim0
        | Sum.inr (Sum.inr b) => some ⟨b.val + 1, by omega⟩
      invFun := fun
        | none => Sum.inl 1
        | some i => if hi : i.val = 0 then Sum.inl 0 else Sum.inr (Sum.inr ⟨i.val - 1, by omega⟩)
      left_inv := fun
        | Sum.inl 0 => by simp
        | Sum.inl 1 => rfl
        | Sum.inr (Sum.inl a) => a.elim0
        | Sum.inr (Sum.inr _) => by simp
      right_inv := fun
        | none => rfl
        | some i => by by_cases hi : i.val = 0 <;> simp [hi, Fin.ext_iff]; omega }
  map_rel_iff' {u v} := by
    rcases u with i | (a | b) <;> rcases v with j | (a' | b')
    · rw [starGraph_adj, doubleStarTree_adj_iff]; fin_cases i <;> fin_cases j <;> simp
    · exact a'.elim0
    · rw [starGraph_adj, doubleStarTree_adj_iff]; fin_cases i <;> simp
    · exact a.elim0
    · exact a.elim0
    · exact a.elim0
    · rw [starGraph_adj, doubleStarTree_adj_iff]; fin_cases j <;> simp
    · exact a'.elim0
    · rw [starGraph_adj, doubleStarTree_adj_iff]; simp

/-- For `p ≠ 2`, `T(p - 2, q - 2, 1)` is isomorphic to `B(p, q)`. -/
private def secondDoubleStarIsoOfNeTwo {p q : ℕ} (hp2 : p ≠ 2) :
    threeInternalTree (p - 2) (q - 2) 1 ≃g secondDoubleStarTree p q where
  toEquiv := Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (finCongr (by simp [hp2]))
      (Equiv.sumCongr (finCongr (by simp [hp2])) (Equiv.refl _)))
  map_rel_iff' {u v} := by
    rcases u with i | (a | (b | c)) <;> rcases v with j | (a' | (b' | c')) <;>
      simp [threeInternalTree_adj_iff, secondDoubleStarTree_eq]

/-- Every finite tree on `n ≥ 2` vertices admits an ordered `(p, q)`-bipartition with
`1 ≤ p ≤ q` and `p + q = n`. -/
private lemma exists_bipartitionSize_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {n : ℕ} (hcard : Fintype.card V = n) (hn : 2 ≤ n) :
    ∃ p q : ℕ, 1 ≤ p ∧ p ≤ q ∧ p + q = n ∧ HasBipartitionSize T p q := by
  classical
  obtain ⟨c⟩ := hT.isBipartite
  set V₁ : Finset V := Finset.univ.filter fun v ↦ (c v).val = 0
  set V₂ : Finset V := Finset.univ.filter fun v ↦ (c v).val = 1
  have hdisj : Disjoint V₁ V₂ := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    simp only [V₁, V₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hcov : (V₁ : Set V) ∪ (V₂ : Set V) = Set.univ := Set.ext fun v ↦ by
    simp only [Set.mem_union, Finset.mem_coe, V₁, V₂, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize hcv : c v = cv; fin_cases cv <;> simp
  have hbip : T.IsBipartiteWith (V₁ : Set V) (V₂ : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj, fun {u v} huv ↦ ?_⟩
    have hne := c.valid huv
    simp only [Finset.mem_coe, V₁, V₂, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize hcu : c u = cu at hne ⊢
    generalize hcv : c v = cv at hne ⊢
    fin_cases cu <;> fin_cases cv <;> simp_all
  have hsum : V₁.card + V₂.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj,
      show V₁ ∪ V₂ = Finset.univ from Finset.coe_injective (by simpa using hcov),
      Finset.card_univ, hcard]
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨w, huw⟩ := (isLeaf_iff_degree_eq_one.mpr hdeg).nonempty_neighborSet
  have hpos1 : 1 ≤ V₁.card := by
    rcases hbip.mem_of_adj huw with ⟨hu1, _⟩ | ⟨_, hw1⟩
    · exact Finset.card_pos.mpr ⟨u, Finset.mem_coe.mp hu1⟩
    · exact Finset.card_pos.mpr ⟨w, Finset.mem_coe.mp hw1⟩
  have hpos2 : 1 ≤ V₂.card := by
    rcases hbip.mem_of_adj huw with ⟨_, hw2⟩ | ⟨hu2, _⟩
    · exact Finset.card_pos.mpr ⟨w, Finset.mem_coe.mp hw2⟩
    · exact Finset.card_pos.mpr ⟨u, Finset.mem_coe.mp hu2⟩
  have hbase : HasBipartitionSize T V₁.card V₂.card := ⟨V₁, V₂, hdisj, hcov, rfl, rfl, hbip⟩
  by_cases hle : V₁.card ≤ V₂.card
  · exact ⟨V₁.card, V₂.card, hpos1, hle, hsum, hbase⟩
  · exact ⟨V₂.card, V₁.card, hpos2, by omega, by omega, hasBipartitionSize_comm.mp hbase⟩

/-- In a tree `T`, every interior vertex of a simple path `p` has degree at least `2`. -/
private lemma two_le_degree_getVert_of_isPath {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {x y : V} {p : T.Walk x y} (hp : p.IsPath) {j : ℕ}
    (hj0 : 0 < j) (hjr : j < p.length) : 2 ≤ T.degree (p.getVert j) := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have h1 : T.Adj (p.getVert j) (p.getVert (j - 1)) := by
    have h := (p.adj_getVert_succ (i := j - 1) (by omega)).symm
    rwa [show j - 1 + 1 = j by omega] at h
  have h2 : T.Adj (p.getVert j) (p.getVert (j + 1)) := p.adj_getVert_succ (i := j) (by omega)
  have hne : p.getVert (j - 1) ≠ p.getVert (j + 1) := fun h ↦ by
    have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) h; omega
  have hsub : {p.getVert (j - 1), p.getVert (j + 1)} ⊆ T.neighborFinset (p.getVert j) :=
    fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact (mem_neighborFinset T _ _).mpr ‹_›
  calc 2 = ({p.getVert (j - 1), p.getVert (j + 1)} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ (T.neighborFinset (p.getVert j)).card := Finset.card_le_card hsub

/-- In a tree `T`, a leaf `z` cannot have a neighbor `w` that is also a leaf unless `|V| ≤ 2`. -/
private lemma not_isLeaf_of_adj_of_isLeaf_of_three_le_card {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    {z w : V} (hz : T.IsLeaf z) (hzw : T.Adj z w) (hw : T.IsLeaf w) : False := by
  classical
  have hsub : (Finset.univ : Finset V) ⊆ {z, w} := fun u _ ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases huz : u = z
    · exact Or.inl huz
    · by_cases huw : u = w
      · exact Or.inr huw
      · exfalso
        let p := (hT.connected z u).some.toPath
        have hlen1 : 1 ≤ p.1.length := by
          by_contra h0
          exact huz ((hT.connected z u).dist_eq_zero_iff.mp
            (by rw [hT.dist_eq_length_of_isPath p.2]; omega)).symm
        have hp1 : p.1.getVert 1 = w :=
          hz.eq_of_adj (by simpa using p.1.adj_getVert_succ (i := 0) (by omega)) hzw
        have hlen2 : 2 ≤ p.1.length := by
          by_contra h1
          exact huw (by rw [← p.1.getVert_length, show p.1.length = 1 by omega, hp1])
        have hp2 : p.1.getVert 2 = z :=
          hw.eq_of_adj (by simpa [hp1] using p.1.adj_getVert_succ (i := 1) (by omega)) hzw.symm
        have := p.2.getVert_injOn (by change 2 ≤ p.1.length; omega)
          (by change 0 ≤ p.1.length; omega) (hp2.trans p.1.getVert_zero.symm)
        omega
  have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le z {w})
  rw [Finset.card_univ, Finset.card_singleton] at hle
  omega

/-- Every finite tree `T` with a `(p, q)`-bipartition (`1 ≤ p ≤ q`) and at most `2` non-leaf
vertices is isomorphic to `doubleStarTree p q`. -/
private lemma exists_iso_doubleStarTree_of_card_nonLeafFinset_le_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {n p q : ℕ} (hcard : Fintype.card V = n)
    (hbip : HasBipartitionSize T p q) (hp : 1 ≤ p) (hpq : p ≤ q) (hpq_sum : p + q = n)
    (hnl : (nonLeafFinset T).card ≤ 2) :
    Nonempty (T ≃g doubleStarTree p q) := by
  classical
  by_cases hn2 : n = 2
  · have hp1 : p = 1 := by omega
    have hq1 : q = 1 := by omega
    subst hp1; subst hq1
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨v, huv⟩ := (isLeaf_iff_degree_eq_one.mpr hdeg).nonempty_neighborSet
    rw [mem_neighborSet] at huv
    have huniv : (Finset.univ : Finset V) = {u, v} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_pair huv.ne, Finset.card_univ]; omega)).symm
    have hstar : T = starGraph u := by
      ext a b; simp only [starGraph_adj]
      have ha : a = u ∨ a = v := by simpa [huniv] using Finset.mem_univ a
      have hb : b = u ∨ b = v := by simpa [huniv] using Finset.mem_univ b
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [huv, huv.symm, huv.ne, huv.ne.symm]
    rw [hstar]
    exact ⟨(starGraphIsoOfCardEq (by simp [hcard]; omega)
      u none).trans (doubleStarTreeOneIsoStarGraph le_rfl).symm⟩
  · have hn3 : 3 ≤ n := by omega
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    rcases Nat.lt_or_eq_of_le hnl with hnl1 | hnl2
    · have hnl_pos : 1 ≤ (nonLeafFinset T).card := by
        by_contra h0
        obtain ⟨z, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
        have hz : T.IsLeaf z := isLeaf_iff_degree_eq_one.mpr hdeg
        obtain ⟨w, hzw⟩ := hz.nonempty_neighborSet
        have hw_nl : w ∈ nonLeafFinset T := by
          rw [mem_nonLeafFinset, isNonLeaf_iff_not_isLeaf hT.connected]
          exact fun hw ↦ not_isLeaf_of_adj_of_isLeaf_of_three_le_card hT (by omega) hz hzw hw
        have := Finset.card_pos.mpr ⟨w, hw_nl⟩; omega
      have hpart := IsTree.card_leafFinset_add_card_nonLeafFinset hT (by omega)
      obtain ⟨r, ⟨e⟩⟩ := IsTree.exists_iso_starGraph_of_card_leafFinset_eq_pred hT (by omega)
        (by omega)
      have eD : T ≃g doubleStarTree 1 (n - 1) :=
        e.trans ((starGraphIsoOfCardEq (by simp [hcard]; omega)
          r none).trans (doubleStarTreeOneIsoStarGraph (by omega)).symm)
      have hbipD := hasBipartitionSize_doubleStarTree le_rfl (by omega : 1 ≤ n - 1)
      have hbipT' : HasBipartitionSize T 1 (n - 1) := (Iso.hasBipartitionSize_iff eD).mpr hbipD
      obtain ⟨rfl, rfl⟩ := Preconnected.hasBipartitionSize_unique hT.connected.preconnected
        hpq (by omega) hbip hbipT'
      exact ⟨eD⟩
    · obtain ⟨u, v, huv, hnl_eq⟩ := Finset.card_eq_two.mp hnl2
      have hadj_uv : T.Adj u v := by
        let p := (hT.connected u v).some.toPath
        have hlen1 : 1 ≤ p.1.length := by
          by_contra h0
          exact huv ((hT.connected u v).dist_eq_zero_iff.mp
            (by rw [hT.dist_eq_length_of_isPath p.2]; omega))
        by_cases hlen : p.1.length = 1
        · have h := p.1.adj_getVert_succ (i := 0) (by omega)
          rwa [Walk.getVert_zero, show 0 + 1 = p.1.length by omega, Walk.getVert_length] at h
        · exfalso
          have hlen2 : 2 ≤ p.1.length := by omega
          have hmem : p.1.getVert 1 ∈ nonLeafFinset T := by
            rw [mem_nonLeafFinset, isNonLeaf_iff_two_le_degree]
            exact two_le_degree_getVert_of_isPath p.2 Nat.zero_lt_one
              (by show 1 < p.1.length; omega)
          rw [hnl_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h1
          · have := p.2.getVert_injOn (by change 1 ≤ p.1.length; omega)
              (by change 0 ≤ p.1.length; omega) (h1.trans p.1.getVert_zero.symm); omega
          · have := p.2.getVert_injOn (by change 1 ≤ p.1.length; omega)
              (by change p.1.length ≤ p.1.length; omega) (h1.trans p.1.getVert_length.symm); omega
      have hleaf_other : ∀ z : V, z ≠ u → z ≠ v → T.IsLeaf z := fun z hzu hzv ↦ by
        rw [← not_not (a := T.IsLeaf z), ← isNonLeaf_iff_not_isLeaf hT.connected,
          ← mem_nonLeafFinset, hnl_eq, Finset.mem_insert, Finset.mem_singleton]
        push Not; exact ⟨hzu, hzv⟩
      have hadj_other : ∀ z : V, z ≠ u → z ≠ v →
          (T.Adj u z ∧ ¬T.Adj v z) ∨ (¬T.Adj u z ∧ T.Adj v z) := fun z hzu hzv ↦ by
        have hz := hleaf_other z hzu hzv
        obtain ⟨w, hzw⟩ := hz.nonempty_neighborSet
        have hw_uv : w = u ∨ w = v := by
          by_contra hne; push Not at hne
          exact not_isLeaf_of_adj_of_isLeaf_of_three_le_card hT (by omega) hz hzw
            (hleaf_other w hne.1 hne.2)
        rcases hw_uv with rfl | rfl
        · exact Or.inl ⟨hzw.symm, fun hvz ↦ huv (hz.eq_of_adj hzw hvz.symm)⟩
        · exact Or.inr ⟨fun huz ↦ huv (hz.eq_of_adj huz.symm hzw), hzw.symm⟩
      let A := {z : V // z ≠ u ∧ z ≠ v ∧ T.Adj u z}
      let B := {z : V // z ≠ u ∧ z ≠ v ∧ T.Adj v z}
      let eA := Fintype.equivFin A
      let eB := Fintype.equivFin B
      let invF : DumbbellVert 2 (Fintype.card A) (Fintype.card B) → V := fun
        | Sum.inl 0 => u
        | Sum.inl 1 => v
        | Sum.inr (Sum.inl i) => (eA.symm i).1
        | Sum.inr (Sum.inr j) => (eB.symm j).1
      have hnot_uv : ∀ z : V, z ≠ u → z ≠ v → ∀ i : Fin 2, invF (Sum.inl i) ≠ z :=
        fun z h1 h2 i ↦ by fin_cases i <;> dsimp [invF] <;> tauto
      have hinj : Function.Injective invF := by
        intro x y hxy
        have h12 : ∀ {i : Fin 2} {q}, invF (Sum.inl i) = invF (Sum.inr q) → False := by
          rintro i (a | b) h
          · obtain ⟨h1, h2, _⟩ := (eA.symm a).2; exact hnot_uv _ h1 h2 i h
          · obtain ⟨h1, h2, _⟩ := (eB.symm b).2; exact hnot_uv _ h1 h2 i h
        rcases x with i | q₁ <;> rcases y with i' | q₂
        · fin_cases i <;> fin_cases i' <;> dsimp [invF] at hxy <;> simp_all
        · exact (h12 hxy).elim
        · exact (h12 hxy.symm).elim
        · rcases q₁ with i | j <;> rcases q₂ with i' | j'
          · exact congrArg (Sum.inr ∘ Sum.inl) (eA.symm.injective (Subtype.ext hxy))
          · obtain ⟨h1, h2, h3⟩ := (eA.symm i).2; dsimp [invF] at hxy
            exact (((hadj_other _ h1 h2).resolve_right (by simp [h3])).2
              (hxy ▸ (eB.symm j').2.2.2)).elim
          · obtain ⟨h1, h2, h3⟩ := (eA.symm i').2; dsimp [invF] at hxy
            exact (((hadj_other _ h1 h2).resolve_right (by simp [h3])).2
              (hxy.symm ▸ (eB.symm j).2.2.2)).elim
          · exact congrArg (Sum.inr ∘ Sum.inr) (eB.symm.injective (Subtype.ext hxy))
      have hsurj : Function.Surjective invF := fun z ↦ by
        by_cases hzu : z = u
        · exact ⟨Sum.inl 0, hzu.symm⟩
        · by_cases hzv : z = v
          · exact ⟨Sum.inl 1, hzv.symm⟩
          · rcases hadj_other z hzu hzv with ⟨huz, _⟩ | ⟨_, hvz⟩
            · exact ⟨Sum.inr (Sum.inl (eA ⟨z, hzu, hzv, huz⟩)), by simp [invF]⟩
            · exact ⟨Sum.inr (Sum.inr (eB ⟨z, hzu, hzv, hvz⟩)), by simp [invF]⟩
      have hleaf_not_adj : ∀ {x y : V}, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
          T.Adj x y → False := fun {x y} hx1 hx2 hy1 hy2 hxy ↦ by
        rcases hadj_other x hx1 hx2 with ⟨hux, _⟩ | ⟨_, hvx⟩
        · exact hy1 ((hleaf_other x hx1 hx2).eq_of_adj hxy hux.symm)
        · exact hy2 ((hleaf_other x hx1 hx2).eq_of_adj hxy hvx.symm)
      have hleaf_spec : ∀ q : Fin (Fintype.card A) ⊕ Fin (Fintype.card B),
          invF (Sum.inr q) ≠ u ∧ invF (Sum.inr q) ≠ v := by
        rintro (i | j)
        · obtain ⟨h1, h2, _⟩ := (eA.symm i).2; exact ⟨h1, h2⟩
        · obtain ⟨h1, h2, _⟩ := (eB.symm j).2; exact ⟨h1, h2⟩
      let fD : DumbbellVert 2 (Fintype.card A) (Fintype.card B) ≃ V :=
        Equiv.ofBijective invF ⟨hinj, hsurj⟩
      have hfD : ∀ x, fD x = invF x := fun _ ↦ rfl
      let eD_inv : doubleStarTree (Fintype.card A + 1) (Fintype.card B + 1) ≃g T :=
        { toEquiv := fD
          map_rel_iff' := fun {x y} ↦ by
            rw [hfD, hfD, doubleStarTree_adj_iff]
            rcases x with i | (i | j) <;> rcases y with i' | q'
            · fin_cases i <;> fin_cases i' <;> dsimp only <;> dsimp only [invF] <;>
                simp [hadj_uv, hadj_uv.symm]
            · rcases q' with i' | j'
              · obtain ⟨h1, h2, h3⟩ := (eA.symm i').2
                have hnv : ¬T.Adj v (eA.symm i').1 :=
                  ((hadj_other _ h1 h2).resolve_right (by simp [h3])).2
                fin_cases i <;> dsimp only <;> dsimp only [invF] <;> simp [h3, hnv]
              · obtain ⟨h1, h2, h3⟩ := (eB.symm j').2
                have hnu : ¬T.Adj u (eB.symm j').1 :=
                  ((hadj_other _ h1 h2).resolve_left (by simp [h3])).1
                fin_cases i <;> dsimp only <;> dsimp only [invF] <;> simp [h3, hnu]
            · obtain ⟨h1, h2, h3⟩ := (eA.symm i).2
              have hnv : ¬T.Adj (eA.symm i).1 v := fun h ↦
                ((hadj_other _ h1 h2).resolve_right (by simp [h3])).2 h.symm
              fin_cases i' <;> dsimp only <;> dsimp only [invF] <;> simp [h3.symm, hnv]
            · obtain ⟨h1, h2⟩ := hleaf_spec (Sum.inl i)
              obtain ⟨h1', h2'⟩ := hleaf_spec q'
              exact ⟨fun h ↦ hleaf_not_adj h1 h2 h1' h2' h, False.elim⟩
            · obtain ⟨h1, h2, h3⟩ := (eB.symm j).2
              have hnu : ¬T.Adj (eB.symm j).1 u := fun h ↦
                ((hadj_other _ h1 h2).resolve_left (by simp [h3])).1 h.symm
              fin_cases i' <;> dsimp only <;> dsimp only [invF] <;> simp [h3.symm, hnu]
            · obtain ⟨h1, h2⟩ := hleaf_spec (Sum.inr j)
              obtain ⟨h1', h2'⟩ := hleaf_spec q'
              exact ⟨fun h ↦ hleaf_not_adj h1 h2 h1' h2' h, False.elim⟩ }
      let eD : T ≃g doubleStarTree (Fintype.card A + 1) (Fintype.card B + 1) := eD_inv.symm
      have hbipD := hasBipartitionSize_doubleStarTree
        (by omega : 1 ≤ Fintype.card A + 1) (by omega : 1 ≤ Fintype.card B + 1)
      have hbipT' : HasBipartitionSize T (Fintype.card A + 1) (Fintype.card B + 1) :=
        (Iso.hasBipartitionSize_iff eD).mpr hbipD
      by_cases hab : Fintype.card A + 1 ≤ Fintype.card B + 1
      · obtain ⟨rfl, rfl⟩ := Preconnected.hasBipartitionSize_unique hT.connected.preconnected
          hpq hab hbip hbipT'
        exact ⟨eD⟩
      · obtain ⟨rfl, rfl⟩ := Preconnected.hasBipartitionSize_unique hT.connected.preconnected
          hpq (by omega) hbip (hasBipartitionSize_comm.mp hbipT')
        exact ⟨eD.trans (doubleStarTreeSymmIso _ _)⟩

/-- Every finite tree `T` with a `(p, q)`-bipartition (`p ≤ q`) and `3` non-leaf vertices is
isomorphic to `threeInternalTree x y z` (`1 ≤ x`, `1 ≤ z`) matching `(p, q)` up to swap. -/
private lemma exists_iso_threeInternalTree_of_card_nonLeafFinset_eq_three {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {p q : ℕ}
    (hbip : HasBipartitionSize T p q) (hpq : p ≤ q)
    (hnl3 : (nonLeafFinset T).card = 3) :
    ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ z ∧ Nonempty (T ≃g threeInternalTree x y z) ∧
      ((2 + y = p ∧ 1 + x + z = q) ∨ (2 + y = q ∧ 1 + x + z = p)) := by
  classical
  obtain ⟨u₀, w₀, v₀, huw₀, huv₀, hwv₀, hnl_eq⟩ := Finset.card_eq_three.mp hnl3
  have hno_tri : ∀ a b c : V, ¬(T.Adj a b ∧ T.Adj b c ∧ T.Adj a c) := by
    obtain ⟨V₁, V₂, hd, _, _, _, hW⟩ := hbip
    have hdS : Disjoint (V₁ : Set V) (V₂ : Set V) := Finset.disjoint_coe.mpr hd
    intro a b c ⟨hab, hbc, hac⟩
    rcases hW.mem_of_adj hab with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩ <;>
      rcases hW.mem_of_adj hbc with ⟨hb1', hc2⟩ | ⟨hb2', hc1⟩ <;>
      rcases hW.mem_of_adj hac with ⟨ha1', hc2'⟩ | ⟨ha2', hc1'⟩
    all_goals first
      | exact Set.disjoint_right.mp hdS hb2 hb1' | exact Set.disjoint_right.mp hdS hc2 hc1'
      | exact Set.disjoint_right.mp hdS ha2 ha1' | exact Set.disjoint_right.mp hdS ha2' ha1
      | exact Set.disjoint_right.mp hdS hc2' hc1 | exact Set.disjoint_right.mp hdS hb2' hb1
  have hex_spine : ∃ u w v : V,
      nonLeafFinset T = {u, w, v} ∧ u ≠ w ∧ u ≠ v ∧ w ≠ v ∧
        T.Adj u w ∧ T.Adj w v ∧ ¬T.Adj u v := by
    have hpath_triple : ∀ a b c : V, nonLeafFinset T = {a, b, c} →
        a ≠ b → a ≠ c → b ≠ c → ¬T.Adj a c → T.Adj a b ∧ T.Adj b c := by
      intro a b c hset hab hac hbc hnot_ac
      let p := (hT.connected a c).some.toPath
      have hlen1 : 1 ≤ p.1.length := by
        by_contra h0
        exact hac ((hT.connected a c).dist_eq_zero_iff.mp
          (by rw [hT.dist_eq_length_of_isPath p.2]; omega))
      have hlen2 : 2 ≤ p.1.length := by
        by_contra h1
        have h := p.1.adj_getVert_succ (i := 0) (by omega)
        rw [Walk.getVert_zero, show 0 + 1 = p.1.length by omega, Walk.getVert_length] at h
        exact hnot_ac h
      have hnot_ends : ∀ k, 0 < k → k < p.1.length → p.1.getVert k ≠ a ∧ p.1.getVert k ≠ c := by
        intro k hk0 hkl
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have := p.2.getVert_injOn (by change k ≤ p.1.length; omega)
            (by change 0 ≤ p.1.length; omega) (h.trans p.1.getVert_zero.symm); omega
        · have := p.2.getVert_injOn (by change k ≤ p.1.length; omega)
            (by change p.1.length ≤ p.1.length; omega) (h.trans p.1.getVert_length.symm); omega
      have hmem_k : ∀ k, 0 < k → k < p.1.length → p.1.getVert k ∈ ({a, b, c} : Finset V) := by
        intro k hk0 hkl
        rw [← hset, mem_nonLeafFinset, isNonLeaf_iff_two_le_degree]
        exact two_le_degree_getVert_of_isPath p.2 hk0 hkl
      have hp1_eq : p.1.getVert 1 = b := by
        have hm := hmem_k 1 (by omega) (by omega)
        have ⟨_, _⟩ := hnot_ends 1 (by omega) (by omega)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
      have hlen_eq : p.1.length = 2 := by
        by_contra hlen3
        have hm := hmem_k 2 (by omega) (by omega)
        have ⟨_, _⟩ := hnot_ends 2 (by omega) (by omega)
        have hne3 : p.1.getVert 2 ≠ b := fun h ↦ by
          have := p.2.getVert_injOn (by change 2 ≤ p.1.length; omega)
            (by change 1 ≤ p.1.length; omega) (h.trans hp1_eq.symm); omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
      refine ⟨?_, ?_⟩
      · have h := p.1.adj_getVert_succ (i := 0) (by omega); rwa [Walk.getVert_zero, hp1_eq] at h
      · have h := p.1.adj_getVert_succ (i := 1) (by omega)
        rwa [hp1_eq, show 1 + 1 = p.1.length by omega, Walk.getVert_length] at h
    by_cases huv : T.Adj u₀ v₀
    · by_cases huw : T.Adj u₀ w₀
      · have hwv : ¬T.Adj w₀ v₀ := fun hwv ↦ hno_tri u₀ w₀ v₀ ⟨huw, hwv, huv⟩
        have hset : nonLeafFinset T = {w₀, u₀, v₀} := by rw [hnl_eq]; ext x; simp [or_left_comm]
        obtain ⟨h1, h2⟩ := hpath_triple w₀ u₀ v₀ hset huw₀.symm hwv₀ huv₀ hwv
        exact ⟨w₀, u₀, v₀, hset, huw₀.symm, hwv₀, huv₀, h1, h2, hwv⟩
      · have hset : nonLeafFinset T = {u₀, v₀, w₀} := by rw [hnl_eq]; ext x; simp [or_comm]
        obtain ⟨h1, h2⟩ := hpath_triple u₀ v₀ w₀ hset huv₀ huw₀ hwv₀.symm huw
        exact ⟨u₀, v₀, w₀, hset, huv₀, huw₀, hwv₀.symm, h1, h2, huw⟩
    · obtain ⟨h1, h2⟩ := hpath_triple u₀ w₀ v₀ hnl_eq huw₀ huv₀ hwv₀ huv
      exact ⟨u₀, w₀, v₀, hnl_eq, huw₀, huv₀, hwv₀, h1, h2, huv⟩
  obtain ⟨u, w, v, hnl_eq, huw, huv, hwv, hadj_uw, hadj_wv, hnot_uv⟩ := hex_spine
  have hcard3 : 3 ≤ Fintype.card V := by
    have := Finset.card_le_univ (nonLeafFinset T); omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hleaf_other : ∀ z : V, z ≠ u → z ≠ w → z ≠ v → T.IsLeaf z := fun z hzu hzw hzv ↦ by
    have hnot_nl : ¬T.IsNonLeaf z := by
      rw [← mem_nonLeafFinset, hnl_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      push Not; exact ⟨hzu, hzw, hzv⟩
    by_contra hnl_z; exact hnot_nl ((isNonLeaf_iff_not_isLeaf hT.connected).mpr hnl_z)
  have hadj_unique : ∀ z : V, z ≠ u → z ≠ w → z ≠ v →
      (T.Adj u z ∧ ¬T.Adj w z ∧ ¬T.Adj v z) ∨
      (¬T.Adj u z ∧ T.Adj w z ∧ ¬T.Adj v z) ∨
      (¬T.Adj u z ∧ ¬T.Adj w z ∧ T.Adj v z) := fun z hzu hzw hzv ↦ by
    have hz := hleaf_other z hzu hzw hzv
    obtain ⟨c, hzc⟩ := hz.nonempty_neighborSet
    have hc_mem : c = u ∨ c = w ∨ c = v := by
      by_contra hne; push Not at hne
      exact not_isLeaf_of_adj_of_isLeaf_of_three_le_card hT hcard3 hz hzc
        (hleaf_other c hne.1 hne.2.1 hne.2.2)
    rcases hc_mem with rfl | rfl | rfl
    · exact Or.inl ⟨hzc.symm, fun hwz ↦ huw (hz.eq_of_adj hzc hwz.symm),
        fun hvz ↦ huv (hz.eq_of_adj hzc hvz.symm)⟩
    · exact Or.inr (Or.inl ⟨fun huz ↦ huw (hz.eq_of_adj huz.symm hzc), hzc.symm,
        fun hvz ↦ hwv (hz.eq_of_adj hzc hvz.symm)⟩)
    · exact Or.inr (Or.inr ⟨fun huz ↦ huv (hz.eq_of_adj huz.symm hzc),
        fun hwz ↦ hwv (hz.eq_of_adj hwz.symm hzc), hzc.symm⟩)
  let X := {z : V // z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ T.Adj u z}
  let Y := {z : V // z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ T.Adj w z}
  let Z := {z : V // z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ T.Adj v z}
  have hpendant_pos : ∀ {ep op : V} (hep_nl : T.IsNonLeaf ep) (hep_not : ¬T.Adj ep op)
      (hep_ne : ep ≠ op) (hep_uv : ep = u ∨ ep = v) (hop_uv : op = u ∨ op = v),
      Nonempty {z : V // z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ T.Adj ep z} := by
    intro ep op hep_nl hep_not hep_ne hep_uv hop_uv
    obtain ⟨a, hea, b, heb, hab⟩ := (isNonLeaf_iff (G := T) (v := ep)).mp hep_nl
    have hmem : ∀ c : V, T.Adj ep c →
        c = w ∨ c ∈ ({z : V | z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ T.Adj ep z}) := fun c hec ↦ by
      by_cases hcw : c = w
      · exact Or.inl hcw
      · right; refine ⟨?_, hcw, ?_, hec⟩
        · intro hcu; rw [hcu] at hec
          rcases hop_uv with rfl | rfl <;> rcases hep_uv with rfl | rfl <;>
            first | exact hep_not hec | exact hec.ne rfl | exact hep_ne rfl
        · intro hcv; rw [hcv] at hec
          rcases hop_uv with rfl | rfl <;> rcases hep_uv with rfl | rfl <;>
            first | exact hep_not hec | exact hec.ne rfl | exact hep_ne rfl
    rcases hmem a hea with rfl | ha'
    · rcases hmem b heb with rfl | hb'
      · exact (hab rfl).elim
      · exact ⟨⟨b, hb'⟩⟩
    · exact ⟨⟨a, ha'⟩⟩
  have hnot_vu : ¬T.Adj v u := fun h ↦ hnot_uv h.symm
  have hx1 : 1 ≤ Fintype.card X :=
    Fintype.card_pos_iff.mpr (hpendant_pos (mem_nonLeafFinset.mp (by rw [hnl_eq]; simp))
      hnot_uv huv (Or.inl rfl) (Or.inr rfl))
  have hz1 : 1 ≤ Fintype.card Z :=
    Fintype.card_pos_iff.mpr (hpendant_pos (mem_nonLeafFinset.mp (by rw [hnl_eq]; simp))
      hnot_vu huv.symm (Or.inr rfl) (Or.inl rfl))
  let eX := Fintype.equivFin X
  let eY := Fintype.equivFin Y
  let eZ := Fintype.equivFin Z
  let invF : ThreeInternalVert (Fintype.card X) (Fintype.card Y) (Fintype.card Z) → V := fun
    | Sum.inl 0 => u
    | Sum.inl 1 => w
    | Sum.inl 2 => v
    | Sum.inr (Sum.inl a) => (eX.symm a).1
    | Sum.inr (Sum.inr (Sum.inl b)) => (eY.symm b).1
    | Sum.inr (Sum.inr (Sum.inr c)) => (eZ.symm c).1
  have hnot_spine : ∀ z : V, z ≠ u → z ≠ w → z ≠ v → ∀ i : Fin 3, invF (Sum.inl i) ≠ z :=
    fun z h1 h2 h3 i ↦ by fin_cases i <;> dsimp [invF] <;> tauto
  have hdisj_XYZ : ∀ z : V, z ≠ u → z ≠ w → z ≠ v →
      (T.Adj u z → ¬T.Adj w z ∧ ¬T.Adj v z) ∧ (T.Adj w z → ¬T.Adj v z) := fun z h1 h2 h3 ↦ by
    rcases hadj_unique z h1 h2 h3 with ⟨_, hnw, hnv⟩ | ⟨hnu, _, hnv⟩ | ⟨hnu, hnw, _⟩ <;> tauto
  have hinj : Function.Injective invF := by
    intro s₁ s₂ hs
    have h12 : ∀ {i : Fin 3} {q}, invF (Sum.inl i) = invF (Sum.inr q) → False := by
      rintro i (a | (b | c)) h
      · obtain ⟨h1, h2, h3, _⟩ := (eX.symm a).2; exact hnot_spine _ h1 h2 h3 i h
      · obtain ⟨h1, h2, h3, _⟩ := (eY.symm b).2; exact hnot_spine _ h1 h2 h3 i h
      · obtain ⟨h1, h2, h3, _⟩ := (eZ.symm c).2; exact hnot_spine _ h1 h2 h3 i h
    rcases s₁ with i | q₁ <;> rcases s₂ with j | q₂
    · fin_cases i <;> fin_cases j <;> dsimp [invF] at hs <;> simp_all
    · exact (h12 hs).elim
    · exact (h12 hs.symm).elim
    · rcases q₁ with a | (b | c) <;> rcases q₂ with a' | (b' | c')
      · exact congrArg (Sum.inr ∘ Sum.inl) (eX.symm.injective (Subtype.ext hs))
      · obtain ⟨h1, h2, h3, h4⟩ := (eX.symm a).2; dsimp [invF] at hs
        exact (((hdisj_XYZ _ h1 h2 h3).1 h4).1 (hs ▸ (eY.symm b').2.2.2.2)).elim
      · obtain ⟨h1, h2, h3, h4⟩ := (eX.symm a).2; dsimp [invF] at hs
        exact (((hdisj_XYZ _ h1 h2 h3).1 h4).2 (hs ▸ (eZ.symm c').2.2.2.2)).elim
      · obtain ⟨h1, h2, h3, h4⟩ := (eX.symm a').2; dsimp [invF] at hs
        exact (((hdisj_XYZ _ h1 h2 h3).1 h4).1 (hs.symm ▸ (eY.symm b).2.2.2.2)).elim
      · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (eY.symm.injective (Subtype.ext hs))
      · obtain ⟨h1, h2, h3, h4⟩ := (eY.symm b).2; dsimp [invF] at hs
        exact ((hdisj_XYZ _ h1 h2 h3).2 h4 (hs ▸ (eZ.symm c').2.2.2.2)).elim
      · obtain ⟨h1, h2, h3, h4⟩ := (eX.symm a').2; dsimp [invF] at hs
        exact (((hdisj_XYZ _ h1 h2 h3).1 h4).2 (hs.symm ▸ (eZ.symm c).2.2.2.2)).elim
      · obtain ⟨h1, h2, h3, h4⟩ := (eY.symm b').2; dsimp [invF] at hs
        exact ((hdisj_XYZ _ h1 h2 h3).2 h4 (hs.symm ▸ (eZ.symm c).2.2.2.2)).elim
      · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (eZ.symm.injective (Subtype.ext hs))
  have hsurj : Function.Surjective invF := fun q₀ ↦ by
    by_cases hqu : q₀ = u
    · exact ⟨Sum.inl 0, hqu.symm⟩
    · by_cases hqw : q₀ = w
      · exact ⟨Sum.inl 1, hqw.symm⟩
      · by_cases hqv : q₀ = v
        · exact ⟨Sum.inl 2, hqv.symm⟩
        · rcases hadj_unique q₀ hqu hqw hqv with ⟨huq, _⟩ | ⟨_, hwq, _⟩ | ⟨_, _, hvq⟩
          · exact ⟨Sum.inr (Sum.inl (eX ⟨q₀, hqu, hqw, hqv, huq⟩)), by simp [invF]⟩
          · exact ⟨Sum.inr (Sum.inr (Sum.inl (eY ⟨q₀, hqu, hqw, hqv, hwq⟩))), by simp [invF]⟩
          · exact ⟨Sum.inr (Sum.inr (Sum.inr (eZ ⟨q₀, hqu, hqw, hqv, hvq⟩))), by simp [invF]⟩
  have hleaf_not_adj : ∀ {q₁ q₂ : V}, q₁ ≠ u → q₁ ≠ w → q₁ ≠ v →
      q₂ ≠ u → q₂ ≠ w → q₂ ≠ v → T.Adj q₁ q₂ → False :=
    fun {q₁ q₂} h1 h2 h3 hy1 hy2 hy3 h12 ↦ by
      rcases hadj_unique q₁ h1 h2 h3 with ⟨hu1, _⟩ | ⟨_, hw1, _⟩ | ⟨_, _, hv1⟩
      · exact hy1 ((hleaf_other q₁ h1 h2 h3).eq_of_adj h12 hu1.symm)
      · exact hy2 ((hleaf_other q₁ h1 h2 h3).eq_of_adj h12 hw1.symm)
      · exact hy3 ((hleaf_other q₁ h1 h2 h3).eq_of_adj h12 hv1.symm)
  have hleaf_spec : ∀ q : Fin (Fintype.card X) ⊕ Fin (Fintype.card Y) ⊕ Fin (Fintype.card Z),
      invF (Sum.inr q) ≠ u ∧ invF (Sum.inr q) ≠ w ∧ invF (Sum.inr q) ≠ v := by
    rintro (a | (b | c))
    · obtain ⟨h1, h2, h3, _⟩ := (eX.symm a).2; exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3, _⟩ := (eY.symm b).2; exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3, _⟩ := (eZ.symm c).2; exact ⟨h1, h2, h3⟩
  have hadj_spine_leaf : ∀ (i : Fin 3)
      (q : Fin (Fintype.card X) ⊕ Fin (Fintype.card Y) ⊕ Fin (Fintype.card Z)),
      T.Adj (invF (Sum.inl i)) (invF (Sum.inr q)) ↔
        (threeInternalTree (Fintype.card X) (Fintype.card Y) (Fintype.card Z)).Adj
          (Sum.inl i) (Sum.inr q) := by
    intro i q
    rw [threeInternalTree_adj_iff]
    rcases q with a' | (b' | c')
    · obtain ⟨h1, h2, h3, h4⟩ := (eX.symm a').2
      have hd := (hadj_unique _ h1 h2 h3).resolve_right (by simp [h4])
      fin_cases i <;> dsimp only [invF] <;> simp [h4, hd.2.1, hd.2.2]
    · obtain ⟨h1, h2, h3, h4⟩ := (eY.symm b').2
      have hd := ((hadj_unique _ h1 h2 h3).resolve_left (by simp [h4])).resolve_right
        (by simp [h4])
      fin_cases i <;> dsimp only [invF] <;> simp [h4, hd.1, hd.2.2]
    · obtain ⟨h1, h2, h3, h4⟩ := (eZ.symm c').2
      have hd := ((hadj_unique _ h1 h2 h3).resolve_left (by simp [h4])).resolve_left
        (by simp [h4])
      fin_cases i <;> dsimp only [invF] <;> simp [h4, hd.1, hd.2.1]
  let fT : ThreeInternalVert (Fintype.card X) (Fintype.card Y) (Fintype.card Z) ≃ V :=
    Equiv.ofBijective invF ⟨hinj, hsurj⟩
  have hfT : ∀ s, fT s = invF s := fun _ ↦ rfl
  let eT_inv : threeInternalTree (Fintype.card X) (Fintype.card Y) (Fintype.card Z) ≃g T :=
    { toEquiv := fT
      map_rel_iff' := fun {s₁ s₂} ↦ by
        rw [hfT, hfT]
        rcases s₁ with i | q₁ <;> rcases s₂ with j | q₂
        · rw [threeInternalTree_adj_iff]
          fin_cases i <;> fin_cases j <;> dsimp only [invF] <;>
            simp [hadj_uw, hadj_uw.symm, hadj_wv, hadj_wv.symm, hnot_uv, hnot_vu]
        · exact hadj_spine_leaf i q₂
        · rw [adj_comm, (threeInternalTree _ _ _).adj_comm]; exact hadj_spine_leaf j q₁
        · simp only [threeInternalTree_adj_iff]
          obtain ⟨h1, h2, h3⟩ := hleaf_spec q₁; obtain ⟨hy1, hy2, hy3⟩ := hleaf_spec q₂
          exact ⟨fun h ↦ hleaf_not_adj h1 h2 h3 hy1 hy2 hy3 h, False.elim⟩ }
  let eT : T ≃g threeInternalTree (Fintype.card X) (Fintype.card Y) (Fintype.card Z) := eT_inv.symm
  have hbip3 : HasBipartitionSize T (2 + Fintype.card Y) (1 + Fintype.card X + Fintype.card Z) :=
    (Iso.hasBipartitionSize_iff eT).mpr
      (hasBipartitionSize_threeInternalTree (Fintype.card X) (Fintype.card Y) (Fintype.card Z))
  by_cases hle : 2 + Fintype.card Y ≤ 1 + Fintype.card X + Fintype.card Z
  · obtain ⟨h1, h2⟩ := Preconnected.hasBipartitionSize_unique hT.connected.preconnected
      hpq hle hbip hbip3
    exact ⟨Fintype.card X, Fintype.card Y, Fintype.card Z, hx1, hz1, ⟨eT⟩,
      Or.inl ⟨h1.symm, h2.symm⟩⟩
  · obtain ⟨h1, h2⟩ := Preconnected.hasBipartitionSize_unique hT.connected.preconnected
      hpq (by omega) hbip (hasBipartitionSize_comm.mp hbip3)
    exact ⟨Fintype.card X, Fintype.card Y, Fintype.card Z, hx1, hz1, ⟨eT⟩,
      Or.inr ⟨h2.symm, h1.symm⟩⟩

end BipartiteClassifications

/-! ### 3. Theorem 1.3(i)–(ii), Remark 1, and Corollary 5.1 -/

section BipartiteExtremalProofs

/-- If a finite tree `T` with a `(p, q)`-bipartition has at least `3` non-leaf vertices, then by
pigeonhole two non-leaves lie in the same bipartition part and rerouting all off-path branches of
one onto the other yields a tree `T'` with the same `(p, q)`-bipartition, strictly larger
`subtreeCount`, and `(nonLeafFinset T').card = (nonLeafFinset T).card - 1`. -/
private lemma exists_reroute_gt_of_three_le_card_nonLeafFinset {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {p q : ℕ} (hbip : HasBipartitionSize T p q)
    (hnl3 : 3 ≤ (nonLeafFinset T).card) :
    ∃ T' : SimpleGraph V, T'.IsTree ∧ HasBipartitionSize T' p q ∧
      subtreeCount T < subtreeCount T' ∧
      (nonLeafFinset T').card = (nonLeafFinset T).card - 1 := by
  classical
  obtain ⟨V₁, V₂, hdisj, hcov, hV1, hV2, hbipW⟩ := hbip
  have hpart_le : (nonLeafFinset T).card ≤
      (nonLeafFinset T ∩ V₁).card + (nonLeafFinset T ∩ V₂).card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2)]
    refine Finset.card_le_card fun x hx ↦ ?_
    rcases hcov ▸ Set.mem_univ x with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_coe.mp h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_coe.mp h2⟩)
  have hex_pair : ∃ (W₁ W₂ : Finset V) (p' q' : ℕ) (u v : V),
      Disjoint W₁ W₂ ∧ (W₁ : Set V) ∪ (W₂ : Set V) = Set.univ ∧
        W₁.card = p' ∧ W₂.card = q' ∧ T.IsBipartiteWith (W₁ : Set V) (W₂ : Set V) ∧
        (p' = p ∧ q' = q ∨ p' = q ∧ q' = p) ∧
        u ∈ nonLeafFinset T ∧ v ∈ nonLeafFinset T ∧ u ∈ W₁ ∧ v ∈ W₁ ∧ u ≠ v := by
    by_cases h1 : 2 ≤ (nonLeafFinset T ∩ V₁).card
    · obtain ⟨u, hu, v, hv, huv⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (nonLeafFinset T ∩ V₁).card)
      exact ⟨V₁, V₂, p, q, u, v, hdisj, hcov, hV1, hV2, hbipW, Or.inl ⟨rfl, rfl⟩,
        (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hv).1,
        (Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hv).2, huv⟩
    · obtain ⟨u, hu, v, hv, huv⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (nonLeafFinset T ∩ V₂).card)
      exact ⟨V₂, V₁, q, p, u, v, hdisj.symm, Set.union_comm (V₁ : Set V) _ ▸ hcov,
        hV2, hV1, hbipW.symm, Or.inr ⟨rfl, rfl⟩,
        (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hv).1,
        (Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hv).2, huv⟩
  obtain ⟨W₁, W₂, p', q', u, v, hdW, hcW, hW1, hW2, hbipW', hpq_cases,
    hu_nl, hv_nl, huW, hvW, huv⟩ := hex_pair
  obtain ⟨w₁, hw₁_mem, _⟩ := IsTree.existsUnique_neighbor_mem_branchSet hT huv.symm
  obtain ⟨w₂, hw₂_mem, _⟩ := IsTree.existsUnique_neighbor_mem_branchSet hT huv
  let S₁ := (T.neighborFinset u).erase w₁.1
  let S₂ := (T.neighborFinset v).erase w₂.1
  have hS_card : ∀ (a : V) (w : {w // T.Adj a w}),
      ((T.neighborFinset a).erase w.1).card = T.degree a - 1 := fun a w ↦ by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset T a w.1).mpr w.2),
      card_neighborFinset_eq_degree]
  have hdeg_u : 2 ≤ T.degree u := isNonLeaf_iff_two_le_degree.mp (mem_nonLeafFinset.mp hu_nl)
  have hdeg_v : 2 ≤ T.degree v := isNonLeaf_iff_two_le_degree.mp (mem_nonLeafFinset.mp hv_nl)
  have hS₁_ne : S₁.Nonempty :=
    Finset.card_pos.mp (by dsimp only [S₁]; rw [hS_card u ⟨w₁.1, w₁.2⟩]; omega)
  have hS₂_ne : S₂.Nonempty :=
    Finset.card_pos.mp (by dsimp only [S₂]; rw [hS_card v ⟨w₂.1, w₂.2⟩]; omega)
  have hS_prop : ∀ {a b : V} (w : {w // T.Adj a w}), b ∈ branchSet T a w.1 →
      ∀ z ∈ (T.neighborFinset a).erase w.1, T.Adj a z ∧ b ∉ branchSet T a z := by
    intro a b w hb_mem z hz
    obtain ⟨hz_ne, hz_nb⟩ := Finset.mem_erase.mp hz
    have haz : T.Adj a z := (mem_neighborFinset T a z).mp hz_nb
    exact ⟨haz, fun hb_br ↦ Set.disjoint_left.mp
      (IsTree.disjoint_branchSet hT w.2 haz hz_ne.symm) hb_mem hb_br⟩
  have hstep : ∀ (a b : V) (hab : a ≠ b) (S : Finset V),
      S.Nonempty → (∀ w ∈ S, T.Adj a w ∧ b ∉ branchSet T a w) →
      a ∈ nonLeafFinset T → b ∈ nonLeafFinset T → a ∈ W₁ → b ∈ W₁ →
      S.card = T.degree a - 1 →
      (rerouteEdges T a b S).IsTree ∧ HasBipartitionSize (rerouteEdges T a b S) p q ∧
        (nonLeafFinset (rerouteEdges T a b S)).card = (nonLeafFinset T).card - 1 := by
    intro a b hab S hSne hS ha_nl hb_nl haW hbW hScard
    have hS1 := fun w hw ↦ (hS w hw).1
    have hS2 := fun w hw ↦ (hS w hw).2
    have hbip' : HasBipartitionSize (rerouteEdges T a b S) p q := by
      have hb := hasBipartitionSize_rerouteEdges (S := S) hdW hcW hW1 hW2 hbipW' haW hbW
      rcases hpq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hb
      · exact hasBipartitionSize_comm.mp hb
    have hdega : 2 ≤ T.degree a := isNonLeaf_iff_two_le_degree.mp (mem_nonLeafFinset.mp ha_nl)
    have hdegb : 2 ≤ T.degree b := isNonLeaf_iff_two_le_degree.mp (mem_nonLeafFinset.mp hb_nl)
    have hnl_eq : nonLeafFinset (rerouteEdges T a b S) = (nonLeafFinset T).erase a := by
      ext x; simp only [mem_nonLeafFinset, isNonLeaf_iff_two_le_degree, Finset.mem_erase]
      by_cases hxa : x = a
      · subst hxa; rw [degree_rerouteEdges_u hab hS1 hS2, hScard]; simp; omega
      · by_cases hxb : x = b
        · subst hxb; have := hSne.card_pos
          rw [degree_rerouteEdges_v hab hS1 hS2]; simp [hxa]; omega
        · rw [degree_rerouteEdges_of_ne hab hxa hxb hS1 hS2]; exact ⟨fun h ↦ ⟨hxa, h⟩, fun h ↦ h.2⟩
    exact ⟨isTree_rerouteEdges hT hab hS1 hS2, hbip',
      by rw [hnl_eq, Finset.card_erase_of_mem ha_nl]⟩
  rcases IsTree.subtreeCount_lt_rerouteEdges_or hT huv hS₁_ne (hS_prop w₁ hw₁_mem)
    hS₂_ne (hS_prop w₂ hw₂_mem) with hlt | hlt
  · obtain ⟨hT', hbip', hcard'⟩ := hstep u v huv S₁ hS₁_ne (hS_prop w₁ hw₁_mem)
      hu_nl hv_nl huW hvW (hS_card u w₁)
    exact ⟨rerouteEdges T u v S₁, hT', hbip', hlt, hcard'⟩
  · obtain ⟨hT', hbip', hcard'⟩ := hstep v u huv.symm S₂ hS₂_ne (hS_prop w₂ hw₂_mem)
      hv_nl hu_nl hvW huW (hS_card v w₂)
    exact ⟨rerouteEdges T v u S₂, hT', hbip', hlt, hcard'⟩

/-- **Theorem 1.3(i) (upper bound)**: among all `n`-vertex trees with a `(p, q)`-bipartition
(`1 ≤ p ≤ q`, `p + q = n`), the double star `D(p, q)` maximizes the total number of subtrees:
`F(T) ≤ F(D(p, q))`. -/
theorem IsTree.subtreeCount_le_doubleStarTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    {n p q : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n)
    (hbip : HasBipartitionSize T p q) (hp : 1 ≤ p) (hpq : p ≤ q) (hpq_sum : p + q = n) :
    subtreeCount T ≤ subtreeCount (doubleStarTree p q) := by
  suffices h : ∀ k : ℕ, ∀ {T' : SimpleGraph V},
      T'.IsTree → HasBipartitionSize T' p q → (nonLeafFinset T').card = k →
      subtreeCount T' ≤ subtreeCount (doubleStarTree p q) from h _ hT hbip rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T' hT' hbip' hk'
    by_cases hle2 : k ≤ 2
    · obtain ⟨e⟩ := exists_iso_doubleStarTree_of_card_nonLeafFinset_le_two
        hT' hcard hbip' hp hpq hpq_sum (by omega)
      exact (Iso.subtreeCount_eq e).le
    · obtain ⟨T'', hT'', hbip'', hlt, _⟩ :=
        exists_reroute_gt_of_three_le_card_nonLeafFinset hT' hbip' (by omega)
      exact le_trans hlt.le (ih (nonLeafFinset T'').card (by omega) hT'' hbip'' rfl)

/-- **Theorem 1.3(i) (uniqueness)**: an `n`-vertex tree `T` with a `(p, q)`-bipartition
(`1 ≤ p ≤ q`, `p + q = n`) attains `F(D(p, q))` if and only if `T` is isomorphic to `D(p, q)`. -/
theorem IsTree.subtreeCount_eq_doubleStarTree_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    {n p q : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n)
    (hbip : HasBipartitionSize T p q) (hp : 1 ≤ p) (hpq : p ≤ q) (hpq_sum : p + q = n) :
    subtreeCount T = subtreeCount (doubleStarTree p q) ↔
      Nonempty (T ≃g doubleStarTree p q) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ Iso.subtreeCount_eq e⟩
  by_cases hle2 : (nonLeafFinset T).card ≤ 2
  · exact exists_iso_doubleStarTree_of_card_nonLeafFinset_le_two hT hcard hbip hp hpq hpq_sum hle2
  · exfalso
    obtain ⟨T', hT', hbip', hlt, _⟩ :=
      exists_reroute_gt_of_three_le_card_nonLeafFinset hT hbip (by omega)
    have hle := IsTree.subtreeCount_le_doubleStarTree hT' hcard hbip' hp hpq hpq_sum; omega

/-- Rerouting step preserving `¬ Nonempty (T ≃g doubleStarTree p q)` when
`4 ≤ (nonLeafFinset T).card`. -/
private lemma exists_reroute_not_iso_doubleStarTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {p q : ℕ} (hbip : HasBipartitionSize T p q) (hp : 2 ≤ p) (hpq : p ≤ q)
    (hnl4 : 4 ≤ (nonLeafFinset T).card) :
    ∃ T' : SimpleGraph V, T'.IsTree ∧ HasBipartitionSize T' p q ∧
      ¬ Nonempty (T' ≃g doubleStarTree p q) ∧ subtreeCount T < subtreeCount T' ∧
      (nonLeafFinset T').card < (nonLeafFinset T).card := by
  obtain ⟨T', hT', hbip', hlt, hcard'⟩ :=
    exists_reroute_gt_of_three_le_card_nonLeafFinset hT hbip (by omega)
  refine ⟨T', hT', hbip', fun ⟨e⟩ ↦ ?_, hlt, by omega⟩
  have hc := Iso.card_nonLeafFinset_eq e
  rw [card_nonLeafFinset_doubleStarTree hp (by omega)] at hc; omega

/-- Evaluation of `F(T)` and `Nonempty (T ≃g B(p, q))` when `(nonLeafFinset T).card = 3`. -/
private lemma subtreeCount_threeInternal_case {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {p q : ℕ} (hbip : HasBipartitionSize T p q)
    (hp : 2 ≤ p) (hpq : p ≤ q) (hq : 3 ≤ q) (hnl3 : (nonLeafFinset T).card = 3) :
    subtreeCount T ≤ subtreeCount (secondDoubleStarTree p q) ∧
      (subtreeCount T = subtreeCount (secondDoubleStarTree p q) →
        Nonempty (T ≃g secondDoubleStarTree p q)) := by
  obtain ⟨x, y, z, hx1, hz1, ⟨eT⟩, hcases⟩ :=
    exists_iso_threeInternalTree_of_card_nonLeafFinset_eq_three hT hbip hpq hnl3
  have hex_one : (x = 1 ∨ z = 1) → Nonempty (T ≃g threeInternalTree (x + z - 1) y 1) := by
    rintro (rfl | rfl)
    · rw [show 1 + z - 1 = z by omega]; exact ⟨eT.trans (threeInternalTreeSymmIso 1 y z)⟩
    · rw [show x + 1 - 1 = x by omega]; exact ⟨eT⟩
  have hof_lt : subtreeCount T < subtreeCount (secondDoubleStarTree p q) →
      subtreeCount T ≤ subtreeCount (secondDoubleStarTree p q) ∧
        (subtreeCount T = subtreeCount (secondDoubleStarTree p q) →
          Nonempty (T ≃g secondDoubleStarTree p q)) := fun h ↦ ⟨h.le, fun heq ↦ (h.ne heq).elim⟩
  rcases hcases with ⟨hy_eq, hxz_eq⟩ | ⟨hy_eq, hxz_eq⟩
  · have hy_p : y = p - 2 := by omega
    have hxz_q : x + z - 1 = q - 2 := by omega
    have hswap : subtreeCount (threeInternalTree (q - 2) (p - 2) 1) ≤
        subtreeCount (secondDoubleStarTree p q) ∧
        (subtreeCount (threeInternalTree (q - 2) (p - 2) 1) =
          subtreeCount (secondDoubleStarTree p q) →
          Nonempty (threeInternalTree (q - 2) (p - 2) 1 ≃g secondDoubleStarTree p q)) := by
      by_cases hp2 : p = 2
      · subst hp2; exact ⟨le_rfl, fun _ ↦ ⟨SimpleGraph.Iso.refl⟩⟩
      · by_cases hpq_eq : p = q
        · subst hpq_eq; exact ⟨(Iso.subtreeCount_eq (secondDoubleStarIsoOfNeTwo hp2)).le,
            fun _ ↦ ⟨secondDoubleStarIsoOfNeTwo hp2⟩⟩
        · have hlt := subtreeCount_threeInternalTree_swap_lt (by omega) (by omega : p < q)
          exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩
    by_cases h1 : x = 1 ∨ z = 1
    · obtain ⟨e'⟩ := hex_one h1; rw [hy_p, hxz_q] at e'; rw [Iso.subtreeCount_eq e']
      exact ⟨hswap.1, fun heq ↦ let ⟨eB⟩ := hswap.2 heq; ⟨e'.trans eB⟩⟩
    · push Not at h1
      have hclaim1 := subtreeCount_threeInternalTree_lt_of_two_le (y := y)
        (by omega : 2 ≤ x) (by omega : 2 ≤ z)
      rw [hxz_q, ← Iso.subtreeCount_eq eT, hy_p] at hclaim1
      exact hof_lt (lt_of_lt_of_le hclaim1 hswap.1)
  · have hp2 : p ≠ 2 := by omega
    have hy_q : y = q - 2 := by omega
    have hxz_p : x + z - 1 = p - 2 := by omega
    by_cases h1 : x = 1 ∨ z = 1
    · obtain ⟨e'⟩ := hex_one h1; rw [hy_q, hxz_p] at e'
      have eB := e'.trans (secondDoubleStarIsoOfNeTwo hp2)
      exact ⟨(Iso.subtreeCount_eq eB).le, fun _ ↦ ⟨eB⟩⟩
    · push Not at h1
      have hclaim1 := subtreeCount_threeInternalTree_lt_of_two_le (y := y)
        (by omega : 2 ≤ x) (by omega : 2 ≤ z)
      rw [hxz_p, ← Iso.subtreeCount_eq eT, hy_q,
        Iso.subtreeCount_eq (secondDoubleStarIsoOfNeTwo hp2)] at hclaim1
      exact hof_lt hclaim1

/-- **Theorem 1.3(ii) (upper bound)**: among all `n`-vertex trees with a `(p, q)`-bipartition
(`2 ≤ p ≤ q`, `3 ≤ q`, `p + q = n`) not isomorphic to `D(p, q)`, the tree `B(p, q)` maximizes
the total number of subtrees: `F(T) ≤ F(B(p, q))`. -/
theorem IsTree.subtreeCount_le_secondDoubleStarTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    {n p q : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n)
    (hbip : HasBipartitionSize T p q) (hp : 2 ≤ p) (hpq : p ≤ q) (hq : 3 ≤ q)
    (hpq_sum : p + q = n) (hnot : ¬ Nonempty (T ≃g doubleStarTree p q)) :
    subtreeCount T ≤ subtreeCount (secondDoubleStarTree p q) := by
  suffices h : ∀ k : ℕ, ∀ {T' : SimpleGraph V},
      T'.IsTree → HasBipartitionSize T' p q →
      ¬ Nonempty (T' ≃g doubleStarTree p q) → (nonLeafFinset T').card = k →
      subtreeCount T' ≤ subtreeCount (secondDoubleStarTree p q) from h _ hT hbip hnot rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T' hT' hbip' hnot' hk'
    by_cases hle2 : k ≤ 2
    · exact (hnot' (exists_iso_doubleStarTree_of_card_nonLeafFinset_le_two
        hT' hcard hbip' (by omega) hpq hpq_sum (by omega))).elim
    · by_cases hk3 : k = 3
      · exact (subtreeCount_threeInternal_case hT' hbip' hp hpq hq (hk'.trans hk3)).1
      · obtain ⟨T'', hT'', hbip'', hnot'', hlt, _⟩ :=
          exists_reroute_not_iso_doubleStarTree hT' hbip' hp hpq (by omega)
        exact le_trans hlt.le (ih (nonLeafFinset T'').card (by omega) hT'' hbip'' hnot'' rfl)

/-- **Theorem 1.3(ii) (uniqueness)**: among `n`-vertex trees with a `(p, q)`-bipartition
(`2 ≤ p ≤ q`, `3 ≤ q`, `p + q = n`) not isomorphic to `D(p, q)`, equality `F(T) = F(B(p, q))`
holds if and only if `T` is isomorphic to `B(p, q)`. -/
theorem IsTree.subtreeCount_eq_secondDoubleStarTree_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} {n p q : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n)
    (hbip : HasBipartitionSize T p q) (hp : 2 ≤ p) (hpq : p ≤ q) (hq : 3 ≤ q)
    (hpq_sum : p + q = n) (hnot : ¬ Nonempty (T ≃g doubleStarTree p q)) :
    subtreeCount T = subtreeCount (secondDoubleStarTree p q) ↔
      Nonempty (T ≃g secondDoubleStarTree p q) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ Iso.subtreeCount_eq e⟩
  by_cases hle2 : (nonLeafFinset T).card ≤ 2
  · exact (hnot (exists_iso_doubleStarTree_of_card_nonLeafFinset_le_two
      hT hcard hbip (by omega) hpq hpq_sum hle2)).elim
  · by_cases hk3 : (nonLeafFinset T).card = 3
    · exact (subtreeCount_threeInternal_case hT hbip hp hpq hq hk3).2 heq
    · exfalso
      obtain ⟨T', hT', hbip', hnot', hlt, _⟩ :=
        exists_reroute_not_iso_doubleStarTree hT hbip hp hpq (by omega)
      have hle :=
        IsTree.subtreeCount_le_secondDoubleStarTree hT' hcard hbip' hp hpq hq hpq_sum hnot'; omega

/-- **Remark 1**: for `2 ≤ p ≤ q`, moving one leaf across the double star strictly increases
the total number of subtrees: `F(D(p, q)) < F(D(p - 1, q + 1))`. -/
theorem subtreeCount_doubleStarTree_lt_of_two_le_p {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    subtreeCount (doubleStarTree p q) < subtreeCount (doubleStarTree (p - 1) (q + 1)) := by
  rw [subtreeCount_doubleStarTree (by omega) (by omega),
    subtreeCount_doubleStarTree (by omega) (by omega)]
  have hp_pow : 2 ^ (p - 1) = 2 * 2 ^ (p - 2) := by
    conv_lhs => rw [show p - 1 = (p - 2) + 1 by omega]; rw [pow_succ']
  have hq_pow : 2 ^ q = 2 * 2 ^ (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega]; rw [pow_succ']
  have hlt : 2 ^ (p - 2) < 2 ^ (q - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [show p - 1 + (q + 1) - 2 = p + q - 2 by omega, show p - 1 - 1 = p - 2 by omega,
    show q + 1 - 1 = q by omega, hp_pow, hq_pow]; omega

/-- Closed-form subtree count of `D(1, n - 1)` for `2 ≤ n`. -/
private lemma subtreeCount_doubleStarTree_one_eq {n : ℕ} (hn : 2 ≤ n) :
    subtreeCount (doubleStarTree 1 (n - 1)) = 2 ^ (n - 1) + n - 1 := by
  rw [subtreeCount_doubleStarTree le_rfl (by omega : 1 ≤ n - 1),
    show 1 + (n - 1) - 2 = n - 2 by omega, show n - 1 - 1 = n - 2 by omega,
    show 1 - 1 = 0 by omega, pow_zero]
  have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by omega)
  have hpow : 2 ^ (n - 2) + 1 + 2 ^ (n - 2) = 2 ^ (n - 1) + 1 := by
    conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega]
    rw [pow_succ, mul_two]; omega
  omega
private lemma subtreeCount_doubleStarTree_le_star_bound :
    ∀ {p q n : ℕ}, 1 ≤ p → p ≤ q → p + q = n →
      subtreeCount (doubleStarTree p q) ≤ 2 ^ (n - 1) + n - 1 ∧
        (2 ≤ p → subtreeCount (doubleStarTree p q) < 2 ^ (n - 1) + n - 1) := by
  intro p; induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro q n hp hpq hpq_sum
    by_cases hp1 : p = 1
    · subst hp1; have hq : q = n - 1 := by omega
      rw [hq, subtreeCount_doubleStarTree_one_eq (by omega)]; exact ⟨le_rfl, fun h2 ↦ by omega⟩
    · have hlt := subtreeCount_doubleStarTree_lt_of_two_le_p (by omega : 2 ≤ p) hpq
      obtain ⟨hle', _⟩ :=
        ih (p - 1) (by omega) (q := q + 1) (n := n) (by omega) (by omega) (by omega)
      have hstrict := lt_of_lt_of_le hlt hle'; exact ⟨hstrict.le, fun _ ↦ hstrict⟩
private lemma subtreeCount_eq_one_of_card_eq_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 1) : subtreeCount T = 1 := by
  have := hT.connected.nonempty
  have := Fintype.card_le_one_iff_subsingleton.mp (by omega : Fintype.card V ≤ 1)
  exact subtreeCount_of_subsingleton T

/-- **Corollary 5.1 (Székely–Wang star maximality)**: every tree `T` on `n ≥ 1` vertices has at
most `2 ^ (n - 1) + n - 1` subtrees. -/
theorem IsTree.subtreeCount_le_starGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    {n : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n) (hn : 1 ≤ n) :
    subtreeCount T ≤ 2 ^ (n - 1) + n - 1 := by
  by_cases hn1 : n = 1
  · subst hn1; rw [subtreeCount_eq_one_of_card_eq_one hT hcard]; simp
  · obtain ⟨p, q, hp, hpq, hpq_sum, hbip⟩ := exists_bipartitionSize_of_isTree hT hcard (by omega)
    exact le_trans (IsTree.subtreeCount_le_doubleStarTree hT hcard hbip hp hpq hpq_sum)
      (subtreeCount_doubleStarTree_le_star_bound hp hpq hpq_sum).1

/-- **Corollary 5.1 (uniqueness)**: an `n`-vertex tree `T` (`n ≥ 1`) achieves the maximum subtree
count `2 ^ (n - 1) + n - 1` if and only if `T` is isomorphic to the star graph `K_{1, n - 1}`. -/
theorem IsTree.subtreeCount_eq_starGraph_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    {n : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n) (hn : 1 ≤ n) :
    subtreeCount T = 2 ^ (n - 1) + n - 1 ↔
      Nonempty (T ≃g starGraph (none : Option (Fin (n - 1)))) := by
  by_cases hn1 : n = 1
  · subst hn1; rw [subtreeCount_eq_one_of_card_eq_one hT hcard]
    have := Fintype.card_le_one_iff_subsingleton.mp (by omega : Fintype.card V ≤ 1)
    refine ⟨fun _ ↦ ⟨⟨Fintype.equivOfCardEq (by simp [hcard]), fun {a b} ↦ ?_⟩⟩, fun _ ↦ by simp⟩
    rw [Subsingleton.elim a b]; simp
  · refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
    · obtain ⟨p, q, hp, hpq, hpq_sum, hbip⟩ := exists_bipartitionSize_of_isTree hT hcard (by omega)
      have hle_D := IsTree.subtreeCount_le_doubleStarTree hT hcard hbip hp hpq hpq_sum
      obtain ⟨_, hstrict⟩ := subtreeCount_doubleStarTree_le_star_bound hp hpq hpq_sum
      have hp1 : p = 1 := by by_contra hp_ne; have := hstrict (by omega); omega
      have hq_eq : q = n - 1 := by omega
      subst hp1; subst hq_eq; rw [subtreeCount_doubleStarTree_one_eq (by omega)] at hle_D
      obtain ⟨eD⟩ := (IsTree.subtreeCount_eq_doubleStarTree_iff hT hcard hbip le_rfl (by omega)
        (by omega)).mp (by rw [subtreeCount_doubleStarTree_one_eq (by omega)]; omega)
      exact ⟨eD.trans (doubleStarTreeOneIsoStarGraph (by omega))⟩
    · rw [Iso.subtreeCount_eq e, subtreeCount_starGraph]
      simp only [Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel]
      have hpow1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by omega); omega
end BipartiteExtremalProofs
end Papers.arxiv_1204_6152
