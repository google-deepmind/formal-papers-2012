module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuchao Li, Shujing Wang, "Further analysis on the total number of subtrees of trees",
arXiv:1204.6152 (v1), https://arxiv.org/abs/1204.6152. Original paper copyright (c) 2012 the
author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1204_6152.Switching

/-!
# Path-Branch Decomposition and Unimodality Along Paths

Formalizes the path-branch comparison inequality (Lemma 2.2) and unimodality of vertex-rooted
subtree counts along paths (Lemma 2.10) from Section 2 of Li and Wang, *Further analysis on the
total number of subtrees of trees* (`arXiv:1204.6152v1`).

## Main declarations

- `pathBranchSet`, `pathBranchSet_def`, `mem_pathBranchSet_self`, `isTree_induce_pathBranchSet`
- `IsTree.subtreeCountAt_eq_sum_prod_pathBranchSet`
- `IsTree.subtreeCountAt_le_of_pathBranchSet`
- `IsTree.subtreeCountAt_eq_of_pathBranchSet_iff`
- `IsTree.two_mul_subtreeCountAt_gt_add`
- `IsTree.exists_unimodal_index_of_isPath`

## Source correspondence

Corresponds to Section 2 (Lemma 2.2 and Lemma 2.10) of `MS.tex`
(`arXiv:1204.6152v1`).

## Formalization notes

Lemma 2.10 in `MS.tex` states the existence of
an interior strict unimodal peak along an arbitrary path `P_r = v_1 ... v_r` in a tree `T`,
omitting both `r ≥ 3` (`2 ≤ p.length`, without which the interior `V_{P_r} \ {v_1, v_r}` is empty)
and the hypothesis that `v_1` and `v_r` are leaves of `T` (which its own proof invokes via Lemma
2.7; without endpoint leafness, attaching many leaves to `v_1` forces the unique maximum at `v_1`).
Here `IsTree.exists_unimodal_index_of_isPath` includes `2 ≤ p.length`, `T.IsLeaf x`, and
`T.IsLeaf y`.
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

private def induceIsoOfEq {V : Type*} (G : SimpleGraph V) {s t : Set V} (h : s = t) :
    G.induce s ≃g G.induce t where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, h.symm ▸ x.2⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := Iff.rfl

private def induceInduceIso {V : Type*} (G : SimpleGraph V) {s : Set V} {t : Set s} {r : Set V}
    (hr : ∀ v : V, v ∈ r ↔ ∃ hv : v ∈ s, ⟨v, hv⟩ ∈ t) :
    (G.induce s).induce t ≃g G.induce r where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, (hr x.1.1).mpr ⟨x.1.2, x.2⟩⟩,
      invFun := fun x ↦ ⟨⟨x.1, ((hr x.1).mp x.2).1⟩, ((hr x.1).mp x.2).2⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := Iff.rfl

private def induceUnivIso {V : Type*} (G : SimpleGraph V) : G.induce Set.univ ≃g G where
  toEquiv :=
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, Set.mem_univ x⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

private lemma reachable_compl_of_walk_notMem {V : Type*} {G : SimpleGraph V} {u a b : V}
    (r : G.Walk a b) (hnot : u ∉ r.support) (ha : a ≠ u) (hb : b ≠ u) :
    (G.induce ({u}ᶜ : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  ⟨r.induce ({u}ᶜ : Set V) fun _ hy heq ↦ hnot (heq ▸ hy)⟩

private lemma mem_branchSet_induce_iff_of_connected {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set V} (hconn : (T.induce S).Connected) {u w v : V}
    (hu : u ∈ S) (hw : w ∈ S) (hv : v ∈ S) :
    ⟨v, hv⟩ ∈ branchSet (T.induce S) ⟨u, hu⟩ ⟨w, hw⟩ ↔ v ∈ branchSet T u w := by
  classical
  constructor
  · rintro ⟨hvu, hwu, ⟨r⟩⟩
    let f : (T.induce S).induce ({⟨u, hu⟩}ᶜ : Set S) →g T.induce ({u}ᶜ : Set V) :=
      { toFun := fun x ↦ ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩, map_rel' := fun h ↦ h }
    exact ⟨fun h ↦ hvu (Subtype.ext h), fun h ↦ hwu (Subtype.ext h), ⟨r.map f⟩⟩
  · rintro ⟨hvu, hwu, ⟨r⟩⟩
    refine ⟨fun h ↦ hvu (congrArg Subtype.val h), fun h ↦ hwu (congrArg Subtype.val h), ?_⟩
    let rT := r.toPath.map (Embedding.induce (G := T) ({u}ᶜ : Set V)).toHom
      (Embedding.induce (G := T) _).injective
    let qP := (hconn ⟨w, hw⟩ ⟨v, hv⟩).some.toPath
    let qT := qP.map (Embedding.induce (G := T) S).toHom (Embedding.induce (G := T) _).injective
    have heq := (hT.isAcyclic.subsingleton_path w v).elim qT rT
    have hu_not : (⟨u, hu⟩ : S) ∉ qP.val.support := fun hm ↦ by
      have hm' : u ∈ qT.val.support := by
        change u ∈ (qP.val.map (Embedding.induce (G := T) S).toHom).support
        rw [Walk.support_map]; exact List.mem_map.mpr ⟨⟨u, hu⟩, hm, rfl⟩
      rw [heq] at hm'
      change u ∈ (r.toPath.val.map (Embedding.induce (G := T) ({u}ᶜ : Set V)).toHom).support
        at hm'
      rw [Walk.support_map] at hm'; obtain ⟨z, -, hz⟩ := List.mem_map.mp hm'; exact z.2 hz
    exact ⟨qP.val.induce ({⟨u, hu⟩}ᶜ : Set S) fun _ hz hq ↦ hu_not (hq ▸ hz)⟩

/-! ### 5. Path-Branch Decomposition and Unimodality Along Paths -/

section PathBranches

variable {V : Type*}

/-- Connected component of `p.getVert j` in `T - E(p)` after deleting all edges of `p`. -/
def pathBranchSet (T : SimpleGraph V) {x y : V} (p : T.Walk x y) (j : ℕ) : Set V :=
  {v : V | (T.deleteEdges {e | e ∈ p.edges}).Reachable (p.getVert j) v}

/-- Definitional unfolding of `pathBranchSet`. -/
lemma pathBranchSet_def (T : SimpleGraph V) {x y : V} (p : T.Walk x y) (j : ℕ) :
    pathBranchSet T p j =
      {v : V | (T.deleteEdges {e | e ∈ p.edges}).Reachable (p.getVert j) v} := rfl

/-- The path vertex `p.getVert j` always belongs to its own branch `pathBranchSet T p j`. -/
lemma mem_pathBranchSet_self (T : SimpleGraph V) {x y : V} (p : T.Walk x y) (j : ℕ) :
    p.getVert j ∈ pathBranchSet T p j := Reachable.refl _

/-- Each branch component `T[pathBranchSet T p j]` remaining after deleting `E(p)` is a tree. -/
theorem isTree_induce_pathBranchSet {T : SimpleGraph V} (hT : T.IsTree) {x y : V}
    (p : T.Walk x y) (j : ℕ) : (T.induce (pathBranchSet T p j)).IsTree := by
  classical
  let S := pathBranchSet T p j
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨p.getVert j, Reachable.refl _⟩⟩⟩,
    hT.isAcyclic.induce S⟩
  have reach_r : ∀ v : S, (T.induce S).Reachable ⟨p.getVert j, Reachable.refl _⟩ v :=
    fun ⟨_, hv⟩ ↦ let q := hv.some; ⟨(q.mapLe (T.deleteEdges_le _)).induce S fun z hz ↦ by
      rw [Walk.support_mapLe_eq_support] at hz; exact (q.takeUntil z hz).reachable⟩
  exact (reach_r a).symm.trans (reach_r b)

private lemma getVert_induce {G : SimpleGraph V} {s : Set V} {u v : V} (p : G.Walk u v)
    (hp : ∀ z ∈ p.support, z ∈ s) (j : ℕ) : ((p.induce s hp).getVert j).1 = p.getVert j := by
  induction p generalizing j with
  | nil => simp
  | cons _ _ ih => cases j with | zero => simp | succ j => simp [ih]

private lemma mem_edges_induce_iff {G : SimpleGraph V} {s : Set V} {u v : V}
    (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ s) (e : Sym2 s) :
    e ∈ (p.induce s hp).edges ↔ Sym2.map Subtype.val e ∈ p.edges := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    simp only [Walk.induce_cons, Walk.edges_cons, List.mem_cons]
    exact or_congr ⟨fun h ↦ by subst h; rfl, fun h ↦ Sym2.map.injective Subtype.val_injective h⟩
      (ih _)

private lemma branchSet_step_deleteEdges {T : SimpleGraph V} (hT : T.IsTree) {u w a b : V}
    (huw : T.Adj u w) {E : Set (Sym2 V)} (huwE : s(u, w) ∈ E)
    (ha : a ∈ branchSet T u w) (hab : (T.deleteEdges E).Adj a b) : b ∈ branchSet T u w := by
  have hbu : b ≠ u := by
    rintro rfl
    have haw : a = w := IsTree.eq_of_mem_branchSet_of_adj hT huw ha hab.1.symm
    subst haw; exact hab.2 ⟨by simpa [Sym2.eq_swap] using huwE, hab.1.ne⟩
  exact mem_branchSet_of_adj ha hab.1 hbu

private lemma pathBranchSet_cons_zero {T : SimpleGraph V} (hT : T.IsTree) {x x₁ y : V}
    (hadj : T.Adj x x₁) {q : T.Walk x₁ y} (hp : (Walk.cons hadj q).IsPath) :
    pathBranchSet T (Walk.cons hadj q) 0 = branchSet T x₁ x := by
  classical
  ext v; simp only [pathBranchSet, Walk.getVert_zero]; constructor
  · rintro ⟨r⟩
    have hstep : ∀ {a b : V} (w : (T.deleteEdges {e | e ∈ (Walk.cons hadj q).edges}).Walk a b),
        a ∈ branchSet T x₁ x → b ∈ branchSet T x₁ x := fun w ha ↦ by
      induction w with
      | nil => exact ha
      | cons h _ ih =>
        exact ih (branchSet_step_deleteEdges hT hadj.symm (by simp [Sym2.eq_swap]) ha h)
    exact hstep r (mem_branchSet_self hadj.symm)
  · intro hv
    have hx_not_q : x ∉ q.support := ((Walk.cons_isPath_iff hadj q).mp hp).2
    have hq_br : ∀ z ∈ q.support, z ∈ branchSet T x x₁ := fun z hz ↦
      ⟨fun h ↦ hx_not_q (h ▸ hz), hadj.ne.symm, reachable_compl_of_walk_notMem (q.takeUntil z hz)
        (fun h ↦ hx_not_q (Walk.support_takeUntil_subset_support q hz h))
        hadj.ne.symm (fun h ↦ hx_not_q (h ▸ hz))⟩
    obtain ⟨r⟩ := (IsTree.isTree_induce_branchSet hT hadj.symm).connected
      ⟨x, mem_branchSet_self hadj.symm⟩ ⟨v, hv⟩
    let rT := r.map (Embedding.induce (G := T) (branchSet T x₁ x)).toHom
    refine ⟨rT.toDeleteEdges {e | e ∈ (Walk.cons hadj q).edges} fun e he he_p ↦ ?_⟩
    rw [Walk.edges_map] at he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    rcases e' with ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Walk.edges_cons, List.mem_cons] at he_p
    rcases he_p with heq | he_q
    · change Sym2.map Subtype.val s(a, b) = s(x, x₁) at heq
      have hax : x₁ ∈ Sym2.map Subtype.val s(a, b) := heq ▸ Sym2.mem_mk_right x x₁
      rcases Sym2.mem_iff.mp hax with h | h
      · exact notMem_branchSet_self x₁ x (h.symm ▸ a.2)
      · exact notMem_branchSet_self x₁ x (h.symm ▸ b.2)
    · exact Set.disjoint_left.mp (IsTree.branchSet_edge_partition hT hadj).1 a.2
        (hq_br a.1 (Walk.fst_mem_support_of_mem_edges q he_q))

private lemma pathBranchSet_cons_succ {T : SimpleGraph V} (hT : T.IsTree) {x x₁ y : V}
    (hadj : T.Adj x x₁) {q : T.Walk x₁ y} (hq_sub : ∀ z ∈ q.support, z ∈ branchSet T x x₁)
    (j : ℕ) (v : V) :
    v ∈ pathBranchSet T (Walk.cons hadj q) (j + 1) ↔
      ∃ hv : v ∈ branchSet T x x₁,
        ⟨v, hv⟩ ∈ pathBranchSet (T.induce (branchSet T x x₁))
          (q.induce (branchSet T x x₁) hq_sub) j := by
  classical
  let B := branchSet T x x₁; let T₁ := T.induce B; let q₁ := q.induce B hq_sub
  change (T.deleteEdges {e | e ∈ (Walk.cons hadj q).edges}).Reachable (q.getVert j) v ↔ _
  constructor
  · rintro ⟨r⟩
    have lift : ∀ {a b : V} (w : (T.deleteEdges {e | e ∈ (Walk.cons hadj q).edges}).Walk a b)
        (ha : a ∈ B),
        ∃ hb : b ∈ B, (T₁.deleteEdges {e | e ∈ q₁.edges}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b w; induction w with
      | nil => intro ha; exact ⟨ha, Reachable.refl _⟩
      | @cons a c b h _ ih =>
        intro ha; have hc := branchSet_step_deleteEdges hT hadj (by simp) ha h
        obtain ⟨hb, rest⟩ := ih hc
        have h1 : (T₁.deleteEdges {e | e ∈ q₁.edges}).Adj ⟨a, ha⟩ ⟨c, hc⟩ := by
          rw [deleteEdges_adj]; refine ⟨h.1, fun hm ↦ ?_⟩
          rw [deleteEdges_adj] at h
          refine h.2 ?_
          simp only [Set.mem_ofPred_eq, Walk.edges_cons, List.mem_cons]
          exact Or.inr ((mem_edges_induce_iff q hq_sub _).mp hm)
        exact ⟨hb, h1.reachable.trans rest⟩
    obtain ⟨hv, hr₁⟩ := lift r (hq_sub _ (q.getVert_mem_support j))
    exact ⟨hv, by rwa [show (⟨q.getVert j, _⟩ : B) = q₁.getVert j from
      Subtype.ext (getVert_induce q hq_sub j).symm] at hr₁⟩
  · rintro ⟨hv, ⟨r₁⟩⟩
    have drop : ∀ {a b : B} (w : (T₁.deleteEdges {e | e ∈ q₁.edges}).Walk a b),
        (T.deleteEdges {e | e ∈ (Walk.cons hadj q).edges}).Reachable a.1 b.1 := by
      intro a b w; induction w with
      | nil => exact Reachable.refl _
      | @cons a c b h _ ih =>
        rw [deleteEdges_adj] at h
        refine Reachable.trans (Adj.reachable ?_) ih
        rw [deleteEdges_adj]; refine ⟨h.1, fun hm ↦ ?_⟩
        simp only [Set.mem_ofPred_eq, Walk.edges_cons, List.mem_cons] at hm
        rcases hm with heq | he_q
        · change Sym2.map Subtype.val s(a, c) = s(x, x₁) at heq
          have hax : x ∈ Sym2.map Subtype.val s(a, c) := heq ▸ Sym2.mem_mk_left x x₁
          rcases Sym2.mem_iff.mp hax with h' | h'
          · exact notMem_branchSet_self x x₁ (h'.symm ▸ a.2)
          · exact notMem_branchSet_self x x₁ (h'.symm ▸ c.2)
        · exact h.2 ((mem_edges_induce_iff q hq_sub s(a, c)).mpr he_q)
    have hr := drop r₁; rwa [getVert_induce q hq_sub j] at hr

private lemma subtreeCountAt_eq_sum_prod_aux :
    ∀ (k : ℕ) {V : Type*} [Fintype V] {T : SimpleGraph V} (_hT : T.IsTree)
      {x y : V} {p : T.Walk x y}, p.IsPath → p.length = k →
      subtreeCountAt T x = by
        classical
        exact ∑ m ∈ Finset.range (k + 1),
          ∏ j ∈ Finset.range (m + 1),
            subtreeCountAt (T.induce (pathBranchSet T p j))
              ⟨p.getVert j, mem_pathBranchSet_self T p j⟩
  | 0, V, _, T, hT, x, y, p, hp, hlen => by
    classical cases p with
    | nil =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.prod_singleton,
        Walk.getVert_zero]
      have hnil : pathBranchSet T (Walk.nil : T.Walk x x) 0 = Set.univ := by
        ext v; simp only [pathBranchSet, Walk.edges_nil, List.not_mem_nil, Set.ofPred_false,
          Walk.getVert_zero, Set.mem_univ, iff_true]
        exact ⟨(hT.connected x v).some.toDeleteEdges ∅ (fun _ _ ↦ id)⟩
      exact (Iso.subtreeCountAt_eq ((induceIsoOfEq T hnil).trans (induceUnivIso T))
        ⟨x, mem_pathBranchSet_self T Walk.nil 0⟩).symm
    | cons _ _ => simp at hlen
  | k + 1, V, _, T, hT, x, y, p, hp, hlen => by
    classical cases p with
    | nil => simp at hlen
    | @cons x x₁ y hadj q =>
      simp only [Walk.length_cons, Nat.succ.injEq] at hlen
      have hq_path : q.IsPath := ((Walk.cons_isPath_iff hadj q).mp hp).1
      have hx_not_q : x ∉ q.support := ((Walk.cons_isPath_iff hadj q).mp hp).2
      have hq_sub : ∀ z ∈ q.support, z ∈ branchSet T x x₁ := fun z hz ↦
        ⟨fun h ↦ hx_not_q (h ▸ hz), hadj.ne.symm, reachable_compl_of_walk_notMem (q.takeUntil z hz)
          (fun h ↦ hx_not_q (Walk.support_takeUntil_subset_support q hz h))
          hadj.ne.symm (fun h ↦ hx_not_q (h ▸ hz))⟩
      let T₁ := T.induce (branchSet T x x₁); have hT₁ := IsTree.isTree_induce_branchSet hT hadj
      let q₁ := q.induce (branchSet T x x₁) hq_sub
      have hq₁_path : q₁.IsPath := by
        rw [Walk.isPath_def]
        exact (by simpa [← Walk.support_map, q₁] using hq_path.support_nodup :
          (q₁.support.map Subtype.val).Nodup).of_map
      have hq₁_len : q₁.length = k := by
        have h := congrArg Walk.length (q.map_induce hq_sub); rw [Walk.length_map] at h
        exact h.trans hlen
      have ih := subtreeCountAt_eq_sum_prod_aux k hT₁ hq₁_path hq₁_len
      have hx_eq : subtreeCountAt T x =
          subtreeCountAvoiding T x x₁ +
            subtreeCountAvoiding T x x₁ * subtreeCountAvoiding T x₁ x := by
        rw [subtreeCountAt_eq_containing_add_avoiding T x x₁,
          IsTree.subtreeCountContaining_of_adj hT hadj, add_comm]
      let c : ℕ → ℕ := fun j ↦ subtreeCountAt (T.induce (pathBranchSet T (Walk.cons hadj q) j))
        ⟨(Walk.cons hadj q).getVert j, mem_pathBranchSet_self T (Walk.cons hadj q) j⟩
      have hc0 : subtreeCountAvoiding T x x₁ = c 0 := by
        rw [IsTree.subtreeCountAvoiding_of_adj hT hadj]
        exact Iso.subtreeCountAt_eq (induceIsoOfEq T (pathBranchSet_cons_zero hT hadj hp).symm)
          ⟨x, mem_branchSet_self hadj.symm⟩
      have hc_succ : ∀ j : ℕ, subtreeCountAt (T₁.induce (pathBranchSet T₁ q₁ j))
          ⟨q₁.getVert j, mem_pathBranchSet_self T₁ q₁ j⟩ = c (j + 1) := fun j ↦
        (Iso.subtreeCountAt_eq (induceInduceIso T (pathBranchSet_cons_succ hT hadj hq_sub j))
          ⟨q₁.getVert j, mem_pathBranchSet_self T₁ q₁ j⟩).trans
          (congrArg (subtreeCountAt _) (Subtype.ext (getVert_induce q hq_sub j)))
      have hx₁_eq : subtreeCountAvoiding T x₁ x =
          ∑ m ∈ Finset.range (k + 1), ∏ j ∈ Finset.range (m + 1), c (j + 1) := by
        rw [IsTree.subtreeCountAvoiding_of_adj hT hadj.symm]
        calc subtreeCountAt T₁ ⟨x₁, mem_branchSet_self hadj⟩
            = ∑ m ∈ Finset.range (k + 1), ∏ j ∈ Finset.range (m + 1),
                subtreeCountAt (T₁.induce (pathBranchSet T₁ q₁ j))
                  ⟨q₁.getVert j, mem_pathBranchSet_self T₁ q₁ j⟩ := by convert ih using 2
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun j _ ↦ hc_succ j
      have hsum : (∑ m ∈ Finset.range (k + 2), ∏ j ∈ Finset.range (m + 1), c j) =
          c 0 + c 0 * ∑ m ∈ Finset.range (k + 1), ∏ j ∈ Finset.range (m + 1), c (j + 1) := by
        rw [Finset.sum_range_succ', Finset.mul_sum]; simp only [Nat.zero_add, Finset.range_one,
          Finset.prod_singleton]; rw [add_comm]; congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.prod_range_succ', mul_comm]
      rw [hx_eq, hc0, hx₁_eq]; exact hsum.symm

/-- Path-branch sum-product formula for `f_T(x)` along any path `p` from `x` to `y` in `T`. -/
theorem IsTree.subtreeCountAt_eq_sum_prod_pathBranchSet [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} {p : T.Walk x y} (hp : p.IsPath) :
    subtreeCountAt T x = by
      classical
      exact ∑ m ∈ Finset.range (p.length + 1),
        ∏ j ∈ Finset.range (m + 1),
          subtreeCountAt (T.induce (pathBranchSet T p j))
            ⟨p.getVert j, mem_pathBranchSet_self T p j⟩ :=
  subtreeCountAt_eq_sum_prod_aux p.length hT hp rfl

private lemma prod_Ico_rev_eq (k m : ℕ) (hm : m ≤ k) (a : ℕ → ℕ) :
    ∏ j ∈ Finset.Ico (k - m) (m + 1), a (k - j) = ∏ j ∈ Finset.Ico (k - m) (m + 1), a j :=
  Finset.prod_bij (fun j _ ↦ k - j)
    (fun j hj ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
    (fun _ hj₁ _ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
    (fun j hj ↦ ⟨k - j, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega),
      by rw [Finset.mem_Ico] at hj; omega⟩)
    (fun _ _ ↦ rfl)

private lemma prod_rev_le_aux (k : ℕ) (a : ℕ → ℕ) (hle : ∀ j, 2 * j < k → a (k - j) ≤ a j) :
    ∀ m ∈ Finset.range (k + 1),
      ∏ j ∈ Finset.range (m + 1), a (k - j) ≤ ∏ j ∈ Finset.range (m + 1), a j := by
  intro m hm; rw [Finset.mem_range] at hm
  by_cases hhalf : 2 * m < k
  · exact Finset.prod_le_prod fun j hj ↦ hle j (by rw [Finset.mem_range] at hj; omega)
  · have hkm : k - m ≤ m + 1 := by omega
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.prod_Ico_consecutive (f := fun j ↦ a (k - j)) (Nat.zero_le _) hkm,
      ← Finset.prod_Ico_consecutive (f := a) (Nat.zero_le _) hkm,
      prod_Ico_rev_eq k m (by omega) a]
    exact Nat.mul_le_mul_right _
      (Finset.prod_le_prod fun j hj ↦ hle j (by rw [Finset.mem_Ico] at hj; omega))

private lemma subtreeCountAt_reverse_eq_sum_prod [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) :
    subtreeCountAt T y = by
      classical
      exact ∑ m ∈ Finset.range (p.length + 1),
        ∏ j ∈ Finset.range (m + 1),
          subtreeCountAt (T.induce (pathBranchSet T p (p.length - j)))
            ⟨p.getVert (p.length - j), mem_pathBranchSet_self T p (p.length - j)⟩ := by
  classical
  have hy := IsTree.subtreeCountAt_eq_sum_prod_pathBranchSet hT hp.reverse
  rw [Walk.length_reverse] at hy; rw [hy]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hm hj
  have hrev : pathBranchSet T p.reverse j = pathBranchSet T p (p.length - j) := by
    have hedges : {e | e ∈ p.reverse.edges} = {e | e ∈ p.edges} := by
      ext e; simp [Walk.edges_reverse]
    simp only [pathBranchSet, hedges, Walk.getVert_reverse _ (by omega)]
  exact (Iso.subtreeCountAt_eq (induceIsoOfEq T hrev)
    ⟨p.reverse.getVert j, mem_pathBranchSet_self T p.reverse j⟩).trans
    (congrArg (subtreeCountAt _) (Subtype.ext (by
      dsimp [induceIsoOfEq]; exact Walk.getVert_reverse p (by omega))))

/-- Path-branch comparison inequality: if every branch along the `x`-half of a path `p` from `x`
to `y` has at least as many rooted subtrees as the corresponding branch along the `y`-half, then
`f_T(y) ≤ f_T(x)`. -/
theorem IsTree.subtreeCountAt_le_of_pathBranchSet [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath)
    (hle : ∀ j, 2 * j < p.length → by
      classical
      exact subtreeCountAt (T.induce (pathBranchSet T p (p.length - j)))
          ⟨p.getVert (p.length - j), mem_pathBranchSet_self T p (p.length - j)⟩ ≤
        subtreeCountAt (T.induce (pathBranchSet T p j))
          ⟨p.getVert j, mem_pathBranchSet_self T p j⟩) :
    subtreeCountAt T y ≤ subtreeCountAt T x := by
  classical
  let a : ℕ → ℕ := fun j ↦
    subtreeCountAt (T.induce (pathBranchSet T p j)) ⟨p.getVert j, mem_pathBranchSet_self T p j⟩
  rw [IsTree.subtreeCountAt_eq_sum_prod_pathBranchSet hT hp,
    subtreeCountAt_reverse_eq_sum_prod hT hp]
  exact Finset.sum_le_sum (prod_rev_le_aux p.length a hle)

/-- Equality holds in `f_T(y) ≤ f_T(x)` under the path-branch dominance hypothesis iff equality
holds on every branch pair with `2 * j < p.length`. -/
theorem IsTree.subtreeCountAt_eq_of_pathBranchSet_iff [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} {p : T.Walk x y} (hp : p.IsPath)
    (hle : ∀ j, 2 * j < p.length → by
      classical
      exact subtreeCountAt (T.induce (pathBranchSet T p (p.length - j)))
          ⟨p.getVert (p.length - j), mem_pathBranchSet_self T p (p.length - j)⟩ ≤
        subtreeCountAt (T.induce (pathBranchSet T p j))
          ⟨p.getVert j, mem_pathBranchSet_self T p j⟩) :
    subtreeCountAt T y = subtreeCountAt T x ↔
      ∀ j, 2 * j < p.length → by
        classical
        exact subtreeCountAt (T.induce (pathBranchSet T p (p.length - j)))
            ⟨p.getVert (p.length - j), mem_pathBranchSet_self T p (p.length - j)⟩ =
          subtreeCountAt (T.induce (pathBranchSet T p j))
            ⟨p.getVert j, mem_pathBranchSet_self T p j⟩ := by
  classical
  let a : ℕ → ℕ := fun j ↦
    subtreeCountAt (T.induce (pathBranchSet T p j)) ⟨p.getVert j, mem_pathBranchSet_self T p j⟩
  rw [IsTree.subtreeCountAt_eq_sum_prod_pathBranchSet hT hp,
    subtreeCountAt_reverse_eq_sum_prod hT hp]
  refine ⟨fun heq j hj ↦ ?_, fun heq_all ↦ Finset.sum_congr rfl fun m hm ↦ ?_⟩
  · have hterm := (Finset.sum_eq_sum_iff_of_le (prod_rev_le_aux p.length a hle)).mp heq j
      (Finset.mem_range.mpr (by omega))
    rw [Finset.prod_range_succ, Finset.prod_range_succ] at hterm
    have hprod_le : ∏ i ∈ Finset.range j, a (p.length - i) ≤ ∏ i ∈ Finset.range j, a i :=
      Finset.prod_le_prod fun i hi ↦ hle i (by rw [Finset.mem_range] at hi; omega)
    have hprod_pos : 1 ≤ ∏ i ∈ Finset.range j, a (p.length - i) :=
      Finset.one_le_prod fun _ _ ↦ one_le_subtreeCountAt _ _
    have haj := hle j hj
    have hpos_j := one_le_subtreeCountAt (T.induce (pathBranchSet T p (p.length - j)))
      ⟨p.getVert (p.length - j), mem_pathBranchSet_self T p (p.length - j)⟩
    nlinarith
  · rw [Finset.mem_range] at hm
    by_cases hhalf : 2 * m < p.length
    · exact Finset.prod_congr rfl fun j hj ↦ heq_all j (by rw [Finset.mem_range] at hj; omega)
    · have hkm : p.length - m ≤ m + 1 := by omega
      rw [← Nat.Ico_zero_eq_range,
        ← Finset.prod_Ico_consecutive (f := fun j ↦ a (p.length - j)) (Nat.zero_le _) hkm,
        ← Finset.prod_Ico_consecutive (f := a) (Nat.zero_le _) hkm,
        prod_Ico_rev_eq p.length m (by omega) a]
      exact congrArg (· * _) (Finset.prod_congr rfl fun j hj ↦
        heq_all j (by rw [Finset.mem_Ico] at hj; omega))

private lemma mem_branchSet_induce_branchSet_iff {T : SimpleGraph V} (hT : T.IsTree)
    {a b c : V} (hab : T.Adj a b) (hbc : T.Adj b c) (hac : a ≠ c) (v : V) :
    v ∈ branchSet T b c ↔
      ∃ hv : v ∈ branchSet T a b,
        ⟨v, hv⟩ ∈ branchSet (T.induce (branchSet T a b))
          ⟨b, mem_branchSet_self hab⟩
          ⟨c, mem_branchSet_of_adj (mem_branchSet_self hab) hbc hac.symm⟩ := by
  have hsub : branchSet T b c ⊆ branchSet T a b := fun x hx ↦
    ((IsTree.branchSet_edge_partition hT hab).2 ▸ Set.mem_univ x).resolve_left fun hxa ↦
      Set.disjoint_left.mp (IsTree.disjoint_branchSet hT hab.symm hbc hac) hxa hx
  have hconn := (IsTree.isTree_induce_branchSet hT hab).connected
  exact ⟨fun hv ↦ ⟨hsub hv, (mem_branchSet_induce_iff_of_connected hT hconn (mem_branchSet_self hab)
    (mem_branchSet_of_adj (mem_branchSet_self hab) hbc hac.symm) (hsub hv)).mpr hv⟩,
    fun ⟨hv1, hv2⟩ ↦ (mem_branchSet_induce_iff_of_connected hT hconn (mem_branchSet_self hab)
      (mem_branchSet_of_adj (mem_branchSet_self hab) hbc hac.symm) hv1).mp hv2⟩

private lemma mem_branchSet_induce_inter_iff {T : SimpleGraph V} (hT : T.IsTree)
    {a b c : V} (hab : T.Adj a b) (hbc : T.Adj b c) (hac : a ≠ c) (v : V) :
    v ∈ branchSet T a b ∩ branchSet T c b ↔
      ∃ hv : v ∈ branchSet T a b,
        ⟨v, hv⟩ ∈ branchSet (T.induce (branchSet T a b))
          ⟨c, mem_branchSet_of_adj (mem_branchSet_self hab) hbc hac.symm⟩
          ⟨b, mem_branchSet_self hab⟩ := by
  have hconn := (IsTree.isTree_induce_branchSet hT hab).connected
  exact ⟨fun ⟨hv1, hv2⟩ ↦ ⟨hv1, (mem_branchSet_induce_iff_of_connected hT hconn
    (mem_branchSet_of_adj (mem_branchSet_self hab) hbc hac.symm)
    (mem_branchSet_self hab) hv1).mpr hv2⟩,
    fun ⟨hv1, hv2⟩ ↦ ⟨hv1, (mem_branchSet_induce_iff_of_connected hT hconn
      (mem_branchSet_of_adj (mem_branchSet_self hab) hbc hac.symm)
      (mem_branchSet_self hab) hv1).mp hv2⟩⟩

/-- Strict concavity of `f_T` on any 3-vertex path `x - y - z` in a finite tree `T`:
`f_T(x) + f_T(z) < 2 * f_T(y)`. -/
theorem IsTree.two_mul_subtreeCountAt_gt_add [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {x y z : V} (hxy : T.Adj x y) (hyz : T.Adj y z) (hxz : x ≠ z) :
    subtreeCountAt T x + subtreeCountAt T z < 2 * subtreeCountAt T y := by
  classical
  let a := subtreeCountAvoiding T x y; let c := subtreeCountAvoiding T z y
  have ha1 : 1 ≤ a := one_le_subtreeCountAvoiding T hxy.ne
  have hc1 : 1 ≤ c := one_le_subtreeCountAvoiding T hyz.ne.symm
  let T₁ := T.induce (branchSet T x y); let T₂ := T.induce (branchSet T z y)
  have hT₁ := IsTree.isTree_induce_branchSet hT hxy
  have hT₂ := IsTree.isTree_induce_branchSet hT hyz.symm
  let hy₁ : y ∈ branchSet T x y := mem_branchSet_self hxy
  let hz₁ : z ∈ branchSet T x y := mem_branchSet_of_adj hy₁ hyz hxz.symm
  let hy₂ : y ∈ branchSet T z y := mem_branchSet_self hyz.symm
  let hx₂ : x ∈ branchSet T z y := mem_branchSet_of_adj hy₂ hxy.symm hxz
  let b := subtreeCountAvoiding T₁ ⟨y, hy₁⟩ ⟨z, hz₁⟩
  have hb1 : 1 ≤ b := one_le_subtreeCountAvoiding T₁ (fun h ↦ hyz.ne (congrArg Subtype.val h))
  have hc_eq : subtreeCountAvoiding T₁ ⟨z, hz₁⟩ ⟨y, hy₁⟩ = c := by
    rw [IsTree.subtreeCountAvoiding_of_adj hT₁ (show T₁.Adj ⟨z, hz₁⟩ ⟨y, hy₁⟩ from hyz.symm),
      show c = subtreeCountAvoiding T z y from rfl, IsTree.subtreeCountAvoiding_of_adj hT hyz.symm]
    exact Iso.subtreeCountAt_eq (induceInduceIso T (mem_branchSet_induce_branchSet_iff hT hxy hyz
      hxz)) ⟨⟨z, hz₁⟩, mem_branchSet_self hyz⟩
  have ha_eq : subtreeCountAvoiding T₂ ⟨x, hx₂⟩ ⟨y, hy₂⟩ = a := by
    rw [IsTree.subtreeCountAvoiding_of_adj hT₂ (show T₂.Adj ⟨x, hx₂⟩ ⟨y, hy₂⟩ from hxy),
      show a = subtreeCountAvoiding T x y from rfl, IsTree.subtreeCountAvoiding_of_adj hT hxy]
    exact Iso.subtreeCountAt_eq (induceInduceIso T
      (mem_branchSet_induce_branchSet_iff hT hyz.symm hxy.symm hxz.symm))
      ⟨⟨x, hx₂⟩, mem_branchSet_self hxy.symm⟩
  have hb_eq : subtreeCountAvoiding T₂ ⟨y, hy₂⟩ ⟨x, hx₂⟩ = b := by
    rw [IsTree.subtreeCountAvoiding_of_adj hT₂ (show T₂.Adj ⟨y, hy₂⟩ ⟨x, hx₂⟩ from hxy.symm),
      show b = subtreeCountAvoiding T₁ ⟨y, hy₁⟩ ⟨z, hz₁⟩ from rfl,
      IsTree.subtreeCountAvoiding_of_adj hT₁ (show T₁.Adj ⟨y, hy₁⟩ ⟨z, hz₁⟩ from hyz)]
    have h2 := Iso.subtreeCountAt_eq ((induceInduceIso T
      (mem_branchSet_induce_inter_iff hT hyz.symm hxy.symm hxz.symm)).trans
      (induceIsoOfEq T (Set.inter_comm (branchSet T z y) (branchSet T x y))))
      ⟨⟨y, hy₂⟩, mem_branchSet_self hxy⟩
    have h1 := Iso.subtreeCountAt_eq
      (induceInduceIso T (mem_branchSet_induce_inter_iff hT hxy hyz hxz))
      ⟨⟨y, hy₁⟩, mem_branchSet_self hyz.symm⟩
    exact h2.trans h1.symm
  have hyx_eq : subtreeCountAvoiding T y x = b * (c + 1) := by
    rw [IsTree.subtreeCountAvoiding_of_adj hT hxy.symm,
      subtreeCountAt_eq_containing_add_avoiding T₁ ⟨y, hy₁⟩ ⟨z, hz₁⟩,
      IsTree.subtreeCountContaining_of_adj hT₁ (show T₁.Adj ⟨y, hy₁⟩ ⟨z, hz₁⟩ from hyz), hc_eq]
    ring
  have hyz_eq : subtreeCountAvoiding T y z = b * (a + 1) := by
    rw [IsTree.subtreeCountAvoiding_of_adj hT hyz,
      subtreeCountAt_eq_containing_add_avoiding T₂ ⟨y, hy₂⟩ ⟨x, hx₂⟩,
      IsTree.subtreeCountContaining_of_adj hT₂ (show T₂.Adj ⟨y, hy₂⟩ ⟨x, hx₂⟩ from hxy.symm),
      ha_eq, hb_eq]
    ring
  have hx_eq : subtreeCountAt T x = a + a * (b * (c + 1)) := by
    rw [subtreeCountAt_eq_containing_add_avoiding T x y,
      IsTree.subtreeCountContaining_of_adj hT hxy, hyx_eq, add_comm]
  have hy_eq : subtreeCountAt T y = (a + 1) * (b * (c + 1)) := by
    rw [subtreeCountAt_eq_containing_add_avoiding T y x, subtreeCountContaining_comm,
      IsTree.subtreeCountContaining_of_adj hT hxy, hyx_eq]; ring
  have hz_eq : subtreeCountAt T z = c + c * (b * (a + 1)) := by
    rw [subtreeCountAt_eq_containing_add_avoiding T z y,
      IsTree.subtreeCountContaining_of_adj hT hyz.symm, hyz_eq, add_comm]
  rw [hx_eq, hy_eq, hz_eq]; nlinarith

/-- Along any path `p` of length at least `2` between two leaves `x` and `y` in a finite tree `T`,
there exists an interior vertex `p.getVert i` (`0 < i < p.length`) at which `f_T` attains a strict
unimodal peak: strictly increasing from `0` to `i` and strictly decreasing from `i + 1` to
`p.length` (with `f_T(p.getVert (i + 1)) ≤ f_T(p.getVert i)`). -/
theorem IsTree.exists_unimodal_index_of_isPath [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) (hlen : 2 ≤ p.length)
    (hx : T.IsLeaf x) (hy : T.IsLeaf y) :
    ∃ i : ℕ, 0 < i ∧ i < p.length ∧
      (∀ j, j < i → subtreeCountAt T (p.getVert j) < subtreeCountAt T (p.getVert (j + 1))) ∧
      subtreeCountAt T (p.getVert (i + 1)) ≤ subtreeCountAt T (p.getVert i) ∧
      (∀ j, i + 1 ≤ j → j < p.length →
        subtreeCountAt T (p.getVert (j + 1)) < subtreeCountAt T (p.getVert j)) := by
  classical
  let f : ℕ → ℕ := fun j ↦ subtreeCountAt T (p.getVert j)
  obtain ⟨m, hm_mem, hm_max⟩ :=
    (Finset.range (p.length + 1)).exists_max_image f ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hex : ∃ j, j ≤ p.length ∧ ∀ u ≤ p.length, f u ≤ f j :=
    ⟨m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem),
      fun u hu ↦ hm_max u (Finset.mem_range.mpr (by omega))⟩
  let i := Nat.find hex
  have hi_spec := Nat.find_spec hex
  have hi_le : i ≤ p.length := hi_spec.1
  have hi_max : ∀ u ≤ p.length, f u ≤ f i := hi_spec.2
  have hi_min : ∀ j < i, f j < f i := fun j hj ↦ by
    have hnot := Nat.find_min hex hj; push Not at hnot
    obtain ⟨u, hu, hfu⟩ := hnot (by omega); exact lt_of_lt_of_le hfu (hi_max u hu)
  have hcard : 3 ≤ Fintype.card V := by
    calc 3 ≤ p.support.toFinset.card := by
          rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]; omega
      _ ≤ Fintype.card V := Finset.card_le_univ _
  have h01 : f 0 < f 1 := by
    have hadj : T.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
    rw [Walk.getVert_zero] at hadj
    simpa [f, Walk.getVert_zero] using
      IsTree.subtreeCountAt_lt_of_isLeaf_of_three_le_card hT hx hadj hcard
  have hlast : f p.length < f (p.length - 1) := by
    have hadj : T.Adj y (p.getVert (p.length - 1)) := by
      have h := (p.adj_getVert_succ (i := p.length - 1) (by omega)).symm
      rwa [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at h
    simpa [f, Walk.getVert_length] using
      IsTree.subtreeCountAt_lt_of_isLeaf_of_three_le_card hT hy hadj hcard
  have hi_pos : 0 < i := by
    by_contra h0; have h1 := hi_max 1 (by omega); rw [show i = 0 by omega] at h1; omega
  have hi_lt : i < p.length := by
    by_contra hge; have h1 := hi_max (p.length - 1) (by omega)
    rw [show i = p.length by omega] at h1; omega
  have hconc : ∀ k, k + 2 ≤ p.length → f k + f (k + 2) < 2 * f (k + 1) := fun k hk ↦
    IsTree.two_mul_subtreeCountAt_gt_add hT
      (p.adj_getVert_succ (by omega)) (p.adj_getVert_succ (by omega))
      (fun heq ↦ by
        have h := hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; omega)
          (by simp [Set.mem_ofPred_eq]; omega) heq; omega)
  have hright : ∀ d, i + 1 + d < p.length → f (i + 1 + d + 1) < f (i + 1 + d) := fun d ↦ by
    induction d with
    | zero =>
      intro hd; have h1 := hconc i (by omega); have h2 := hi_max (i + 1) (by omega)
      simpa only [Nat.add_zero] using show f (i + 2) < f (i + 1) by omega
    | succ d ih =>
      intro hd; have hprev := ih (by omega); have h1 := hconc (i + 1 + d) (by omega)
      rw [show i + 1 + (d + 1) + 1 = i + 1 + d + 2 by omega,
        show i + 1 + (d + 1) = i + 1 + d + 1 by omega]; omega
  have hleft_step : ∀ d, d ≤ i - 1 → f (i - 1 - d) < f (i - d) := fun d ↦ by
    induction d with
    | zero => intro _; simpa using hi_min (i - 1) (by omega)
    | succ d ih =>
      intro hd; have hnext := ih (by omega); have h1 := hconc (i - 1 - (d + 1)) (by omega)
      rw [show i - 1 - (d + 1) + 2 = i - d by omega,
        show i - 1 - (d + 1) + 1 = i - 1 - d by omega] at h1
      rw [show i - (d + 1) = i - 1 - d by omega]; omega
  refine ⟨i, hi_pos, hi_lt, ?_, hi_max (i + 1) (by omega), ?_⟩
  · intro j hj; have h := hleft_step (i - 1 - j) (by omega)
    rwa [show i - 1 - (i - 1 - j) = j by omega, show i - (i - 1 - j) = j + 1 by omega] at h
  · intro j hji hjlen; have h := hright (j - (i + 1)) (by omega)
    rwa [show i + 1 + (j - (i + 1)) = j by omega] at h

end PathBranches
end Papers.arxiv_1204_6152
