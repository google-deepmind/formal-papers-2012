module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuchao Li, Shujing Wang, "Further analysis on the total number of subtrees of trees",
arXiv:1204.6152 (v1), https://arxiv.org/abs/1204.6152. Original paper copyright (c) 2012 the
author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1204_6152.PathBranching
public import Papers.arxiv_1204_6152.PathMinimality

/-!
# Extremal Subtree Maximization for Trees of Prescribed Diameter

Formalizes Section 4 (`Theorem 1.2`) of Li and Wang, *Further analysis on the total number of
subtrees of trees* (`arXiv:1204.6152v1`):

- Exact subtree count of the path-with-star tree `\hat{T}_{n, k}^d` (`pathStarTree d r k`):
  `subtreeCount_pathStarTree` and `subtreeCount_pathStarTree_mid`.
- Extremal maximization and uniqueness among `n`-vertex trees of diameter `d` (`1 ≤ d ≤ n - 1`):
  `IsTree.subtreeCount_le_pathStarTree_mid` and `IsTree.subtreeCount_eq_pathStarTree_mid_iff`,
  showing that `\hat{T}_{n, i}^d` (`i = ⌊d / 2⌋` or `i = ⌈d / 2⌉`, 0-indexed) uniquely maximizes
  the total number of subtrees among all `n`-vertex trees of diameter `d`.

## Main declarations

- `subtreeCount_pathStarTree`, `subtreeCount_pathStarTree_mid`
- `IsTree.subtreeCount_le_pathStarTree_mid`, `IsTree.subtreeCount_eq_pathStarTree_mid_iff`

## Source correspondence

Corresponds to Theorem 1.2 and Section 4 of `MS.tex`
(`arXiv:1204.6152v1`).

## Formalization notes

In `MS.tex` (Theorem 1.2, line 186), the closed-form subtree count of
`\hat{T}_{n, i}^d` prints a product
`\binom{\lfloor d/2 \rfloor + 1}{2}\binom{\lceil d/2 \rceil + 1}{2}`
instead of the sum `\binom{\lfloor d/2 \rfloor + 1}{2} + \binom{\lceil d/2 \rceil + 1}{2}`. Here
`subtreeCount_pathStarTree` and `subtreeCount_pathStarTree_mid` establish the exact sum formula
(see `README.md` (`## Formalization Notes`) and `Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 1. Exact Subtree Count of `\hat{T}_{n, k}^d` (`pathStarTree d r k`) -/

section PathStarCount

private def pathStarTreeIsoWedge (d r : ℕ) (k : Fin (d + 1)) :
    pathStarTree d r k ≃g
      wedgeGraph (pathGraph (d + 1)) (starGraph (none : Option (Fin r))) k none where
  toFun | Sum.inl i => Sum.inl i | Sum.inr t => Sum.inr ⟨some t, Option.some_ne_none _⟩
  invFun
    | Sum.inl i => Sum.inl i
    | Sum.inr ⟨none, h⟩ => absurd rfl h
    | Sum.inr ⟨some t, _⟩ => Sum.inr t
  left_inv | Sum.inl _ | Sum.inr _ => rfl
  right_inv | Sum.inl _ | Sum.inr ⟨some _, _⟩ => rfl | Sum.inr ⟨none, h⟩ => absurd rfl h
  map_rel_iff' {a b} := by
    rcases a with i | t <;> rcases b with j | s
    · change (pathGraph (d + 1)).Adj i j ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
      exact pathGraph_adj
    · change i = k ∧ (starGraph none).Adj none (some s) ↔ i = k; simp
    · change j = k ∧ (starGraph none).Adj none (some t) ↔ j = k; simp
    · change (starGraph none).Adj (some t) (some s) ↔ False; simp

private lemma two_mul_choose_two_eq (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  cases m with
  | zero => simp
  | succ n =>
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    refine Nat.mul_div_cancel' ?_
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma choose_two_path_split {d k : ℕ} (hk : k ≤ d) :
    (d + 2).choose 2 =
      (k + 1) * (d + 1 - k) + (k + 1).choose 2 + (d + 1 - k).choose 2 := by
  have h1 := two_mul_choose_two_eq (d + 2)
  have h2 := two_mul_choose_two_eq (k + 1)
  have h3 := two_mul_choose_two_eq (d + 1 - k)
  rw [show d + 2 - 1 = d + 1 by omega] at h1
  rw [Nat.add_sub_cancel] at h2
  rw [show d + 1 - k - 1 = d - k by omega] at h3
  zify [hk, show k ≤ d + 1 by omega] at h1 h2 h3 ⊢; linarith

/-- Exact subtree count of `\hat{T}_{n, k}^d` (`pathStarTree d r k` with `r = n - d - 1`). -/
theorem subtreeCount_pathStarTree (d r : ℕ) (k : Fin (d + 1)) :
    subtreeCount (pathStarTree d r k) =
      2 ^ r * (k.val + 1) * (d + 1 - k.val) +
        (k.val + 1).choose 2 + (d + 1 - k.val).choose 2 + r := by
  rw [Iso.subtreeCount_eq (pathStarTreeIsoWedge d r k)]
  have hW := subtreeCount_wedgeGraph (pathGraph (d + 1))
    (starGraph (none : Option (Fin r))) k none
  have hP_at := subtreeCountAt_pathGraph (d + 1) k
  have hP_tot := subtreeCount_pathGraph (d + 1)
  have hS_at : subtreeCountAt (starGraph (none : Option (Fin r))) none = 2 ^ r := by
    rw [subtreeCountAt_starGraph_center]; simp
  have hS_tot : subtreeCount (starGraph (none : Option (Fin r))) = 2 ^ r + r := by
    rw [subtreeCount_starGraph]; simp
  have hsplit := choose_two_path_split (Nat.lt_succ_iff.mp k.isLt)
  rw [hP_at, hP_tot, hS_at, hS_tot, hsplit] at hW
  zify at hW ⊢; linarith

/-- Balanced middle evaluation of `subtreeCount (pathStarTree d (n - d - 1) i)` for
`i = ⌊d / 2⌋` or `i = ⌈d / 2⌉` (0-indexed). -/
theorem subtreeCount_pathStarTree_mid {n d : ℕ} (_hd : d ≤ n - 1) {i : Fin (d + 1)}
    (hi : i.val = d / 2 ∨ i.val = (d + 1) / 2) :
    subtreeCount (pathStarTree d (n - d - 1) i) =
      2 ^ (n - d - 1) * (d / 2 + 1) * ((d + 1) / 2 + 1) +
        (d / 2 + 1).choose 2 + ((d + 1) / 2 + 1).choose 2 + (n - d - 1) := by
  rw [subtreeCount_pathStarTree]
  rcases hi with h | h
  · rw [show i.val + 1 = d / 2 + 1 by omega, show d + 1 - i.val = (d + 1) / 2 + 1 by omega]
  · rw [show i.val + 1 = (d + 1) / 2 + 1 by omega, show d + 1 - i.val = d / 2 + 1 by omega]; ring

end PathStarCount

/-! ### 2. Structural Helpers for Diameter-`d` Trees -/

section DiameterHelpers

variable {V : Type*}

private lemma IsTree.dist_getVert_eq_sub {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    T.dist (p.getVert i) (p.getVert j) = j - i := by
  have hdist := hT.dist_eq_length_of_isPath ((hp.take j).drop i)
  rw [Walk.drop_length, Walk.take_length, Nat.min_eq_left hj,
    Walk.take_getVert, Nat.min_eq_right hij] at hdist
  exact hdist

private lemma IsTree.dist_getVert_le {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) :
    T.dist (p.getVert i) (p.getVert j) ≤ p.length := by
  rcases le_total i j with hij | hji
  · rw [IsTree.dist_getVert_eq_sub hT hp hij hj]; omega
  · rw [dist_comm, IsTree.dist_getVert_eq_sub hT hp hji hi]; omega

private lemma IsTree.notMem_support_of_adj_end {T : SimpleGraph V} (hT : T.IsTree)
    {u₀ w z : V} {q : T.Walk u₀ w} (hq : q.IsPath) (hwz : T.Adj w z)
    (hne : z ≠ q.getVert (q.length - 1)) : z ∉ q.support := by
  intro hzm
  obtain ⟨k, hkeq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzm
  subst hkeq
  have hk_ne_len : k ≠ q.length := fun h ↦
    hwz.ne ((Walk.getVert_length q).symm.trans (congrArg q.getVert h.symm))
  let oneEdge : T.Walk (q.getVert k) w := Walk.cons hwz.symm Walk.nil
  have hone_path : oneEdge.IsPath := by rw [Walk.isPath_def]; simp [oneEdge, hwz.ne.symm]
  have heq := (hT.isAcyclic.subsingleton_path (q.getVert k) w).elim
    ⟨q.drop k, hq.drop k⟩ ⟨oneEdge, hone_path⟩
  have hlen := congrArg (fun x : T.Path (q.getVert k) w ↦ x.val.length) heq
  rw [Walk.drop_length] at hlen; dsimp [oneEdge] at hlen
  exact hne (congrArg q.getVert (by omega))

private lemma IsTree.diam_eq_of_caterpillar {T : SimpleGraph V} (hT : T.IsTree)
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : p.IsPath)
    (hcat : ∀ w : V, w ∉ p.support →
      ∃ idx : ℕ, 0 < idx ∧ idx < p.length ∧ T.Adj w (p.getVert idx)) :
    T.diam = p.length := by
  have hdist_uv : T.dist u₀ v₀ = p.length := hT.dist_eq_length_of_isPath hp
  have hdist_all : ∀ x y : V, T.dist x y ≤ p.length := by
    intro x y
    by_cases hx : x ∈ p.support <;> by_cases hy : y ∈ p.support
    · obtain ⟨i, hi_eq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      obtain ⟨j, hj_eq, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hy
      rw [← hi_eq, ← hj_eq]; exact IsTree.dist_getVert_le hT hp hi hj
    · obtain ⟨i, hi_eq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      obtain ⟨idx, h0, hlt, hadj⟩ := hcat y hy
      rw [← hi_eq]
      have htri := hT.connected.dist_triangle (u := p.getVert i) (v := p.getVert idx) (w := y)
      have hdy : T.dist (p.getVert idx) y = 1 := dist_eq_one_iff_adj.mpr hadj.symm
      rcases le_total i idx with h1 | h2
      · rw [IsTree.dist_getVert_eq_sub hT hp h1 (by omega), hdy] at htri; omega
      · rw [dist_comm (u := p.getVert i) (v := p.getVert idx),
          IsTree.dist_getVert_eq_sub hT hp h2 hi, hdy] at htri; omega
    · obtain ⟨idx, h0, hlt, hadj⟩ := hcat x hx
      obtain ⟨j, hj_eq, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hy
      rw [← hj_eq]
      have htri := hT.connected.dist_triangle (u := x) (v := p.getVert idx) (w := p.getVert j)
      have hdx : T.dist x (p.getVert idx) = 1 := dist_eq_one_iff_adj.mpr hadj
      rcases le_total idx j with h1 | h2
      · rw [hdx, IsTree.dist_getVert_eq_sub hT hp h1 hj] at htri; omega
      · rw [hdx, dist_comm (u := p.getVert idx) (v := p.getVert j),
          IsTree.dist_getVert_eq_sub hT hp h2 (by omega)] at htri; omega
    · obtain ⟨ix, hx0, hxlt, hadjx⟩ := hcat x hx
      obtain ⟨iy, hy0, hylt, hadjy⟩ := hcat y hy
      have htri1 := hT.connected.dist_triangle (u := x) (v := p.getVert ix) (w := y)
      have htri2 := hT.connected.dist_triangle (u := p.getVert ix) (v := p.getVert iy) (w := y)
      have hdx : T.dist x (p.getVert ix) = 1 := dist_eq_one_iff_adj.mpr hadjx
      have hdy : T.dist (p.getVert iy) y = 1 := dist_eq_one_iff_adj.mpr hadjy.symm
      rcases le_total ix iy with h1 | h2
      · rw [IsTree.dist_getVert_eq_sub hT hp h1 (by omega), hdy] at htri2; rw [hdx] at htri1; omega
      · rw [dist_comm (u := p.getVert ix) (v := p.getVert iy),
          IsTree.dist_getVert_eq_sub hT hp h2 (by omega), hdy] at htri2; rw [hdx] at htri1; omega
  have hediam : T.ediam = p.length := by
    refine le_antisymm (ediam_le_of_edist_le fun x y ↦ ?_) ?_
    · rw [← (hT.connected x y).coe_dist_eq_edist]; exact mod_cast hdist_all x y
    · have hle := edist_le_ediam (G := T) (u := u₀) (v := v₀)
      rw [← (hT.connected u₀ v₀).coe_dist_eq_edist, hdist_uv] at hle; exact hle
  simp [diam, hediam]

private lemma nonempty_iso_pathStarTree_one_zero [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 2) :
    Nonempty (T ≃g pathStarTree 1 0 ⟨0, by omega⟩) := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have huniv : ({u, v} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair huv, hcard])
  have hadj : T.Adj u v := by
    obtain ⟨p⟩ := hT.connected u v
    have hne : ¬p.Nil := Walk.not_nil_of_ne huv
    have hmem : p.snd ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h2 | h2
    · exact absurd h2 (p.adj_snd hne).ne.symm
    · exact h2 ▸ p.adj_snd hne
  let f : V ≃ PathStarVert 1 0 :=
    { toFun := fun x ↦ if x = u then Sum.inl 0 else Sum.inl 1
      invFun := fun | Sum.inl 0 => u | Sum.inl 1 => v | Sum.inr t => Fin.elim0 t
      left_inv := fun x ↦ by
        have hx : x ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [huv.symm]
      right_inv := fun
        | Sum.inl 0 => by simp
        | Sum.inl 1 => by simp [huv.symm]
        | Sum.inr t => Fin.elim0 t }
  refine ⟨{ toEquiv := f, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  have ha : a ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ _
  have hb : b ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp [f]
  · rw [pathStarTree_adj]; dsimp [f]; simp [huv.symm, hadj]
  · rw [pathStarTree_adj]; dsimp [f]; simp [huv.symm, hadj.symm]
  · simp [f]

private lemma card_eq_two_of_diam_eq_one [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hdiam : T.diam = 1) : Fintype.card V = 2 := by
  classical
  have hnt : Nontrivial V := nontrivial_of_diam_ne_zero (by rw [hdiam]; omega)
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  by_contra hne
  have h3 : 3 ≤ Fintype.card V := by omega
  obtain ⟨u, hdeg_u⟩ := hT.exists_vert_degree_one_of_nontrivial
  have hu : T.IsLeaf u := isLeaf_iff_degree_eq_one.mpr hdeg_u
  obtain ⟨v, huv⟩ := hu.nonempty_neighborSet
  have hv_nonleaf : T.IsNonLeaf v := by
    by_contra hv_leaf
    rw [isNonLeaf_iff_not_isLeaf hT.connected, not_not] at hv_leaf
    have huniv : ({u, v} : Finset V) = Finset.univ := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
      obtain ⟨p, hp⟩ := hT.connected.exists_isPath u x
      cases p with
      | nil => left; rfl
      | @cons _ w _ huw q =>
        have hwv : w = v := hu.eq_of_adj huw huv; subst hwv
        cases q with
        | nil => right; rfl
        | @cons _ z _ hwz q' =>
          have hzu : z ≠ u := fun h ↦
            ((Walk.cons_isPath_iff huw _).mp hp).2 (h ▸ by simp)
          exact absurd (hv_leaf.eq_of_adj hwz huw.symm) hzu
    have hc : Fintype.card V ≤ 2 := by rw [← Finset.card_univ, ← huniv]; exact Finset.card_le_two
    omega
  obtain ⟨w, hvw, z, hvz, hwz⟩ := isNonLeaf_iff.mp hv_nonleaf
  have hvz' : T.Adj v z := hvz
  have hvw' : T.Adj v w := hvw
  let p : T.Walk w z := Walk.cons hvw'.symm (Walk.cons hvz' Walk.nil)
  have hp1 : (Walk.cons hvz' Walk.nil : T.Walk v z).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [hvz'.ne])
  have hp : p.IsPath := Walk.IsPath.cons hp1 (by simp [hvw'.ne.symm, hwz])
  have hdist : T.dist w z = 2 := hT.dist_eq_length_of_isPath hp
  have hle : T.dist w z ≤ T.diam := dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected)
  omega

/-- Transporting a walk avoiding `S` into `rerouteEdges T u v S` (`u ≠ v`, `v ∉ S`). -/
private def walkRerouteSet {T : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {S : Finset V} (hvS : v ∉ S) :
    ∀ {a b : V} (q : T.Walk a b), (∀ z ∈ q.support, z ∉ S) → (rerouteEdges T u v S).Walk a b
  | _, _, .nil, _ => .nil
  | c, _, .cons hcd r, hnot =>
    have hc : c ∉ S := hnot c (Walk.start_mem_support _)
    have hd : _ ∉ S := hnot _ (by
      rw [Walk.support_cons, List.mem_cons]; right; exact Walk.start_mem_support r)
    have hr : ∀ z ∈ r.support, z ∉ S := fun z hz ↦
      hnot z (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hz)
    .cons (by
      rw [rerouteEdges_def]
      refine Or.inl ⟨huv, hvS, Or.inl ⟨hcd, ?_, ?_⟩⟩
      · rintro ⟨_, h1⟩; exact hd h1
      · rintro ⟨_, h1⟩; exact hc h1)
      (walkRerouteSet huv hvS r hr)

private lemma length_walkRerouteSet {T : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {S : Finset V} (hvS : v ∉ S) {a b : V} (q : T.Walk a b) (hnot : ∀ z ∈ q.support, z ∉ S) :
    (walkRerouteSet huv hvS q hnot).length = q.length := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [walkRerouteSet, ih]

private lemma support_walkRerouteSet {T : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {S : Finset V} (hvS : v ∉ S) {a b : V} (q : T.Walk a b) (hnot : ∀ z ∈ q.support, z ∉ S) :
    (walkRerouteSet huv hvS q hnot).support = q.support := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [walkRerouteSet, ih]

private lemma getVert_walkRerouteSet {T : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {S : Finset V} (hvS : v ∉ S) {a b : V} (q : T.Walk a b) (hnot : ∀ z ∈ q.support, z ∉ S)
    (j : ℕ) : (walkRerouteSet huv hvS q hnot).getVert j = q.getVert j := by
  induction q generalizing j with
  | nil => cases j <;> rfl
  | cons _ _ ih => cases j with
    | zero => rfl
    | succ j => simp [walkRerouteSet, ih]

private lemma IsTree.notMem_support_of_mem_path_notMem {T : SimpleGraph V} (hT : T.IsTree)
    {u₀ v₀ w z : V} {p : T.Walk u₀ v₀} (hp : p.IsPath) {q : T.Walk u₀ z} (hq : q.IsPath)
    (hw_q : w ∈ q.support) (hw_p : w ∉ p.support) : z ∉ p.support := by
  intro hzp
  obtain ⟨iz, hiz_eq, hiz⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
  subst hiz_eq
  have hq_eq : q = p.take iz := congrArg Subtype.val
    ((hT.isAcyclic.subsingleton_path u₀ _).elim ⟨q, hq⟩ ⟨p.take iz, hp.take iz⟩)
  rw [hq_eq, Walk.support_take] at hw_q
  exact hw_p (List.mem_of_mem_take hw_q)

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.diam = H.diam := by
  have hed : G.ediam = H.ediam := by
    simp only [ediam_eq_iSup_iSup_edist]
    refine le_antisymm (iSup₂_le fun u v ↦ ?_) (iSup₂_le fun x y ↦ ?_)
    · rw [← e.edist_eq u v]; exact le_iSup₂ (f := H.edist) (e u) (e v)
    · rw [← e.symm.edist_eq x y]; exact le_iSup₂ (f := G.edist) (e.symm x) (e.symm y)
  simp [diam, hed]

/-- Leaf-rerouting step when some vertex outside a diametral path `p` is not a leaf:
picking a vertex `x ∉ p.support` at maximum distance from `p.support` (which has distance `≥ 2`
to `p.support`), rerouting `x` from its parent `u` to its grandparent `par` yields a tree on `V`
with the same diameter `d` and strictly more subtrees. -/
private lemma exists_tree_gt_of_exists_nonleaf_off_path [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : p.IsPath)
    (hdiam : T.diam = p.length) (hd : 2 ≤ p.length)
    (hex_nl : ∃ w : V, w ∉ p.support ∧ ¬ T.IsLeaf w) :
    ∃ T' : SimpleGraph V, T'.IsTree ∧ T'.diam = p.length ∧ subtreeCount T < subtreeCount T' := by
  classical
  have : Nonempty V := ⟨u₀⟩
  have : Nontrivial V := ⟨⟨u₀, v₀, fun h ↦ by
    subst h; have := hT.dist_eq_length_of_isPath hp; simp at this; omega⟩⟩
  have hediam_ne : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  let pathToU (z : V) : T.Walk u₀ z := (hT.existsUnique_path u₀ z).choose
  have hpathToU_spec (z : V) : (pathToU z).IsPath := (hT.existsUnique_path u₀ z).choose_spec.1
  have hpath_uniq : ∀ {z : V} (q : T.Walk u₀ z), q.IsPath → pathToU z = q := fun q hq ↦
    congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path u₀ _).elim ⟨pathToU _, hpathToU_spec _⟩ ⟨q, hq⟩)
  let anchorIdx (z : V) : ℕ :=
    (Finset.range ((pathToU z).length + 1)).sup fun j ↦
      if (pathToU z).getVert j ∈ p.support then j else 0
  let offLen (z : V) : ℕ := (pathToU z).length - anchorIdx z
  have hanchor_le : ∀ z : V, anchorIdx z ≤ (pathToU z).length := fun z ↦
    Finset.sup_le fun j hj ↦ by have := Finset.mem_range.mp hj; split_ifs <;> omega
  have hanchor_in_p : ∀ z : V, (pathToU z).getVert (anchorIdx z) ∈ p.support := by
    intro z
    have h0_mem : 0 ∈ Finset.range ((pathToU z).length + 1) := Finset.mem_range.mpr (by omega)
    obtain ⟨j, hj_mem, hj_sup⟩ := Finset.exists_mem_eq_sup
      (Finset.range ((pathToU z).length + 1)) ⟨0, h0_mem⟩
      (fun j ↦ if (pathToU z).getVert j ∈ p.support then j else 0)
    by_cases hjp : (pathToU z).getVert j ∈ p.support
    · simp only [hjp, ↓reduceIte] at hj_sup
      change anchorIdx z = j at hj_sup; rwa [hj_sup]
    · simp only [hjp, ↓reduceIte] at hj_sup
      change anchorIdx z = 0 at hj_sup
      rw [hj_sup, Walk.getVert_zero]; exact Walk.start_mem_support p
  have hanchor_max : ∀ (z : V) {j : ℕ},
      j ≤ (pathToU z).length → (pathToU z).getVert j ∈ p.support → j ≤ anchorIdx z := by
    intro z j hj_le hjp
    have hle := Finset.le_sup (f := fun k ↦
      if (pathToU z).getVert k ∈ p.support then k else 0)
      (Finset.mem_range.mpr (by omega : j < (pathToU z).length + 1))
    simp only [hjp, ↓reduceIte] at hle; exact hle
  have hoffLen_pos : ∀ z : V, z ∉ p.support → 1 ≤ offLen z := by
    intro z hz
    have hle := hanchor_le z
    have hne : anchorIdx z ≠ (pathToU z).length := fun h ↦ by
      have hp_mem := hanchor_in_p z; rw [h, Walk.getVert_length] at hp_mem; exact hz hp_mem
    dsimp [offLen]; omega
  have hanc_extend : ∀ {w y : V} (hw_not : w ∉ p.support) (hwy : T.Adj w y)
      (hy_ne : y ≠ (pathToU w).getVert ((pathToU w).length - 1)),
      y ∉ p.support ∧ offLen y = offLen w + 1 := by
    intro w y hw_not hwy hy_ne
    let qy : T.Walk u₀ y := (pathToU w).concat hwy
    have hqy_path : qy.IsPath := (hpathToU_spec w).concat
      (IsTree.notMem_support_of_adj_end hT (hpathToU_spec w) hwy hy_ne) hwy
    have hqy_eq : pathToU y = qy := hpath_uniq qy hqy_path
    have hy_not_p : y ∉ p.support :=
      IsTree.notMem_support_of_mem_path_notMem hT hp hqy_path
        (by simp [qy, Walk.support_concat]) hw_not
    have hqy_len : (pathToU y).length = (pathToU w).length + 1 := by
      rw [hqy_eq]; dsimp [qy]; rw [Walk.length_concat]
    have hget_le : ∀ j ≤ (pathToU w).length, (pathToU y).getVert j = (pathToU w).getVert j := by
      intro j hj; rw [hqy_eq]; dsimp [qy]
      rw [Walk.concat_eq_append, Walk.getVert_append]
      split_ifs with hlt
      · rfl
      · have hjeq : j = (pathToU w).length := by omega
        subst hjeq; simp
    have hanc_eq : anchorIdx y = anchorIdx w := by
      apply le_antisymm
      · have hle_y := hanchor_le y
        have hne_end : anchorIdx y ≠ (pathToU w).length + 1 := fun h ↦ by
          have hm := hanchor_in_p y; rw [h, ← hqy_len, Walk.getVert_length] at hm; exact hy_not_p hm
        have hle_w : anchorIdx y ≤ (pathToU w).length := by omega
        exact hanchor_max w hle_w (by rw [← hget_le _ hle_w]; exact hanchor_in_p y)
      · have hle_w := hanchor_le w
        exact hanchor_max y (by omega) (by rw [hget_le _ hle_w]; exact hanchor_in_p w)
    have hpos_w := hoffLen_pos w hw_not
    refine ⟨hy_not_p, ?_⟩
    dsimp [offLen] at hpos_w ⊢; omega
  let S_off : Finset V := Finset.univ.filter (fun z : V ↦ z ∉ p.support)
  have hS_ne : S_off.Nonempty := by
    obtain ⟨w, hw, _⟩ := hex_nl; exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  obtain ⟨x, hx_mem, hx_max⟩ := S_off.exists_max_image offLen hS_ne
  have hx_not : x ∉ p.support := (Finset.mem_filter.mp hx_mem).2
  have hoff_ge_two : 2 ≤ offLen x := by
    obtain ⟨w, hw_not, hw_nl⟩ := hex_nl
    have hpos_w := hoffLen_pos w hw_not
    have hlen_w : 1 ≤ (pathToU w).length := by dsimp [offLen] at hpos_w; omega
    have hadj_pw : T.Adj ((pathToU w).getVert ((pathToU w).length - 1)) w := by
      have h := (pathToU w).adj_getVert_succ (i := (pathToU w).length - 1) (by omega)
      rwa [show (pathToU w).length - 1 + 1 = (pathToU w).length by omega,
        Walk.getVert_length] at h
    rw [← isNonLeaf_iff_not_isLeaf hT.connected] at hw_nl
    obtain ⟨a, hwa, b, hwb, hab⟩ := hw_nl
    have hex_y : ∃ y, T.Adj w y ∧ y ≠ (pathToU w).getVert ((pathToU w).length - 1) := by
      by_cases ha : a = (pathToU w).getVert ((pathToU w).length - 1)
      · exact ⟨b, hwb, fun hb ↦ hab (ha.trans hb.symm)⟩
      · exact ⟨a, hwa, ha⟩
    obtain ⟨y, hwy, hy_ne⟩ := hex_y
    obtain ⟨hy_not_p, hoff_y⟩ := hanc_extend hw_not hwy hy_ne
    have hxy := hx_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_not_p⟩)
    omega
  have hlen_x : 2 ≤ (pathToU x).length := by dsimp [offLen] at hoff_ge_two; omega
  let u := (pathToU x).getVert ((pathToU x).length - 1)
  let par := (pathToU x).getVert ((pathToU x).length - 2)
  have hadj_ux : T.Adj u x := by
    have h := (pathToU x).adj_getVert_succ (i := (pathToU x).length - 1) (by omega)
    rwa [show (pathToU x).length - 1 + 1 = (pathToU x).length by omega,
      Walk.getVert_length] at h
  have hadj_pu : T.Adj par u := by
    have h := (pathToU x).adj_getVert_succ (i := (pathToU x).length - 2) (by omega)
    rwa [show (pathToU x).length - 2 + 1 = (pathToU x).length - 1 by omega] at h
  have hpar_ne_x : par ≠ x := fun h ↦ by
    have := (hpathToU_spec x).getVert_injOn (by simp) (by simp)
      (h.trans (Walk.getVert_length (pathToU x)).symm)
    omega
  have hu_ne_par : u ≠ par := hadj_pu.ne.symm
  let j₀ := anchorIdx x
  have hj₀_le : j₀ ≤ (pathToU x).length := hanchor_le x
  have hj₀_in_p : (pathToU x).getVert j₀ ∈ p.support := hanchor_in_p x
  have hu_not_p : u ∉ p.support := fun hup ↦ by
    have hle := hanchor_max x (by omega : (pathToU x).length - 1 ≤ (pathToU x).length) hup
    dsimp [offLen] at hoff_ge_two; omega
  have hstep_off : ∀ {y : V} (hadj_uy : T.Adj u y) (hy_ne_par : y ≠ par),
      y ∉ p.support ∧ offLen y = offLen x ∧
        (pathToU y).getVert ((pathToU y).length - 1) = u := by
    intro y hadj_uy hy_ne_par
    let q_take := (pathToU x).take ((pathToU x).length - 1)
    have hq_take_path : q_take.IsPath := (hpathToU_spec x).take _
    have hq_take_len : q_take.length = (pathToU x).length - 1 := by
      dsimp [q_take]; rw [Walk.take_length]; omega
    have hy_not_take : y ∉ q_take.support := by
      refine IsTree.notMem_support_of_adj_end hT hq_take_path hadj_uy ?_
      rw [hq_take_len]; dsimp [q_take]; rw [Walk.take_getVert, Nat.min_eq_right (by omega)]
      exact hy_ne_par
    let qy : T.Walk u₀ y := q_take.concat hadj_uy
    have hqy_path : qy.IsPath := hq_take_path.concat hy_not_take hadj_uy
    have hqy_eq : pathToU y = qy := hpath_uniq qy hqy_path
    have hu_in_qy : u ∈ qy.support := by
      have hu1 : u ∈ q_take.support := Walk.end_mem_support q_take
      simp [qy, Walk.support_concat, hu1]
    have hy_not_p : y ∉ p.support :=
      IsTree.notMem_support_of_mem_path_notMem hT hp hqy_path hu_in_qy hu_not_p
    have hqy_len : (pathToU y).length = (pathToU x).length := by
      rw [hqy_eq]; dsimp [qy]; rw [Walk.length_concat, hq_take_len]; omega
    have hget_lt : ∀ j ≤ (pathToU x).length - 1,
        (pathToU y).getVert j = (pathToU x).getVert j := by
      intro j hj
      rw [hqy_eq]; dsimp [qy]; rw [Walk.concat_eq_append, Walk.getVert_append]
      split_ifs with hlt_t
      · dsimp [q_take]; rw [Walk.take_getVert, Nat.min_eq_right (by omega)]
      · rw [hq_take_len] at hlt_t
        have hjeq : j = (pathToU x).length - 1 := by omega
        subst hjeq
        have hsub : (pathToU x).length - 1 - q_take.length = 0 := by omega
        rw [hsub]; rfl
    have hanc_y : anchorIdx y = anchorIdx x := by
      apply le_antisymm
      · have hle_y := hanchor_le y
        have hne_end : anchorIdx y ≠ (pathToU x).length := fun h ↦ by
          have hm := hanchor_in_p y; rw [h, ← hqy_len, Walk.getVert_length] at hm; exact hy_not_p hm
        have hle_u : anchorIdx y ≤ (pathToU x).length - 1 := by omega
        exact hanchor_max x (by omega) (by rw [← hget_lt _ hle_u]; exact hanchor_in_p y)
      · have hle_u : anchorIdx x ≤ (pathToU x).length - 1 := by
          dsimp [offLen] at hoff_ge_two; omega
        exact hanchor_max y (by omega) (by rw [hget_lt _ hle_u]; exact hanchor_in_p x)
    have hy_prev : (pathToU y).getVert ((pathToU y).length - 1) = u := by
      rw [hqy_len]; exact hget_lt _ le_rfl
    refine ⟨hy_not_p, ?_, hy_prev⟩
    dsimp [offLen]; omega
  let S_u : Finset V := Finset.univ.filter fun w : V ↦ T.Adj u w ∧ w ≠ par
  have hx_in_Su : x ∈ S_u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hadj_ux, hpar_ne_x.symm⟩
  have hSu_ne : S_u.Nonempty := ⟨x, hx_in_Su⟩
  have hSu_prop : ∀ {w : V}, w ∈ S_u →
      T.Adj u w ∧ w ≠ par ∧ w ∉ p.support ∧ T.IsLeaf w ∧
        branchSet T u w = {w} ∧ par ∉ branchSet T u w := by
    intro w hwS
    obtain ⟨hw_adj, hw_ne_par⟩ := (Finset.mem_filter.mp hwS).2
    obtain ⟨hw_not_p, hoff_w, hw_prev⟩ := hstep_off hw_adj hw_ne_par
    have hw_leaf : T.IsLeaf w := by
      refine ⟨u, hw_adj.symm, fun z hwz ↦ ?_⟩
      by_contra hzu
      obtain ⟨hz_not_p, hoff_z⟩ := hanc_extend hw_not_p hwz (hw_prev.symm ▸ hzu)
      have hxz_max := hx_max z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_not_p⟩)
      omega
    have hbr_w : branchSet T u w = {w} := by
      ext z; simp only [mem_branchSet_iff, Set.mem_singleton_iff]
      refine ⟨?_, by rintro rfl; exact ⟨hw_adj.ne.symm, hw_adj.ne.symm, Reachable.refl _⟩⟩
      rintro ⟨_, _, ⟨r⟩⟩; cases r with
      | nil => rfl
      | @cons _ b _ hab _ => exact absurd (hw_leaf.eq_of_adj hab hw_adj.symm) b.2
    refine ⟨hw_adj, hw_ne_par, hw_not_p, hw_leaf, hbr_w, ?_⟩
    simp [hbr_w, hw_ne_par.symm]
  have hpar_not_Su : par ∉ S_u := fun h ↦ (hSu_prop h).2.1 rfl
  let T' := rerouteEdges T u par S_u
  have hT' : T'.IsTree := isTree_rerouteEdges hT hu_ne_par
    (fun w hw ↦ (hSu_prop hw).1) (fun w hw ↦ (hSu_prop hw).2.2.2.2.2)
  have hcore_eq : rerouteCore T u S_u = ((S_u : Set V)ᶜ : Set V) := by
    ext z
    simp only [rerouteCore_def, rerouteBranchSet_def, Set.mem_compl_iff, Set.mem_iUnion,
      exists_prop, Finset.mem_coe]
    refine ⟨fun hz hzS ↦ hz ⟨z, hzS, (hSu_prop hzS).2.2.2.2.1 ▸ Set.mem_singleton z⟩, ?_⟩
    rintro hz ⟨w, hwS, hzw⟩
    rw [(hSu_prop hwS).2.2.2.2.1, Set.mem_singleton_iff] at hzw
    exact hz (hzw ▸ hwS)
  have hcard_core : 3 ≤ Fintype.card (rerouteCore T u S_u) := by
    have hp_card : 3 ≤ p.support.toFinset.card := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]; omega
    let f_emb : p.support.toFinset ↪ rerouteCore T u S_u :=
      ⟨fun z ↦ ⟨z.1, by
        rw [hcore_eq]; simp only [Set.mem_compl_iff, Finset.mem_coe]
        exact fun hzS ↦ (hSu_prop hzS).2.2.1 (List.mem_toFinset.mp z.2)⟩,
       fun a b h ↦ Subtype.ext (congrArg (Subtype.val : rerouteCore T u S_u → V) h)⟩
    have hle := Fintype.card_le_of_embedding f_emb
    rw [Fintype.card_coe] at hle
    exact hp_card.trans hle
  have hu_leaf_core :
      (T.induce (rerouteCore T u S_u)).IsLeaf ⟨u, mem_rerouteCore_self T u S_u⟩ := by
    refine ⟨⟨par, mem_rerouteCore_of_notMem fun _ hwS ↦ (hSu_prop hwS).2.2.2.2.2⟩,
      hadj_pu.symm, fun z hz ↦ ?_⟩
    apply Subtype.ext
    have hzu_adj : T.Adj u z.1 := hz
    by_contra hzpar
    have hz_in_Su : z.1 ∈ S_u := Finset.mem_filter.mpr ⟨Finset.mem_univ z.1, hzu_adj, hzpar⟩
    exact (Set.ext_iff.mp hcore_eq z.1).mp z.2 hz_in_Su
  have hadj_core : (T.induce (rerouteCore T u S_u)).Adj
      ⟨u, mem_rerouteCore_self T u S_u⟩
      ⟨par, mem_rerouteCore_of_notMem fun _ hwS ↦ (hSu_prop hwS).2.2.2.2.2⟩ := hadj_pu.symm
  have hlt_core := IsTree.subtreeCountAt_lt_of_isLeaf_of_three_le_card
    (isTree_induce_rerouteCore hT u S_u) hu_leaf_core hadj_core hcard_core
  have hlt := subtreeCount_lt_rerouteEdges hT hu_ne_par hSu_ne
    (fun w hw ↦ (hSu_prop hw).1) (fun w hw ↦ (hSu_prop hw).2.2.2.2.2) hlt_core
  have hdiam' : T'.diam = p.length := by
    have h_same_dist : ∀ a b : V, a ∉ S_u → b ∉ S_u → T'.dist a b = T.dist a b := by
      intro a b haS hbS
      let q := (hT.existsUnique_path a b).choose
      have hq_path : q.IsPath := (hT.existsUnique_path a b).choose_spec.1
      have hSu_not_q : ∀ z ∈ q.support, z ∉ S_u := by
        intro z hz hzS
        obtain ⟨k, hkeq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
        have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
          subst h0; rw [Walk.getVert_zero] at hkeq; exact haS (hkeq ▸ hzS)
        have hk_lt : k < q.length := by
          by_contra hge; have : k = q.length := by omega
          subst this; rw [Walk.getVert_length] at hkeq; exact hbS (hkeq ▸ hzS)
        have hadj1 : T.Adj (q.getVert (k - 1)) z := by
          have h := q.adj_getVert_succ (i := k - 1) (by omega)
          rwa [show k - 1 + 1 = k by omega, hkeq] at h
        have hadj2 : T.Adj z (q.getVert (k + 1)) := hkeq ▸ q.adj_getVert_succ (i := k) hk_lt
        have := hq_path.getVert_injOn (by simp; omega) (by simp; omega)
          ((hSu_prop hzS).2.2.2.1.eq_of_adj hadj1.symm hadj2)
        omega
      let q' := walkRerouteSet hu_ne_par hpar_not_Su q hSu_not_q
      have hq'_path : q'.IsPath := by
        rw [Walk.isPath_def, support_walkRerouteSet]; exact hq_path.support_nodup
      have h1 := hT'.dist_eq_length_of_isPath hq'_path
      have h2 := hT.dist_eq_length_of_isPath hq_path
      rw [length_walkRerouteSet] at h1; exact h1.trans h2.symm
    have hdist_uv' : T'.dist u₀ v₀ = p.length := by
      have hu₀ : u₀ ∉ S_u := fun h ↦ (hSu_prop h).2.2.1 (Walk.start_mem_support p)
      have hv₀ : v₀ ∉ S_u := fun h ↦ (hSu_prop h).2.2.1 (Walk.end_mem_support p)
      rw [h_same_dist u₀ v₀ hu₀ hv₀, hT.dist_eq_length_of_isPath hp]
    have hpar_w_adj : ∀ w ∈ S_u, T'.Adj w par := by
      intro w hwS
      rw [rerouteEdges_def]
      exact Or.inl ⟨hu_ne_par, hpar_not_Su, Or.inr (Or.inr ⟨rfl, hwS, (hSu_prop hwS).1⟩)⟩
    have hpar_bound : ∀ b : V, b ∉ S_u → 1 + T.dist par b ≤ p.length := by
      intro b hbS
      by_cases hbu : b = u
      · subst hbu; rw [dist_eq_one_iff_adj.mpr hadj_pu]; omega
      · by_cases hbr : b ∈ branchSet T par u
        · obtain ⟨_, _, hr⟩ := hbr
          let q_ub : T.Walk u b :=
            hr.some.toPath.val.map (Embedding.induce (G := T) ({par}ᶜ : Set V)).toHom
          have hq_ub_path : q_ub.IsPath :=
            hr.some.toPath.property.map (Embedding.induce (G := T) _).injective
          have hpar_not_qub : par ∉ q_ub.support := by
            intro hm
            have hm' : par ∈ (hr.some.toPath.val.map
                (Embedding.induce (G := T) ({par}ᶜ : Set V)).toHom).support := hm
            rw [Walk.support_map] at hm'; obtain ⟨z, -, hz⟩ := List.mem_map.mp hm'; exact z.2 hz
          have hqub_len : q_ub.length ≤ 1 := by
            by_contra hgt
            let y := q_ub.getVert 1
            let z := q_ub.getVert 2
            have hy_mem : y ∈ q_ub.support := Walk.getVert_mem_support q_ub 1
            have hadj_uy : T.Adj u y := by
              have h := q_ub.adj_getVert_succ (i := 0) (by omega); simpa [y] using h
            have hadj_yz : T.Adj y z := q_ub.adj_getVert_succ (i := 1) (by omega)
            have hy_ne_par : y ≠ par := fun h ↦ hpar_not_qub (h ▸ hy_mem)
            obtain ⟨hy_not_p, hoff_y, hy_prev⟩ := hstep_off hadj_uy hy_ne_par
            have hz_ne_prev : z ≠ (pathToU y).getVert ((pathToU y).length - 1) := by
              rw [hy_prev]
              intro hzu
              have := hq_ub_path.getVert_injOn (by simp; omega) (by simp)
                (hzu.trans (Walk.getVert_zero q_ub).symm)
              omega
            obtain ⟨hz_not_p, hoff_z⟩ := hanc_extend hy_not_p hadj_yz hz_ne_prev
            have hxz_max := hx_max z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_not_p⟩)
            omega
          have hub_dist : T.dist u b ≤ 1 := by
            rw [hT.dist_eq_length_of_isPath hq_ub_path]; exact hqub_len
          have h_three_le_len : 3 ≤ p.length := by
            obtain ⟨ip, hip_eq, hip⟩ := Walk.mem_support_iff_exists_getVert.mp hj₀_in_p
            have hj₀_ip : j₀ = ip := by
              have h1 := hT.dist_eq_length_of_isPath ((hpathToU_spec x).take j₀)
              have h2 := hT.dist_eq_length_of_isPath (hp.take ip)
              rw [Walk.take_length, Nat.min_eq_left hj₀_le, ← hip_eq] at h1
              rw [Walk.take_length, Nat.min_eq_left hip] at h2
              omega
            by_cases hip_end : ip = p.length
            · have hdist_ux := hT.dist_eq_length_of_isPath (hpathToU_spec x)
              have hle_diam := dist_le_diam (u := u₀) (v := x) hediam_ne
              dsimp [j₀, offLen] at hj₀_ip hoff_ge_two; omega
            · let tail_x := (pathToU x).drop j₀
              have htail_path : tail_x.IsPath := (hpathToU_spec x).drop j₀
              have htail_len : tail_x.length = offLen x := by
                dsimp [tail_x]; rw [Walk.drop_length]
              have h_no_hit : ∀ z ∈ tail_x.support, z ≠ p.getVert ip → z ∉ p.support := by
                intro z hz hzne hzp
                obtain ⟨kz, hkzeq, hkz_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
                dsimp [tail_x] at hkz_le hkzeq; rw [Walk.drop_length] at hkz_le
                rw [Walk.drop_getVert] at hkzeq
                have hkz_pos : 0 < kz := Nat.pos_of_ne_zero fun h0 ↦ by
                  subst h0; exact hzne (hkzeq.symm.trans hip_eq.symm)
                have hle := hanchor_max x (by omega : j₀ + kz ≤ (pathToU x).length)
                  (hkzeq ▸ hzp)
                dsimp [j₀] at hle; omega
              let q_right : T.Walk v₀ x := (p.drop ip).reverse.append (tail_x.copy hip_eq.symm rfl)
              have hq_right_path : q_right.IsPath := by
                rw [Walk.isPath_def, Walk.support_append]
                refine List.nodup_append.mpr ⟨(hp.drop ip).reverse.support_nodup, ?_, ?_⟩
                · rw [Walk.support_copy]; exact htail_path.support_nodup.tail
                · intro a ha c hc hac; subst hac
                  rw [Walk.support_copy] at hc; rw [Walk.support_reverse, List.mem_reverse] at ha
                  have ha_p : a ∈ p.support := by
                    obtain ⟨m, hmeq, _⟩ := Walk.mem_support_iff_exists_getVert.mp ha
                    rw [Walk.drop_getVert] at hmeq; exact hmeq ▸ Walk.getVert_mem_support p (ip + m)
                  have hc_mem : a ∈ tail_x.support := List.mem_of_mem_tail hc
                  have ha_ne_ip : a ≠ p.getVert ip := by
                    intro ha_eq
                    have hhead : tail_x.support = p.getVert ip :: tail_x.support.tail := by
                      cases hs : tail_x.support with
                      | nil => exact (Walk.support_ne_nil _ hs).elim
                      | cons d ds =>
                        have : d = p.getVert ip := by
                          have hh := Walk.head_support tail_x
                          simp only [hs, List.head_cons] at hh
                          exact hh.trans hip_eq.symm
                        subst this; rfl
                    have h_nd := htail_path.support_nodup
                    rw [hhead, List.nodup_cons] at h_nd
                    exact h_nd.1 (ha_eq ▸ hc)
                  exact h_no_hit a hc_mem ha_ne_ip ha_p
              have hdist_vx := hT.dist_eq_length_of_isPath hq_right_path
              have hle_diam := dist_le_diam (u := v₀) (v := x) hediam_ne
              rw [hdist_vx, Walk.length_append, Walk.length_reverse, Walk.drop_length,
                Walk.length_copy, htail_len] at hle_diam; omega
          have htri := hT.connected.dist_triangle (u := par) (v := u) (w := b)
          rw [dist_eq_one_iff_adj.mpr hadj_pu] at htri; omega
        · have hpart := IsTree.branchSet_edge_partition hT hadj_pu
          have hb_in : b ∈ branchSet T u par := (hpart.2 ▸ Set.mem_univ b).resolve_right hbr
          obtain ⟨_, _, hr⟩ := hb_in
          let q_pb : T.Walk par b :=
            hr.some.toPath.val.map (Embedding.induce (G := T) ({u}ᶜ : Set V)).toHom
          have hq_pb_path : q_pb.IsPath :=
            hr.some.toPath.property.map (Embedding.induce (G := T) _).injective
          have hu_not_qpb : u ∉ q_pb.support := by
            intro hm
            have hm' : u ∈ (hr.some.toPath.val.map
                (Embedding.induce (G := T) ({u}ᶜ : Set V)).toHom).support := hm
            rw [Walk.support_map] at hm'; obtain ⟨z, -, hz⟩ := List.mem_map.mp hm'; exact z.2 hz
          have hx_not_qpb : x ∉ q_pb.support := by
            intro hm
            obtain ⟨k, hkeq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hm
            have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
              subst h0; rw [Walk.getVert_zero] at hkeq; exact hpar_ne_x hkeq
            have hadj_x : T.Adj (q_pb.getVert (k - 1)) x := by
              have h := q_pb.adj_getVert_succ (i := k - 1) (by omega)
              rwa [show k - 1 + 1 = k by omega, hkeq] at h
            have heq_u := (hSu_prop hx_in_Su).2.2.2.1.eq_of_adj hadj_x.symm hadj_ux.symm
            exact hu_not_qpb (heq_u ▸ Walk.getVert_mem_support q_pb (k - 1))
          let q_xb : T.Walk x b := Walk.cons hadj_ux.symm (Walk.cons hadj_pu.symm q_pb)
          have hq_xb_path : q_xb.IsPath := by
            refine Walk.IsPath.cons (Walk.IsPath.cons hq_pb_path hu_not_qpb) ?_
            simp only [Walk.support_cons, List.mem_cons, not_or]
            exact ⟨hadj_ux.ne.symm, hx_not_qpb⟩
          have hdist_xb := hT.dist_eq_length_of_isPath hq_xb_path
          have hdist_pb := hT.dist_eq_length_of_isPath hq_pb_path
          have hle_diam := dist_le_diam (u := x) (v := b) hediam_ne
          dsimp [q_xb] at hdist_xb; omega
    have hdist_all' : ∀ a b : V, T'.dist a b ≤ p.length := by
      intro a b
      by_cases haS : a ∈ S_u <;> by_cases hbS : b ∈ S_u
      · have htri := hT'.connected.dist_triangle (u := a) (v := par) (w := b)
        rw [dist_eq_one_iff_adj.mpr (hpar_w_adj a haS),
          dist_eq_one_iff_adj.mpr (hpar_w_adj b hbS).symm] at htri; omega
      · have htri := hT'.connected.dist_triangle (u := a) (v := par) (w := b)
        rw [dist_eq_one_iff_adj.mpr (hpar_w_adj a haS), h_same_dist par b hpar_not_Su hbS] at htri
        have := hpar_bound b hbS; omega
      · rw [SimpleGraph.dist_comm]
        have htri := hT'.connected.dist_triangle (u := b) (v := par) (w := a)
        rw [dist_eq_one_iff_adj.mpr (hpar_w_adj b hbS), h_same_dist par a hpar_not_Su haS] at htri
        have := hpar_bound a haS; omega
      · rw [h_same_dist a b haS hbS]
        have hle := dist_le_diam (u := a) (v := b) hediam_ne; omega
    have hediam' : T'.ediam = p.length := by
      refine le_antisymm (ediam_le_of_edist_le fun a b ↦ ?_) ?_
      · rw [← (hT'.connected a b).coe_dist_eq_edist]; exact mod_cast hdist_all' a b
      · have hle := edist_le_ediam (G := T') (u := u₀) (v := v₀)
        rw [← (hT'.connected u₀ v₀).coe_dist_eq_edist, hdist_uv'] at hle; exact hle
    simp [diam, hediam']
  exact ⟨T', hT', hdiam', hlt⟩

private lemma exists_tree_gt_of_not_iso_pathStarTree_mid [Fintype V] {T : SimpleGraph V}
    {n d : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n) (hdiam : T.diam = d)
    (hd : 1 ≤ d) (hdn : d ≤ n - 1)
    (hnot : ¬ (Nonempty (T ≃g pathStarTree d (n - d - 1) ⟨d / 2, by omega⟩) ∨
      Nonempty (T ≃g pathStarTree d (n - d - 1) ⟨(d + 1) / 2, by omega⟩))) :
    ∃ T' : SimpleGraph V, T'.IsTree ∧ T'.diam = d ∧ subtreeCount T < subtreeCount T' := by
  classical
  by_cases hd1 : d = 1
  · subst hd1
    have hc2 := card_eq_two_of_diam_eq_one hT hdiam
    exfalso; apply hnot; left
    rw [show n - 1 - 1 = 0 by omega]
    exact nonempty_iso_pathStarTree_one_zero hT hc2
  · have hd2 : 2 ≤ d := by omega
    have : Nonempty V := hT.connected.nonempty
    have hediam_ne : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
    obtain ⟨u₀, v₀, hdist_uv⟩ := SimpleGraph.exists_dist_eq_diam (G := T)
    rw [hdiam] at hdist_uv
    obtain ⟨p, hp_len⟩ := hT.connected.exists_walk_length_eq_dist u₀ v₀
    rw [hdist_uv] at hp_len
    have hp : p.IsPath := p.isPath_of_length_eq_dist (hp_len.trans hdist_uv.symm)
    by_cases hex_nl : ∃ w : V, w ∉ p.support ∧ ¬ T.IsLeaf w
    · obtain ⟨T', hT', hdiam', hlt⟩ :=
        exists_tree_gt_of_exists_nonleaf_off_path hT hp (hdiam.trans hp_len.symm)
          (by omega) hex_nl
      exact ⟨T', hT', hdiam'.trans hp_len, hlt⟩
    · push Not at hex_nl
      have h_cat : ∀ w : V, w ∉ p.support →
          ∃ idx : Fin (d + 1), 0 < idx.val ∧ idx.val < d ∧ T.Adj w (p.getVert idx.val) := by
        intro w hw
        have hw_leaf : T.IsLeaf w := hex_nl w hw
        obtain ⟨y, hwy⟩ := hw_leaf.nonempty_neighborSet
        have hy_in_p : y ∈ p.support := by
          by_contra hy_not
          have hy_leaf : T.IsLeaf y := hex_nl y hy_not
          obtain ⟨q, hq_path⟩ := hT.connected.exists_isPath w u₀
          cases q with
          | nil => exact hw (Walk.start_mem_support p)
          | @cons _ b _ hwa q' =>
            have hba : b = y := hw_leaf.eq_of_adj hwa hwy
            subst hba
            cases q' with
            | nil => exact hy_not (Walk.start_mem_support p)
            | @cons _ c _ hac q'' =>
              have hcw : c = w := hy_leaf.eq_of_adj hac hwa.symm
              subst hcw
              have hnd := hq_path.support_nodup
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              exact hnd.1 (Or.inr (Walk.start_mem_support _))
        obtain ⟨k, hkeq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy_in_p
        subst hkeq; rw [hp_len] at hk_le
        have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
          subst h0
          have hwy0 : T.Adj w u₀ := by rwa [Walk.getVert_zero] at hwy
          have hdist_wv := hT.dist_eq_length_of_isPath
            (Walk.IsPath.cons hp hw : (Walk.cons hwy0 p).IsPath)
          have hle := dist_le_diam (u := w) (v := v₀) hediam_ne
          rw [Walk.length_cons] at hdist_wv; omega
        have hkd : k < d := by
          by_contra hge; have hkeq : k = d := by omega
          have hwy' : T.Adj v₀ w := by
            have h := hwy.symm; rw [hkeq, ← hp_len, Walk.getVert_length] at h; exact h
          have hdist_uw := hT.dist_eq_length_of_isPath (hp.concat hw hwy')
          have hle := dist_le_diam (u := u₀) (v := w) hediam_ne
          rw [Walk.length_concat] at hdist_uw; omega
        exact ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, hk0, hkd, hwy⟩
      let idxOf (w : V) (hw : w ∉ p.support) : Fin (d + 1) := (h_cat w hw).choose
      have hidx_spec (w : V) (hw : w ∉ p.support) :
          0 < (idxOf w hw).val ∧ (idxOf w hw).val < d ∧ T.Adj w (p.getVert (idxOf w hw).val) :=
        (h_cat w hw).choose_spec
      have hidx_uniq : ∀ (w : V) (hw : w ∉ p.support) (i : Fin (d + 1)),
          T.Adj w (p.getVert i.val) → i = idxOf w hw := by
        intro w hw i hadj
        have heq := (hex_nl w hw).eq_of_adj hadj (hidx_spec w hw).2.2
        apply Fin.ext
        exact hp.getVert_injOn (by simp [hp_len]; omega)
          (by simp [hp_len]; have := (idxOf w hw).isLt; omega) heq
      by_cases h_two_centers :
          ∃ (w₁ : V) (hw₁ : w₁ ∉ p.support) (w₂ : V) (hw₂ : w₂ ∉ p.support),
            idxOf w₁ hw₁ ≠ idxOf w₂ hw₂
      · obtain ⟨w₁, hw₁, w₂, hw₂, hne_idx⟩ := h_two_centers
        let k₁ := idxOf w₁ hw₁
        let k₂ := idxOf w₂ hw₂
        let u := p.getVert k₁.val
        let v := p.getVert k₂.val
        have huv : u ≠ v := fun h ↦ hne_idx (Fin.ext (hp.getVert_injOn
          (by simp [hp_len]; have := k₁.isLt; omega)
          (by simp [hp_len]; have := k₂.isLt; omega) h))
        let S₁ : Finset V := Finset.univ.filter fun w : V ↦
          ∃ hw : w ∉ p.support, idxOf w hw = k₁
        let S₂ : Finset V := Finset.univ.filter fun w : V ↦
          ∃ hw : w ∉ p.support, idxOf w hw = k₂
        have hS₁_ne : S₁.Nonempty := ⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hw₁, rfl⟩⟩
        have hS₂_ne : S₂.Nonempty := ⟨w₂, Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, hw₂, rfl⟩⟩
        have hS_prop : ∀ (ka kb : Fin (d + 1)) (S : Finset V),
            (∀ w ∈ S, ∃ hw : w ∉ p.support, idxOf w hw = ka) →
            ∀ w ∈ S, T.Adj (p.getVert ka.val) w ∧
              p.getVert kb.val ∉ branchSet T (p.getVert ka.val) w ∧ w ∉ p.support := by
          intro ka kb S hmem w hwS
          obtain ⟨hw_not, hidx_w⟩ := hmem w hwS
          have haw : T.Adj (p.getVert ka.val) w := by
            have := (hidx_spec w hw_not).2.2.symm; rw [hidx_w] at this; exact this
          have hbr_w : branchSet T (p.getVert ka.val) w = {w} := by
            ext z; simp only [mem_branchSet_iff, Set.mem_singleton_iff]
            refine ⟨?_, by rintro rfl; exact ⟨haw.ne.symm, haw.ne.symm, Reachable.refl _⟩⟩
            rintro ⟨_, _, ⟨r⟩⟩; cases r with
            | nil => rfl
            | @cons _ b _ hab _ => exact absurd ((hex_nl w hw_not).eq_of_adj hab haw.symm) b.2
          refine ⟨haw, ?_, hw_not⟩
          simp only [hbr_w, Set.mem_singleton_iff]
          exact fun hbw ↦ hw_not (hbw ▸ Walk.getVert_mem_support p kb.val)
        have hS₁_prop := hS_prop k₁ k₂ S₁ (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
        have hS₂_prop := hS_prop k₂ k₁ S₂ (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
        have preserve_diam : ∀ {a b : V} (hab : a ≠ b) (ha_mem : a ∈ p.support)
            (kb : Fin (d + 1)) (hb_eq : b = p.getVert kb.val)
            (hkb0 : 0 < kb.val) (hkbd : kb.val < d)
            {S : Finset V} (hS : ∀ w ∈ S, T.Adj a w ∧ b ∉ branchSet T a w ∧ w ∉ p.support),
            (rerouteEdges T a b S).diam = d := by
          intro a b hab ha_mem kb hb_eq hkb0 hkbd S hS
          have hvS : b ∉ S := fun hbS ↦ (hS b hbS).2.1 (mem_branchSet_self (hS b hbS).1)
          have hp_not_S : ∀ z ∈ p.support, z ∉ S := fun z hz hzS ↦ (hS z hzS).2.2 hz
          let p' := walkRerouteSet hab hvS p hp_not_S
          have hp'_len : p'.length = d := (length_walkRerouteSet hab hvS p hp_not_S).trans hp_len
          have hp'_supp : p'.support = p.support := support_walkRerouteSet hab hvS p hp_not_S
          have hp'_path : p'.IsPath := by
            rw [Walk.isPath_def, hp'_supp]; exact hp.support_nodup
          have hp'_get : ∀ j, p'.getVert j = p.getVert j :=
            getVert_walkRerouteSet hab hvS p hp_not_S
          have hT' := isTree_rerouteEdges hT hab (fun w hw ↦ (hS w hw).1) (fun w hw ↦ (hS w hw).2.1)
          rw [← hp'_len]
          refine IsTree.diam_eq_of_caterpillar hT' hp'_path fun w hw ↦ ?_
          rw [hp'_supp] at hw
          by_cases hwS : w ∈ S
          · refine ⟨kb.val, hkb0, by omega, ?_⟩
            rw [hp'_get, ← hb_eq, rerouteEdges_def]
            exact Or.inl ⟨hab, hvS, Or.inr (Or.inr ⟨rfl, hwS, (hS w hwS).1⟩)⟩
          · have hidx_lt : (idxOf w hw).val < d := (hidx_spec w hw).2.1
            refine ⟨(idxOf w hw).val, (hidx_spec w hw).1, by omega, ?_⟩
            rw [hp'_get, rerouteEdges_def]
            refine Or.inl ⟨hab, hvS, Or.inl ⟨(hidx_spec w hw).2.2, ?_, ?_⟩⟩
            · rintro ⟨rfl, _⟩; exact hw ha_mem
            · rintro ⟨_, hwS'⟩; exact hwS hwS'
        rcases IsTree.subtreeCount_lt_rerouteEdges_or hT huv hS₁_ne
            (fun w hw ↦ ⟨(hS₁_prop w hw).1, (hS₁_prop w hw).2.1⟩) hS₂_ne
            (fun w hw ↦ ⟨(hS₂_prop w hw).1, (hS₂_prop w hw).2.1⟩) with hlt | hlt
        · exact ⟨rerouteEdges T u v S₁,
            isTree_rerouteEdges hT huv (fun w hw ↦ (hS₁_prop w hw).1)
              (fun w hw ↦ (hS₁_prop w hw).2.1),
            preserve_diam huv (Walk.getVert_mem_support p k₁.val) k₂ rfl
              (hidx_spec w₂ hw₂).1 (hidx_spec w₂ hw₂).2.1 hS₁_prop, hlt⟩
        · exact ⟨rerouteEdges T v u S₂,
            isTree_rerouteEdges hT huv.symm (fun w hw ↦ (hS₂_prop w hw).1)
              (fun w hw ↦ (hS₂_prop w hw).2.1),
            preserve_diam huv.symm (Walk.getVert_mem_support p k₂.val) k₁ rfl
              (hidx_spec w₁ hw₁).1 (hidx_spec w₁ hw₁).2.1 hS₂_prop, hlt⟩
      · push Not at h_two_centers
        let k : Fin (d + 1) :=
          if hex : ∃ w : V, w ∉ p.support then idxOf hex.choose hex.choose_spec
          else ⟨d / 2, by omega⟩
        have hall_k : ∀ (w : V) (hw : w ∉ p.support), idxOf w hw = k := by
          intro w hw
          have hex : ∃ z : V, z ∉ p.support := ⟨w, hw⟩
          dsimp [k]; simp only [hex, ↓reduceDIte]
          exact h_two_centers w hw hex.choose hex.choose_spec
        let S_off_fin : Finset V := Finset.univ.filter fun w : V ↦ w ∉ p.support
        have hS_off_card : Fintype.card S_off_fin = n - d - 1 := by
          rw [Fintype.card_coe]
          have hp_card : p.support.toFinset.card = d + 1 := by
            rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hp_len]
          have hunion : p.support.toFinset ∪ S_off_fin = Finset.univ := by
            ext z; simp [S_off_fin, em]
          have hdisj : Disjoint p.support.toFinset S_off_fin := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            exact (Finset.mem_filter.mp hz2).2 (List.mem_toFinset.mp hz1)
          have htot := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, hcard, hp_card] at htot; omega
        let e_off : S_off_fin ≃ Fin (n - d - 1) := Fintype.equivFinOfCardEq hS_off_card
        have hex_idx : ∀ {z : V} (hz : z ∈ p.support), ∃ idx, p.getVert idx = z ∧ idx ≤ d :=
          fun hz ↦ by
            obtain ⟨idx, h1, h2⟩ := Walk.mem_support_iff_exists_getVert.mp hz
            exact ⟨idx, h1, by omega⟩
        let f_iso : V ≃ PathStarVert d (n - d - 1) :=
          { toFun := fun z ↦
              if hz : z ∈ p.support then
                Sum.inl ⟨(hex_idx hz).choose, Nat.lt_succ_of_le (hex_idx hz).choose_spec.2⟩
              else
                Sum.inr (e_off ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩)
            invFun := fun | Sum.inl i => p.getVert i.val | Sum.inr t => (e_off.symm t).1
            left_inv := fun z ↦ by
              by_cases hz : z ∈ p.support
              · simp only [hz, ↓reduceDIte]; exact (hex_idx hz).choose_spec.1
              · simp only [hz, ↓reduceDIte, Equiv.symm_apply_apply]
            right_inv := fun
              | Sum.inl i => by
                have hi_mem : p.getVert i.val ∈ p.support := Walk.getVert_mem_support p i.val
                have hi_le : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
                simp only [hi_mem, ↓reduceDIte, Sum.inl.injEq]; apply Fin.ext
                exact hp.getVert_injOn
                  (by have := (hex_idx hi_mem).choose_spec.2; simp [hp_len]; omega)
                  (by simp only [Set.mem_ofPred_eq, hp_len]; exact hi_le)
                  (hex_idx hi_mem).choose_spec.1
              | Sum.inr t => by
                have ht_not : (e_off.symm t).1 ∉ p.support :=
                  (Finset.mem_filter.mp (e_off.symm t).2).2
                simp only [ht_not, ↓reduceDIte, Sum.inr.injEq]
                exact Equiv.eq_symm_apply e_off |>.mp (Subtype.ext rfl) }
        have hf_inl : ∀ {z : V} {iz : ℕ} (hiz : iz ≤ p.length) (hzeq : p.getVert iz = z),
            f_iso z = Sum.inl ⟨iz, by omega⟩ := by
          intro z iz hiz hzeq
          have hz : z ∈ p.support := hzeq ▸ Walk.getVert_mem_support p iz
          dsimp [f_iso]; simp only [hz, ↓reduceDIte]
          congr 1; apply Fin.ext
          exact hp.getVert_injOn
            (by have := (hex_idx hz).choose_spec.2; simp [hp_len]; omega)
            (by simp [hp_len]; omega)
            ((hex_idx hz).choose_spec.1.trans hzeq.symm)
        have hf_inr : ∀ {z : V} (hz : z ∉ p.support),
            f_iso z = Sum.inr (e_off ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩) := by
          intro z hz; simp [f_iso, hz]
        have hiso_k : T ≃g pathStarTree d (n - d - 1) k :=
          { toEquiv := f_iso
            map_rel_iff' := fun {a b} ↦ by
              by_cases ha : a ∈ p.support <;> by_cases hb : b ∈ p.support
              · obtain ⟨ia, hia_eq, hia⟩ := Walk.mem_support_iff_exists_getVert.mp ha
                obtain ⟨ib, hib_eq, hib⟩ := Walk.mem_support_iff_exists_getVert.mp hb
                rw [hf_inl hia hia_eq, hf_inl hib hib_eq, ← hia_eq, ← hib_eq]
                change (ia + 1 = ib ∨ ib + 1 = ia) ↔ T.Adj (p.getVert ia) (p.getVert ib)
                constructor
                · rintro (h1 | h2)
                  · have h := p.adj_getVert_succ (i := ia) (by omega)
                    rwa [show ia + 1 = ib by omega] at h
                  · have h := (p.adj_getVert_succ (i := ib) (by omega)).symm
                    rwa [show ib + 1 = ia by omega] at h
                · intro hadj
                  by_cases h1 : ia + 1 = ib
                  · exact Or.inl h1
                  · by_cases h2 : ib + 1 = ia
                    · exact Or.inr h2
                    · by_cases heq : ia = ib
                      · subst heq; exact (T.loopless.irrefl _ hadj).elim
                      · have hdist1 : T.dist (p.getVert ia) (p.getVert ib) = 1 :=
                          dist_eq_one_iff_adj.mpr hadj
                        have hdist2 := IsTree.dist_getVert_le hT hp hia hib
                        rcases le_total ia ib with hle | hle
                        · rw [IsTree.dist_getVert_eq_sub hT hp hle hib] at hdist1; omega
                        · rw [SimpleGraph.dist_comm, IsTree.dist_getVert_eq_sub hT hp hle hia]
                            at hdist1; omega
              · obtain ⟨ia, hia_eq, hia⟩ := Walk.mem_support_iff_exists_getVert.mp ha
                rw [hf_inl hia hia_eq, hf_inr hb, ← hia_eq]
                change (⟨ia, Nat.lt_succ_of_le (by omega)⟩ : Fin (d + 1)) = k ↔
                  T.Adj (p.getVert ia) b
                simp only [Fin.ext_iff]
                refine ⟨fun hia_k ↦ ?_, fun hadj ↦ ?_⟩
                · have h_adj := (hidx_spec b hb).2.2.symm
                  rw [hall_k b hb] at h_adj; rwa [hia_k]
                · have hidx_eq := hidx_uniq b hb ⟨ia, by omega⟩ hadj.symm
                  rw [hall_k b hb] at hidx_eq; exact congrArg Fin.val hidx_eq
              · obtain ⟨ib, hib_eq, hib⟩ := Walk.mem_support_iff_exists_getVert.mp hb
                rw [hf_inr ha, hf_inl hib hib_eq, ← hib_eq]
                change (⟨ib, Nat.lt_succ_of_le (by omega)⟩ : Fin (d + 1)) = k ↔
                  T.Adj a (p.getVert ib)
                simp only [Fin.ext_iff]
                refine ⟨fun hib_k ↦ ?_, fun hadj ↦ ?_⟩
                · have h_adj := (hidx_spec a ha).2.2
                  rw [hall_k a ha] at h_adj; rwa [hib_k]
                · have hidx_eq := hidx_uniq a ha ⟨ib, by omega⟩ hadj
                  rw [hall_k a ha] at hidx_eq; exact congrArg Fin.val hidx_eq
              · rw [hf_inr ha, hf_inr hb]
                change False ↔ T.Adj a b
                simp only [false_iff]
                intro hab
                have hnb := (hex_nl a ha).eq_of_adj hab (hidx_spec a ha).2.2
                exact hb (hnb ▸ Walk.getVert_mem_support p _) }
        by_cases hk_mid : k.val = d / 2 ∨ k.val = (d + 1) / 2
        · exfalso; apply hnot
          rcases hk_mid with h1 | h2
          · left; exact ⟨hiso_k.trans (by rw [show k = ⟨d / 2, by omega⟩ from Fin.ext h1])⟩
          · right; exact ⟨hiso_k.trans (by rw [show k = ⟨(d + 1) / 2, by omega⟩ from Fin.ext h2])⟩
        · push Not at hk_mid
          have hr_pos : 1 ≤ n - d - 1 := by
            by_contra hr0
            have hr_eq : n - d - 1 = 0 := by omega
            have he_zero : pathStarTree d (n - d - 1) k ≃g
                pathStarTree d (n - d - 1) ⟨d / 2, by omega⟩ := by
              rw [hr_eq]
              refine
                { toFun := fun | Sum.inl i => Sum.inl i | Sum.inr t => Fin.elim0 t
                  invFun := fun | Sum.inl i => Sum.inl i | Sum.inr t => Fin.elim0 t
                  left_inv := fun | Sum.inl _ => rfl | Sum.inr t => Fin.elim0 t
                  right_inv := fun | Sum.inl _ => rfl | Sum.inr t => Fin.elim0 t
                  map_rel_iff' := fun {a b} ↦ by
                    rcases a with i | t <;> rcases b with j | s
                    · rfl
                    · exact Fin.elim0 s
                    · exact Fin.elim0 t
                    · exact Fin.elim0 t }
            exact hnot (Or.inl ⟨hiso_k.trans he_zero⟩)
          obtain ⟨kv, hkv_lt⟩ := k
          dsimp only at hk_mid
          have hd_split : d / 2 + (d + 1) / 2 = d := by omega
          have hrev : (Fin.rev (⟨kv, hkv_lt⟩ : Fin (d + 1))).val = d - kv := by
            rw [Fin.val_rev]; dsimp only; omega
          let H := starGraph (none : Option (Fin (n - d - 1)))
          have hH_tree : H.IsTree := isTree_starGraph _
          have hH_card : 2 ≤ Fintype.card (Option (Fin (n - d - 1))) := by simp; omega
          have h_att_iso : ∀ j : Fin (d + 1),
              pathStarTree d (n - d - 1) j ≃g attachToPath H none (d + 1) j := fun j ↦
            pathStarTreeIsoWedge d (n - d - 1) j
          let k_bal_val : ℕ := if kv < d / 2 then kv + 1 else d - kv + 1
          have hk_bal_int : 0 < k_bal_val ∧ k_bal_val < d := by
            dsimp [k_bal_val]; split_ifs <;> omega
          let k_bal : Fin (d + 1) := ⟨k_bal_val, by omega⟩
          have hlt_bal : subtreeCount (pathStarTree d (n - d - 1) ⟨kv, hkv_lt⟩) <
              subtreeCount (pathStarTree d (n - d - 1) k_bal) := by
            rw [Iso.subtreeCount_eq (h_att_iso ⟨kv, hkv_lt⟩), Iso.subtreeCount_eq (h_att_iso k_bal)]
            dsimp [k_bal, k_bal_val]; split_ifs with hlt_half
            · exact subtreeCount_attachToPath_strictMono hH_tree hH_card none ⟨kv, hkv_lt⟩
                ⟨kv + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            · rw [subtreeCount_attachToPath_symm H none (d + 1) ⟨kv, hkv_lt⟩]
              have hrev_succ : (⟨d - kv + 1, by omega⟩ : Fin (d + 1)) =
                  ⟨(Fin.rev (⟨kv, hkv_lt⟩ : Fin (d + 1))).val + 1, by rw [hrev]; omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hrev_succ]
              exact subtreeCount_attachToPath_strictMono hH_tree hH_card none
                (Fin.rev ⟨kv, hkv_lt⟩)
                ⟨(Fin.rev (⟨kv, hkv_lt⟩ : Fin (d + 1))).val + 1, by rw [hrev]; omega⟩
                (by dsimp; omega) (by dsimp; omega)
          have hcard_bal : Fintype.card (PathStarVert d (n - d - 1)) = Fintype.card V := by
            rw [card_pathStarVert, hcard]; omega
          let φ := Fintype.equivOfCardEq hcard_bal
          let T' := (pathStarTree d (n - d - 1) k_bal).comap φ.symm
          have hiso' : T' ≃g pathStarTree d (n - d - 1) k_bal :=
            { toEquiv := φ.symm, map_rel_iff' := Iff.rfl }
          refine ⟨T', hiso'.isTree_iff.mpr (isTree_pathStarTree _ _ _), ?_, ?_⟩
          · rw [iso_diam_eq hiso', diam_pathStarTree d (n - d - 1) k_bal (Or.inr hk_bal_int)]
          · rw [Iso.subtreeCount_eq hiso_k, Iso.subtreeCount_eq hiso']; exact hlt_bal

end DiameterHelpers

/-! ### 3. Theorem 1.2: Extremal Maximization and Uniqueness -/

section Theorem1_2

private lemma subtreeCount_le_two_pow_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    subtreeCount G ≤ 2 ^ Fintype.card V := by
  classical
  calc subtreeCount G = (subtreeSets G).card := rfl
    _ ≤ (Finset.univ : Finset V).powerset.card :=
      Finset.card_le_card fun S _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ S)
    _ = 2 ^ Fintype.card V := by simp

private lemma subtreeCount_eq_mid_of_iso {V : Type*} [Fintype V] {T : SimpleGraph V}
    {n d : ℕ} (hdn : d ≤ n - 1)
    (hiso : Nonempty (T ≃g pathStarTree d (n - d - 1) ⟨d / 2, by omega⟩) ∨
      Nonempty (T ≃g pathStarTree d (n - d - 1) ⟨(d + 1) / 2, by omega⟩)) :
    subtreeCount T = subtreeCount (pathStarTree d (n - d - 1) ⟨d / 2, by omega⟩) := by
  rcases hiso with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact Iso.subtreeCount_eq e
  · rw [Iso.subtreeCount_eq e,
      subtreeCount_pathStarTree_mid hdn (Or.inr rfl),
      subtreeCount_pathStarTree_mid hdn (Or.inl rfl)]

/-- **Theorem 1.2 (upper bound)**: among `n`-vertex trees of diameter `d` (`1 ≤ d ≤ n - 1`),
`\hat{T}_{n, ⌊d/2⌋}^d` maximizes the total number of subtrees. -/
theorem IsTree.subtreeCount_le_pathStarTree_mid {V : Type*} [Fintype V] {T : SimpleGraph V}
    {n d : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n) (hdiam : T.diam = d)
    (hd : 1 ≤ d) (hdn : d ≤ n - 1) :
    subtreeCount T ≤ subtreeCount (pathStarTree d (n - d - 1) ⟨d / 2, by omega⟩) := by
  suffices h : ∀ (rem : ℕ) {T' : SimpleGraph V},
      2 ^ n - subtreeCount T' = rem → T'.IsTree → T'.diam = d →
      subtreeCount T' ≤ subtreeCount (pathStarTree d (n - d - 1) ⟨d / 2, by omega⟩) from
    h (2 ^ n - subtreeCount T) rfl hT hdiam
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro T' hrem hT' hdiam'
    by_cases hiso : Nonempty (T' ≃g pathStarTree d (n - d - 1) ⟨d / 2, by omega⟩) ∨
        Nonempty (T' ≃g pathStarTree d (n - d - 1) ⟨(d + 1) / 2, by omega⟩)
    · exact (subtreeCount_eq_mid_of_iso hdn hiso).le
    · obtain ⟨T'', hT'', hdiam'', hlt⟩ :=
        exists_tree_gt_of_not_iso_pathStarTree_mid hT' hcard hdiam' hd hdn hiso
      have hle2 := subtreeCount_le_two_pow_card T''
      rw [hcard] at hle2
      have hlt_rem : 2 ^ n - subtreeCount T'' < rem := by omega
      exact le_trans hlt.le (ih (2 ^ n - subtreeCount T'') hlt_rem rfl hT'' hdiam'')

/-- **Theorem 1.2 (uniqueness)**: an `n`-vertex tree `T` of diameter `d` (`1 ≤ d ≤ n - 1`) attains
the maximum subtree count iff `T` is isomorphic to `\hat{T}_{n, ⌊d/2⌋}^d` or
`\hat{T}_{n, ⌈d/2⌉}^d`. -/
theorem IsTree.subtreeCount_eq_pathStarTree_mid_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    {n d : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n) (hdiam : T.diam = d)
    (hd : 1 ≤ d) (hdn : d ≤ n - 1) :
    subtreeCount T = subtreeCount (pathStarTree d (n - d - 1) ⟨d / 2, by omega⟩) ↔
      Nonempty (T ≃g pathStarTree d (n - d - 1) ⟨d / 2, by omega⟩) ∨
        Nonempty (T ≃g pathStarTree d (n - d - 1) ⟨(d + 1) / 2, by omega⟩) := by
  refine ⟨fun heq ↦ by_contra fun hnot ↦ ?_, subtreeCount_eq_mid_of_iso hdn⟩
  obtain ⟨T', hT', hdiam', hlt⟩ :=
    exists_tree_gt_of_not_iso_pathStarTree_mid hT hcard hdiam hd hdn hnot
  have hle := IsTree.subtreeCount_le_pathStarTree_mid hT' hcard hdiam' hd hdn
  omega

end Theorem1_2

end Papers.arxiv_1204_6152
