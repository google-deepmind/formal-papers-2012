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
public import Papers.arxiv_1204_6152.WedgeSum
public import Papers.arxiv_1204_6152.TreeFamilies
public import PaperLib.Combinatorics.DistanceSpectrum.Starlike

/-!
# Subtree Switching, Unimodality, and Branch Rerouting Lemmas

Formalizes Section 2 (Lemma 2.3, Corollary 2.4, and Lemmas 2.5–2.9) of Li and Wang, *Further
analysis on the total number of subtrees of trees* (`arXiv:1204.6152v1`).

## Main declarations

- **Path unimodality**: `subtreeCountAt_pathGraph_symm`, `subtreeCountAt_pathGraph_strictMono_half`,
  `subtreeCountAt_pathGraph_mid_eq`, `subtreeCountAt_pathGraph_strictAnti_half`,
  `subtreeCountAt_pathGraph_le_mid`, `subtreeCountAt_pathGraph_eq_mid_iff`.
- **Wedge switching & path attachment**: `doubleWedge`, `isTree_doubleWedge`,
  `subtreeCount_doubleWedge_comm_eq`, `subtreeCount_doubleWedge_lt`,
  `subtreeCount_wedgeGraph_lt_of_subtreeCountAt_lt`, `attachToPath`, `attachToPathRevIso`,
  `subtreeCount_attachToPath_symm`, `subtreeCount_attachToPath_strictMono`.
- **Leaf-edge & addition inequalities**: `IsTree.subtreeCountAt_le_of_isLeaf`,
  `IsTree.subtreeCountAt_eq_of_isLeaf_iff`, `IsTree.subtreeCountAt_lt_of_isLeaf_of_three_le_card`,
  `IsTree.subtreeCountAt_wedgeGraph_lt_of_le`, `IsTree.subtreeCountContaining_lt_of_mem_path`,
  `IsTree.subtreeCountAt_wedgeGraph_lt_of_mem_path`,
  `IsTree.subtreeCountAt_addPendant_lt_of_mem_path`.
- **Branch rerouting**: `rerouteEdges`, `rerouteBranchSet`, `rerouteCore`, `rerouteBranchGraph`,
  `isoWedgeGraphOfRerouteCore`, `rerouteEdgesIsoWedgeGraph`, `isTree_rerouteEdges`,
  `subtreeCount_lt_rerouteEdges`, `rerouteEdges_subtreeCount_lt`, `degree_rerouteEdges_of_ne`,
  `degree_rerouteEdges_u`, `degree_rerouteEdges_v`, `hasBipartitionSize_rerouteEdges`,
  `IsTree.subtreeCount_lt_rerouteEdges_or`.

## Source correspondence

Corresponds to Section 2 (Lemma 2.3, Corollary 2.4, and Lemmas 2.5–2.9) of
`MS.tex` (`arXiv:1204.6152v1`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 1. Path Subtree-Count Unimodality -/

section PathUnimodality

/-- Symmetry of rooted subtree counts along `pathGraph n`: `f_{P_n}(k) = f_{P_n}(n - 1 - k)`. -/
theorem subtreeCountAt_pathGraph_symm (n : ℕ) (k : Fin n) :
    subtreeCountAt (pathGraph n) k = subtreeCountAt (pathGraph n) (Fin.rev k) := by
  simpa using Iso.subtreeCountAt_eq (TauCeti.pathGraphRevIso n) k

/-- Strict monotonicity of `f_{P_n}(k)` on the first half `0 ≤ k ≤ ⌊(n - 1) / 2⌋`. -/
theorem subtreeCountAt_pathGraph_strictMono_half {n : ℕ} (i j : Fin n)
    (hij : i.val < j.val) (hj : j.val ≤ (n - 1) / 2) :
    subtreeCountAt (pathGraph n) i < subtreeCountAt (pathGraph n) j := by
  rw [subtreeCountAt_pathGraph, subtreeCountAt_pathGraph]
  have h1 : i.val ≤ n := by omega
  have h2 : j.val ≤ n := by omega
  have hsum : i.val + j.val + 1 < n := by omega
  zify [h1, h2]; nlinarith

/-- Middle symmetry of `f_{P_n}` at `⌊(n - 1) / 2⌋` and `⌊n / 2⌋`. -/
theorem subtreeCountAt_pathGraph_mid_eq {n : ℕ} (hn : 1 ≤ n) :
    subtreeCountAt (pathGraph n) ⟨(n - 1) / 2, by omega⟩ =
      subtreeCountAt (pathGraph n) ⟨n / 2, by omega⟩ := by
  rw [subtreeCountAt_pathGraph_symm]; congr 1; ext; simp [Fin.val_rev]; omega

/-- Strict antitonicity of `f_{P_n}(k)` on the second half `⌊n / 2⌋ ≤ k < n`. -/
theorem subtreeCountAt_pathGraph_strictAnti_half {n : ℕ} (i j : Fin n)
    (hi : n / 2 ≤ i.val) (hij : i.val < j.val) :
    subtreeCountAt (pathGraph n) j < subtreeCountAt (pathGraph n) i := by
  rw [subtreeCountAt_pathGraph_symm n i, subtreeCountAt_pathGraph_symm n j]
  exact subtreeCountAt_pathGraph_strictMono_half _ _
    (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)

/-- Global maximum of `f_{P_n}(i)` is achieved at the midpoint `⌊(n - 1) / 2⌋`. -/
theorem subtreeCountAt_pathGraph_le_mid {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    subtreeCountAt (pathGraph n) i ≤ subtreeCountAt (pathGraph n) ⟨(n - 1) / 2, by omega⟩ := by
  rcases Nat.lt_trichotomy i.val ((n - 1) / 2) with hlt | heq | hgt
  · exact (subtreeCountAt_pathGraph_strictMono_half i ⟨(n - 1) / 2, by omega⟩ hlt le_rfl).le
  · rw [show i = ⟨(n - 1) / 2, by omega⟩ from Fin.ext heq]
  · rw [subtreeCountAt_pathGraph_mid_eq hn]
    by_cases hmid : i.val = n / 2
    · rw [show i = ⟨n / 2, by omega⟩ from Fin.ext hmid]
    · exact (subtreeCountAt_pathGraph_strictAnti_half ⟨n / 2, by omega⟩ i le_rfl
        (show n / 2 < i.val by omega)).le

/-- Characterization of the maximizers of `f_{P_n}(i)`: `i = ⌊(n - 1) / 2⌋` or `i = ⌊n / 2⌋`. -/
theorem subtreeCountAt_pathGraph_eq_mid_iff {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    subtreeCountAt (pathGraph n) i = subtreeCountAt (pathGraph n) ⟨(n - 1) / 2, by omega⟩ ↔
      i.val = (n - 1) / 2 ∨ i.val = n / 2 := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, ?_⟩
  · push Not at hne
    rcases lt_or_gt_of_ne hne.1 with hlt | hgt
    · exact absurd heq
        (subtreeCountAt_pathGraph_strictMono_half i ⟨(n - 1) / 2, by omega⟩ hlt le_rfl).ne
    · rw [subtreeCountAt_pathGraph_mid_eq hn] at heq
      exact absurd heq (subtreeCountAt_pathGraph_strictAnti_half
        ⟨n / 2, by omega⟩ i le_rfl (show n / 2 < i.val by omega)).ne
  · rintro (h | h)
    · rw [show i = ⟨(n - 1) / 2, by omega⟩ from Fin.ext h]
    · rw [subtreeCountAt_pathGraph_mid_eq hn, show i = ⟨n / 2, by omega⟩ from Fin.ext h]

end PathUnimodality

/-! ### 2. Double-Wedge Switching and Path Attachment Monotonicity -/

section WedgeSwitching

variable {V VX VY : Type*}

/-- Double wedge obtained from `T` by attaching `X` (at `rX`) to `x` and `Y` (at `rY`) to `y`. -/
def doubleWedge (T : SimpleGraph V) (X : SimpleGraph VX) (Y : SimpleGraph VY)
    (x y : V) (rX : VX) (rY : VY) :
    SimpleGraph (WedgeVert (WedgeVert V VX rX) VY rY) :=
  wedgeGraph (wedgeGraph T X x rX) Y (Sum.inl y) rY

/-- Definitional unfolding of `doubleWedge`. -/
lemma doubleWedge_def (T : SimpleGraph V) (X : SimpleGraph VX) (Y : SimpleGraph VY)
    (x y : V) (rX : VX) (rY : VY) :
    doubleWedge T X Y x y rX rY = wedgeGraph (wedgeGraph T X x rX) Y (Sum.inl y) rY := rfl

/-- Attaching two trees to vertices of a tree yields a tree. -/
theorem isTree_doubleWedge {T : SimpleGraph V} {X : SimpleGraph VX} {Y : SimpleGraph VY}
    (hT : T.IsTree) (hX : X.IsTree) (hY : Y.IsTree) (x y : V) (rX : VX) (rY : VY) :
    (doubleWedge T X Y x y rX rY).IsTree :=
  isTree_wedgeGraph (isTree_wedgeGraph hT hX x rX) hY (Sum.inl y) rY

private lemma doubleWedge_count_eq [Fintype V] [Fintype VX] [Fintype VY]
    (T : SimpleGraph V) (X : SimpleGraph VX) (Y : SimpleGraph VY)
    (x y : V) (rX : VX) (rY : VY) [Fintype {a : VX // a ≠ rX}] [Fintype {b : VY // b ≠ rY}] :
    (subtreeCount (doubleWedge T X Y x y rX rY) : ℤ) + subtreeCountAt T x + subtreeCountAt T y +
        subtreeCountAt X rX + subtreeCountAt Y rY =
      subtreeCount T + subtreeCount X + subtreeCount Y +
        subtreeCountAt T x * subtreeCountAt X rX + subtreeCountAt T y * subtreeCountAt Y rY +
        subtreeCountContaining T x y * (subtreeCountAt X rX - 1) * (subtreeCountAt Y rY - 1) := by
  have hW1 := subtreeCount_wedgeGraph T X x rX
  have hW2 := subtreeCount_wedgeGraph (wedgeGraph T X x rX) Y (Sum.inl y) rY
  have hfat := subtreeCountAt_wedgeGraph_inl T X x y rX
  have hy := subtreeCountAt_eq_containing_add_avoiding T y x
  have hcomm := subtreeCountContaining_comm T x y
  dsimp only [doubleWedge]; rw [hfat, ← hcomm] at hW2; rw [← hcomm] at hy
  zify at hW1 hW2 hy; linear_combination hW2 + hW1 + (1 - (subtreeCountAt Y rY : ℤ)) * hy

/-- Exact subtree-switching identity comparing `doubleWedge T X Y x y rX rY` and
`doubleWedge T Y X x y rY rX`. -/
theorem subtreeCount_doubleWedge_comm_eq [Fintype V] [Fintype VX] [Fintype VY]
    (T : SimpleGraph V) (X : SimpleGraph VX) (Y : SimpleGraph VY)
    (x y : V) (rX : VX) (rY : VY) [Fintype {a : VX // a ≠ rX}] [Fintype {b : VY // b ≠ rY}] :
    subtreeCount (doubleWedge T Y X x y rY rX) +
        subtreeCountAt T x * subtreeCountAt X rX + subtreeCountAt T y * subtreeCountAt Y rY =
      subtreeCount (doubleWedge T X Y x y rX rY) +
        subtreeCountAt T x * subtreeCountAt Y rY + subtreeCountAt T y * subtreeCountAt X rX := by
  have hXY := doubleWedge_count_eq T X Y x y rX rY
  have hYX := doubleWedge_count_eq T Y X x y rY rX
  zify; linear_combination hYX - hXY

/-- Subtree switching inequality: moving a larger attached tree `Y` from `y` to `x` strictly
increases the total number of subtrees when `f_T(y) < f_T(x)` and `f_X(rX) < f_Y(rY)`. -/
theorem subtreeCount_doubleWedge_lt [Fintype V] [Fintype VX] [Fintype VY]
    (T : SimpleGraph V) (X : SimpleGraph VX) (Y : SimpleGraph VY)
    (x y : V) (rX : VX) (rY : VY) [Fintype {a : VX // a ≠ rX}] [Fintype {b : VY // b ≠ rY}]
    (hT : subtreeCountAt T y < subtreeCountAt T x)
    (hXY : subtreeCountAt X rX < subtreeCountAt Y rY) :
    subtreeCount (doubleWedge T X Y x y rX rY) < subtreeCount (doubleWedge T Y X x y rY rX) := by
  have heq := subtreeCount_doubleWedge_comm_eq T X Y x y rX rY
  zify at heq hT hXY ⊢; nlinarith

/-- Single-tree attachment monotonicity: attaching a nontrivial tree `X` at `x` rather than `y`
yields strictly more subtrees whenever `f_T(y) < f_T(x)`. -/
theorem subtreeCount_wedgeGraph_lt_of_subtreeCountAt_lt [Fintype V] [Fintype VX]
    (T : SimpleGraph V) {X : SimpleGraph VX} (hX : X.IsTree) (hcard : 2 ≤ Fintype.card VX)
    {x y : V} (rX : VX) [Fintype {a : VX // a ≠ rX}]
    (hT : subtreeCountAt T y < subtreeCountAt T x) :
    subtreeCount (wedgeGraph T X y rX) < subtreeCount (wedgeGraph T X x rX) := by
  have h1 := subtreeCount_wedgeGraph T X y rX; have h2 := subtreeCount_wedgeGraph T X x rX
  have hX2 : 2 ≤ subtreeCountAt X rX := le_trans hcard (IsTree.card_le_subtreeCountAt hX rX)
  zify at h1 h2 hX2 hT ⊢; nlinarith

/-- Tree obtained by identifying vertex `v` of `T` with vertex `i` of the path `pathGraph k`. -/
def attachToPath (T : SimpleGraph V) (v : V) (k : ℕ) (i : Fin k) :
    SimpleGraph (WedgeVert (Fin k) V v) :=
  wedgeGraph (pathGraph k) T i v

/-- Definitional unfolding of `attachToPath`. -/
lemma attachToPath_def (T : SimpleGraph V) (v : V) (k : ℕ) (i : Fin k) :
    attachToPath T v k i = wedgeGraph (pathGraph k) T i v := rfl

/-- Reversing `pathGraph k` yields an isomorphism between `attachToPath T v k i` and
`attachToPath T v k (Fin.rev i)`. -/
def attachToPathRevIso (T : SimpleGraph V) (v : V) (k : ℕ) (i : Fin k) :
    attachToPath T v k i ≃g attachToPath T v k (Fin.rev i) where
  toEquiv := Equiv.sumCongr (TauCeti.pathGraphRevIso k).toEquiv (Equiv.refl _)
  map_rel_iff' {a b} := by
    cases a <;> cases b
    · exact (TauCeti.pathGraphRevIso k).map_rel_iff
    · exact and_congr_left fun _ ↦ by
        change (TauCeti.pathGraphRevIso k) _ = Fin.rev i ↔ _
        rw [TauCeti.pathGraphRevIso_apply, Fin.rev_inj]
    · exact and_congr_left fun _ ↦ by
        change (TauCeti.pathGraphRevIso k) _ = Fin.rev i ↔ _
        rw [TauCeti.pathGraphRevIso_apply, Fin.rev_inj]
    · rfl

/-- Symmetry of subtree counts when attaching `T` at `i` versus `k - 1 - i` on `P_k`. -/
theorem subtreeCount_attachToPath_symm (T : SimpleGraph V) (v : V)
    (k : ℕ) (i : Fin k) [Fintype {y : V // y ≠ v}] :
    subtreeCount (attachToPath T v k i) = subtreeCount (attachToPath T v k (Fin.rev i)) :=
  Iso.subtreeCount_eq (attachToPathRevIso T v k i)

/-- Path attachment monotonicity: attaching a nontrivial tree `T` closer to the midpoint of `P_k`
strictly increases the total number of subtrees. -/
theorem subtreeCount_attachToPath_strictMono [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 2 ≤ Fintype.card V) (v : V) {k : ℕ} (i j : Fin k)
    (hij : i.val < j.val) (hj : j.val ≤ (k - 1) / 2) [Fintype {y : V // y ≠ v}] :
    subtreeCount (attachToPath T v k i) < subtreeCount (attachToPath T v k j) :=
  subtreeCount_wedgeGraph_lt_of_subtreeCountAt_lt (pathGraph k) hT hcard v
    (subtreeCountAt_pathGraph_strictMono_half i j hij hj)

end WedgeSwitching

/-! ### 3. Leaf-Edge Inequality and Vertex/Tree Addition Inequalities -/

section LeafAndAddition

variable {V VX : Type*}

private def induceIsoOfEq (G : SimpleGraph V) {s t : Set V} (h : s = t) :
    G.induce s ≃g G.induce t where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, h.symm ▸ x.2⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := Iff.rfl

private def induceInduceIso (G : SimpleGraph V) {s : Set V} {t : Set s} {r : Set V}
    (hr : ∀ v : V, v ∈ r ↔ ∃ hv : v ∈ s, ⟨v, hv⟩ ∈ t) :
    (G.induce s).induce t ≃g G.induce r where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, (hr x.1.1).mpr ⟨x.1.2, x.2⟩⟩,
      invFun := fun x ↦ ⟨⟨x.1, ((hr x.1).mp x.2).1⟩, ((hr x.1).mp x.2).2⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := Iff.rfl

private lemma reachable_compl_of_walk_notMem {G : SimpleGraph V} {u a b : V}
    (r : G.Walk a b) (hnot : u ∉ r.support) (ha : a ≠ u) (hb : b ≠ u) :
    (G.induce ({u}ᶜ : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  ⟨r.induce ({u}ᶜ : Set V) fun _ hy heq ↦ hnot (heq ▸ hy)⟩

private lemma notMem_map_induce_compl {G : SimpleGraph V} {u : V} {a b : ({u}ᶜ : Set V)}
    (q : (G.induce ({u}ᶜ : Set V)).Walk a b) :
    u ∉ (q.map (Embedding.induce ({u}ᶜ : Set V)).toHom).support := by
  rw [Walk.support_map]; rintro hm; obtain ⟨z, -, hz⟩ := List.mem_map.mp hm; exact z.2 hz

private lemma notMem_dropUntil_start {G : SimpleGraph V} {u v z : V}
    {p : G.Walk u v} (hp : p.IsPath) (hz : z ∈ p.support) (hzu : z ≠ u) :
    u ∉ (by classical exact (p.dropUntil z hz).support) := by
  classical
  have hnodup := hp.support_nodup; rw [← Walk.take_spec p hz, Walk.support_append] at hnodup
  cases hds : (p.dropUntil z hz).support with
  | nil => exact (Walk.support_ne_nil _ hds).elim
  | cons a t =>
    have ha : a = z := by simpa [hds] using Walk.head_support (p.dropUntil z hz)
    intro hu_in; rw [List.mem_cons] at hu_in
    rcases hu_in with rfl | ht
    · exact hzu ha.symm
    · have hmem : u ∈ (p.dropUntil z hz).support.tail := by rw [hds]; exact ht
      exact List.disjoint_of_nodup_append hnodup (Walk.start_mem_support _) hmem

private lemma mem_branchSet_induce_iff_of_connected {T : SimpleGraph V} (hT : T.IsTree)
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

private lemma branchSet_isLeaf_eq_singleton {T : SimpleGraph V} {u v : V}
    (hu : T.IsLeaf u) (huv : T.Adj u v) : branchSet T v u = {u} := by
  ext x; simp only [mem_branchSet_iff, Set.mem_singleton_iff]
  refine ⟨?_, by rintro rfl; exact ⟨huv.ne, huv.ne, Reachable.refl _⟩⟩
  rintro ⟨_, _, ⟨r⟩⟩; cases r with
  | nil => rfl
  | @cons _ b _ hab _ => exact absurd (hu.eq_of_adj hab huv) b.2

private lemma subtreeCountAvoiding_isLeaf_eq_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hu : T.IsLeaf u) (huv : T.Adj u v) : subtreeCountAvoiding T u v = 1 := by
  classical
  rw [IsTree.subtreeCountAvoiding_of_adj hT huv,
    Iso.subtreeCountAt_eq (induceIsoOfEq T (branchSet_isLeaf_eq_singleton hu huv))
      ⟨u, mem_branchSet_self huv.symm⟩,
    subtreeCountAt_of_subsingleton]

/-- If `u` is a leaf adjacent to `v` in a finite tree `T`, then `f_T(u) ≤ f_T(v)`. -/
theorem IsTree.subtreeCountAt_le_of_isLeaf [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hu : T.IsLeaf u) (huv : T.Adj u v) :
    subtreeCountAt T u ≤ subtreeCountAt T v := by
  have h1 := subtreeCountAt_eq_containing_add_avoiding T u v
  have h2 := subtreeCountAt_eq_containing_add_avoiding T v u
  rw [subtreeCountContaining_comm] at h2
  have hav_u := subtreeCountAvoiding_isLeaf_eq_one hT hu huv
  have hav_v := one_le_subtreeCountAvoiding T huv.ne.symm; omega

/-- Equality holds in `f_T(u) ≤ f_T(v)` (for a leaf `u` adjacent to `v`) iff `|V| = 2`. -/
theorem IsTree.subtreeCountAt_eq_of_isLeaf_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hu : T.IsLeaf u) (huv : T.Adj u v) :
    subtreeCountAt T u = subtreeCountAt T v ↔ Fintype.card V = 2 := by
  classical
  have h1 := subtreeCountAt_eq_containing_add_avoiding T u v
  have h2 := subtreeCountAt_eq_containing_add_avoiding T v u
  rw [subtreeCountContaining_comm] at h2
  have hav_u := subtreeCountAvoiding_isLeaf_eq_one hT hu huv
  have hav_v := IsTree.subtreeCountAvoiding_of_adj hT huv.symm
  have hbr : branchSet T u v = ({u}ᶜ : Set V) := by
    have hpart := IsTree.branchSet_edge_partition hT huv
    rw [branchSet_isLeaf_eq_singleton hu huv] at hpart
    ext x; exact ⟨fun hx hxu ↦ Set.disjoint_left.mp hpart.1 (hxu ▸ Set.mem_singleton u) hx,
      fun hx ↦ (hpart.2 ▸ Set.mem_univ x).resolve_left hx⟩
  have hcard_br : Fintype.card (branchSet T u v) = Fintype.card V - 1 := by
    rw [Fintype.card_congr (induceIsoOfEq T hbr).toEquiv]
    change Fintype.card {x : V // x ≠ u} = Fintype.card V - 1
    rw [Fintype.card_subtype_compl, show Fintype.card {x : V // x = u} = 1 from Fintype.card_unique]
  have h2_le : 2 ≤ Fintype.card V :=
    let _ : Nontrivial V := ⟨⟨u, v, huv.ne⟩⟩; Fintype.one_lt_card
  constructor
  · intro heq; have hle := IsTree.card_le_subtreeCountAt (IsTree.isTree_induce_branchSet hT huv)
      ⟨v, mem_branchSet_self huv⟩; omega
  · intro hcard2; have _ : Subsingleton (branchSet T u v) := by
      rw [← Fintype.card_le_one_iff_subsingleton, hcard_br]; omega
    have hvu : subtreeCountAvoiding T v u = 1 := by
      rw [hav_v]; exact subtreeCountAt_of_subsingleton _ _
    omega

/-- If `u` is a leaf adjacent to `v` in a finite tree `T` with `|V| ≥ 3`, then `f_T(u) < f_T(v)`.
-/
theorem IsTree.subtreeCountAt_lt_of_isLeaf_of_three_le_card [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (hu : T.IsLeaf u) (huv : T.Adj u v)
    (hcard : 3 ≤ Fintype.card V) :
    subtreeCountAt T u < subtreeCountAt T v :=
  lt_of_le_of_ne (IsTree.subtreeCountAt_le_of_isLeaf hT hu huv)
    (fun heq ↦ by have h2 := (IsTree.subtreeCountAt_eq_of_isLeaf_iff hT hu huv).mp heq; omega)

/-- Attaching a nontrivial tree `X` at `u` makes `f_W(u)` strictly exceed `f_W(v)` whenever
`f_T(v) ≤ f_T(u)` and `u ≠ v`. -/
theorem IsTree.subtreeCountAt_wedgeGraph_lt_of_le [Fintype V] [Fintype VX] {T : SimpleGraph V}
    (hT : T.IsTree) {X : SimpleGraph VX} (hX : X.IsTree) (hcard : 2 ≤ Fintype.card VX)
    {u v : V} (huv : u ≠ v) (rX : VX) [Fintype {y : VX // y ≠ rX}]
    (hle : subtreeCountAt T v ≤ subtreeCountAt T u) :
    subtreeCountAt (wedgeGraph T X u rX) (Sum.inl v) <
      subtreeCountAt (wedgeGraph T X u rX) (Sum.inl u) := by
  classical
  obtain ⟨w, hvw, _⟩ := IsTree.existsUnique_neighbor_mem_branchSet hT huv.symm
  have hav : 1 ≤ subtreeCountAvoiding T v u := by
    rw [subtreeCountAvoiding_def]; refine Finset.one_le_card.mpr ⟨{v}, ?_⟩
    simp only [Finset.mem_filter, mem_subtreeSets_iff]
    exact ⟨isSubtreeSet_singleton T v, Finset.mem_singleton_self v,
      fun h ↦ by
        have huv_eq : u = v := Finset.mem_singleton.mp h
        subst huv_eq
        exact notMem_branchSet_self u w.1 hvw⟩
  rw [subtreeCountAt_wedgeGraph_inl, subtreeCountAt_wedgeGraph_root]
  have hv := subtreeCountAt_eq_containing_add_avoiding T v u
  have hm : 2 ≤ subtreeCountAt X rX := le_trans hcard (IsTree.card_le_subtreeCountAt hX rX)
  zify at hle hv hav hm ⊢; nlinarith

/-- If `v ≠ u` lies on the unique path from `u` to `w` in a tree `T`, then strictly more subtrees
contain both `v` and `w` than contain both `u` and `w`. -/
theorem IsTree.subtreeCountContaining_lt_of_mem_path [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v w : V} (huv : u ≠ v) {p : T.Walk u w} (hp : p.IsPath)
    (hv : v ∈ p.support) :
    subtreeCountContaining T u w < subtreeCountContaining T v w := by
  classical
  rw [subtreeCountContaining_def, subtreeCountContaining_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun S hS ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, mem_subtreeSets_iff] at hS ⊢
    refine ⟨hS.1, ?_, hS.2.2⟩
    obtain ⟨q⟩ := hS.1.preconnected ⟨u, Finset.mem_coe.mpr hS.2.1⟩ ⟨w, Finset.mem_coe.mpr hS.2.2⟩
    let qp := q.toPath
    let qT : T.Walk u w := qp.val.map (Embedding.induce (G := T) (S : Set V)).toHom
    have hp_eq : qT = p := congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u w).elim
      ⟨qT, qp.property.map (Embedding.induce (G := T) _).injective⟩ ⟨p, hp⟩)
    have hv' : v ∈ qT.support := hp_eq ▸ hv
    change v ∈ (qp.val.map (Embedding.induce (G := T) (S : Set V)).toHom).support at hv'
    rw [Walk.support_map] at hv'
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv'; exact Finset.mem_coe.mp z.2
  · let q := p.dropUntil v hv
    have hS₀ : q.support.toFinset ∈ (subtreeSets T).filter (fun S ↦ v ∈ S ∧ w ∈ S) := by
      simp only [Finset.mem_filter, mem_subtreeSets_iff, isSubtreeSet_iff, List.mem_toFinset]
      refine ⟨?_, Walk.start_mem_support q, Walk.end_mem_support q⟩
      rw [show (q.support.toFinset : Set V) = {z | z ∈ q.support} from by ext z; simp]
      exact q.connected_induce_support
    rw [← heq] at hS₀
    exact notMem_dropUntil_start hp hv huv.symm (by simpa using (Finset.mem_filter.mp hS₀).2.1)

/-- Attaching a nontrivial tree `X` at `w` makes `f_{T'}(v)` strictly exceed `f_{T'}(u)` whenever
`f_T(u) ≤ f_T(v)`, `u ≠ v`, and `v` lies on the path from `u` to `w`. -/
theorem IsTree.subtreeCountAt_wedgeGraph_lt_of_mem_path [Fintype V] [Fintype VX]
    {T : SimpleGraph V} (hT : T.IsTree) {X : SimpleGraph VX} (hX : X.IsTree)
    (hcard : 2 ≤ Fintype.card VX) {u v w : V} (huv : u ≠ v)
    (hle : subtreeCountAt T u ≤ subtreeCountAt T v)
    (hpath : ∃ p : T.Walk u w, p.IsPath ∧ v ∈ p.support)
    (rX : VX) [Fintype {y : VX // y ≠ rX}] :
    subtreeCountAt (wedgeGraph T X w rX) (Sum.inl u) <
      subtreeCountAt (wedgeGraph T X w rX) (Sum.inl v) := by
  obtain ⟨p, hp, hv⟩ := hpath
  have hcont := IsTree.subtreeCountContaining_lt_of_mem_path hT huv hp hv
  have hm : 2 ≤ subtreeCountAt X rX := le_trans hcard (IsTree.card_le_subtreeCountAt hX rX)
  rw [subtreeCountAt_wedgeGraph_inl, subtreeCountAt_wedgeGraph_inl]
  have hu := subtreeCountAt_eq_containing_add_avoiding T u w
  have hv_eq := subtreeCountAt_eq_containing_add_avoiding T v w
  zify at hle hcont hm hu hv_eq ⊢; nlinarith

/-- Adding a pendant vertex at `w` makes `f_{T'}(v)` strictly exceed `f_{T'}(u)` whenever
`f_T(u) ≤ f_T(v)`, `u ≠ v`, and `v` lies on the path from `u` to `w`. -/
theorem IsTree.subtreeCountAt_addPendant_lt_of_mem_path [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v w : V} (huv : u ≠ v) (hle : subtreeCountAt T u ≤ subtreeCountAt T v)
    (hpath : ∃ p : T.Walk u w, p.IsPath ∧ v ∈ p.support) :
    subtreeCountAt (wedgeGraph T (pathGraph 2) w (0 : Fin 2)) (Sum.inl u) <
      subtreeCountAt (wedgeGraph T (pathGraph 2) w (0 : Fin 2)) (Sum.inl v) :=
  IsTree.subtreeCountAt_wedgeGraph_lt_of_mem_path hT (isTree_pathGraph.mpr (by omega))
    (by simp) huv hle hpath (0 : Fin 2)

end LeafAndAddition

/-! ### 4. Branch Rerouting Surgery -/

section RerouteEdges

variable {V : Type*}

/-- Reroutes the edges between `u` and elements of `S` to become edges incident to `v` instead
(when `u ≠ v` and `v ∉ S`), leaving all other edges unchanged. -/
def rerouteEdges (G : SimpleGraph V) (u v : V) (S : Finset V) : SimpleGraph V where
  Adj a b :=
    (u ≠ v ∧ v ∉ S ∧
      ((G.Adj a b ∧ ¬(a = u ∧ b ∈ S) ∧ ¬(b = u ∧ a ∈ S)) ∨
        (a = v ∧ b ∈ S ∧ G.Adj u b) ∨ (b = v ∧ a ∈ S ∧ G.Adj u a))) ∨
    (¬(u ≠ v ∧ v ∉ S) ∧ G.Adj a b)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨_, hvS, (⟨hG, _⟩ | ⟨rfl, haS, _⟩ | ⟨rfl, haS, _⟩)⟩ | ⟨_, hG⟩
    · exact G.loopless.irrefl a hG
    · exact hvS haS
    · exact hvS haS
    · exact G.loopless.irrefl a hG⟩

/-- Definitional unfolding of `rerouteEdges` adjacency. -/
lemma rerouteEdges_def (G : SimpleGraph V) (u v : V) (S : Finset V) (a b : V) :
    (rerouteEdges G u v S).Adj a b ↔
      (u ≠ v ∧ v ∉ S ∧
        ((G.Adj a b ∧ ¬(a = u ∧ b ∈ S) ∧ ¬(b = u ∧ a ∈ S)) ∨
          (a = v ∧ b ∈ S ∧ G.Adj u b) ∨ (b = v ∧ a ∈ S ∧ G.Adj u a))) ∨
      (¬(u ≠ v ∧ v ∉ S) ∧ G.Adj a b) := Iff.rfl

private lemma rerouteEdges_adj_iff {G : SimpleGraph V} {u v : V} {S : Finset V}
    (huv : u ≠ v) (hvS : v ∉ S) (a b : V) :
    (rerouteEdges G u v S).Adj a b ↔
      (G.Adj a b ∧ ¬(a = u ∧ b ∈ S) ∧ ¬(b = u ∧ a ∈ S)) ∨
        (a = v ∧ b ∈ S ∧ G.Adj u b) ∨ (b = v ∧ a ∈ S ∧ G.Adj u a) := by
  rw [rerouteEdges_def]; constructor <;> intro h <;> tauto

/-- Union of the branch sets of `u` in `T` corresponding to neighbors `w ∈ S`. -/
def rerouteBranchSet (T : SimpleGraph V) (u : V) (S : Finset V) : Set V :=
  ⋃ w ∈ S, branchSet T u w

/-- Definitional unfolding of `rerouteBranchSet`. -/
lemma rerouteBranchSet_def (T : SimpleGraph V) (u : V) (S : Finset V) :
    rerouteBranchSet T u S = ⋃ w ∈ S, branchSet T u w := rfl

/-- Core vertex set remaining after deleting the branches of `u` indexed by `S`. -/
def rerouteCore (T : SimpleGraph V) (u : V) (S : Finset V) : Set V :=
  (rerouteBranchSet T u S)ᶜ

/-- Definitional unfolding of `rerouteCore`. -/
lemma rerouteCore_def (T : SimpleGraph V) (u : V) (S : Finset V) :
    rerouteCore T u S = (rerouteBranchSet T u S)ᶜ := rfl

/-- Tree formed by `u` (represented as `none`) together with the branches in `rerouteBranchSet`. -/
def rerouteBranchGraph (T : SimpleGraph V) (u : V) (S : Finset V) :
    SimpleGraph (Option (rerouteBranchSet T u S)) where
  Adj a b := match a, b with
    | none, none => False
    | none, some y => T.Adj u y.1
    | some x, none => T.Adj u x.1
    | some x, some y => T.Adj x.1 y.1
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    cases a with | none => exact h | some x => exact T.loopless.irrefl x.1 h⟩

/-- Definitional unfolding of `rerouteBranchGraph` adjacency. -/
lemma rerouteBranchGraph_def (T : SimpleGraph V) (u : V) (S : Finset V)
    (a b : Option (rerouteBranchSet T u S)) :
    (rerouteBranchGraph T u S).Adj a b ↔ match a, b with
      | none, none => False
      | none, some y => T.Adj u y.1
      | some x, none => T.Adj u x.1
      | some x, some y => T.Adj x.1 y.1 := Iff.rfl

private lemma notMem_rerouteBranchSet_self (T : SimpleGraph V) (u : V) (S : Finset V) :
    u ∉ rerouteBranchSet T u S := by
  simp only [rerouteBranchSet, Set.mem_iUnion, exists_prop]
  rintro ⟨w, _, hw⟩; exact notMem_branchSet_self u w hw

/-- The root vertex `u` always belongs to `rerouteCore T u S`. -/
lemma mem_rerouteCore_self (T : SimpleGraph V) (u : V) (S : Finset V) :
    u ∈ rerouteCore T u S := notMem_rerouteBranchSet_self T u S

/-- Any vertex outside every branch `branchSet T u w` (`w ∈ S`) lies in `rerouteCore T u S`. -/
lemma mem_rerouteCore_of_notMem {T : SimpleGraph V} {u v : V} {S : Finset V}
    (hv_not : ∀ w ∈ S, v ∉ branchSet T u w) : v ∈ rerouteCore T u S := by
  simp only [rerouteCore, Set.mem_compl_iff, rerouteBranchSet, Set.mem_iUnion, exists_prop,
    not_exists, not_and]
  exact hv_not

private lemma notMem_of_mem_rerouteCore {T : SimpleGraph V} {u v : V} {S : Finset V}
    (hS : ∀ w ∈ S, T.Adj u w) (hv_not : ∀ w ∈ S, v ∉ branchSet T u w) : v ∉ S :=
  fun hvS ↦ hv_not v hvS (mem_branchSet_self (hS v hvS))

private lemma walk_mem_rerouteCore {T : SimpleGraph V} {u x : V} {S : Finset V}
    (hx : x ∈ rerouteCore T u S) {p : T.Walk u x} (hp : p.IsPath) :
    ∀ z ∈ p.support, z ∈ rerouteCore T u S := by
  classical
  intro z hz hzb; simp only [rerouteBranchSet, Set.mem_iUnion, exists_prop] at hzb
  obtain ⟨w, hwS, hzw⟩ := hzb
  have hzu : z ≠ u := fun h ↦ notMem_branchSet_self u w (h ▸ hzw)
  have hxu : x ≠ u := fun h ↦ hzu (by
    subst h; cases p with
    | nil => simpa using hz
    | cons hadj q => exact absurd q.end_mem_support ((Walk.cons_isPath_iff hadj q).mp hp).2)
  obtain ⟨_, hwu, hr⟩ := hzw
  have hzx := reachable_compl_of_walk_notMem (p.dropUntil z hz)
    (notMem_dropUntil_start hp hz hzu) hzu hxu
  exact hx (Set.mem_iUnion₂.mpr ⟨w, hwS, ⟨hxu, hwu, hr.trans hzx⟩⟩)

/-- The core induced subgraph `T[rerouteCore T u S]` of a tree `T` is a tree. -/
theorem isTree_induce_rerouteCore {T : SimpleGraph V} (hT : T.IsTree) (u : V) (S : Finset V) :
    (T.induce (rerouteCore T u S)).IsTree := by
  classical
  have hu := mem_rerouteCore_self T u S
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨u, hu⟩⟩⟩, hT.isAcyclic.induce _⟩
  have reach_u : ∀ x : rerouteCore T u S,
      (T.induce (rerouteCore T u S)).Reachable ⟨u, hu⟩ x := fun x ↦
    let p := (hT.connected u x.1).some.toPath
    ⟨p.val.induce _ (walk_mem_rerouteCore x.2 p.property)⟩
  exact (reach_u a).symm.trans (reach_u b)

/-- The branch tree `rerouteBranchGraph T u S` is a tree whenever `S` consists of neighbors of
`u`. -/
theorem isTree_rerouteBranchGraph {T : SimpleGraph V} (hT : T.IsTree) {u : V} {S : Finset V}
    (hS : ∀ w ∈ S, T.Adj u w) : (rerouteBranchGraph T u S).IsTree := by
  classical
  let U := insert u (rerouteBranchSet T u S)
  let e : rerouteBranchGraph T u S ≃g T.induce U :=
    { toEquiv :=
        { toFun := fun | none => ⟨u, Set.mem_insert u _⟩
                       | some x => ⟨x.1, Set.mem_insert_of_mem u x.2⟩,
          invFun := fun ⟨x, hx⟩ ↦
            if hxu : x = u then none else some ⟨x, (Set.mem_insert_iff.mp hx).resolve_left hxu⟩,
          left_inv := fun
            | none => by simp
            | some x => by
              have hxu : x.1 ≠ u := fun h ↦ by
                have hx' : x.1 ∈ rerouteBranchSet T u S := x.2
                rw [h] at hx'
                exact notMem_rerouteBranchSet_self T u S hx'
              simp [hxu],
          right_inv := fun ⟨x, hx⟩ ↦ by by_cases hxu : x = u <;> simp [hxu] },
      map_rel_iff' := fun {a b} ↦ by
        cases a <;> cases b <;> simp [rerouteBranchGraph, adj_comm] }
  rw [e.isTree_iff]
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨u, Set.mem_insert u _⟩⟩⟩, hT.isAcyclic.induce _⟩
  have reach_u : ∀ x : U, (T.induce U).Reachable ⟨u, Set.mem_insert u _⟩ x := by
    rintro ⟨x, hx⟩; rcases Set.mem_insert_iff.mp hx with rfl | hxB
    · exact Reachable.refl _
    · simp only [rerouteBranchSet, Set.mem_iUnion, exists_prop] at hxB
      obtain ⟨w, hwS, hxw⟩ := hxB
      have hbw := IsTree.isTree_induce_branchSet hT (hS w hwS)
      have hwU : w ∈ U := Set.mem_insert_of_mem u
        (Set.mem_iUnion₂.mpr ⟨w, hwS, mem_branchSet_self (hS w hwS)⟩)
      have hadj : (T.induce U).Adj ⟨u, Set.mem_insert u _⟩ ⟨w, hwU⟩ := hS w hwS
      have hinc : branchSet T u w ≤ U := fun y hy ↦
        Set.mem_insert_of_mem u (Set.mem_iUnion₂.mpr ⟨w, hwS, hy⟩)
      exact hadj.reachable.trans ((hbw.connected ⟨w, mem_branchSet_self (hS w hwS)⟩
        ⟨x, hxw⟩).map (T.induceHomOfLE hinc).toHom)
  exact (reach_u a).symm.trans (reach_u b)

/-- Canonical bijection splitting `V` into the core `rerouteCore T u S` and branch vertices
`rerouteBranchSet T u S`. -/
noncomputable def rerouteWedgeEquiv (T : SimpleGraph V) (u : V) (S : Finset V) :
    V ≃ WedgeVert (rerouteCore T u S) (Option (rerouteBranchSet T u S)) none := by
  classical
  exact
    { toFun := fun x ↦
        if hx : x ∈ rerouteCore T u S then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨some ⟨x, Set.notMem_compl_iff.mp hx⟩, Option.some_ne_none _⟩
      invFun := fun
        | Sum.inl x => x.1
        | Sum.inr ⟨none, h⟩ => absurd rfl h
        | Sum.inr ⟨some y, _⟩ => y.1
      left_inv := fun x ↦ by by_cases hx : x ∈ rerouteCore T u S <;> simp [hx]
      right_inv := fun
        | Sum.inl ⟨x, hx⟩ => by simp [hx]
        | Sum.inr ⟨none, h⟩ => (h rfl).elim
        | Sum.inr ⟨some y, _⟩ => by
          have hnot : y.1 ∉ rerouteCore T u S := Set.notMem_compl_iff.mpr y.2; simp [hnot] }

/-- `T` is isomorphic to the wedge of `T[rerouteCore T u S]` and `rerouteBranchGraph T u S`
attached at `u`. -/
noncomputable def isoWedgeGraphOfRerouteCore (T : SimpleGraph V) (u : V) (S : Finset V) :
    T ≃g wedgeGraph (T.induce (rerouteCore T u S)) (rerouteBranchGraph T u S)
      ⟨u, mem_rerouteCore_self T u S⟩ none where
  toEquiv := rerouteWedgeEquiv T u S
  map_rel_iff' {a b} := by
    classical
    have hcb : ∀ {x y : V} (hx : x ∈ rerouteCore T u S) (hy : y ∉ rerouteCore T u S),
        (⟨x, hx⟩ : rerouteCore T u S) = ⟨u, mem_rerouteCore_self T u S⟩ ∧
          (rerouteBranchGraph T u S).Adj none (some ⟨y, Set.notMem_compl_iff.mp hy⟩) ↔
          T.Adj x y := fun {x y} hx hy ↦ by
      refine ⟨fun ⟨hxu, h⟩ ↦ ?_, fun hxy ↦ ?_⟩
      · have h' : x = u := Subtype.ext_iff.mp hxu; subst h'; exact h
      · have hxu : x = u := by
          by_contra hne
          obtain ⟨w, hwS, hyw⟩ := Set.mem_iUnion₂.mp (Set.notMem_compl_iff.mp hy)
          exact hx (Set.mem_iUnion₂.mpr ⟨w, hwS, mem_branchSet_of_adj hyw hxy.symm hne⟩)
        exact ⟨Subtype.ext hxu, hxu ▸ hxy⟩
    by_cases ha : a ∈ rerouteCore T u S <;> by_cases hb : b ∈ rerouteCore T u S
    · simp only [rerouteWedgeEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]; exact Iff.rfl
    · simp only [rerouteWedgeEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]; exact hcb ha hb
    · simp only [rerouteWedgeEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]
      exact (SimpleGraph.adj_comm _ _ _).trans ((hcb hb ha).trans (SimpleGraph.adj_comm _ _ _))
    · simp only [rerouteWedgeEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]; exact Iff.rfl

/-- Evaluation of `isoWedgeGraphOfRerouteCore` on a vertex inside `rerouteCore T u S`. -/
lemma isoWedgeGraphOfRerouteCore_apply_mem {T : SimpleGraph V} {u : V} {S : Finset V}
    {x : V} (hx : x ∈ rerouteCore T u S) :
    isoWedgeGraphOfRerouteCore T u S x = Sum.inl ⟨x, hx⟩ := by
  classical simp [isoWedgeGraphOfRerouteCore, rerouteWedgeEquiv, hx]

/-- `rerouteEdges T u v S` is isomorphic to the wedge of `T[rerouteCore T u S]` and
`rerouteBranchGraph T u S` attached at `v`. -/
noncomputable def rerouteEdgesIsoWedgeGraph {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (huv : u ≠ v) {S : Finset V} (hS : ∀ w ∈ S, T.Adj u w)
    (hv_not : ∀ w ∈ S, v ∉ branchSet T u w) :
    rerouteEdges T u v S ≃g
      wedgeGraph (T.induce (rerouteCore T u S)) (rerouteBranchGraph T u S)
        ⟨v, mem_rerouteCore_of_notMem hv_not⟩ none where
  toEquiv := rerouteWedgeEquiv T u S
  map_rel_iff' {a b} := by
    classical
    have hvS : v ∉ S := fun h ↦ hv_not v h (mem_branchSet_self (hS v h))
    have hnotS : ∀ x ∈ rerouteCore T u S, x ∉ S := fun x hx hxS ↦
      hx (Set.mem_iUnion₂.mpr ⟨x, hxS, mem_branchSet_self (hS x hxS)⟩)
    have hne_uv : ∀ x ∈ rerouteBranchSet T u S, x ≠ u ∧ x ≠ v := fun x hx ↦
      ⟨fun h ↦ notMem_rerouteBranchSet_self T u S (h ▸ hx),
       fun h ↦ mem_rerouteCore_of_notMem hv_not (h ▸ hx)⟩
    have hmem_S : ∀ x ∈ rerouteBranchSet T u S, T.Adj u x → x ∈ S := fun x hx hux ↦ by
      obtain ⟨w, hwS, hxw⟩ := Set.mem_iUnion₂.mp hx
      rwa [IsTree.eq_of_mem_branchSet_of_adj hT (hS w hwS) hxw hux]
    have hnot_adj : ∀ x ∈ rerouteCore T u S, x ≠ u →
        ∀ y ∈ rerouteBranchSet T u S, ¬T.Adj x y := fun x hx hxu y hy hxy ↦ by
      obtain ⟨w, hwS, hyw⟩ := Set.mem_iUnion₂.mp hy
      exact hx (Set.mem_iUnion₂.mpr ⟨w, hwS, mem_branchSet_of_adj hyw hxy.symm hxu⟩)
    have hcb : ∀ {x y : V} (hx : x ∈ rerouteCore T u S) (hy : y ∉ rerouteCore T u S),
        (⟨x, hx⟩ : rerouteCore T u S) = ⟨v, mem_rerouteCore_of_notMem hv_not⟩ ∧
          (rerouteBranchGraph T u S).Adj none (some ⟨y, Set.notMem_compl_iff.mp hy⟩) ↔
          (rerouteEdges T u v S).Adj x y := fun {x y} hx hy ↦ by
      have hyB := Set.notMem_compl_iff.mp hy
      rw [rerouteEdges_def]
      refine ⟨fun ⟨hxv, hux⟩ ↦ Or.inl ⟨huv, hvS, Or.inr (Or.inl ⟨congrArg Subtype.val hxv,
        hmem_S y hyB hux, hux⟩)⟩, ?_⟩
      rintro (⟨_, _, (⟨hxy, h1, _⟩ | ⟨rfl, _, huy⟩ | ⟨rfl, _, _⟩)⟩ | ⟨h, _⟩)
      · by_cases hxu : x = u
        · subst hxu; exact (h1 ⟨rfl, hmem_S y hyB hxy⟩).elim
        · exact (hnot_adj x hx hxu y hyB hxy).elim
      · exact ⟨rfl, huy⟩
      · exact ((hne_uv y hyB).2 rfl).elim
      · exact (h ⟨huv, hvS⟩).elim
    by_cases ha : a ∈ rerouteCore T u S <;> by_cases hb : b ∈ rerouteCore T u S
    · simp only [rerouteWedgeEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]; rw [rerouteEdges_def]
      refine ⟨fun h ↦ Or.inl ⟨huv, hvS, Or.inl ⟨h, fun h' ↦ hnotS b hb h'.2,
        fun h' ↦ hnotS a ha h'.2⟩⟩, ?_⟩
      rintro (⟨_, _, (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩)⟩ | ⟨h, _⟩)
      · exact h
      · exact (hnotS b hb h).elim
      · exact (hnotS a ha h).elim
      · exact (h ⟨huv, hvS⟩).elim
    · simp only [rerouteWedgeEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]; exact hcb ha hb
    · simp only [rerouteWedgeEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]
      exact (SimpleGraph.adj_comm _ _ _).trans ((hcb hb ha).trans (SimpleGraph.adj_comm _ _ _))
    · have haB := Set.notMem_compl_iff.mp ha; have hbB := Set.notMem_compl_iff.mp hb
      simp only [rerouteWedgeEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]; rw [rerouteEdges_def]
      refine ⟨fun h ↦ Or.inl ⟨huv, hvS, Or.inl ⟨h, fun h' ↦ (hne_uv a haB).1 h'.1,
        fun h' ↦ (hne_uv b hbB).1 h'.1⟩⟩, ?_⟩
      rintro (⟨_, _, (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩ | ⟨h, _⟩)
      · exact h
      · exact ((hne_uv a haB).2 h).elim
      · exact ((hne_uv b hbB).2 h).elim
      · exact (h ⟨huv, hvS⟩).elim

/-- Rerouting a subset `S` of branches of `u` to `v` (outside those branches) preserves being a
tree. -/
theorem isTree_rerouteEdges {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : u ≠ v)
    {S : Finset V} (hS : ∀ w ∈ S, T.Adj u w) (hv_not : ∀ w ∈ S, v ∉ branchSet T u w) :
    (rerouteEdges T u v S).IsTree :=
  (rerouteEdgesIsoWedgeGraph hT huv hS hv_not).isTree_iff.mpr
    (isTree_wedgeGraph (isTree_induce_rerouteCore hT u S) (isTree_rerouteBranchGraph hT hS) _ none)

private lemma two_le_card_option_rerouteBranchSet {T : SimpleGraph V} {u : V}
    {S : Finset V} (hS_ne : S.Nonempty) (hS : ∀ w ∈ S, T.Adj u w)
    [Fintype (Option (rerouteBranchSet T u S))] :
    2 ≤ Fintype.card (Option (rerouteBranchSet T u S)) := by
  obtain ⟨w, hwS⟩ := hS_ne
  let _ : Nontrivial (Option (rerouteBranchSet T u S)) :=
    ⟨⟨none, some ⟨w, Set.mem_iUnion₂.mpr ⟨w, hwS, mem_branchSet_self (hS w hwS)⟩⟩,
      (Option.some_ne_none _).symm⟩⟩
  exact Fintype.one_lt_card

/-- If `f_A(u) < f_A(v)` in the core `A = rerouteCore T u S` and `S` is nonempty, then
rerouting `S` from `u` to `v` strictly increases `F(T)`. -/
theorem subtreeCount_lt_rerouteEdges [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) {S : Finset V} (hS_ne : S.Nonempty)
    (hS : ∀ w ∈ S, T.Adj u w) (hv_not : ∀ w ∈ S, v ∉ branchSet T u w)
    [Fintype (rerouteCore T u S)]
    (hlt : subtreeCountAt (T.induce (rerouteCore T u S)) ⟨u, mem_rerouteCore_self T u S⟩ <
      subtreeCountAt (T.induce (rerouteCore T u S)) ⟨v, mem_rerouteCore_of_notMem hv_not⟩) :
    subtreeCount T < subtreeCount (rerouteEdges T u v S) := by
  classical
  rw [Iso.subtreeCount_eq (isoWedgeGraphOfRerouteCore T u S),
    Iso.subtreeCount_eq (rerouteEdgesIsoWedgeGraph hT huv hS hv_not)]
  exact subtreeCount_wedgeGraph_lt_of_subtreeCountAt_lt (T.induce (rerouteCore T u S))
    (isTree_rerouteBranchGraph hT hS) (two_le_card_option_rerouteBranchSet hS_ne hS) none hlt

/-- Symmetrically, if `f_A(v) < f_A(u)` in the core `A = rerouteCore T u S` and `S` is nonempty,
then rerouting `S` from `u` to `v` strictly decreases `F(T)`. -/
theorem rerouteEdges_subtreeCount_lt [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) {S : Finset V} (hS_ne : S.Nonempty)
    (hS : ∀ w ∈ S, T.Adj u w) (hv_not : ∀ w ∈ S, v ∉ branchSet T u w)
    [Fintype (rerouteCore T u S)]
    (hlt : subtreeCountAt (T.induce (rerouteCore T u S)) ⟨v, mem_rerouteCore_of_notMem hv_not⟩ <
      subtreeCountAt (T.induce (rerouteCore T u S)) ⟨u, mem_rerouteCore_self T u S⟩) :
    subtreeCount (rerouteEdges T u v S) < subtreeCount T := by
  classical
  rw [Iso.subtreeCount_eq (isoWedgeGraphOfRerouteCore T u S),
    Iso.subtreeCount_eq (rerouteEdgesIsoWedgeGraph hT huv hS hv_not)]
  exact subtreeCount_wedgeGraph_lt_of_subtreeCountAt_lt (T.induce (rerouteCore T u S))
    (isTree_rerouteBranchGraph hT hS) (two_le_card_option_rerouteBranchSet hS_ne hS) none hlt

private lemma not_adj_of_mem_of_notMem_branchSet {T : SimpleGraph V} {u v w : V}
    (huv : u ≠ v) (huw : T.Adj u w) (hv_not : v ∉ branchSet T u w) : ¬T.Adj v w := fun hvw ↦
  hv_not (mem_branchSet_of_adj (mem_branchSet_self huw) hvw.symm huv.symm)

/-- Rerouting `S` from `u` to `v` preserves the degree of every vertex `x ∉ {u, v}`. -/
theorem degree_rerouteEdges_of_ne {T : SimpleGraph V}
    {u v x : V} (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) {S : Finset V}
    (hS : ∀ w ∈ S, T.Adj u w) (hv_not : ∀ w ∈ S, v ∉ branchSet T u w)
    [Fintype ((rerouteEdges T u v S).neighborSet x)] [Fintype (T.neighborSet x)] :
    (rerouteEdges T u v S).degree x = T.degree x := by
  classical
  have hvS := notMem_of_mem_rerouteCore hS hv_not
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine (Fintype.card_congr ?_).symm
  by_cases hxS : x ∈ S
  · have hux := hS x hxS; have hvx := not_adj_of_mem_of_notMem_branchSet huv hux (hv_not x hxS)
    refine Equiv.subtypeEquiv (Equiv.swap u v) fun y ↦ ?_
    simp only [mem_neighborSet, rerouteEdges_adj_iff huv hvS]
    by_cases hyu : y = u
    · rw [hyu, Equiv.swap_apply_left]
      refine ⟨fun _ ↦ Or.inr (Or.inr ⟨rfl, hxS, hux⟩), fun h ↦ ?_⟩
      rcases h with ⟨hxv', _, _⟩ | ⟨hxv', _, _⟩ | ⟨_, _, hux'⟩
      · exact absurd hxv'.symm hvx
      · exact absurd hxv' hxv
      · exact hux'.symm
    · by_cases hyv : y = v
      · rw [hyv, Equiv.swap_apply_right]
        refine ⟨fun h ↦ absurd h.symm hvx, fun h ↦ ?_⟩
        rcases h with ⟨_, _, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd ⟨rfl, hxS⟩ h2
        · exact absurd h hxv
        · exact absurd h huv
      · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]
        exact ⟨fun h ↦ Or.inl ⟨h, fun h' ↦ hxu h'.1, fun h' ↦ hyu h'.1⟩,
          by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
             · exact h
             · exact (hxv h).elim
             · exact (hyv h).elim⟩
  · refine Equiv.subtypeEquiv (Equiv.refl _) fun y ↦ ?_
    simp only [mem_neighborSet, rerouteEdges_adj_iff huv hvS, Equiv.refl_apply]
    exact ⟨fun h ↦ Or.inl ⟨h, fun h' ↦ hxu h'.1, fun h' ↦ hxS h'.2⟩, by
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩)
      · exact h
      · exact (hxv h).elim
      · exact (hxS h).elim⟩

/-- Rerouting `S` from `u` to `v` reduces the degree of `u` by `|S|`. -/
theorem degree_rerouteEdges_u {T : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {S : Finset V} (hS : ∀ w ∈ S, T.Adj u w) (hv_not : ∀ w ∈ S, v ∉ branchSet T u w)
    [Fintype ((rerouteEdges T u v S).neighborSet u)] [Fintype (T.neighborSet u)] :
    (rerouteEdges T u v S).degree u = T.degree u - S.card := by
  classical
  have hvS := notMem_of_mem_rerouteCore hS hv_not
  have huS : u ∉ S := fun h ↦ T.ne_of_adj (hS u h) rfl
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hsub : S ⊆ T.neighborFinset u := fun w hw ↦ (mem_neighborFinset T u w).mpr (hS w hw)
  have hEq : (rerouteEdges T u v S).neighborFinset u = T.neighborFinset u \ S := by
    ext y; simp only [mem_neighborFinset, Finset.mem_sdiff, rerouteEdges_adj_iff huv hvS]
    constructor
    · rintro (⟨h, h1, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩)
      · exact ⟨h, fun hyS ↦ h1 ⟨trivial, hyS⟩⟩
      · exact (huv h).elim
      · exact (huS h).elim
    · exact fun ⟨hy, hyS⟩ ↦ Or.inl ⟨hy, fun h ↦ hyS h.2, fun h ↦ huS h.2⟩
  rw [hEq, Finset.card_sdiff_of_subset hsub]

/-- Rerouting `S` from `u` to `v` increases the degree of `v` by `|S|`. -/
theorem degree_rerouteEdges_v {T : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {S : Finset V} (hS : ∀ w ∈ S, T.Adj u w) (hv_not : ∀ w ∈ S, v ∉ branchSet T u w)
    [Fintype ((rerouteEdges T u v S).neighborSet v)] [Fintype (T.neighborSet v)] :
    (rerouteEdges T u v S).degree v = T.degree v + S.card := by
  classical
  have hvS := notMem_of_mem_rerouteCore hS hv_not
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hdisj : Disjoint (T.neighborFinset v) S := Finset.disjoint_left.mpr fun w hw hwS ↦
    not_adj_of_mem_of_notMem_branchSet huv (hS w hwS) (hv_not w hwS)
      ((mem_neighborFinset T v w).mp hw)
  have hEq : (rerouteEdges T u v S).neighborFinset v = T.neighborFinset v ∪ S := by
    ext y; simp only [mem_neighborFinset, Finset.mem_union, rerouteEdges_adj_iff huv hvS]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, hyS, _⟩ | ⟨rfl, hvS', _⟩)
      · exact Or.inl h
      · exact Or.inr hyS
      · exact (hvS hvS').elim
    · rintro (hy | hyS)
      · exact Or.inl ⟨hy, fun h ↦ huv h.1.symm, fun h ↦ hvS h.2⟩
      · exact Or.inr (Or.inl ⟨trivial, hyS, hS y hyS⟩)
  rw [hEq, Finset.card_union_of_disjoint hdisj]

/-- If `u` and `v` belong to the same part `V₁` of a `(p, q)`-bipartition `(V₁, V₂)` of `G`,
then `rerouteEdges G u v S` still has a `(p, q)`-bipartition `(V₁, V₂)`. -/
theorem hasBipartitionSize_rerouteEdges {G : SimpleGraph V} {u v : V} {S : Finset V} {p q : ℕ}
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hcov : (V₁ : Set V) ∪ (V₂ : Set V) = Set.univ)
    (h1 : V₁.card = p) (h2 : V₂.card = q) (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V))
    (hu : u ∈ V₁) (hv : v ∈ V₁) : HasBipartitionSize (rerouteEdges G u v S) p q := by
  refine ⟨V₁, V₂, hdisj, hcov, h1, h2, hbip.1, fun a b hab ↦ ?_⟩
  rw [rerouteEdges_def] at hab
  rcases hab with ⟨_, _, (⟨hG, _⟩ | ⟨rfl, _, hub⟩ | ⟨rfl, _, hua⟩)⟩ | ⟨_, hG⟩
  · exact hbip.mem_of_adj hG
  · rcases hbip.mem_of_adj hub with ⟨_, hb2⟩ | ⟨hu2, _⟩
    · exact Or.inl ⟨Finset.mem_coe.mpr hv, hb2⟩
    · exact (Finset.disjoint_left.mp hdisj hu (Finset.mem_coe.mp hu2)).elim
  · rcases hbip.mem_of_adj hua with ⟨_, ha2⟩ | ⟨hu2, _⟩
    · exact Or.inr ⟨ha2, Finset.mem_coe.mpr hv⟩
    · exact (Finset.disjoint_left.mp hdisj hu (Finset.mem_coe.mp hu2)).elim
  · exact hbip.mem_of_adj hG

private lemma disjoint_rerouteBranchSet_of_notMem {T : SimpleGraph V}
    {u v : V} (huv : u ≠ v) {S₁ S₂ : Finset V}
    (hS₁ : ∀ w ∈ S₁, T.Adj u w ∧ v ∉ branchSet T u w)
    (hS₂ : ∀ z ∈ S₂, T.Adj v z ∧ u ∉ branchSet T v z) :
    Disjoint (rerouteBranchSet T u S₁) (rerouteBranchSet T v S₂) := by
  classical
  rw [Set.disjoint_left]; rintro x hx₁ hx₂
  simp only [rerouteBranchSet, Set.mem_iUnion, exists_prop] at hx₁ hx₂
  obtain ⟨w, hwS, hxw⟩ := hx₁; obtain ⟨z, hzS, hxz⟩ := hx₂
  obtain ⟨hxv, hzv, ⟨q⟩⟩ := hxz
  let qT : T.Walk z x := q.map (Embedding.induce (G := T) ({v}ᶜ : Set V)).toHom
  have hv_not_q : v ∉ qT.support := notMem_map_induce_compl _
  let r : T.Walk v x := Walk.cons (hS₂ z hzS).1 qT
  by_cases hu_r : u ∈ r.support
  · have hu_q : u ∈ qT.support :=
      (List.mem_cons.mp (Walk.support_cons (hS₂ z hzS).1 qT ▸ hu_r)).resolve_left huv
    have hzx := reachable_compl_of_walk_notMem (qT.takeUntil u hu_q)
      (fun h ↦ hv_not_q (Walk.support_takeUntil_subset_support qT hu_q h)) hzv huv
    exact (hS₂ z hzS).2 ⟨huv, hzv, hzx⟩
  · have hvx := reachable_compl_of_walk_notMem r hu_r huv.symm
      (fun h ↦ notMem_branchSet_self u w (h ▸ hxw))
    obtain ⟨_, hwu, hrx⟩ := hxw
    exact (hS₁ w hwS).2 ⟨huv.symm, hwu, hrx.trans hvx.symm⟩

private lemma reroute_side_lt [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) {S₁ S₂ : Finset V}
    (hS₁_ne : S₁.Nonempty) (hS₁ : ∀ w ∈ S₁, T.Adj u w ∧ v ∉ branchSet T u w)
    (hS₂_ne : S₂.Nonempty) (hS₂ : ∀ z ∈ S₂, T.Adj v z ∧ u ∉ branchSet T v z)
    [Fintype (rerouteCore T u S₁ ∩ rerouteCore T v S₂ : Set V)]
    (hu₁₂ : u ∈ rerouteCore T u S₁ ∩ rerouteCore T v S₂)
    (hv₁₂ : v ∈ rerouteCore T u S₁ ∩ rerouteCore T v S₂)
    (hle : subtreeCountAt (T.induce (rerouteCore T u S₁ ∩ rerouteCore T v S₂)) ⟨u, hu₁₂⟩ ≤
      subtreeCountAt (T.induce (rerouteCore T u S₁ ∩ rerouteCore T v S₂)) ⟨v, hv₁₂⟩) :
    subtreeCount T < subtreeCount (rerouteEdges T u v S₁) := by
  classical
  have hdisj := disjoint_rerouteBranchSet_of_notMem huv hS₁ hS₂
  let A₁ := rerouteCore T u S₁; let A₂ := rerouteCore T v S₂; let T₁ := T.induce A₁
  have hT₁ := isTree_induce_rerouteCore hT u S₁
  let u₁ : A₁ := ⟨u, mem_rerouteCore_self T u S₁⟩
  let v₁ : A₁ := ⟨v, mem_rerouteCore_of_notMem (fun w hw ↦ (hS₁ w hw).2)⟩
  let S₂' : Finset A₁ := Finset.univ.filter (fun x : A₁ ↦ x.1 ∈ S₂)
  have hS₂'_ne : S₂'.Nonempty := by
    obtain ⟨z, hz⟩ := hS₂_ne
    exact ⟨⟨z, Set.disjoint_right.mp hdisj (Set.mem_iUnion₂.mpr
      ⟨z, hz, mem_branchSet_self (hS₂ z hz).1⟩)⟩, by simp [S₂', hz]⟩
  have hS₂'_adj : ∀ z ∈ S₂', T₁.Adj v₁ z := fun z hz ↦ (hS₂ z.1 (Finset.mem_filter.mp hz).2).1
  have hcore_eq : ∀ x : A₁, x ∈ rerouteCore T₁ v₁ S₂' ↔ x.1 ∈ A₁ ∩ A₂ := fun x ↦ by
    refine ⟨fun hx ↦ ⟨x.2, fun hxB ↦ ?_⟩, fun hx hxB ↦ ?_⟩
    · obtain ⟨z, hzS, hxz⟩ := Set.mem_iUnion₂.mp hxB
      have hzA₁ : z ∈ rerouteCore T u S₁ := Set.disjoint_right.mp hdisj
        (Set.mem_iUnion₂.mpr ⟨z, hzS, mem_branchSet_self (hS₂ z hzS).1⟩)
      have hzS₂' : (⟨z, hzA₁⟩ : A₁) ∈ S₂' := by simp [S₂', hzS]
      exact hx (Set.mem_iUnion₂.mpr ⟨⟨z, hzA₁⟩, hzS₂',
        (mem_branchSet_induce_iff_of_connected hT hT₁.connected v₁.2 hzA₁ x.2).mpr hxz⟩)
    · obtain ⟨z, hzS₂', hxz⟩ := Set.mem_iUnion₂.mp hxB
      have hzS : z.1 ∈ S₂ := (Finset.mem_filter.mp hzS₂').2
      exact hx.2 (Set.mem_iUnion₂.mpr ⟨z.1, hzS,
        (mem_branchSet_induce_iff_of_connected hT hT₁.connected v₁.2 z.2 x.2).mp hxz⟩)
  let e₁₂ : T₁.induce (rerouteCore T₁ v₁ S₂') ≃g T.induce (A₁ ∩ A₂) :=
    induceInduceIso T fun w ↦ ⟨fun h ↦ ⟨h.1, (hcore_eq ⟨w, h.1⟩).mpr h⟩,
      fun ⟨hw, h⟩ ↦ (hcore_eq ⟨w, hw⟩).mp h⟩
  have hle_C : subtreeCountAt (T₁.induce (rerouteCore T₁ v₁ S₂')) ⟨u₁, (hcore_eq u₁).mpr hu₁₂⟩ ≤
      subtreeCountAt (T₁.induce (rerouteCore T₁ v₁ S₂')) ⟨v₁, (hcore_eq v₁).mpr hv₁₂⟩ := by
    rwa [Iso.subtreeCountAt_eq e₁₂, Iso.subtreeCountAt_eq e₁₂]
  have hwedge := IsTree.subtreeCountAt_wedgeGraph_lt_of_le
    (isTree_induce_rerouteCore hT₁ v₁ S₂') (isTree_rerouteBranchGraph hT₁ hS₂'_adj)
    (two_le_card_option_rerouteBranchSet hS₂'_ne hS₂'_adj)
    (fun h ↦ huv (congrArg (fun p ↦ p.1.1) h).symm) none hle_C
  have hT₁_lt : subtreeCountAt T₁ u₁ < subtreeCountAt T₁ v₁ := by
    rw [Iso.subtreeCountAt_eq (isoWedgeGraphOfRerouteCore T₁ v₁ S₂') u₁,
      Iso.subtreeCountAt_eq (isoWedgeGraphOfRerouteCore T₁ v₁ S₂') v₁,
      isoWedgeGraphOfRerouteCore_apply_mem ((hcore_eq u₁).mpr hu₁₂),
      isoWedgeGraphOfRerouteCore_apply_mem ((hcore_eq v₁).mpr hv₁₂)]
    exact hwedge
  exact subtreeCount_lt_rerouteEdges hT huv hS₁_ne (fun w hw ↦ (hS₁ w hw).1)
    (fun w hw ↦ (hS₁ w hw).2) hT₁_lt

/-- Branch-rerouting alternative: for two disjoint nonempty branch bundles `S₁` at `u` and `S₂`
at `v` (`u ≠ v`), rerouting either `S₁` to `v` or `S₂` to `u` strictly increases `F(T)`. -/
theorem IsTree.subtreeCount_lt_rerouteEdges_or [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) {S₁ S₂ : Finset V}
    (hS₁_ne : S₁.Nonempty) (hS₁ : ∀ w ∈ S₁, T.Adj u w ∧ v ∉ branchSet T u w)
    (hS₂_ne : S₂.Nonempty) (hS₂ : ∀ z ∈ S₂, T.Adj v z ∧ u ∉ branchSet T v z) :
    subtreeCount T < subtreeCount (rerouteEdges T u v S₁) ∨
      subtreeCount T < subtreeCount (rerouteEdges T v u S₂) := by
  classical
  have hu₁₂ : u ∈ rerouteCore T u S₁ ∩ rerouteCore T v S₂ :=
    ⟨mem_rerouteCore_self T u S₁, mem_rerouteCore_of_notMem (fun z hz ↦ (hS₂ z hz).2)⟩
  have hv₁₂ : v ∈ rerouteCore T u S₁ ∩ rerouteCore T v S₂ :=
    ⟨mem_rerouteCore_of_notMem (fun w hw ↦ (hS₁ w hw).2), mem_rerouteCore_self T v S₂⟩
  rcases le_total
      (subtreeCountAt (T.induce (rerouteCore T u S₁ ∩ rerouteCore T v S₂)) ⟨u, hu₁₂⟩)
      (subtreeCountAt (T.induce (rerouteCore T u S₁ ∩ rerouteCore T v S₂)) ⟨v, hv₁₂⟩)
    with hle | hle
  · exact Or.inl (reroute_side_lt hT huv hS₁_ne hS₁ hS₂_ne hS₂ hu₁₂ hv₁₂ hle)
  · right
    have heu := Iso.subtreeCountAt_eq (induceIsoOfEq T (Set.inter_comm
      (rerouteCore T u S₁) (rerouteCore T v S₂))) ⟨u, hu₁₂⟩
    have hev := Iso.subtreeCountAt_eq (induceIsoOfEq T (Set.inter_comm
      (rerouteCore T u S₁) (rerouteCore T v S₂))) ⟨v, hv₁₂⟩
    rw [heu, hev] at hle
    exact reroute_side_lt hT huv.symm hS₂_ne hS₂ hS₁_ne hS₁ ⟨hv₁₂.2, hv₁₂.1⟩ ⟨hu₁₂.2, hu₁₂.1⟩ hle

end RerouteEdges

end Papers.arxiv_1204_6152
