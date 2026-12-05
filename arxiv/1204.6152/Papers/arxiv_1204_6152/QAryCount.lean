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
# Exact Subtree Count of the `q`-ary Caterpillar `\hat{T}_n^q`

Formalizes the exact subtree count of the `q`-ary caterpillar `qAryCaterpillar n q`
(`\hat{T}_n^q`) from Section 6 (Theorem 1.4) of Li and Wang, *Further analysis on the
total number of subtrees of trees* (`arXiv:1204.6152v1`).

## Main declarations

- `qAryCaterpillarTwoIsoPathGraph`, `subtreeCount_qAryCaterpillar_two`
- `QAryHalfTailVert`, `qAryHalfTail`, `isTree_qAryHalfTail`
- `subtreeCountAt_eq_prod_neighborFinset`, `subtreeCount_deleteVertex_eq_sum_neighborFinset`,
  `subsingleton_branchSet_of_isLeaf`
- `subtreeCount_qAryCaterpillar_cleared`
- `dvd_qAryCaterpillar_num`, `subtreeCount_qAryCaterpillar`

## Source correspondence

Corresponds to the exact evaluation of `F(\hat{T}_n^q)` in Section 6 (Theorem 1.4) of
`MS.tex` (`arXiv:1204.6152v1`).

## Formalization notes

Theorem 1.4 in `MS.tex` states `q ≥ 2` without excluding `q = 2`
from the closed-form quotient formula, whose denominator `2^{q - 2} - 1` vanishes at `q = 2`
(handled here via `subtreeCount_qAryCaterpillar_two` and the cleared identity
`subtreeCount_qAryCaterpillar_cleared`). See `Errata.lean` and `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 1. Exact Subtree Count of `qAryCaterpillar n q` (`\hat{T}_n^q`) -/

section QAryCaterpillarCount

/-- Canonical isomorphism `qAryCaterpillar n 2 ≃g pathGraph (n + 2)`. -/
def qAryCaterpillarTwoIsoPathGraph (n : ℕ) : qAryCaterpillar n 2 ≃g pathGraph (n + 2) where
  toFun
    | Sum.inl i => i
    | Sum.inr ⟨_, t⟩ => Fin.elim0 t
  invFun i := Sum.inl i
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, t⟩ => Fin.elim0 t
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rcases a with i | ⟨_, t⟩ <;> rcases b with j | ⟨_, s⟩
    · rw [qAryCaterpillar_adj]; simp [pathGraph_adj]
    · exact Fin.elim0 s
    · exact Fin.elim0 t
    · exact Fin.elim0 t

/-- For `q = 2`, `\hat{T}_n^2 ≃g P_{n+2}` has `(n + 3).choose 2` subtrees. -/
theorem subtreeCount_qAryCaterpillar_two (n : ℕ) :
    subtreeCount (qAryCaterpillar n 2) = (n + 3).choose 2 := by
  rw [Iso.subtreeCount_eq (qAryCaterpillarTwoIsoPathGraph n), subtreeCount_pathGraph]

/-- Vertex type of the half-tail caterpillar `\hat{T}_n^q - v_0 - v_1 - (pendant leaves at v_1)`
(`n ≥ 1`): `Fin n` spine vertices (`v_2, ..., v_{n+1}`) and `(n - 1) * (q - 2)` pendant leaves
attached to the first `n - 1` spine vertices. -/
abbrev QAryHalfTailVert (n q : ℕ) := Fin n ⊕ (Fin (n - 1) × Fin (q - 2))

/-- Half-tail caterpillar graph obtained from `\hat{T}_n^q` (`n ≥ 1`) by deleting `v_0`, `v_1`,
and the `q - 2` pendant leaves attached to `v_1`. -/
def qAryHalfTail (n q : ℕ) : SimpleGraph (QAryHalfTailVert n q) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | Sum.inl i, Sum.inr ⟨k, _⟩ => i.val = k.val
    | Sum.inr ⟨k, _⟩, Sum.inl i => i.val = k.val
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by cases u with | inl _ => omega | inr _ => exact h⟩

private def qAryHalfTailHeight (n q : ℕ) : QAryHalfTailVert n q → ℕ
  | Sum.inl i => i.val
  | Sum.inr ⟨k, _⟩ => k.val + 1

/-- For `1 ≤ n`, `qAryHalfTail n q` is a tree. -/
theorem isTree_qAryHalfTail {n : ℕ} (hn : 1 ≤ n) (q : ℕ) : (qAryHalfTail n q).IsTree := by
  have hconn : (qAryHalfTail n q).Connected := by
    have : Nonempty (QAryHalfTailVert n q) := ⟨Sum.inl ⟨0, by omega⟩⟩
    refine Connected.mk (fun u v ↦ ?_)
    have reach_spine : ∀ i : Fin n,
        (qAryHalfTail n q).Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inl i) := by
      intro ⟨m, hm⟩
      induction m with
      | zero => exact Reachable.refl _
      | succ m ih =>
        exact (ih (by omega)).trans
          (Adj.reachable (G := qAryHalfTail n q) (u := Sum.inl ⟨m, by omega⟩)
            (v := Sum.inl ⟨m + 1, hm⟩) (Or.inl rfl))
    have reach : ∀ z : QAryHalfTailVert n q,
        (qAryHalfTail n q).Reachable (Sum.inl ⟨0, by omega⟩) z := fun z ↦ by
      cases z with
      | inl i => exact reach_spine i
      | inr p =>
        exact (reach_spine ⟨p.1.val, by have := p.1.2; omega⟩).trans
          (Adj.reachable (G := qAryHalfTail n q) rfl)
    exact (reach u).symm.trans (reach v)
  refine ⟨hconn, isAcyclic_of_forall_adj_le_eq (qAryHalfTailHeight n q) ?_⟩
  intro v u w hvu hvw hle_u hle_w
  cases v with
  | inl i =>
    cases u <;> cases w <;> simp only [qAryHalfTail, qAryHalfTailHeight] at hvu hvw hle_u hle_w
    · congr 1; exact Fin.ext (by omega)
    all_goals omega
  | inr p =>
    cases u <;> cases w <;> simp only [qAryHalfTail] at hvu hvw
    · congr 1; exact Fin.ext (by omega)

/-- Product formula for `subtreeCountAt T u` indexed by `T.neighborFinset u`. -/
lemma subtreeCountAt_eq_prod_neighborFinset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) :
    subtreeCountAt T u = by
      classical
      exact ∏ w ∈ T.neighborFinset u,
        if hw : T.Adj u w then
          @subtreeCountAt _ (T.induce (branchSet T u w)) (Fintype.ofFinite _)
            ⟨w, mem_branchSet_self hw⟩ + 1
        else 1 := by
  classical
  rw [IsTree.subtreeCountAt_eq_prod_branches hT u]
  refine Finset.prod_bij (fun (w : T.neighborSet u) _ ↦ w.1)
    (fun w _ ↦ (mem_neighborFinset T u w.1).mpr w.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (mem_neighborFinset T u w).mp hw⟩, Finset.mem_univ _, rfl⟩)
    (fun w _ ↦ by
      have hadj : T.Adj u w.1 := (mem_neighborSet T u w.1).mp w.2
      simp [hadj])

/-- Sum formula for `subtreeCount (T - u)` indexed by `T.neighborFinset u`. -/
lemma subtreeCount_deleteVertex_eq_sum_neighborFinset {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (u : V) [Fintype ({u}ᶜ : Set V)] :
    subtreeCount (T.induce ({u}ᶜ : Set V)) = by
      classical
      exact ∑ w ∈ T.neighborFinset u,
        @subtreeCount _ (T.induce (branchSet T u w)) (Fintype.ofFinite _) := by
  classical
  rw [IsTree.subtreeCount_deleteVertex_eq_sum_branches hT u]
  refine Finset.sum_bij (fun (w : T.neighborSet u) _ ↦ w.1)
    (fun w _ ↦ (mem_neighborFinset T u w.1).mpr w.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (mem_neighborFinset T u w).mp hw⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- If `w` is a leaf adjacent to `u` in `T`, then `branchSet T u w` is a subsingleton `{w}`. -/
lemma subsingleton_branchSet_of_isLeaf {V : Type*} {T : SimpleGraph V} {u w : V}
    (huw : T.Adj u w) (hw : T.IsLeaf w) : Subsingleton (branchSet T u w) := by
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩
  have heq : ∀ x ∈ branchSet T u w, x = w := by
    rintro x ⟨_, _, ⟨r⟩⟩
    cases r with
    | nil => rfl
    | @cons _ c _ hwc _ => exact (c.2 (hw.eq_of_adj hwc huw.symm)).elim
  exact (heq a ha).trans (heq b hb).symm

/-- Characterization of `branchSet (qAryHalfTail (n + 1) q) (Sum.inl 0) (Sum.inl 1)`. -/
private lemma mem_branchSet_qAryHalfTail_iff {n : ℕ} (hn : 1 ≤ n) (q : ℕ)
    (z : QAryHalfTailVert (n + 1) q) :
    z ∈ branchSet (qAryHalfTail (n + 1) q) (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩) ↔
      match z with
      | Sum.inl i => 1 ≤ i.val
      | Sum.inr ⟨k, _⟩ => 1 ≤ k.val := by
  have hne10 : (Sum.inl ⟨1, by omega⟩ : QAryHalfTailVert (n + 1) q) ≠ Sum.inl ⟨0, by omega⟩ :=
    fun h ↦ by have hval : (1 : ℕ) = 0 := congrArg Fin.val (Sum.inl.inj h); omega
  constructor
  · rintro ⟨_, _, ⟨r⟩⟩
    have hstep : ∀ {a b : ({(Sum.inl ⟨0, by omega⟩ : QAryHalfTailVert (n + 1) q)}ᶜ : Set _)}
        (w : ((qAryHalfTail (n + 1) q).induce _).Walk a b),
        (match a.1 with | Sum.inl i => 1 ≤ i.val | Sum.inr ⟨k, _⟩ => 1 ≤ k.val) →
        (match b.1 with | Sum.inl i => 1 ≤ i.val | Sum.inr ⟨k, _⟩ => 1 ≤ k.val) := by
      intro a b w; induction w with
      | nil => exact id
      | @cons c d e hcd _ ih =>
        intro hc; apply ih
        rcases c with ⟨ic | ⟨kc, tc⟩, _⟩ <;> rcases d with ⟨id | ⟨kd, td⟩, hdu⟩
        · have hadj : (qAryHalfTail (n + 1) q).Adj (Sum.inl ic) (Sum.inl id) := hcd
          simp only [qAryHalfTail] at hadj
          have hid0 : id.val ≠ 0 := fun h ↦
            hdu (congrArg Sum.inl (Fin.ext (by simpa using h)))
          dsimp at hc ⊢; omega
        · have hadj : (qAryHalfTail (n + 1) q).Adj (Sum.inl ic) (Sum.inr ⟨kd, td⟩) := hcd
          change ic.val = kd.val at hadj; dsimp at hc ⊢; omega
        · have hadj : (qAryHalfTail (n + 1) q).Adj (Sum.inr ⟨kc, tc⟩) (Sum.inl id) := hcd
          change id.val = kc.val at hadj; dsimp at hc ⊢; omega
        · exact absurd hcd (by simp [qAryHalfTail])
    exact hstep r (by simp)
  · intro hz
    have reach_sp : ∀ (m : ℕ) (hm : m < n + 1) (hm1 : 1 ≤ m),
        ((qAryHalfTail (n + 1) q).induce
          ({(Sum.inl ⟨0, by omega⟩ : QAryHalfTailVert (n + 1) q)}ᶜ : Set _)).Reachable
          ⟨Sum.inl ⟨1, by omega⟩, hne10⟩
          ⟨Sum.inl ⟨m, hm⟩, fun h ↦ by
            have hval : m = 0 := congrArg Fin.val (Sum.inl.inj h); omega⟩ := by
      intro m; induction m with
      | zero => intro _ h; omega
      | succ m ih =>
        intro hm hm1
        rcases eq_or_lt_of_le hm1 with h1 | hgt
        · obtain rfl : m = 0 := by omega
          exact Reachable.refl _
        · have hstep : ((qAryHalfTail (n + 1) q).induce
              ({(Sum.inl ⟨0, by omega⟩ : QAryHalfTailVert (n + 1) q)}ᶜ : Set _)).Adj
              ⟨Sum.inl ⟨m, by omega⟩, fun h ↦ by
                have hval : m = 0 := congrArg Fin.val (Sum.inl.inj h); omega⟩
              ⟨Sum.inl ⟨m + 1, hm⟩, fun h ↦ by
                have hval : m + 1 = 0 := congrArg Fin.val (Sum.inl.inj h); omega⟩ := Or.inl rfl
          exact (ih (by omega) (by omega)).trans hstep.reachable
    cases z with
    | inl i =>
      dsimp at hz
      refine ⟨fun h ↦ by have hval : i.val = 0 := congrArg Fin.val (Sum.inl.inj h); omega,
        hne10, ?_⟩
      exact reach_sp i.val i.2 hz
    | inr p =>
      dsimp at hz
      refine ⟨by simp, hne10, ?_⟩
      have hleaf : ((qAryHalfTail (n + 1) q).induce
          ({(Sum.inl ⟨0, by omega⟩ : QAryHalfTailVert (n + 1) q)}ᶜ : Set _)).Adj
          ⟨Sum.inl ⟨p.1.val, by have := p.1.2; omega⟩, fun h ↦ by
            have hval : p.1.val = 0 := congrArg Fin.val (Sum.inl.inj h); omega⟩
          ⟨Sum.inr p, by simp⟩ := rfl
      exact (reach_sp p.1.val (by have := p.1.2; omega) hz).trans hleaf.reachable

/-- Branch isomorphism for `qAryHalfTail (n + 1) q` at `Sum.inl 0` (`1 ≤ n`). -/
private def qAryHalfTailBranchIso {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    (qAryHalfTail (n + 1) q).induce
      (branchSet (qAryHalfTail (n + 1) q) (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩)) ≃g
      qAryHalfTail n q where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦
        have hx' := (mem_branchSet_qAryHalfTail_iff hn q x).mp hx
        match x with
        | Sum.inl i => Sum.inl ⟨i.val - 1, by omega⟩
        | Sum.inr ⟨k, t⟩ => Sum.inr ⟨⟨k.val - 1, by have := k.2; omega⟩, t⟩
      invFun := fun
        | Sum.inl j => ⟨Sum.inl ⟨j.val + 1, by omega⟩,
            (mem_branchSet_qAryHalfTail_iff hn q _).mpr (by simp)⟩
        | Sum.inr ⟨k, t⟩ => ⟨Sum.inr ⟨⟨k.val + 1, by have := k.2; omega⟩, t⟩,
            (mem_branchSet_qAryHalfTail_iff hn q _).mpr (by simp)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        have hx' := (mem_branchSet_qAryHalfTail_iff hn q x).mp hx
        rcases x with i | ⟨k, t⟩ <;> dsimp at hx'
        · exact Subtype.ext (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
        · exact Subtype.ext (congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) rfl))
      right_inv := fun
        | Sum.inl _ => congrArg Sum.inl (Fin.ext (by simp))
        | Sum.inr ⟨_, _⟩ => congrArg Sum.inr (Prod.ext (Fin.ext (by simp)) rfl) }
  map_rel_iff' {a b} := by
    have ha := (mem_branchSet_qAryHalfTail_iff hn q a.1).mp a.2
    have hb := (mem_branchSet_qAryHalfTail_iff hn q b.1).mp b.2
    rcases a with ⟨ia | ⟨ka, ta⟩, _⟩ <;> rcases b with ⟨ib | ⟨kb, tb⟩, _⟩
    · change (ia.val - 1) + 1 = (ib.val - 1) ∨ (ib.val - 1) + 1 = (ia.val - 1) ↔
        ia.val + 1 = ib.val ∨ ib.val + 1 = ia.val
      dsimp at ha hb; constructor <;> intro h <;> omega
    · change ia.val - 1 = kb.val - 1 ↔ ia.val = kb.val
      dsimp at ha hb; constructor <;> intro h <;> omega
    · change ib.val - 1 = ka.val - 1 ↔ ib.val = ka.val
      dsimp at ha hb; constructor <;> intro h <;> omega
    · exact Iff.rfl

/-- Characterization of `branchSet (qAryCaterpillar n q) (Sum.inl 1) (Sum.inl 2)`. -/
private lemma mem_branchSet_qAryCaterpillar_iff {n : ℕ} (hn : 1 ≤ n) (q : ℕ)
    (z : QAryCatVert n q) :
    z ∈ branchSet (qAryCaterpillar n q) (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨2, by omega⟩) ↔
      match z with
      | Sum.inl i => 2 ≤ i.val
      | Sum.inr ⟨k, _⟩ => 1 ≤ k.val := by
  have hne21 : (Sum.inl ⟨2, by omega⟩ : QAryCatVert n q) ≠ Sum.inl ⟨1, by omega⟩ :=
    fun h ↦ by have hval : (2 : ℕ) = 1 := congrArg Fin.val (Sum.inl.inj h); omega
  constructor
  · rintro ⟨_, _, ⟨r⟩⟩
    have hstep : ∀ {a b : ({(Sum.inl ⟨1, by omega⟩ : QAryCatVert n q)}ᶜ : Set _)}
        (w : ((qAryCaterpillar n q).induce _).Walk a b),
        (match a.1 with | Sum.inl i => 2 ≤ i.val | Sum.inr ⟨k, _⟩ => 1 ≤ k.val) →
        (match b.1 with | Sum.inl i => 2 ≤ i.val | Sum.inr ⟨k, _⟩ => 1 ≤ k.val) := by
      intro a b w; induction w with
      | nil => exact id
      | @cons c d e hcd _ ih =>
        intro hc; apply ih
        rcases c with ⟨ic | ⟨kc, tc⟩, _⟩ <;> rcases d with ⟨id | ⟨kd, td⟩, hdu⟩
        · have hadj : (qAryCaterpillar n q).Adj (Sum.inl ic) (Sum.inl id) := hcd
          rw [qAryCaterpillar_adj] at hadj
          have hid1 : id.val ≠ 1 := fun h ↦
            hdu (congrArg Sum.inl (Fin.ext (by simpa using h)))
          dsimp at hc ⊢; omega
        · have hadj : (qAryCaterpillar n q).Adj (Sum.inl ic) (Sum.inr ⟨kd, td⟩) := hcd
          change ic.val = kd.val + 1 at hadj; dsimp at hc ⊢; omega
        · have hadj : (qAryCaterpillar n q).Adj (Sum.inr ⟨kc, tc⟩) (Sum.inl id) := hcd
          change id.val = kc.val + 1 at hadj; dsimp at hc ⊢; omega
        · rw [comap_adj, Function.Embedding.coe_subtype, qAryCaterpillar_adj] at hcd; exact hcd.elim
    exact hstep r (by simp)
  · intro hz
    have reach_sp : ∀ (m : ℕ) (hm : m < n + 2) (hm2 : 2 ≤ m),
        ((qAryCaterpillar n q).induce
          ({(Sum.inl ⟨1, by omega⟩ : QAryCatVert n q)}ᶜ : Set _)).Reachable
          ⟨Sum.inl ⟨2, by omega⟩, hne21⟩
          ⟨Sum.inl ⟨m, hm⟩, fun h ↦ by
            have hval : m = 1 := congrArg Fin.val (Sum.inl.inj h); omega⟩ := by
      intro m; induction m with
      | zero => intro _ h; omega
      | succ m ih =>
        intro hm hm2
        rcases eq_or_lt_of_le hm2 with h2 | hgt
        · obtain rfl : m = 1 := by omega
          exact Reachable.refl _
        · have hstep : ((qAryCaterpillar n q).induce
              ({(Sum.inl ⟨1, by omega⟩ : QAryCatVert n q)}ᶜ : Set _)).Adj
              ⟨Sum.inl ⟨m, by omega⟩, fun h ↦ by
                have hval : m = 1 := congrArg Fin.val (Sum.inl.inj h); omega⟩
              ⟨Sum.inl ⟨m + 1, hm⟩, fun h ↦ by
                have hval : m + 1 = 1 := congrArg Fin.val (Sum.inl.inj h); omega⟩ := Or.inl rfl
          exact (ih (by omega) (by omega)).trans hstep.reachable
    cases z with
    | inl i =>
      dsimp at hz
      refine ⟨fun h ↦ by have hval : i.val = 1 := congrArg Fin.val (Sum.inl.inj h); omega,
        hne21, ?_⟩
      exact reach_sp i.val i.2 hz
    | inr p =>
      dsimp at hz
      refine ⟨by simp, hne21, ?_⟩
      have hleaf : ((qAryCaterpillar n q).induce
          ({(Sum.inl ⟨1, by omega⟩ : QAryCatVert n q)}ᶜ : Set _)).Adj
          ⟨Sum.inl ⟨p.1.val + 1, by have := p.1.2; omega⟩, fun h ↦ by
            have hval : p.1.val + 1 = 1 := congrArg Fin.val (Sum.inl.inj h); omega⟩
          ⟨Sum.inr p, by simp⟩ := rfl
      exact (reach_sp (p.1.val + 1) (by have := p.1.2; omega) (by omega)).trans hleaf.reachable

/-- Branch isomorphism for `qAryCaterpillar n q` at `Sum.inl 1` (`1 ≤ n`). -/
private def qAryCaterpillarBranchIso {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    (qAryCaterpillar n q).induce
      (branchSet (qAryCaterpillar n q) (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨2, by omega⟩)) ≃g
      qAryHalfTail n q where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦
        have hx' := (mem_branchSet_qAryCaterpillar_iff hn q x).mp hx
        match x with
        | Sum.inl i => Sum.inl ⟨i.val - 2, by omega⟩
        | Sum.inr ⟨k, t⟩ => Sum.inr ⟨⟨k.val - 1, by have := k.2; omega⟩, t⟩
      invFun := fun
        | Sum.inl j => ⟨Sum.inl ⟨j.val + 2, by omega⟩,
            (mem_branchSet_qAryCaterpillar_iff hn q _).mpr (by simp)⟩
        | Sum.inr ⟨k, t⟩ => ⟨Sum.inr ⟨⟨k.val + 1, by have := k.2; omega⟩, t⟩,
            (mem_branchSet_qAryCaterpillar_iff hn q _).mpr (by simp)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        have hx' := (mem_branchSet_qAryCaterpillar_iff hn q x).mp hx
        rcases x with i | ⟨k, t⟩ <;> dsimp at hx'
        · exact Subtype.ext (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
        · exact Subtype.ext (congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) rfl))
      right_inv := fun
        | Sum.inl _ => congrArg Sum.inl (Fin.ext (by simp))
        | Sum.inr ⟨_, _⟩ => congrArg Sum.inr (Prod.ext (Fin.ext (by simp)) rfl) }
  map_rel_iff' {a b} := by
    have ha := (mem_branchSet_qAryCaterpillar_iff hn q a.1).mp a.2
    have hb := (mem_branchSet_qAryCaterpillar_iff hn q b.1).mp b.2
    rcases a with ⟨ia | ⟨ka, ta⟩, _⟩ <;> rcases b with ⟨ib | ⟨kb, tb⟩, _⟩
    · change (ia.val - 2) + 1 = (ib.val - 2) ∨ (ib.val - 2) + 1 = (ia.val - 2) ↔
        ia.val + 1 = ib.val ∨ ib.val + 1 = ia.val
      dsimp at ha hb; constructor <;> intro h <;> omega
    · change ia.val - 2 = kb.val - 1 ↔ ia.val = kb.val + 1
      dsimp at ha hb; constructor <;> intro h <;> omega
    · change ib.val - 2 = ka.val - 1 ↔ ib.val = ka.val + 1
      dsimp at ha hb; constructor <;> intro h <;> omega
    · exact Iff.rfl

/-- Recurrences for `qAryHalfTail` and `qAryCaterpillar` (`1 ≤ n`, `2 ≤ q`). -/
private lemma qAry_recurrences {n : ℕ} (hn : 1 ≤ n) {q : ℕ} (hq : 2 ≤ q) :
    subtreeCountAt (qAryHalfTail (n + 1) q) (Sum.inl ⟨0, by omega⟩) =
      2 ^ (q - 2) * (subtreeCountAt (qAryHalfTail n q) (Sum.inl ⟨0, by omega⟩) + 1) ∧
    subtreeCount (qAryHalfTail (n + 1) q) =
      subtreeCountAt (qAryHalfTail (n + 1) q) (Sum.inl ⟨0, by omega⟩) + (q - 2) +
        subtreeCount (qAryHalfTail n q) ∧
    subtreeCountAt (qAryCaterpillar n q) (Sum.inl ⟨1, by omega⟩) =
      2 ^ (q - 1) * (subtreeCountAt (qAryHalfTail n q) (Sum.inl ⟨0, by omega⟩) + 1) ∧
    subtreeCount (qAryCaterpillar n q) =
      subtreeCountAt (qAryCaterpillar n q) (Sum.inl ⟨1, by omega⟩) + (q - 1) +
        subtreeCount (qAryHalfTail n q) := by
  classical
  let H := qAryHalfTail (n + 1) q
  have hH : H.IsTree := isTree_qAryHalfTail (by omega) q
  let uH : QAryHalfTailVert (n + 1) q := Sum.inl ⟨0, by omega⟩
  have hnbH : H.neighborFinset uH =
      insert (Sum.inl ⟨1, by omega⟩)
        (Finset.univ.image fun t : Fin (q - 2) ↦ Sum.inr (⟨0, by omega⟩, t)) := by
    ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and]
    rcases z with j | ⟨k, t⟩
    · simp only [H, uH, qAryHalfTail, Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, exists_false,
        or_false]; omega
    · simp only [H, uH, qAryHalfTail, reduceCtorEq, false_or, Sum.inr.injEq, Prod.ext_iff]
      exact ⟨fun h ↦ ⟨t, Fin.ext (by omega), rfl⟩,
        by rintro ⟨_, hk, _⟩; exact congrArg Fin.val hk⟩
  have hleafH : ∀ t : Fin (q - 2), H.IsLeaf (Sum.inr (⟨0, by omega⟩, t)) := fun t ↦
    ⟨uH, show H.Adj _ uH from rfl, fun z hz ↦ by
      rcases z with j | _
      · exact congrArg Sum.inl (Fin.ext (by change j.val = 0 at hz; omega))
      · exact hz.elim⟩
  have hadjH1 : H.Adj uH (Sum.inl ⟨1, by omega⟩) := Or.inl rfl
  have hadjHt : ∀ t : Fin (q - 2), H.Adj uH (Sum.inr (⟨0, by omega⟩, t)) := fun _ ↦ rfl
  have hatH : subtreeCountAt H uH =
      2 ^ (q - 2) * (subtreeCountAt (qAryHalfTail n q) (Sum.inl ⟨0, by omega⟩) + 1) := by
    rw [subtreeCountAt_eq_prod_neighborFinset hH uH, hnbH, Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2),
      dite_eq_left hadjH1]
    have hbr := @Iso.subtreeCountAt_eq _ _ (Fintype.ofFinite _) _ _ _ (qAryHalfTailBranchIso hn q)
      ⟨Sum.inl ⟨1, by omega⟩, mem_branchSet_self hadjH1⟩
    have hroot : qAryHalfTailBranchIso hn q
        ⟨Sum.inl ⟨1, by omega⟩, mem_branchSet_self hadjH1⟩ = Sum.inl ⟨0, by omega⟩ := rfl
    rw [hroot] at hbr
    have hlp : ∀ t ∈ (Finset.univ : Finset (Fin (q - 2))),
        (if hw : H.Adj uH (Sum.inr (⟨0, by omega⟩, t)) then
          @subtreeCountAt _ (H.induce (branchSet H uH (Sum.inr (⟨0, by omega⟩, t))))
            (Fintype.ofFinite _) ⟨Sum.inr (⟨0, by omega⟩, t), mem_branchSet_self hw⟩ + 1
        else 1) = 2 :=
      fun t _ ↦ by
        rw [dite_eq_left (hadjHt t)]
        have _ := subsingleton_branchSet_of_isLeaf (hadjHt t) (hleafH t)
        rw [@subtreeCountAt_of_subsingleton _ (Fintype.ofFinite _) _ _]
    rw [Finset.prod_congr rfl hlp, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hbr, mul_comm]
  have htotH : subtreeCount H =
      subtreeCountAt H uH + (q - 2) + subtreeCount (qAryHalfTail n q) := by
    rw [subtreeCount_eq_at_add_delete H uH, subtreeCount_deleteVertex_eq_sum_neighborFinset hH uH,
      hnbH, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2)]
    have hlp : ∀ t ∈ (Finset.univ : Finset (Fin (q - 2))),
        @subtreeCount _ (H.induce (branchSet H uH (Sum.inr (⟨0, by omega⟩, t))))
          (Fintype.ofFinite _) = 1 := fun t _ ↦ by
      have _ : Nonempty (branchSet H uH (Sum.inr (⟨0, by omega⟩, t))) :=
        ⟨⟨_, mem_branchSet_self (hadjHt t)⟩⟩
      have _ := subsingleton_branchSet_of_isLeaf (hadjHt t) (hleafH t)
      exact @subtreeCount_of_subsingleton _ (Fintype.ofFinite _) _ _ _
    rw [Finset.sum_congr rfl hlp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one,
      @Iso.subtreeCount_eq _ _ (Fintype.ofFinite _) _ _ _ (qAryHalfTailBranchIso hn q)]
    omega
  let G := qAryCaterpillar n q
  have hG : G.IsTree := isTree_qAryCaterpillar n q
  let uG : QAryCatVert n q := Sum.inl ⟨1, by omega⟩
  have hnbG : G.neighborFinset uG =
      insert (Sum.inl ⟨2, by omega⟩)
        (insert (Sum.inl ⟨0, by omega⟩)
          (Finset.univ.image fun t : Fin (q - 2) ↦ Sum.inr (⟨0, by omega⟩, t))) := by
    ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and]
    rcases z with j | ⟨k, t⟩
    · dsimp only [G, uG]; rw [qAryCaterpillar_adj]
      simp only [Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, exists_false, or_false]; omega
    · dsimp only [G, uG]; rw [qAryCaterpillar_adj]
      simp only [reduceCtorEq, false_or, Sum.inr.injEq, Prod.ext_iff, Fin.ext_iff]
      exact ⟨fun h ↦ ⟨t, by omega, rfl⟩, by rintro ⟨_, hk, _⟩; omega⟩
  have hadjG2 : G.Adj uG (Sum.inl ⟨2, by omega⟩) := Or.inl rfl
  have hadjG0 : G.Adj uG (Sum.inl ⟨0, by omega⟩) := Or.inr rfl
  have hadjGt : ∀ t : Fin (q - 2), G.Adj uG (Sum.inr (⟨0, by omega⟩, t)) := fun _ ↦ rfl
  have hleafG0 : G.IsLeaf (Sum.inl ⟨0, by omega⟩) :=
    ⟨uG, hadjG0.symm, fun z hz ↦ by
      dsimp only [uG]
      rcases z with j | _
      · exact congrArg Sum.inl (Fin.ext (by
          dsimp only [G] at hz; rw [qAryCaterpillar_adj] at hz
          change (0 : ℕ) + 1 = j.val ∨ j.val + 1 = 0 at hz; change j.val = (1 : ℕ); omega))
      · dsimp only [G] at hz; rw [qAryCaterpillar_adj] at hz; dsimp at hz; omega⟩
  have hleafGt : ∀ t : Fin (q - 2), G.IsLeaf (Sum.inr (⟨0, by omega⟩, t)) := fun t ↦
    ⟨uG, (hadjGt t).symm, fun z hz ↦ by
      rcases z with j | _
      · exact congrArg Sum.inl (Fin.ext (by change j.val = 1 at hz; omega))
      · exact hz.elim⟩
  have hatG : subtreeCountAt G uG =
      2 ^ (q - 1) * (subtreeCountAt (qAryHalfTail n q) (Sum.inl ⟨0, by omega⟩) + 1) := by
    rw [subtreeCountAt_eq_prod_neighborFinset hG uG, hnbG,
      Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2),
      dite_eq_left hadjG2, dite_eq_left hadjG0]
    have hbr := @Iso.subtreeCountAt_eq _ _ (Fintype.ofFinite _) _ _ _
      (qAryCaterpillarBranchIso hn q) ⟨Sum.inl ⟨2, by omega⟩, mem_branchSet_self hadjG2⟩
    have hroot : qAryCaterpillarBranchIso hn q
        ⟨Sum.inl ⟨2, by omega⟩, mem_branchSet_self hadjG2⟩ = Sum.inl ⟨0, by omega⟩ := rfl
    rw [hroot] at hbr
    have _ := subsingleton_branchSet_of_isLeaf hadjG0 hleafG0
    have hlp : ∀ t ∈ (Finset.univ : Finset (Fin (q - 2))),
        (if hw : G.Adj uG (Sum.inr (⟨0, by omega⟩, t)) then
          @subtreeCountAt _ (G.induce (branchSet G uG (Sum.inr (⟨0, by omega⟩, t))))
            (Fintype.ofFinite _) ⟨Sum.inr (⟨0, by omega⟩, t), mem_branchSet_self hw⟩ + 1
        else 1) = 2 :=
      fun t _ ↦ by
        rw [dite_eq_left (hadjGt t)]
        have _ := subsingleton_branchSet_of_isLeaf (hadjGt t) (hleafGt t)
        rw [@subtreeCountAt_of_subsingleton _ (Fintype.ofFinite _) _ _]
    rw [hbr, @subtreeCountAt_of_subsingleton _ (Fintype.ofFinite _) _ _,
      Finset.prod_congr rfl hlp, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hpow : 2 * 2 ^ (q - 2) = 2 ^ (q - 1) := by
      have hq1 : (q - 2) + 1 = q - 1 := by omega
      calc 2 * 2 ^ (q - 2) = 2 ^ ((q - 2) + 1) := (pow_succ' 2 (q - 2)).symm
        _ = 2 ^ (q - 1) := by rw [hq1]
    calc (subtreeCountAt (qAryHalfTail n q) (Sum.inl ⟨0, by omega⟩) + 1) * (2 * 2 ^ (q - 2))
        = (subtreeCountAt (qAryHalfTail n q) (Sum.inl ⟨0, by omega⟩) + 1) * 2 ^ (q - 1) := by
            rw [hpow]
      _ = 2 ^ (q - 1) * (subtreeCountAt (qAryHalfTail n q) (Sum.inl ⟨0, by omega⟩) + 1) :=
            mul_comm _ _
  have htotG : subtreeCount G =
      subtreeCountAt G uG + (q - 1) + subtreeCount (qAryHalfTail n q) := by
    rw [subtreeCount_eq_at_add_delete G uG, subtreeCount_deleteVertex_eq_sum_neighborFinset hG uG,
      hnbG, Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2)]
    have _ : Nonempty (branchSet G uG (Sum.inl ⟨0, by omega⟩)) :=
      ⟨⟨_, mem_branchSet_self hadjG0⟩⟩
    have _ := subsingleton_branchSet_of_isLeaf hadjG0 hleafG0
    have hlp : ∀ t ∈ (Finset.univ : Finset (Fin (q - 2))),
        @subtreeCount _ (G.induce (branchSet G uG (Sum.inr (⟨0, by omega⟩, t))))
          (Fintype.ofFinite _) = 1 := fun t _ ↦ by
      have _ : Nonempty (branchSet G uG (Sum.inr (⟨0, by omega⟩, t))) :=
        ⟨⟨_, mem_branchSet_self (hadjGt t)⟩⟩
      have _ := subsingleton_branchSet_of_isLeaf (hadjGt t) (hleafGt t)
      exact @subtreeCount_of_subsingleton _ (Fintype.ofFinite _) _ _ _
    rw [@Iso.subtreeCount_eq _ _ (Fintype.ofFinite _) _ _ _ (qAryCaterpillarBranchIso hn q),
      @subtreeCount_of_subsingleton _ (Fintype.ofFinite _) _ _ _,
      Finset.sum_congr rfl hlp, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  exact ⟨hatH, htotH, hatG, htotG⟩

/-- Closed-form cleared identity for `subtreeCountAt (qAryHalfTail n q) (Sum.inl 0)` (`1 ≤ n`). -/
private lemma subtreeCountAt_qAryHalfTail_cleared {n : ℕ} (hn : 1 ≤ n) {q : ℕ} (hq : 2 ≤ q) :
    (2 ^ (q - 2) - 1) * (subtreeCountAt (qAryHalfTail n q) (Sum.inl ⟨0, by omega⟩) + 1) + 1 =
      2 ^ ((n - 1) * (q - 2)) * (2 ^ (q - 1) - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have _ : Subsingleton (QAryHalfTailVert 1 q) := ⟨fun a b ↦ by
      rcases a with i | ⟨k, _⟩ <;> rcases b with j | ⟨l, _⟩
      · exact congrArg Sum.inl (Subsingleton.elim i j)
      · exact Fin.elim0 l
      · exact Fin.elim0 k
      · exact Fin.elim0 k⟩
    rw [subtreeCountAt_of_subsingleton]
    have h1 : 1 ≤ 2 ^ (q - 2) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
    have hpow : 2 * 2 ^ (q - 2) = 2 ^ (q - 1) := by
      have hq1 : (q - 2) + 1 = q - 1 := by omega
      calc 2 * 2 ^ (q - 2) = 2 ^ ((q - 2) + 1) := (pow_succ' 2 (q - 2)).symm
        _ = 2 ^ (q - 1) := by rw [hq1]
    have hpowz : (2 : ℤ) * 2 ^ (q - 2) = 2 ^ (q - 1) := by exact_mod_cast hpow
    zify [h1, h2]
    linear_combination hpowz
  | succ m hm ih =>
    rw [(qAry_recurrences hm hq).1]
    have h1 : 1 ≤ 2 ^ (q - 2) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
    have hm1 : 1 + (m - 1) = m := by omega
    have hexp : m * (q - 2) = (q - 2) + (m - 1) * (q - 2) := by
      calc m * (q - 2) = (1 + (m - 1)) * (q - 2) := by rw [hm1]
        _ = (q - 2) + (m - 1) * (q - 2) := by ring
    rw [Nat.add_sub_cancel, hexp, pow_add]
    zify [h1, h2] at ih ⊢
    linear_combination (2 : ℤ) ^ (q - 2) * ih

/-- Cleared exact subtree-count identity for `qAryCaterpillar n q` (`1 ≤ n`, `2 ≤ q`), valid for
all `q ≥ 2` without division by zero at `q = 2`. -/
theorem subtreeCount_qAryCaterpillar_cleared {n : ℕ} (hn : 1 ≤ n) {q : ℕ} (hq : 2 ≤ q) :
    (2 ^ (q - 2) - 1) ^ 2 * subtreeCount (qAryCaterpillar n q) + (n - 1) * (2 ^ (q - 2) - 1) =
      2 ^ (q - 2) * (2 ^ (q - 1) - 1) ^ 2 * (2 ^ ((n - 1) * (q - 2)) - 1) +
        (2 ^ (q - 2) - 1) ^ 2 * (2 ^ q + n * q - 3 * n + 3) := by
  rcases eq_or_lt_of_le hq with rfl | hq3
  · simp
  induction n, hn using Nat.le_induction with
  | base =>
    have _ : Subsingleton (QAryHalfTailVert 1 q) := ⟨fun a b ↦ by
      rcases a with i | ⟨k, _⟩ <;> rcases b with j | ⟨l, _⟩
      · exact congrArg Sum.inl (Subsingleton.elim i j)
      · exact Fin.elim0 l
      · exact Fin.elim0 k
      · exact Fin.elim0 k⟩
    have hF1 : subtreeCount (qAryCaterpillar 1 q) = 2 ^ q + q := by
      rw [(qAry_recurrences le_rfl hq).2.2.2, (qAry_recurrences le_rfl hq).2.2.1,
        subtreeCountAt_of_subsingleton, subtreeCount_of_subsingleton]
      have hq1 : (q - 1) + 1 = q := by omega
      have hpow : 2 ^ (q - 1) * 2 = 2 ^ q := by
        calc 2 ^ (q - 1) * 2 = 2 ^ ((q - 1) + 1) := (pow_succ 2 (q - 1)).symm
          _ = 2 ^ q := by rw [hq1]
      omega
    rw [hF1]
    have h2q : 2 ≤ 2 ^ q := Nat.le_self_pow (by omega) 2
    simp only [tsub_self, zero_mul, Nat.mul_zero, add_zero, Nat.zero_add, pow_zero, one_mul,
      mul_one, Nat.sub_add_cancel (by omega : 3 ≤ 2 ^ q + q)]
  | succ m hm ih =>
    have hrec_m := qAry_recurrences hm hq
    have hrec_s := qAry_recurrences (by omega : 1 ≤ m + 1) hq
    have hclosed := subtreeCountAt_qAryHalfTail_cleared hm hq
    have h3m : 3 * m ≤ 2 ^ q + m * q :=
      le_trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right m hq3) (Nat.le_add_left _ _)
    have h3m1 : 3 * (m + 1) ≤ 2 ^ q + (m + 1) * q :=
      le_trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (m + 1) hq3)
        (Nat.le_add_left _ _)
    set b := subtreeCountAt (qAryHalfTail m q) (Sum.inl ⟨0, by omega⟩)
    set d := 2 ^ (q - 2) - 1
    have hstep : subtreeCount (qAryCaterpillar (m + 1) q) + 2 ^ (q - 1) * (b + 1) =
        subtreeCount (qAryCaterpillar m q) +
          (2 ^ (q - 1) + 1) * (2 ^ (q - 2) * (b + 1)) + 2 ^ (q - 1) + (q - 2) := by
      rw [hrec_s.2.2.2, hrec_m.2.2.2, hrec_s.2.2.1, hrec_m.2.2.1, hrec_m.2.1, hrec_m.1]; ring
    have h1 : 1 ≤ 2 ^ (q - 2) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ ((m - 1) * (q - 2)) := Nat.one_le_two_pow
    have h4 : 1 ≤ 2 ^ (m * (q - 2)) := Nat.one_le_two_pow
    have hpow_q : 2 * 2 ^ (q - 2) = 2 ^ (q - 1) := by
      have hq1 : (q - 2) + 1 = q - 1 := by omega
      calc 2 * 2 ^ (q - 2) = 2 ^ ((q - 2) + 1) := (pow_succ' 2 (q - 2)).symm
        _ = 2 ^ (q - 1) := by rw [hq1]
    have hpow_m : 2 ^ (m * (q - 2)) = 2 ^ (q - 2) * 2 ^ ((m - 1) * (q - 2)) := by
      have hm1 : 1 + (m - 1) = m := by omega
      have hexp : m * (q - 2) = (q - 2) + (m - 1) * (q - 2) := by
        calc m * (q - 2) = (1 + (m - 1)) * (q - 2) := by rw [hm1]
          _ = (q - 2) + (m - 1) * (q - 2) := by ring
      rw [hexp, pow_add]
    rw [show (m + 1 - 1 : ℕ) = m by omega]
    zify [hm, hq, h1, h2, h3, h4, h3m, h3m1] at ih hclosed hstep ⊢
    have hd_def : (d : ℤ) = (2 : ℤ) ^ (q - 2) - 1 := by simp [d, h1]
    have hpqz : (2 : ℤ) * (2 : ℤ) ^ (q - 2) = (2 : ℤ) ^ (q - 1) := by exact_mod_cast hpow_q
    have hpmz : (2 : ℤ) ^ (m * (q - 2)) = (2 : ℤ) ^ (q - 2) * (2 : ℤ) ^ ((m - 1) * (q - 2)) := by
      exact_mod_cast hpow_m
    have hstep_z : (subtreeCount (qAryCaterpillar (m + 1) q) : ℤ) =
        (subtreeCount (qAryCaterpillar m q) : ℤ) +
          (2 : ℤ) ^ (q - 2) * ((2 : ℤ) ^ (q - 1) - 1) * ((b : ℤ) + 1) +
          (2 : ℤ) ^ (q - 1) + (q : ℤ) - 2 := by
      linear_combination hstep + ((b : ℤ) + 1) * hpqz
    calc
      (d : ℤ) ^ 2 * (subtreeCount (qAryCaterpillar (m + 1) q) : ℤ) + (m : ℤ) * (d : ℤ)
        = (d : ℤ) ^ 2 * (subtreeCount (qAryCaterpillar m q) : ℤ) + ((m : ℤ) - 1) * (d : ℤ) +
            (d : ℤ) * ((2 : ℤ) ^ (q - 2) * ((2 : ℤ) ^ (q - 1) - 1) * ((d : ℤ) * ((b : ℤ) + 1)) +
              (d : ℤ) * ((2 : ℤ) ^ (q - 1) + (q : ℤ) - 2) + 1) := by
          linear_combination (d : ℤ) ^ 2 * hstep_z
      _ = (2 : ℤ) ^ (q - 2) * ((2 : ℤ) ^ (q - 1) - 1) ^ 2 * ((2 : ℤ) ^ ((m - 1) * (q - 2)) - 1) +
            (d : ℤ) ^ 2 * ((2 : ℤ) ^ q + (m : ℤ) * (q : ℤ) - 3 * (m : ℤ) + 3) +
            (d : ℤ) * ((2 : ℤ) ^ (q - 2) * ((2 : ℤ) ^ (q - 1) - 1) *
              ((2 : ℤ) ^ ((m - 1) * (q - 2)) * ((2 : ℤ) ^ (q - 1) - 1) - 1) +
              (d : ℤ) * ((2 : ℤ) ^ (q - 1) + (q : ℤ) - 2) + 1) := by
          rw [ih]; congr 1
          linear_combination (d : ℤ) * (2 : ℤ) ^ (q - 2) * ((2 : ℤ) ^ (q - 1) - 1) * hclosed
      _ = (2 : ℤ) ^ (q - 2) * ((2 : ℤ) ^ (q - 1) - 1) ^ 2 * ((2 : ℤ) ^ (m * (q - 2)) - 1) +
            (d : ℤ) ^ 2 * ((2 : ℤ) ^ q + ((m : ℤ) + 1) * (q : ℤ) - 3 * ((m : ℤ) + 1) + 3) := by
          rw [hpmz]
          generalize hX : (2 : ℤ) ^ (q - 2) = X, hY : (2 : ℤ) ^ (q - 1) = Y
          rw [hX] at hd_def
          rw [hX, hY] at hpqz
          set M : ℤ := (2 : ℤ) ^ ((m - 1) * (q - 2))
          linear_combination
            (d : ℤ) * hpqz +
            (X * (Y - 1) ^ 2 * M + Y * (d : ℤ) + (d : ℤ)) * hd_def

/-- Exact `ℕ` divisibility for the closed-form subtree count of `qAryCaterpillar n q` (`1 ≤ n`,
`3 ≤ q`). -/
theorem dvd_qAryCaterpillar_num {n : ℕ} (hn : 1 ≤ n) {q : ℕ} (hq : 3 ≤ q) :
    (2 ^ (q - 2) - 1) ^ 2 ∣
      2 ^ (q - 2) * (2 ^ (q - 1) - 1) ^ 2 * (2 ^ ((n - 1) * (q - 2)) - 1) +
        (2 ^ (q - 2) - 1) ^ 2 * (2 ^ q + n * q - 3 * n + 3) -
        (n - 1) * (2 ^ (q - 2) - 1) := by
  have hcl := subtreeCount_qAryCaterpillar_cleared hn (by omega : 2 ≤ q)
  refine ⟨subtreeCount (qAryCaterpillar n q), ?_⟩
  omega

/-- Closed-form subtree count of `qAryCaterpillar n q` (`1 ≤ n`, `3 ≤ q`), matching Theorem 1.4
of Li and Wang (`arXiv:1204.6152v1`) without floor-division loss. -/
theorem subtreeCount_qAryCaterpillar {n : ℕ} (hn : 1 ≤ n) {q : ℕ} (hq : 3 ≤ q) :
    subtreeCount (qAryCaterpillar n q) =
      (2 ^ (q - 2) * (2 ^ (q - 1) - 1) ^ 2 * (2 ^ ((n - 1) * (q - 2)) - 1)) /
        ((2 ^ (q - 2) - 1) ^ 2) +
        (2 ^ q + n * q - 3 * n + 3) - (n - 1) / (2 ^ (q - 2) - 1) := by
  have hcl := subtreeCount_qAryCaterpillar_cleared hn (by omega : 2 ≤ q)
  set d := 2 ^ (q - 2) - 1
  set A := 2 ^ (q - 2) * (2 ^ (q - 1) - 1) ^ 2 * (2 ^ ((n - 1) * (q - 2)) - 1)
  set B := 2 ^ q + n * q - 3 * n + 3
  set F := subtreeCount (qAryCaterpillar n q)
  have hd_pos : 0 < d := by have : 2 ≤ 2 ^ (q - 2) := Nat.le_self_pow (by omega) 2; omega
  have hd_dvd_A : d ∣ A := by
    refine ⟨F * d + (n - 1) - d * B, ?_⟩
    have hle : d * B ≤ F * d + (n - 1) := by
      have hmul : d * (d * B) ≤ d * (F * d + (n - 1)) := by
        calc d * (d * B) = d ^ 2 * B := by ring
          _ ≤ A + d ^ 2 * B := Nat.le_add_left _ _
          _ = d ^ 2 * F + (n - 1) * d := hcl.symm
          _ = d * (F * d + (n - 1)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hd_pos
    zify [hle] at hcl ⊢; linear_combination -hcl
  obtain ⟨Q, hQ⟩ := hd_dvd_A
  have hlin : d * F + (n - 1) = Q + d * B := by
    have hmul : d * (d * F + (n - 1)) = d * (Q + d * B) := by
      calc d * (d * F + (n - 1)) = d ^ 2 * F + (n - 1) * d := by ring
        _ = A + d ^ 2 * B := hcl
        _ = d * (Q + d * B) := by rw [hQ]; ring
    exact Nat.mul_left_cancel hd_pos hmul
  rw [hQ, sq, Nat.mul_div_mul_left Q d hd_pos]
  have hmod : (n - 1) % d = Q % d := by
    have h1 := congrArg (· % d) hlin
    simp only [Nat.mul_add_mod_self_left, Nat.add_mul_mod_self_left] at h1; exact h1
  have hdiv1 := Nat.div_add_mod (n - 1) d
  have hdiv2 := Nat.div_add_mod Q d
  rw [← hdiv1, ← hdiv2, hmod] at hlin
  have hmul2 : d * (F + (n - 1) / d) = d * (Q / d + B) := by linarith
  have hcancel := Nat.mul_left_cancel hd_pos hmul2
  omega

end QAryCaterpillarCount

end Papers.arxiv_1204_6152
