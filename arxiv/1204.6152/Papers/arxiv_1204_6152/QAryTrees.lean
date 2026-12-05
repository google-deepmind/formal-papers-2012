module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuchao Li, Shujing Wang, "Further analysis on the total number of subtrees of trees",
arXiv:1204.6152 (v1), https://arxiv.org/abs/1204.6152. Original paper copyright (c) 2012 the
author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1204_6152.QAryCount
public import Papers.arxiv_1204_6152.PathBranching
public import Papers.arxiv_1204_6152.PathMinimality

/-!
# Extremal Subtree Minimization for Complete `q`-ary Trees (Theorem 1.4 and Corollary 6.1)

Formalizes Section 6 (Theorem 1.4, Remark 2, and Corollary 6.1) of Li and Wang, *Further analysis
on the total number of subtrees of trees* (`arXiv:1204.6152v1`), building on the exact caterpillar
subtree count formulas in `Papers.arxiv_1204_6152.QAryCount`.

## Main declarations

- **Theorem 1.4 (Extremal minimization and uniqueness in `\mathscr{A}_n^q`)**:
  - `IsCompleteQAryTree.subtreeCount_qAryCaterpillar_le_and_eq_iff`
  - `IsCompleteQAryTree.subtreeCount_qAryCaterpillar_le`
  - `IsCompleteQAryTree.subtreeCount_eq_qAryCaterpillar_iff`
- **Corollary 6.1 (`n`-leaf binary caterpillars `\hat{T}_{n-2}^3`)**:
  - `subtreeCount_binaryCaterpillar`
  - `IsNLeafBinaryTree.subtreeCount_binaryCaterpillar_le`
  - `IsNLeafBinaryTree.subtreeCount_eq_binaryCaterpillar_iff`
  - `IsCompleteQAryTree.subtreeCount_binaryCaterpillar_le`
  - `IsCompleteQAryTree.subtreeCount_eq_binaryCaterpillar_iff`

## Source correspondence

Corresponds to Section 6 (Theorem 1.4, Remark 2, and Corollary 6.1) of
`MS.tex` (`arXiv:1204.6152v1`).

## Formalization notes

Theorem 1.4 in `MS.tex` states `q ≥ 2` without excluding `q = 2`
from the closed-form quotient formula, whose denominator `2^{q - 2} - 1` vanishes at `q = 2`
(handled in `Papers.arxiv_1204_6152.QAryCount` via `subtreeCount_qAryCaterpillar_two` and
`subtreeCount_qAryCaterpillar_cleared`). See `Errata.lean` and `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 1. Longest Paths and Extremal Surgery in `\mathscr{A}_n^q` -/

section QAryExtremal

variable {V : Type*}

/-- Every nonempty finite tree admits a path of maximum length (`T.diam`). -/
private lemma exists_longest_path [Finite V] [Nonempty V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ (x y : V) (p : T.Walk x y), p.IsPath ∧ ∀ (u v : V) (q : T.Walk u v),
      q.IsPath → q.length ≤ p.length := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset ℕ := (Finset.univ ×ˢ (Finset.univ : Finset V)).image fun uv ↦ T.dist uv.1 uv.2
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hSne : S.Nonempty := ⟨T.dist u₀ u₀, Finset.mem_image.mpr ⟨(u₀, u₀), by simp, rfl⟩⟩
  obtain ⟨uv, _, huv⟩ := Finset.mem_image.mp (Finset.max'_mem S hSne)
  let p : T.Walk uv.1 uv.2 := (hT.existsUnique_path uv.1 uv.2).choose
  have hp : p.IsPath := (hT.existsUnique_path uv.1 uv.2).choose_spec.1
  have hlen : p.length = S.max' hSne := (hT.dist_eq_length_of_isPath hp).symm.trans huv
  refine ⟨uv.1, uv.2, p, hp, fun u v q hq ↦ ?_⟩
  rw [hlen, ← hT.dist_eq_length_of_isPath hq]
  exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨(u, v), by simp, rfl⟩)

/-- Both endpoints of a longest path in a tree on `≥ 3` vertices are leaves. -/
private lemma isLeaf_start_of_longest_path [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) {x y : V} {p : T.Walk x y} (hp : p.IsPath)
    (hmax : ∀ (u v : V) (q : T.Walk u v), q.IsPath → q.length ≤ p.length) :
    T.IsLeaf x := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : 1 ≤ p.length := by
    by_contra h0; have hl0 : p.length = 0 := by omega
    cases p with
    | nil =>
      obtain ⟨w, hxw⟩ := exists_ne x; obtain ⟨q⟩ := hT.connected x w
      have hne : ¬q.Nil := Walk.not_nil_of_ne hxw.symm
      have hq1 := hmax x q.snd (Walk.cons (q.adj_snd hne) .nil) (q.adj_snd hne).isPath_toWalk
      simp at hq1
    | cons _ _ => simp at hl0
  have hne_nil : ¬p.Nil := by intro h; cases h; simp at hpos
  refine ⟨p.snd, p.adj_snd hne_nil, fun w hw ↦ ?_⟩
  by_contra hne
  have hnot : w ∉ p.support := fun hm ↦ hne (hT.isAcyclic.eq_snd_of_adj_start hp hw hm)
  have hle := hmax w y (Walk.cons hw.symm p) (hp.cons hnot (h := hw.symm))
  simp at hle

/-- In `IsCompleteQAryTree T n q` (`1 ≤ n`, `2 ≤ q`), a longest path has `2 ≤ p.length ≤ n + 1`. -/
private lemma length_longest_path_bounds [Fintype V] {T : SimpleGraph V} {n q : ℕ}
    (hA : IsCompleteQAryTree T n q) (hn : 1 ≤ n) (hq : 2 ≤ q)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath)
    (hmax : ∀ (u v : V) (q : T.Walk u v), q.IsPath → q.length ≤ p.length) :
    2 ≤ p.length ∧ p.length ≤ n + 1 := by
  classical
  obtain ⟨hT, hcard_nl, hdeg_nl⟩ := hA
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < (nonLeafFinset T).card)
  have hcard3 : 3 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using three_le_card_of_isNonLeaf (mem_nonLeafFinset.mp hv₀)
  have hsub : (Finset.Ico 1 p.length).image (fun i ↦ p.getVert i) ⊆ nonLeafFinset T := by
    intro z hz; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz; rw [Finset.mem_Ico] at hi
    rw [mem_nonLeafFinset, isNonLeaf_iff]
    refine ⟨p.getVert (i - 1), ?_, p.getVert (i + 1), ?_, fun heq ↦ ?_⟩
    · have h := (p.adj_getVert_succ (i := i - 1) (by omega)).symm
      rwa [show i - 1 + 1 = i by omega] at h
    · exact p.adj_getVert_succ (by omega)
    · have h := hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; omega)
        (by simp [Set.mem_ofPred_eq]; omega) heq; omega
  have hinj : Set.InjOn (fun i ↦ p.getVert i) (Finset.Ico 1 p.length) := fun i hi j hj h ↦ by
    rw [Finset.coe_Ico, Set.mem_Ico] at hi hj
    exact hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; omega)
      (by simp [Set.mem_ofPred_eq]; omega) h
  have hle_n : p.length - 1 ≤ n := by
    calc p.length - 1 = (Finset.Ico 1 p.length).card := by simp
      _ = ((Finset.Ico 1 p.length).image (fun i ↦ p.getVert i)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (nonLeafFinset T).card := Finset.card_le_card hsub
      _ = n := hcard_nl
  have h2 : 2 ≤ p.length := by
    by_contra hlt
    have hx_leaf := isLeaf_start_of_longest_path hT hcard3 hp hmax
    obtain ⟨z, hxz⟩ := hx_leaf.nonempty_neighborSet
    have hz_nl : T.IsNonLeaf z := hT.connected.isNonLeaf_of_adj_isLeaf
      (by simpa [Nat.card_eq_fintype_card] using hcard3) hxz.symm hx_leaf
    have hdz : T.degree z = q := hdeg_nl z (mem_nonLeafFinset.mpr hz_nl)
    obtain ⟨w, hwx⟩ := Fintype.exists_ne_of_one_lt_card
      (by rw [card_neighborSet_eq_degree, hdz]; omega : 1 < Fintype.card (T.neighborSet z))
      ⟨x, hxz.symm⟩
    have hzw : T.Adj z w.1 := w.2
    have hwx' : w.1 ≠ x := fun h ↦ hwx (Subtype.ext h)
    have hle := hmax x w.1 (Walk.cons hxz (Walk.cons hzw .nil))
      ((Walk.cons_isPath_iff hxz _).mpr ⟨hzw.isPath_toWalk, by simp [hxz.ne, hwx'.symm]⟩)
    change 2 ≤ p.length at hle; omega
  exact ⟨h2, by omega⟩

/-- If a longest path in `IsCompleteQAryTree T n q` has length `n + 1`, then
`T ≃g qAryCaterpillar n q`. -/
private lemma isCompleteQAryTree_iso_of_longest_path_eq [Fintype V] {T : SimpleGraph V}
    {n q : ℕ} (hA : IsCompleteQAryTree T n q) (hn : 1 ≤ n)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath)
    (hlen : p.length = n + 1) :
    Nonempty (T ≃g qAryCaterpillar n q) := by
  classical
  obtain ⟨hT, hcard_nl, hdeg_nl⟩ := hA
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < (nonLeafFinset T).card)
  have hcard3 : 3 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using three_le_card_of_isNonLeaf (mem_nonLeafFinset.mp hv₀)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hsub : (Finset.Ico 1 p.length).image (fun i ↦ p.getVert i) ⊆ nonLeafFinset T := by
    intro z hz; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz; rw [Finset.mem_Ico] at hi
    rw [mem_nonLeafFinset, isNonLeaf_iff]
    refine ⟨p.getVert (i - 1), ?_, p.getVert (i + 1), ?_, fun heq ↦ ?_⟩
    · have h := (p.adj_getVert_succ (i := i - 1) (by omega)).symm
      rwa [show i - 1 + 1 = i by omega] at h
    · exact p.adj_getVert_succ (by omega)
    · have h := hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; omega)
        (by simp [Set.mem_ofPred_eq]; omega) heq; omega
  have hinj : Set.InjOn (fun i ↦ p.getVert i) (Finset.Ico 1 p.length) := fun i hi j hj h ↦ by
    rw [Finset.coe_Ico, Set.mem_Ico] at hi hj
    exact hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; omega)
      (by simp [Set.mem_ofPred_eq]; omega) h
  have hnl_eq : (Finset.Ico 1 p.length).image (fun i ↦ p.getVert i) = nonLeafFinset T := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico, hlen, hcard_nl]; omega
  have hdeg_sp : ∀ k : Fin n, T.degree (p.getVert (k.val + 1)) = q := fun k ↦
    hdeg_nl _ (hnl_eq ▸ Finset.mem_image.mpr
      ⟨k.val + 1, Finset.mem_Ico.mpr ⟨by omega, by have := k.2; omega⟩, rfl⟩)
  let L (k : Fin n) : Finset V :=
    T.neighborFinset (p.getVert (k.val + 1)) \ {p.getVert k.val, p.getVert (k.val + 2)}
  have hL_card : ∀ k : Fin n, (L k).card = q - 2 := fun k ↦ by
    have hsub_pair : {p.getVert k.val, p.getVert (k.val + 2)} ⊆
        T.neighborFinset (p.getVert (k.val + 1)) := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact (p.adj_getVert_succ (i := k.val) (by have := k.2; omega)).symm
      · exact p.adj_getVert_succ (i := k.val + 1) (by have := k.2; omega)
    have hne_pair : p.getVert k.val ≠ p.getVert (k.val + 2) := fun h ↦ by
      have h' := hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; have := k.2; omega)
        (by simp [Set.mem_ofPred_eq]; have := k.2; omega) h; omega
    rw [Finset.card_sdiff_of_subset hsub_pair, Finset.card_pair hne_pair,
      card_neighborFinset_eq_degree, hdeg_sp k]
  have hL_not_path : ∀ (k : Fin n) {z : V}, z ∈ L k → z ∉ p.support := fun k z hz hzp ↦ by
    simp only [L, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hz
    obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
    subst hj_eq
    have hk_le : k.val + 1 ≤ p.length := hlen ▸ Nat.le_succ_of_le (Nat.succ_le_of_lt k.2)
    rcases Nat.lt_trichotomy j (k.val + 1) with hlt | heq | hgt
    · have hj1 : j + 1 < k.val + 1 := by
        by_contra hne; exact hz.2.1 (congrArg p.getVert (by omega))
      exact hT.isAcyclic.not_adj_getVert_of_add_one_lt hp hj1 hk_le hz.1.symm
    · exact T.ne_of_adj hz.1 (congrArg _ heq.symm)
    · have hk1 : (k.val + 1) + 1 < j := by
        by_contra hne; exact hz.2.2 (congrArg p.getVert (by omega))
      exact hT.isAcyclic.not_adj_getVert_of_add_one_lt hp hk1 hj_le hz.1
  have hL_leaf : ∀ (k : Fin n) {z : V}, z ∈ L k → T.IsLeaf z := fun k z hz ↦ by
    have hnot_nl : z ∉ nonLeafFinset T := by
      rw [← hnl_eq, Finset.mem_image]; rintro ⟨i, hi, rfl⟩; rw [Finset.mem_Ico] at hi
      exact hL_not_path k hz (p.getVert_mem_support i)
    rw [mem_nonLeafFinset, isNonLeaf_iff_not_isLeaf hT.connected] at hnot_nl
    exact not_not.mp hnot_nl
  let ek : ∀ k : Fin n, L k ≃ Fin (q - 2) := fun k ↦
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hL_card k)
  let toF : QAryCatVert n q → V := fun
    | Sum.inl i => p.getVert i.val
    | Sum.inr ⟨k, t⟩ => ((ek k).symm t).1
  have htoF_inj : Function.Injective toF := fun a b hab ↦ by
    rcases a with i | ⟨ka, ta⟩ <;> rcases b with j | ⟨kb, tb⟩
    · exact congrArg Sum.inl (Fin.ext (hp.getVert_injOn
        (by simp [Set.mem_ofPred_eq]; have := i.2; omega)
        (by simp [Set.mem_ofPred_eq]; have := j.2; omega) hab))
    · have hab' : p.getVert i.val = ((ek kb).symm tb).1 := hab
      exact (hL_not_path kb ((ek kb).symm tb).2 (hab' ▸ p.getVert_mem_support i.val)).elim
    · have hab' : p.getVert j.val = ((ek ka).symm ta).1 := hab.symm
      exact (hL_not_path ka ((ek ka).symm ta).2 (hab' ▸ p.getVert_mem_support j.val)).elim
    · have hab' : ((ek ka).symm ta).1 = ((ek kb).symm tb).1 := hab
      have hza := ((ek ka).symm ta).2; have hzb := ((ek kb).symm tb).2
      have hsp_eq := (hL_leaf ka hza).eq_of_adj
        ((mem_neighborFinset T _ _).mp (Finset.mem_sdiff.mp hza).1).symm
        (hab' ▸ ((mem_neighborFinset T _ _).mp (Finset.mem_sdiff.mp hzb).1).symm)
      have hk_eq : ka = kb := Fin.ext (by
        have h := hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; have := ka.2; omega)
          (by simp [Set.mem_ofPred_eq]; have := kb.2; omega) hsp_eq; omega)
      subst hk_eq; rw [(ek ka).symm.injective (Subtype.ext hab')]
  have htoF_surj : Function.Surjective toF := fun z ↦ by
    by_cases hzp : z ∈ p.support
    · obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
      subst hj_eq
      exact ⟨Sum.inl ⟨j, by omega⟩, rfl⟩
    · have hnot_nl : z ∉ nonLeafFinset T := by
        rw [← hnl_eq, Finset.mem_image]; rintro ⟨i, hi, rfl⟩; rw [Finset.mem_Ico] at hi
        exact hzp (p.getVert_mem_support i)
      have hz_leaf : T.IsLeaf z := by
        rw [mem_nonLeafFinset, isNonLeaf_iff_not_isLeaf hT.connected] at hnot_nl
        exact not_not.mp hnot_nl
      obtain ⟨u, hzu⟩ := hz_leaf.nonempty_neighborSet
      have hu_nl : u ∈ nonLeafFinset T := mem_nonLeafFinset.mpr
        (hT.connected.isNonLeaf_of_adj_isLeaf
          (by simpa [Nat.card_eq_fintype_card] using hcard3) hzu.symm hz_leaf)
      rw [← hnl_eq, Finset.mem_image] at hu_nl; obtain ⟨i, hi, rfl⟩ := hu_nl
      rw [Finset.mem_Ico] at hi
      let k : Fin n := ⟨i - 1, by omega⟩
      have hi_eq : p.getVert i = p.getVert (k.val + 1) := by congr 1; dsimp [k]; omega
      have hzL : z ∈ L k := by
        simp only [L, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨hi_eq ▸ hzu.symm, fun h ↦ hzp (h ▸ p.getVert_mem_support k.val),
          fun h ↦ hzp (h ▸ p.getVert_mem_support (k.val + 2))⟩
      exact ⟨Sum.inr ⟨k, ek k ⟨z, hzL⟩⟩, by simp [toF]⟩
  let eqv : QAryCatVert n q ≃ V := Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
  have h_adj_iff : ∀ u v : QAryCatVert n q,
      T.Adj (toF u) (toF v) ↔ (qAryCaterpillar n q).Adj u v := by
    intro u v
    rcases u with i | ⟨ka, ta⟩ <;> rcases v with j | ⟨kb, tb⟩
    · rw [qAryCaterpillar_adj]; simp only [toF]
      refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
      · rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
        · left; by_contra hne
          exact hT.isAcyclic.not_adj_getVert_of_add_one_lt hp (by omega)
            (by have := j.2; omega) hadj
        · exact absurd (congrArg _ heq) (T.ne_of_adj hadj)
        · right; by_contra hne
          exact hT.isAcyclic.not_adj_getVert_of_add_one_lt hp (by omega)
            (by have := i.2; omega) hadj.symm
      · rcases h with h | h
        · have hstep := p.adj_getVert_succ (i := i.val) (by have := j.2; omega)
          rwa [show i.val + 1 = j.val by omega] at hstep
        · have hstep := (p.adj_getVert_succ (i := j.val) (by have := i.2; omega)).symm
          rwa [show j.val + 1 = i.val by omega] at hstep
    · rw [qAryCaterpillar_adj]; simp only [toF]
      have hzb := ((ek kb).symm tb).2
      have hadjb : T.Adj (p.getVert (kb.val + 1)) ((ek kb).symm tb).1 :=
        (mem_neighborFinset T _ _).mp (Finset.mem_sdiff.mp hzb).1
      refine ⟨fun hadj ↦ hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; have := i.2; omega)
          (by simp [Set.mem_ofPred_eq]; have := kb.2; omega)
          ((hL_leaf kb hzb).eq_of_adj hadj.symm hadjb.symm),
        fun hval ↦ (congrArg p.getVert hval : p.getVert i.val = p.getVert (kb.val + 1)) ▸ hadjb⟩
    · rw [qAryCaterpillar_adj]; simp only [toF]
      have hza := ((ek ka).symm ta).2
      have hadja : T.Adj (p.getVert (ka.val + 1)) ((ek ka).symm ta).1 :=
        (mem_neighborFinset T _ _).mp (Finset.mem_sdiff.mp hza).1
      refine ⟨fun hadj ↦ hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; have := j.2; omega)
          (by simp [Set.mem_ofPred_eq]; have := ka.2; omega)
          ((hL_leaf ka hza).eq_of_adj hadj hadja.symm),
        fun hval ↦
          (congrArg p.getVert hval : p.getVert j.val = p.getVert (ka.val + 1)) ▸ hadja.symm⟩
    · rw [qAryCaterpillar_adj]; simp only [toF, iff_false]
      exact hT.connected.not_adj_of_isLeaf_of_isLeaf
        (by simpa [Nat.card_eq_fintype_card] using hcard3)
        (hL_leaf ka ((ek ka).symm ta).2) (hL_leaf kb ((ek kb).symm tb).2)
  refine ⟨{ toEquiv := eqv.symm, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  have h1 : toF (eqv.symm a) = a := eqv.apply_symm_apply a
  have h2 : toF (eqv.symm b) = b := eqv.apply_symm_apply b
  calc (qAryCaterpillar n q).Adj (eqv.symm a) (eqv.symm b)
      ↔ T.Adj (toF (eqv.symm a)) (toF (eqv.symm b)) := (h_adj_iff _ _).symm
    _ ↔ T.Adj a b := by rw [h1, h2]

private def walkGetVertAsc {T : SimpleGraph V} {x y : V} (p : T.Walk x y) :
    ∀ (a m : ℕ) (_hm : a + m ≤ p.length), T.Walk (p.getVert a) (p.getVert (a + m))
  | _, 0, _ => .nil
  | a, m + 1, hm =>
    .cons (p.adj_getVert_succ (by omega))
      ((walkGetVertAsc p (a + 1) m (by omega)).copy rfl (congrArg p.getVert (by omega)))

private lemma length_walkGetVertAsc {T : SimpleGraph V} {x y : V} (p : T.Walk x y) :
    ∀ (a m : ℕ) (_hm : a + m ≤ p.length), (walkGetVertAsc p a m _hm).length = m
  | _, 0, _ => rfl
  | a, m + 1, hm => by simp [walkGetVertAsc, length_walkGetVertAsc p (a + 1) m (by omega)]

private lemma mem_support_walkGetVertAsc {T : SimpleGraph V} {x y : V} (p : T.Walk x y) {z : V} :
    ∀ (a m : ℕ) (_hm : a + m ≤ p.length),
      z ∈ (walkGetVertAsc p a m _hm).support → ∃ k, a ≤ k ∧ k ≤ a + m ∧ z = p.getVert k
  | a, 0, _, hz => by
    simp only [walkGetVertAsc, Walk.support_nil, List.mem_singleton] at hz
    exact ⟨a, le_rfl, le_rfl, hz⟩
  | a, m + 1, hm, hz => by
    simp only [walkGetVertAsc, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨a, le_rfl, by omega, rfl⟩
    · rw [Walk.support_copy] at hz
      obtain ⟨k, h1, h2, rfl⟩ := mem_support_walkGetVertAsc p (a + 1) m (by omega) hz
      exact ⟨k, by omega, by omega, rfl⟩

private lemma isPath_walkGetVertAsc {T : SimpleGraph V} {x y : V} {p : T.Walk x y}
    (hp : p.IsPath) : ∀ (a m : ℕ) (_hm : a + m ≤ p.length), (walkGetVertAsc p a m _hm).IsPath
  | _, 0, _ => Walk.IsPath.nil
  | a, m + 1, hm => by
    dsimp only [walkGetVertAsc]; apply Walk.IsPath.cons
    · rw [Walk.isPath_copy]
      exact isPath_walkGetVertAsc hp (a + 1) m (by omega)
    · intro hmem; rw [Walk.support_copy] at hmem
      obtain ⟨k, h1, h2, hk⟩ := mem_support_walkGetVertAsc p (a + 1) m (by omega) hmem
      have h := hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; omega)
        (by simp [Set.mem_ofPred_eq]; omega) hk; omega

private def walkGetVertDesc {T : SimpleGraph V} {x y : V} (p : T.Walk x y) :
    ∀ (a m : ℕ) (_hm : a + m ≤ p.length), T.Walk (p.getVert (a + m)) (p.getVert a)
  | _, 0, _ => .nil
  | a, m + 1, hm =>
    .cons ((p.adj_getVert_succ (i := a + m) (by omega)).symm) (walkGetVertDesc p a m (by omega))

private lemma length_walkGetVertDesc {T : SimpleGraph V} {x y : V} (p : T.Walk x y) :
    ∀ (a m : ℕ) (_hm : a + m ≤ p.length), (walkGetVertDesc p a m _hm).length = m
  | _, 0, _ => rfl
  | a, m + 1, hm => by simp [walkGetVertDesc, length_walkGetVertDesc p a m (by omega)]

private lemma mem_support_walkGetVertDesc {T : SimpleGraph V} {x y : V} (p : T.Walk x y) {z : V} :
    ∀ (a m : ℕ) (_hm : a + m ≤ p.length),
      z ∈ (walkGetVertDesc p a m _hm).support → ∃ k, a ≤ k ∧ k ≤ a + m ∧ z = p.getVert k
  | a, 0, _, hz => by
    simp only [walkGetVertDesc, Walk.support_nil, List.mem_singleton] at hz
    exact ⟨a, le_rfl, le_rfl, hz⟩
  | a, m + 1, hm, hz => by
    simp only [walkGetVertDesc, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨a + m + 1, by omega, le_rfl, rfl⟩
    · obtain ⟨k, h1, h2, rfl⟩ := mem_support_walkGetVertDesc p a m (by omega) hz
      exact ⟨k, h1, by omega, rfl⟩

private lemma isPath_walkGetVertDesc {T : SimpleGraph V} {x y : V} {p : T.Walk x y}
    (hp : p.IsPath) : ∀ (a m : ℕ) (_hm : a + m ≤ p.length), (walkGetVertDesc p a m _hm).IsPath
  | _, 0, _ => Walk.IsPath.nil
  | a, m + 1, hm => by
    dsimp only [walkGetVertDesc]; apply Walk.IsPath.cons
    · exact isPath_walkGetVertDesc hp a m (by omega)
    · intro hmem
      obtain ⟨k, h1, h2, hk⟩ := mem_support_walkGetVertDesc p a m (by omega) hmem
      have h := hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; omega)
        (by simp [Set.mem_ofPred_eq]; omega) hk; omega

private lemma getVert_walkGetVertDesc {T : SimpleGraph V} {x y : V} (p : T.Walk x y) :
    ∀ (a m : ℕ) (_hm : a + m ≤ p.length) (j : ℕ) (_hj : j ≤ m),
      (walkGetVertDesc p a m _hm).getVert j = p.getVert (a + m - j)
  | _, 0, _, j, hj => by
    obtain rfl : j = 0 := by omega
    simp [walkGetVertDesc]
  | _, _ + 1, _, 0, _ => by simp [walkGetVertDesc]
  | a, m + 1, hm, j + 1, hj => by
    simp only [walkGetVertDesc, Walk.getVert_cons_succ]
    rw [getVert_walkGetVertDesc p a m (by omega) j (by omega)]; congr 1; omega

private lemma getVert_induce_val {G : SimpleGraph V} {s : Set V} {u v : V} (p : G.Walk u v)
    (hp : ∀ z ∈ p.support, z ∈ s) (j : ℕ) : ((p.induce s hp).getVert j).1 = p.getVert j := by
  induction p generalizing j with
  | nil => simp
  | cons _ _ ih => cases j with | zero => simp | succ j => simp [ih]

private lemma length_induce_walk {G : SimpleGraph V} {s : Set V} {u v : V} (p : G.Walk u v)
    (hp : ∀ z ∈ p.support, z ∈ s) : (p.induce s hp).length = p.length := by
  induction p <;> simp [*]

private lemma support_induce_map_val {G : SimpleGraph V} {s : Set V} {u v : V} (p : G.Walk u v)
    (hp : ∀ z ∈ p.support, z ∈ s) : (p.induce s hp).support.map Subtype.val = p.support := by
  induction p <;> simp [*]

private lemma adj_getVert_succ_mem_edges {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ {m : ℕ}, m < p.length → s(p.getVert m, p.getVert (m + 1)) ∈ p.edges := by
  induction p with
  | nil => intro m hm; simp at hm
  | cons _ _ ih =>
    intro m hm; cases m with
    | zero => simp
    | succ m => exact List.mem_cons_of_mem _ (ih (by simp at hm; omega))

private lemma not_mem_edges_of_forall {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {a b : V} (h : ∀ m, m < p.length → ¬((a = p.getVert m ∧ b = p.getVert (m + 1)) ∨
      (a = p.getVert (m + 1) ∧ b = p.getVert m))) : s(a, b) ∉ p.edges := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
    refine ⟨not_or.mp (by simpa using h 0 (by simp)), ih fun m hm ↦ ?_⟩
    simpa using h (m + 1) (by simp at hm ⊢; omega)

/-- If `3 ≤ q` and a longest path in `IsCompleteQAryTree T n q` has length `≤ n`, then rerouting
branches yields `T'` on `V` with `IsCompleteQAryTree T' n q` and `subtreeCount T' < subtreeCount T`.
-/
private lemma exists_reroute_strict_lt_of_longest_path_le [Fintype V] {T : SimpleGraph V}
    {n q : ℕ} (hA : IsCompleteQAryTree T n q) (hn : 1 ≤ n) (hq : 3 ≤ q)
    {x y_end : V} {p : T.Walk x y_end} (hp : p.IsPath)
    (hmax : ∀ (u v : V) (q : T.Walk u v), q.IsPath → q.length ≤ p.length)
    (hlen_le : p.length ≤ n) :
    ∃ T' : SimpleGraph V, IsCompleteQAryTree T' n q ∧ subtreeCount T' < subtreeCount T := by
  classical
  obtain ⟨hT, hcard_nl, hdeg_nl⟩ := hA
  have hbounds := length_longest_path_bounds ⟨hT, hcard_nl, hdeg_nl⟩ hn (by omega) hp hmax
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < (nonLeafFinset T).card)
  have hcard3 : 3 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using three_le_card_of_isNonLeaf (mem_nonLeafFinset.mp hv₀)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hx_leaf := isLeaf_start_of_longest_path hT hcard3 hp hmax
  have hyend_leaf : T.IsLeaf y_end := isLeaf_start_of_longest_path hT hcard3 hp.reverse
    fun u v q hq' ↦ by simpa using hmax u v q hq'
  let I : Finset V := (Finset.Ico 1 p.length).image (fun i ↦ p.getVert i)
  have hI_card : I.card < (nonLeafFinset T).card := by
    calc I.card ≤ (Finset.Ico 1 p.length).card := Finset.card_image_le
      _ = p.length - 1 := Nat.card_Ico 1 p.length
      _ < n := by omega
      _ = (nonLeafFinset T).card := hcard_nl.symm
  obtain ⟨w, hw_nl, hw_notI⟩ := Finset.exists_mem_notMem_of_card_lt_card hI_card
  have hw_not_supp : w ∉ p.support := fun hwp ↦ by
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
    subst hi_eq
    by_cases hi0 : i = 0
    · subst hi0; rw [Walk.getVert_zero] at hw_nl
      exact (mem_nonLeafFinset.mp hw_nl).not_isLeaf hx_leaf
    · by_cases hil : i = p.length
      · subst hil; rw [Walk.getVert_length] at hw_nl
        exact (mem_nonLeafFinset.mp hw_nl).not_isLeaf hyend_leaf
      · exact hw_notI (Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)
  let q₀ : T.Walk x w := (hT.existsUnique_path x w).choose
  have hq₀ : q₀.IsPath := (hT.existsUnique_path x w).choose_spec.1
  have hex_off : ∃ m ≤ q₀.length, q₀.getVert m ∉ p.support :=
    ⟨q₀.length, le_rfl, by simpa using hw_not_supp⟩
  let m := Nat.find hex_off
  have hm_spec := Nat.find_spec hex_off
  have hm_pos : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    have hmem : q₀.getVert m ∉ p.support := hm_spec.2
    rw [hm0, Walk.getVert_zero] at hmem
    exact hmem (Walk.start_mem_support p)
  have hu_supp : q₀.getVert (m - 1) ∈ p.support := by
    by_contra hnot; exact Nat.find_min hex_off (by omega) ⟨by omega, hnot⟩
  obtain ⟨i₀, hi₀_eq, hi₀_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu_supp
  have hy_nl : q₀.getVert m ∈ nonLeafFinset T := by
    by_cases hmw : m = q₀.length
    · simpa [hmw] using hw_nl
    · rw [mem_nonLeafFinset, isNonLeaf_iff]
      refine ⟨q₀.getVert (m - 1), ?_, q₀.getVert (m + 1), ?_, fun heq ↦ ?_⟩
      · have h := (q₀.adj_getVert_succ (i := m - 1) (by omega)).symm
        rwa [show m - 1 + 1 = m by omega] at h
      · exact q₀.adj_getVert_succ (by omega)
      · have h := hq₀.getVert_injOn (by simp [Set.mem_ofPred_eq]; omega)
          (by simp [Set.mem_ofPred_eq]; omega) heq; omega
  have hadj_i₀ : T.Adj (p.getVert i₀) (q₀.getVert m) := by
    rw [hi₀_eq]; have h := q₀.adj_getVert_succ (i := m - 1) (by omega)
    rwa [show m - 1 + 1 = m by omega] at h
  let P_idx : ℕ → Prop := fun l ↦
    l ≤ p.length ∧ ∃ y ∉ p.support, T.Adj (p.getVert l) y ∧ y ∈ nonLeafFinset T
  have hex_l : ∃ l, P_idx l := ⟨i₀, hi₀_le, q₀.getVert m, hm_spec.2, hadj_i₀, hy_nl⟩
  let l := Nat.find hex_l
  have hl_spec := Nat.find_spec hex_l
  have hl_le : l ≤ p.length := hl_spec.1
  obtain ⟨y, hy_not_supp, hly, hy_nl'⟩ := hl_spec.2
  have hl_bounds : 2 ≤ l ∧ l + 2 ≤ p.length := by
    have hdy : T.degree y = q := hdeg_nl y hy_nl'
    obtain ⟨z, hzl⟩ := Fintype.exists_ne_of_one_lt_card
      (by rw [card_neighborSet_eq_degree, hdy]; omega : 1 < Fintype.card (T.neighborSet y))
      ⟨p.getVert l, hly.symm⟩
    have hzy : T.Adj y z.1 := z.2
    have hzl' : z.1 ≠ p.getVert l := fun h ↦ hzl (Subtype.ext h)
    have hz_not_supp : z.1 ∉ p.support := fun hzp ↦ by
      obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
      rw [← hj_eq] at hzy hzl'
      have hj_ne : j ≠ l := fun h ↦ hzl' (congrArg _ h)
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · let q₁ : T.Walk (p.getVert j) (p.getVert l) :=
          (walkGetVertAsc p j (l - j) (by omega)).copy rfl (congrArg p.getVert (by omega))
        have hq₁ : q₁.IsPath := (Walk.isPath_copy _ _ _).mpr
          (isPath_walkGetVertAsc hp j (l - j) (by omega))
        let q₂ : T.Walk (p.getVert j) (p.getVert l) := Walk.cons hzy.symm (Walk.cons hly.symm .nil)
        have hq₂ : q₂.IsPath := (Walk.cons_isPath_iff hzy.symm _).mpr
          ⟨hly.symm.isPath_toWalk, by
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false, not_or]
            exact ⟨hzy.ne.symm, hzl'⟩⟩
        have hsupp := congrArg (fun r : T.Path _ _ ↦ r.val.support)
          ((hT.isAcyclic.subsingleton_path _ _).elim ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩)
        have hy_on : y ∈ q₁.support := hsupp ▸ (by simp [q₂])
        rw [Walk.support_copy] at hy_on
        obtain ⟨k, _, _, rfl⟩ := mem_support_walkGetVertAsc p j (l - j) (by omega) hy_on
        exact hy_not_supp (p.getVert_mem_support k)
      · let q₁ : T.Walk (p.getVert l) (p.getVert j) :=
          (walkGetVertAsc p l (j - l) (by omega)).copy rfl (congrArg p.getVert (by omega))
        have hq₁ : q₁.IsPath := (Walk.isPath_copy _ _ _).mpr
          (isPath_walkGetVertAsc hp l (j - l) (by omega))
        let q₂ : T.Walk (p.getVert l) (p.getVert j) := Walk.cons hly (Walk.cons hzy .nil)
        have hq₂ : q₂.IsPath := (Walk.cons_isPath_iff hly _).mpr
          ⟨hzy.isPath_toWalk, by
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false, not_or]
            exact ⟨hly.ne, hzl'.symm⟩⟩
        have hsupp := congrArg (fun r : T.Path _ _ ↦ r.val.support)
          ((hT.isAcyclic.subsingleton_path _ _).elim ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩)
        have hy_on : y ∈ q₁.support := hsupp ▸ (by simp [q₂])
        rw [Walk.support_copy] at hy_on
        obtain ⟨k, _, _, rfl⟩ := mem_support_walkGetVertAsc p l (j - l) (by omega) hy_on
        exact hy_not_supp (p.getVert_mem_support k)
    have h2 : 2 ≤ l := by
      by_contra hlt
      let tail : T.Walk (p.getVert l) y_end :=
        (walkGetVertAsc p l (p.length - l) (by omega)).copy rfl
          (by rw [show l + (p.length - l) = p.length by omega, Walk.getVert_length])
      have htail : tail.IsPath := (Walk.isPath_copy _ _ _).mpr
        (isPath_walkGetVertAsc hp l (p.length - l) (by omega))
      have hy_not_tail : y ∉ tail.support := fun hm ↦ by
        rw [Walk.support_copy] at hm
        obtain ⟨k, _, _, rfl⟩ := mem_support_walkGetVertAsc p l (p.length - l) (by omega) hm
        exact hy_not_supp (p.getVert_mem_support k)
      have hz_not_tail : z.1 ∉ tail.support := fun hm ↦ by
        rw [Walk.support_copy] at hm
        obtain ⟨k, _, _, hk⟩ := mem_support_walkGetVertAsc p l (p.length - l) (by omega) hm
        rw [hk] at hz_not_supp
        exact hz_not_supp (p.getVert_mem_support k)
      have hle := hmax z.1 y_end (Walk.cons hzy.symm (Walk.cons hly.symm tail))
        ((Walk.cons_isPath_iff hzy.symm _).mpr
          ⟨htail.cons hy_not_tail (h := hly.symm),
            by
              simp only [Walk.support_cons, List.mem_cons, not_or]
              exact ⟨hzy.ne.symm, hz_not_tail⟩⟩)
      dsimp [tail] at hle; rw [Walk.length_copy, length_walkGetVertAsc] at hle; omega
    have hup : l + 2 ≤ p.length := by
      by_contra hgt
      let tail : T.Walk (p.getVert l) x :=
        (walkGetVertDesc p 0 l (by omega)).copy
          (congrArg p.getVert (zero_add l)) (Walk.getVert_zero p)
      have htail : tail.IsPath := (Walk.isPath_copy _ _ _).mpr
        (isPath_walkGetVertDesc hp 0 l (by omega))
      have hy_not_tail : y ∉ tail.support := fun hm ↦ by
        rw [Walk.support_copy] at hm
        obtain ⟨k, _, _, rfl⟩ := mem_support_walkGetVertDesc p 0 l (by omega) hm
        exact hy_not_supp (p.getVert_mem_support k)
      have hz_not_tail : z.1 ∉ tail.support := fun hm ↦ by
        rw [Walk.support_copy] at hm
        obtain ⟨k, _, _, hk⟩ := mem_support_walkGetVertDesc p 0 l (by omega) hm
        rw [hk] at hz_not_supp
        exact hz_not_supp (p.getVert_mem_support k)
      have hle := hmax z.1 x (Walk.cons hzy.symm (Walk.cons hly.symm tail))
        ((Walk.cons_isPath_iff hzy.symm _).mpr
          ⟨htail.cons hy_not_tail (h := hly.symm),
            by
              simp only [Walk.support_cons, List.mem_cons, not_or]
              exact ⟨hzy.ne.symm, hz_not_tail⟩⟩)
      dsimp [tail] at hle; rw [Walk.length_copy, length_walkGetVertDesc] at hle; omega
    exact ⟨h2, hup⟩
  have hsp_leaf_nbr : ∀ {k : ℕ}, 1 ≤ k → k < l → ∀ {z : V},
      T.Adj (p.getVert k) z → z ≠ p.getVert (k - 1) → z ≠ p.getVert (k + 1) → T.IsLeaf z := by
    intro k hk1 hkl z hkz hz1 hz2
    have hz_not_supp : z ∉ p.support := fun hzp ↦ by
      obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
      subst hj_eq
      rcases Nat.lt_trichotomy j k with hlt | heq | hgt
      · have hj1 : j + 1 < k := by by_contra hne; exact hz1 (congrArg _ (by omega))
        exact hT.isAcyclic.not_adj_getVert_of_add_one_lt hp hj1 (by omega) hkz.symm
      · exact T.ne_of_adj hkz (congrArg _ heq.symm)
      · have hk1' : k + 1 < j := by by_contra hne; exact hz2 (congrArg _ (by omega))
        exact hT.isAcyclic.not_adj_getVert_of_add_one_lt hp hk1' hj_le hkz
    have hz_not_nl : z ∉ nonLeafFinset T := fun hznl ↦
      Nat.find_min hex_l hkl ⟨by omega, z, hz_not_supp, hkz, hznl⟩
    rw [mem_nonLeafFinset, isNonLeaf_iff_not_isLeaf hT.connected] at hz_not_nl
    exact not_not.mp hz_not_nl
  let S_reroute : Finset V := T.neighborFinset y \ {p.getVert l}
  have hS_card : S_reroute.card = q - 1 := by
    rw [Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.mpr ((mem_neighborFinset T y _).mpr hly.symm)),
      Finset.card_singleton, card_neighborFinset_eq_degree, hdeg_nl y hy_nl']
  have hS_ne : S_reroute.Nonempty := Finset.card_pos.mp (by omega)
  have hS_adj : ∀ w ∈ S_reroute, T.Adj y w := fun w hw ↦
    (mem_neighborFinset T y w).mp (Finset.mem_sdiff.mp hw).1
  have hS_ne_vl : ∀ w ∈ S_reroute, w ≠ p.getVert l := fun w hw ↦
    Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hw).2
  have hyx : y ≠ x := fun h ↦ hy_not_supp (h ▸ Walk.start_mem_support p)
  have hsupp_in_br : ∀ {k : ℕ}, k ≤ p.length → p.getVert k ∈ branchSet T y (p.getVert l) := by
    intro k hk
    refine ⟨fun h ↦ hy_not_supp (h ▸ p.getVert_mem_support k), hly.ne, ?_⟩
    rcases le_total k l with hkl | hlk
    · let w₁ : T.Walk (p.getVert l) (p.getVert k) :=
        (walkGetVertDesc p k (l - k) (by omega)).copy (congrArg p.getVert (by omega)) rfl
      refine ⟨w₁.induce ({y}ᶜ : Set V) fun z hz hzy ↦ ?_⟩
      dsimp [w₁] at hz; rw [Walk.support_copy] at hz
      obtain ⟨j, _, _, rfl⟩ := mem_support_walkGetVertDesc p k (l - k) (by omega) hz
      exact hy_not_supp (hzy ▸ p.getVert_mem_support j)
    · let w₁ : T.Walk (p.getVert l) (p.getVert k) :=
        (walkGetVertAsc p l (k - l) (by omega)).copy rfl (congrArg p.getVert (by omega))
      refine ⟨w₁.induce ({y}ᶜ : Set V) fun z hz hzy ↦ ?_⟩
      dsimp [w₁] at hz; rw [Walk.support_copy] at hz
      obtain ⟨j, _, _, rfl⟩ := mem_support_walkGetVertAsc p l (k - l) (by omega) hz
      exact hy_not_supp (hzy ▸ p.getVert_mem_support j)
  have hx_not_br : ∀ w ∈ S_reroute, x ∉ branchSet T y w := fun w hw hxw ↦ by
    have hx_vl : x ∈ branchSet T y (p.getVert l) := by
      simpa using hsupp_in_br (k := 0) (Nat.zero_le _)
    exact Set.disjoint_left.mp (IsTree.disjoint_branchSet hT hly.symm (hS_adj w hw)
      (hS_ne_vl w hw).symm) hx_vl hxw
  have hsupp_core : ∀ {k : ℕ}, k ≤ p.length → p.getVert k ∈ rerouteCore T y S_reroute := fun hk ↦
    mem_rerouteCore_of_notMem fun w hw hkw ↦ Set.disjoint_left.mp
      (IsTree.disjoint_branchSet hT hly.symm (hS_adj w hw) (hS_ne_vl w hw).symm)
      (hsupp_in_br hk) hkw
  let A := rerouteCore T y S_reroute
  let T_S := T.induce A
  have hT_S : T_S.IsTree := isTree_induce_rerouteCore hT y S_reroute
  let y_S : A := ⟨y, mem_rerouteCore_self T y S_reroute⟩
  let x_S : A := ⟨x, by simpa using hsupp_core (k := 0) (Nat.zero_le _)⟩
  let descT : T.Walk (p.getVert l) x :=
    (walkGetVertDesc p 0 l (by omega)).copy
      (congrArg p.getVert (zero_add l)) (Walk.getVert_zero p)
  have hdesc_sub : ∀ z ∈ descT.support, z ∈ A := fun z hz ↦ by
    dsimp [descT] at hz; rw [Walk.support_copy] at hz
    obtain ⟨k, _, hk2, rfl⟩ := mem_support_walkGetVertDesc p 0 l (by omega) hz
    exact hsupp_core (by omega)
  have hdesc_path : descT.IsPath :=
    (Walk.isPath_copy (walkGetVertDesc p 0 l (by omega))
      (congrArg p.getVert (zero_add l)) (Walk.getVert_zero p)).mpr
      (isPath_walkGetVertDesc hp 0 l (by omega))
  let pw : T_S.Walk y_S x_S :=
    Walk.cons (show T_S.Adj y_S ⟨p.getVert l, hsupp_core hl_le⟩ from hly.symm)
      (descT.induce A hdesc_sub)
  have hpw_len : pw.length = l + 1 := by
    dsimp [pw, descT]
    rw [length_induce_walk, Walk.length_copy, length_walkGetVertDesc]
  have hpw_path : pw.IsPath := by
    dsimp [pw]
    refine (Walk.cons_isPath_iff _ _).mpr ⟨?_, ?_⟩
    · rw [Walk.isPath_def]
      have hnod := hdesc_path.support_nodup
      rw [← support_induce_map_val descT hdesc_sub] at hnod; exact hnod.of_map
    · intro hm
      have hm' : y ∈ (descT.induce A hdesc_sub).support.map Subtype.val :=
        List.mem_map.mpr ⟨y_S, hm, rfl⟩
      rw [support_induce_map_val] at hm'
      dsimp [descT] at hm'; rw [Walk.support_copy] at hm'
      obtain ⟨k, _, _, rfl⟩ := mem_support_walkGetVertDesc p 0 l (by omega) hm'
      exact hy_not_supp (p.getVert_mem_support k)
  have hpw_getVert : ∀ j, 1 ≤ j → j ≤ l + 1 → (pw.getVert j).1 = p.getVert (l + 1 - j) := by
    intro j hj1 hjl; cases j with | zero => omega | succ j' =>
      dsimp [pw, descT]; rw [getVert_induce_val]
      change ((walkGetVertDesc p 0 l (by omega)).copy _ _).getVert j' = _
      have hcopy : ∀ {u v u' v' : V} (w : T.Walk u v) (hu : u = u') (hv : v = v') (i : ℕ),
          (w.copy hu hv).getVert i = w.getVert i := by
        intro _ _ _ _ _ hu hv _; subst hu; subst hv; rfl
      rw [hcopy, getVert_walkGetVertDesc p 0 l (by omega) j' (by omega)]; congr 1; omega
  have hpw_mem_iff : ∀ z : A, z ∈ pw.support ↔ z.1 = y ∨ ∃ k ≤ l, z.1 = p.getVert k := fun z ↦ by
    rw [Walk.mem_support_iff_exists_getVert, hpw_len]
    constructor
    · rintro ⟨j, hj_eq, hj⟩
      subst hj_eq
      cases j with
      | zero => left; rfl
      | succ j' => right; exact ⟨l - j', by omega, by
          have h := hpw_getVert (j' + 1) (by omega) hj
          rwa [show l + 1 - (j' + 1) = l - j' by omega] at h⟩
    · rintro (hzy | ⟨k, hkl, hzk⟩)
      · exact ⟨0, Subtype.ext hzy.symm, Nat.zero_le _⟩
      · have h1 : 1 ≤ l + 1 - k := by omega
        have h2 : l + 1 - k ≤ l + 1 := Nat.sub_le (l + 1) k
        refine ⟨l + 1 - k, Subtype.ext ?_, h2⟩
        rw [hpw_getVert (l + 1 - k) h1 h2, Nat.sub_sub_self (Nat.le_succ_of_le hkl), hzk]
  -- Edge in `T_S` not in `pw.edges` iff endpoints are not consecutive on `pw`.
  have not_mem_pw_edges : ∀ {a b : A}, T_S.Adj a b →
      (∀ m, m < pw.length → ¬((a = pw.getVert m ∧ b = pw.getVert (m + 1)) ∨
        (a = pw.getVert (m + 1) ∧ b = pw.getVert m))) →
      s(a, b) ∉ pw.edges := fun _ hnot ↦ not_mem_edges_of_forall pw hnot
  -- Branch count at `j = 0` (`y_S`) and `j = l + 1` (`x_S`) are both `1`.
  have hbr_zero :
      subtreeCountAt (T_S.induce (pathBranchSet T_S pw 0))
        ⟨pw.getVert 0, mem_pathBranchSet_self T_S pw 0⟩ = 1 := by
    have hsub : Subsingleton (pathBranchSet T_S pw 0) := by
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩
      have heq : ∀ z ∈ pathBranchSet T_S pw 0, z = y_S := fun z ⟨r⟩ ↦ by
        cases r with
        | nil => rfl
        | @cons _ c _ hstep _ =>
          obtain ⟨hadj, hnot_e⟩ := deleteEdges_adj.mp hstep
          have hc_mem : c.1 ∈ T.neighborFinset y := (mem_neighborFinset T y c.1).mpr hadj
          have hc_not : c.1 ∉ S_reroute := fun hS ↦ c.2 (Set.mem_iUnion₂.mpr
            ⟨c.1, hS, mem_branchSet_self (hS_adj c.1 hS)⟩)
          have hcvl : c.1 = p.getVert l := by
            by_contra hne; exact hc_not (Finset.mem_sdiff.mpr ⟨hc_mem, by simp [hne]⟩)
          have hc_eq : c = pw.getVert 1 := Subtype.ext (hcvl.trans
            (by simp [hpw_getVert 1 (by omega) (by omega)]))
          have hedge : s(y_S, c) ∈ pw.edges := by
            have he := adj_getVert_succ_mem_edges pw (m := 0) (by omega)
            rw [Walk.getVert_zero, zero_add, ← hc_eq] at he
            exact he
          exact (hnot_e hedge).elim
      exact (heq a ha).trans (heq b hb).symm
    have _ : Subsingleton (pathBranchSet T_S pw 0) := hsub
    exact subtreeCountAt_of_subsingleton _ _
  have hbr_last :
      subtreeCountAt (T_S.induce (pathBranchSet T_S pw (pw.length)))
        ⟨pw.getVert pw.length, mem_pathBranchSet_self T_S pw pw.length⟩ = 1 := by
    have hsub : Subsingleton (pathBranchSet T_S pw pw.length) := by
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩
      have heq : ∀ z ∈ pathBranchSet T_S pw pw.length, z = x_S := fun z ⟨r⟩ ↦ by
        rw [Walk.getVert_length] at r
        cases r with
        | nil => rfl
        | @cons _ c _ hstep _ =>
          obtain ⟨hadj, hnot_e⟩ := deleteEdges_adj.mp hstep
          have h1 : T.Adj x (p.getVert 1) := by
            simpa using p.adj_getVert_succ (i := 0) (by omega)
          have hcv1 : c.1 = p.getVert 1 := hx_leaf.eq_of_adj hadj h1
          have hc_eq : c = pw.getVert l := Subtype.ext (hcv1.trans
            (by
              have h := hpw_getVert l (by omega) (by omega)
              rw [show l + 1 - l = 1 by omega] at h
              exact h.symm))
          have hedge : s(x_S, c) ∈ pw.edges := by
            have he := adj_getVert_succ_mem_edges pw (m := l) (by omega)
            rw [hpw_len.symm, Walk.getVert_length, ← hc_eq, Sym2.eq_swap] at he
            exact he
          exact (hnot_e hedge).elim
      exact (heq a ha).trans (heq b hb).symm
    have _ : Subsingleton (pathBranchSet T_S pw pw.length) := hsub
    exact subtreeCountAt_of_subsingleton _ _
  -- Branch count at `pw.getVert m` for `2 ≤ m ≤ l` (`1 ≤ k ≤ l - 1`) equals `2 ^ (q - 2)`.
  have hbr_mid : ∀ m, 2 ≤ m → m ≤ l →
      subtreeCountAt (T_S.induce (pathBranchSet T_S pw m))
        ⟨pw.getVert m, mem_pathBranchSet_self T_S pw m⟩ = 2 ^ (q - 2) := by
    intro m hm2 hml
    let k := l + 1 - m
    have hk_bounds : 1 ≤ k ∧ k ≤ l - 1 := ⟨by omega, by omega⟩
    have hwm_val : (pw.getVert m).1 = p.getVert k := hpw_getVert m (by omega) (by omega)
    let Bm := pathBranchSet T_S pw m
    let Tm := T_S.induce Bm
    have hTm : Tm.IsTree := isTree_induce_pathBranchSet hT_S pw m
    let rm : Bm := ⟨pw.getVert m, mem_pathBranchSet_self T_S pw m⟩
    have hnbr_leaf : ∀ w : Bm, Tm.Adj rm w → Tm.IsLeaf w := fun w hrmw ↦ by
      have hadjT : T.Adj (p.getVert k) w.1.1 := hwm_val ▸ hrmw
      have hnot_e : s(pw.getVert m, w.1) ∉ pw.edges := by
        intro he
        have hw_reach : (T_S.deleteEdges {e | e ∈ pw.edges}).Reachable (pw.getVert m) w.1 := w.2
        have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT_S.isAcyclic hrmw
        rw [isBridge_iff] at hbr
        obtain ⟨q_walk⟩ := hw_reach
        have hle_g : T_S.deleteEdges {e | e ∈ pw.edges} ≤
            T_S \ fromEdgeSet {s(pw.getVert m, w.1)} := fun {u v} he' ↦
          ⟨he'.1, fun hsm ↦
            have h_eq : s(u, v) = s(pw.getVert m, w.1) := hsm.1
            he'.2 ⟨show s(u, v) ∈ pw.edges from h_eq.symm ▸ he, hsm.2⟩⟩
        exact hbr ⟨q_walk.mapLe hle_g⟩
      have hw_ne1 : w.1.1 ≠ p.getVert (k + 1) := fun h ↦ hnot_e (by
        have hprev : pw.getVert (m - 1) = w.1 := Subtype.ext (by
          rw [hpw_getVert (m - 1) (by omega) (by omega), h]; congr 1; omega)
        have he := adj_getVert_succ_mem_edges pw (m := m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega, hprev, Sym2.eq_swap] at he; exact he)
      have hw_ne2 : w.1.1 ≠ p.getVert (k - 1) := fun h ↦ hnot_e (by
        have hnext : pw.getVert (m + 1) = w.1 := Subtype.ext (by
          rw [hpw_getVert (m + 1) (by omega) (by omega), h]; congr 1)
        have he := adj_getVert_succ_mem_edges pw (m := m) (by omega)
        rwa [hnext] at he)
      have hw_leafT : T.IsLeaf w.1.1 := hsp_leaf_nbr hk_bounds.1 (by omega) hadjT hw_ne2 hw_ne1
      refine ⟨rm, hrmw.symm, fun u hu ↦ Subtype.ext (Subtype.ext ?_)⟩
      have h1 : T.Adj w.1.1 rm.1.1 := by
        change T.Adj w.1.1 (pw.getVert m).1
        rw [hwm_val]; exact hadjT.symm
      exact hw_leafT.eq_of_adj hu h1
    let Lk : Finset V :=
      T.neighborFinset (p.getVert k) \ {p.getVert (k - 1), p.getVert (k + 1)}
    have hLk_card : Lk.card = q - 2 := by
      have hsub_p : {p.getVert (k - 1), p.getVert (k + 1)} ⊆ T.neighborFinset (p.getVert k) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl
        · have h := (p.adj_getVert_succ (i := k - 1) (by omega)).symm
          rwa [show k - 1 + 1 = k by omega] at h
        · exact p.adj_getVert_succ (by omega)
      have hne_p : p.getVert (k - 1) ≠ p.getVert (k + 1) := fun h ↦ by
        have h' := hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; omega)
          (by simp [Set.mem_ofPred_eq]; omega) h; omega
      have hvk_nl : p.getVert k ∈ nonLeafFinset T := mem_nonLeafFinset.mpr
        ⟨p.getVert (k - 1),
          (by have h := (p.adj_getVert_succ (i := k - 1) (by omega)).symm
              rwa [show k - 1 + 1 = k by omega] at h),
          p.getVert (k + 1), p.adj_getVert_succ (by omega), hne_p⟩
      rw [Finset.card_sdiff_of_subset hsub_p, Finset.card_pair hne_p,
        card_neighborFinset_eq_degree, hdeg_nl _ hvk_nl]
    have hnb_card : (Tm.neighborFinset rm).card = Lk.card := by
      refine Finset.card_bij (fun (w : Bm) _ ↦ w.1.1) ?_ ?_ ?_
      · intro w hw
        have hrmw : Tm.Adj rm w := (mem_neighborFinset Tm rm w).mp hw
        have hadjT : T.Adj (p.getVert k) w.1.1 := hwm_val ▸ hrmw
        have hnot_e : s(pw.getVert m, w.1) ∉ pw.edges := by
          intro he
          have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT_S.isAcyclic hrmw
          rw [isBridge_iff] at hbr
          obtain ⟨q_walk⟩ := w.2
          have hle_g : T_S.deleteEdges {e | e ∈ pw.edges} ≤
              T_S \ fromEdgeSet {s(pw.getVert m, w.1)} := fun {u v} he' ↦
            ⟨he'.1, fun hsm ↦
              have h_eq : s(u, v) = s(pw.getVert m, w.1) := hsm.1
              he'.2 ⟨show s(u, v) ∈ pw.edges from h_eq.symm ▸ he, hsm.2⟩⟩
          exact hbr ⟨q_walk.mapLe hle_g⟩
        simp only [Lk, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        refine ⟨hadjT, fun h ↦ hnot_e ?_, fun h ↦ hnot_e ?_⟩
        · have hnext : pw.getVert (m + 1) = w.1 := Subtype.ext (by
            rw [hpw_getVert (m + 1) (by omega) (by omega), h]; congr 1)
          have he := adj_getVert_succ_mem_edges pw (m := m) (by omega); rwa [hnext] at he
        · have hprev : pw.getVert (m - 1) = w.1 := Subtype.ext (by
            rw [hpw_getVert (m - 1) (by omega) (by omega), h]; congr 1; omega)
          have he := adj_getVert_succ_mem_edges pw (m := m - 1) (by omega)
          rw [show m - 1 + 1 = m by omega, hprev, Sym2.eq_swap] at he; exact he
      · intro _ _ _ _ h; exact Subtype.ext (Subtype.ext h)
      · intro z hz
        simp only [Lk, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hz
        have hz_leaf : T.IsLeaf z := hsp_leaf_nbr hk_bounds.1 (by omega) hz.1 hz.2.1 hz.2.2
        have hzA : z ∈ A := mem_rerouteCore_of_notMem fun w hw hzw ↦ by
          have hvk_not_br : p.getVert k ∉ branchSet T y w := fun hvk_br ↦
            Set.disjoint_left.mp
              (IsTree.disjoint_branchSet hT hly.symm (hS_adj w hw) (hS_ne_vl w hw).symm)
              (hsupp_in_br (by omega)) hvk_br
          obtain ⟨hzy_ne, hwu, ⟨r_walk⟩⟩ := hzw
          by_cases hzw_eq : z = w
          · subst hzw_eq
            exact hvk_not_br (mem_branchSet_of_adj (mem_branchSet_self (hS_adj z hw)) hz.1.symm
              (fun h ↦ hy_not_supp (h ▸ p.getVert_mem_support k)))
          · have hne_sub : (⟨z, hzy_ne⟩ : ({y}ᶜ : Set V)) ≠ ⟨w, hwu⟩ :=
              fun h ↦ hzw_eq (congrArg Subtype.val h)
            let r_rev := r_walk.reverse
            have hnot_nil : ¬r_rev.Nil := Walk.not_nil_of_ne hne_sub
            let c := r_rev.snd
            have hzc : T.Adj z c.1 := r_rev.adj_snd hnot_nil
            have hcvk : c.1 = p.getVert k := hz_leaf.eq_of_adj hzc hz.1.symm
            have hc_br : c.1 ∈ branchSet T y w :=
              ⟨c.2, hwu, ⟨r_rev.tail.reverse⟩⟩
            exact hvk_not_br (hcvk ▸ hc_br)
        have hadj_mz : T_S.Adj (pw.getVert m) ⟨z, hzA⟩ := by
          change T.Adj (pw.getVert m).1 z
          rw [hwm_val]; exact hz.1
        have hnot_e : s(pw.getVert m, (⟨z, hzA⟩ : A)) ∉ pw.edges :=
          not_mem_pw_edges hadj_mz fun j hj hpair ↦ by
            have hz_on : (⟨z, hzA⟩ : A) ∈ pw.support := by
              rcases hpair with ⟨_, h⟩ | ⟨_, h⟩
              · rw [h]; exact pw.getVert_mem_support (j + 1)
              · rw [h]; exact pw.getVert_mem_support j
            rcases (hpw_mem_iff ⟨z, hzA⟩).mp hz_on with hzy | ⟨i, hil, hzi⟩
            · exact (mem_nonLeafFinset.mp hy_nl').not_isLeaf (hzy ▸ hz_leaf)
            · have hi_eq : p.getVert i = z := hzi.symm
              rcases Nat.lt_trichotomy i k with hlt | heq | hgt
              · have hi1 : i + 1 < k := by
                  by_contra hne; exact hz.2.1 (by rw [← hi_eq]; congr 1; omega)
                exact hT.isAcyclic.not_adj_getVert_of_add_one_lt hp hi1 (by omega)
                  (hi_eq ▸ hz.1.symm)
              · exact T.ne_of_adj hz.1 (by rw [← hi_eq, heq])
              · have hk1 : k + 1 < i := by
                  by_contra hne; exact hz.2.2 (by rw [← hi_eq]; congr 1; omega)
                exact hT.isAcyclic.not_adj_getVert_of_add_one_lt hp hk1 (by omega)
                  (hi_eq ▸ hz.1)
        have hzBm : (⟨z, hzA⟩ : A) ∈ Bm :=
          Adj.reachable (deleteEdges_adj.mpr ⟨hadj_mz, hnot_e⟩)
        refine ⟨⟨⟨z, hzA⟩, hzBm⟩, (mem_neighborFinset Tm rm _).mpr hadj_mz, rfl⟩
    rw [subtreeCountAt_eq_prod_neighborFinset hTm rm]
    trans ∏ _w ∈ Tm.neighborFinset rm, 2
    · refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hadj := (mem_neighborFinset Tm rm w).mp hw
      rw [dite_eq_left hadj]
      have _ := subsingleton_branchSet_of_isLeaf hadj (hnbr_leaf w hadj)
      rw [@subtreeCountAt_of_subsingleton _ (Fintype.ofFinite _) _ _]
    · rw [Finset.prod_const, hnb_card, hLk_card]
  -- At `j = 1` (`pw.getVert 1 = p.getVert l`), `subtreeCountAt ≥ 3 * 2 ^ (q - 3) > 2 ^ (q - 2)`.
  have hbr_one :
      2 ^ (q - 2) <
        subtreeCountAt (T_S.induce (pathBranchSet T_S pw 1))
          ⟨pw.getVert 1, mem_pathBranchSet_self T_S pw 1⟩ := by
    let B1 := pathBranchSet T_S pw 1
    let T1 := T_S.induce B1
    have hT1 : T1.IsTree := isTree_induce_pathBranchSet hT_S pw 1
    let r1 : B1 := ⟨pw.getVert 1, mem_pathBranchSet_self T_S pw 1⟩
    have hw1_val : (pw.getVert 1).1 = p.getVert l := by
      have h := hpw_getVert 1 (by omega) (by omega); rwa [show l + 1 - 1 = l by omega] at h
    have hnot_e_vl : ∀ {z : A}, T_S.Adj (pw.getVert 1) z →
        z.1 ≠ y → z.1 ≠ p.getVert (l - 1) → s(pw.getVert 1, z) ∉ pw.edges := by
      intro z hadj hzy hzl1
      refine not_mem_pw_edges hadj fun j hj hpair ↦ ?_
      have hz_on : z ∈ pw.support := by
        rcases hpair with ⟨_, h⟩ | ⟨_, h⟩
        · rw [h]; exact pw.getVert_mem_support (j + 1)
        · rw [h]; exact pw.getVert_mem_support j
      rcases (hpw_mem_iff z).mp hz_on with hzy' | ⟨i, hil, hzi⟩
      · exact hzy hzy'
      · have hadjT : T.Adj (p.getVert l) (p.getVert i) := hzi ▸ hw1_val ▸ hadj
        rcases Nat.lt_trichotomy i l with hlt | heq | hgt
        · have hi1 : i + 1 < l := by by_contra hne; exact hzl1 (by rw [hzi]; congr 1; omega)
          exact hT.isAcyclic.not_adj_getVert_of_add_one_lt hp hi1 hl_le hadjT.symm
        · exact T.ne_of_adj hadjT (congrArg p.getVert heq.symm)
        · omega
    let vl1A : A := ⟨p.getVert (l + 1), hsupp_core (by omega)⟩
    let vl2A : A := ⟨p.getVert (l + 2), hsupp_core (by omega)⟩
    have hadj_vl1 : T_S.Adj (pw.getVert 1) vl1A := by
      change T.Adj (pw.getVert 1).1 (p.getVert (l + 1))
      rw [hw1_val]; exact p.adj_getVert_succ (i := l) (by omega)
    have hvl1_ne_y : vl1A.1 ≠ y := fun h ↦ hy_not_supp (h ▸ p.getVert_mem_support (l + 1))
    have hvl1_ne_l1 : vl1A.1 ≠ p.getVert (l - 1) := fun h ↦ by
      have h' := hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; omega)
        (by simp [Set.mem_ofPred_eq]; omega) h; omega
    have hvl1_B1 : vl1A ∈ B1 :=
      Adj.reachable (deleteEdges_adj.mpr ⟨hadj_vl1, hnot_e_vl hadj_vl1 hvl1_ne_y hvl1_ne_l1⟩)
    have hadj_vl2 : T_S.Adj vl1A vl2A := p.adj_getVert_succ (i := l + 1) (by omega)
    have hnot_e_vl2 : s(vl1A, vl2A) ∉ pw.edges := not_mem_pw_edges hadj_vl2 fun j hj hpair ↦ by
      have h1_on : vl1A ∈ pw.support := by
        rcases hpair with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; exact pw.getVert_mem_support j
        · rw [h]; exact pw.getVert_mem_support (j + 1)
      rcases (hpw_mem_iff vl1A).mp h1_on with h1y | ⟨i, hil, h1i⟩
      · exact hvl1_ne_y h1y
      · have h' := hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; omega)
          (by simp [Set.mem_ofPred_eq]; omega) h1i; omega
    have hvl2_B1 : vl2A ∈ B1 := hvl1_B1.trans
      (Adj.reachable (deleteEdges_adj.mpr ⟨hadj_vl2, hnot_e_vl2⟩))
    let u1 : B1 := ⟨vl1A, hvl1_B1⟩
    let u2 : B1 := ⟨vl2A, hvl2_B1⟩
    have hu1_adj : T1.Adj r1 u1 := hadj_vl1
    have hu2_adj : T1.Adj u1 u2 := hadj_vl2
    have hu1_br : 2 ≤ @subtreeCountAt _ (T1.induce (branchSet T1 r1 u1)) (Fintype.ofFinite _)
        ⟨u1, mem_branchSet_self hu1_adj⟩ := by
      have hadj12 : (T1.induce (branchSet T1 r1 u1)).Adj
          ⟨u1, mem_branchSet_self hu1_adj⟩
          ⟨u2, mem_branchSet_of_adj (mem_branchSet_self hu1_adj) hu2_adj fun h ↦ by
            have heq : p.getVert (l + 2) = p.getVert l :=
              (congrArg (fun x : B1 ↦ x.1.1) h).trans hw1_val
            have h' := hp.getVert_injOn (by simp [Set.mem_ofPred_eq]; omega)
              (by simp [Set.mem_ofPred_eq]; omega) heq
            omega⟩ :=
        hu2_adj
      exact @two_le_subtreeCountAt_of_adj _ (Fintype.ofFinite _) _ _ _ hadj12
    let R : Finset V :=
      T.neighborFinset (p.getVert l) \ {y, p.getVert (l - 1), p.getVert (l + 1)}
    have hR_card : R.card = q - 3 := by
      have hsub3 : {y, p.getVert (l - 1), p.getVert (l + 1)} ⊆
          T.neighborFinset (p.getVert l) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        · exact hly
        · have h := (p.adj_getVert_succ (i := l - 1) (by omega)).symm
          rwa [show l - 1 + 1 = l by omega] at h
        · exact p.adj_getVert_succ (i := l) (by omega)
      have hne1 : y ≠ p.getVert (l - 1) := fun h ↦ hy_not_supp (h ▸ p.getVert_mem_support (l - 1))
      have hne2 : y ≠ p.getVert (l + 1) := hvl1_ne_y.symm
      have hne3 : p.getVert (l - 1) ≠ p.getVert (l + 1) := hvl1_ne_l1.symm
      rw [Finset.card_sdiff_of_subset hsub3,
        Finset.card_insert_of_notMem (by simp [hne1, hne2]),
        Finset.card_pair hne3, card_neighborFinset_eq_degree,
        hdeg_nl _ (mem_nonLeafFinset.mpr ⟨y, hly, p.getVert (l - 1),
          (by have h := (p.adj_getVert_succ (i := l - 1) (by omega)).symm
              rwa [show l - 1 + 1 = l by omega] at h), hne1⟩)]
    have hR_embed : ∀ z ∈ R, ∃ w : B1, w ∈ T1.neighborFinset r1 ∧ w ≠ u1 ∧ w.1.1 = z := by
      intro z hz
      simp only [R, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hz
      have hz_br_vl : z ∈ branchSet T y (p.getVert l) :=
        mem_branchSet_of_adj (mem_branchSet_self hly.symm) hz.1 hz.2.1
      have hzA : z ∈ A := mem_rerouteCore_of_notMem fun w hw hzw ↦ Set.disjoint_left.mp
        (IsTree.disjoint_branchSet hT hly.symm (hS_adj w hw) (hS_ne_vl w hw).symm) hz_br_vl hzw
      have hadj_z : T_S.Adj (pw.getVert 1) ⟨z, hzA⟩ := by
        change T.Adj (pw.getVert 1).1 z
        rw [hw1_val]; exact hz.1
      have hz_B1 : (⟨z, hzA⟩ : A) ∈ B1 :=
        Adj.reachable (deleteEdges_adj.mpr ⟨hadj_z, hnot_e_vl hadj_z hz.2.1 hz.2.2.1⟩)
      refine ⟨⟨⟨z, hzA⟩, hz_B1⟩, (mem_neighborFinset T1 r1 _).mpr hadj_z,
        fun h ↦ hz.2.2.2 (congrArg (fun x : B1 ↦ x.1.1) h), rfl⟩
    let embR : R → B1 := fun z ↦ (hR_embed z.1 z.2).choose
    have hembR_inj : Function.Injective embR := fun a b h ↦ Subtype.ext
      ((hR_embed a.1 a.2).choose_spec.2.2.symm.trans
        ((congrArg (fun x : B1 ↦ x.1.1) h).trans (hR_embed b.1 b.2).choose_spec.2.2))
    let subN : Finset B1 := insert u1 (Finset.univ.image embR)
    have hsubN_sub : subN ⊆ T1.neighborFinset r1 := by
      intro w hw; simp only [subN, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hw
      rcases hw with rfl | ⟨a, rfl⟩
      · exact (mem_neighborFinset T1 r1 u1).mpr hu1_adj
      · exact (hR_embed a.1 a.2).choose_spec.1
    have hu1_not_img : u1 ∉ Finset.univ.image embR := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro a ha; exact (hR_embed a.1 a.2).choose_spec.2.1 ha
    rw [subtreeCountAt_eq_prod_neighborFinset hT1 r1]
    have hprod_le :
        (∏ w ∈ subN,
          if hw : T1.Adj r1 w then
            @subtreeCountAt _ (T1.induce (branchSet T1 r1 w)) (Fintype.ofFinite _)
              ⟨w, mem_branchSet_self hw⟩ + 1
          else 1) ≤
        ∏ w ∈ T1.neighborFinset r1,
          if hw : T1.Adj r1 w then
            @subtreeCountAt _ (T1.induce (branchSet T1 r1 w)) (Fintype.ofFinite _)
              ⟨w, mem_branchSet_self hw⟩ + 1
          else 1 :=
      Finset.prod_le_prod_of_subset_of_one_le hsubN_sub fun w _ _ ↦ by
        split_ifs
        · exact Nat.le_add_left 1 _
        · exact le_rfl
    rw [Finset.prod_insert hu1_not_img, Finset.prod_image (fun a _ b _ h ↦ hembR_inj h),
      dite_eq_left hu1_adj] at hprod_le
    have hR_prod : 2 ^ (q - 3) ≤
        ∏ a ∈ (Finset.univ : Finset R),
          if hw : T1.Adj r1 (embR a) then
            @subtreeCountAt _ (T1.induce (branchSet T1 r1 (embR a))) (Fintype.ofFinite _)
              ⟨embR a, mem_branchSet_self hw⟩ + 1
          else 1 := by
      calc 2 ^ (q - 3) = ∏ _a ∈ (Finset.univ : Finset R), 2 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hR_card]
        _ ≤ _ := Finset.prod_le_prod fun a _ ↦ by
            have hadj : T1.Adj r1 (embR a) :=
              (mem_neighborFinset T1 r1 (embR a)).mp (hR_embed a.1 a.2).choose_spec.1
            rw [dite_eq_left hadj]
            exact Nat.add_le_add_right (@one_le_subtreeCountAt _ (Fintype.ofFinite _) _ _) 1
    have h3q : 3 * 2 ^ (q - 3) ≤
        (@subtreeCountAt _ (T1.induce (branchSet T1 r1 u1)) (Fintype.ofFinite _)
          ⟨u1, mem_branchSet_self hu1_adj⟩ + 1) *
        ∏ a ∈ (Finset.univ : Finset R),
          if hw : T1.Adj r1 (embR a) then
            @subtreeCountAt _ (T1.induce (branchSet T1 r1 (embR a))) (Fintype.ofFinite _)
              ⟨embR a, mem_branchSet_self hw⟩ + 1
          else 1 :=
      Nat.mul_le_mul (by omega) hR_prod
    have hpow2 : 2 ^ (q - 2) = 2 * 2 ^ (q - 3) := by
      have hq3 : (q - 3) + 1 = q - 2 := by omega
      calc 2 ^ (q - 2) = 2 ^ ((q - 3) + 1) := by rw [hq3]
        _ = 2 * 2 ^ (q - 3) := pow_succ' 2 (q - 3)
    have hpow_pos : 0 < 2 ^ (q - 3) := Nat.two_pow_pos _
    exact lt_of_lt_of_le (by rw [hpow2]; omega) hprod_le
  -- Apply Lemma 2.2 (`subtreeCountAt_le_of_pathBranchSet` &
  -- `subtreeCountAt_eq_of_pathBranchSet_iff`).
  have hle_branches : ∀ j, 2 * j < pw.length → by
      classical
      exact subtreeCountAt (T_S.induce (pathBranchSet T_S pw (pw.length - j)))
          ⟨pw.getVert (pw.length - j), mem_pathBranchSet_self T_S pw (pw.length - j)⟩ ≤
        subtreeCountAt (T_S.induce (pathBranchSet T_S pw j))
          ⟨pw.getVert j, mem_pathBranchSet_self T_S pw j⟩ := by
    intro j hj; rw [hpw_len] at hj ⊢
    cases j with
    | zero =>
      rw [Nat.sub_zero, ← hpw_len, hbr_last, hbr_zero]
    | succ j' =>
      rw [hbr_mid (l + 1 - (j' + 1)) (by omega) (by omega)]
      rcases eq_or_lt_of_le (Nat.zero_le j') with h0 | hpos
      · subst h0; exact le_of_lt hbr_one
      · rw [hbr_mid (j' + 1) (by omega) (by omega)]
  have hle_yx := IsTree.subtreeCountAt_le_of_pathBranchSet hT_S hpw_path hle_branches
  have hne_yx : subtreeCountAt T_S x_S ≠ subtreeCountAt T_S y_S := by
    intro heq_yx
    have hall :=
      (IsTree.subtreeCountAt_eq_of_pathBranchSet_iff hT_S hpw_path hle_branches).mp heq_yx
    have h1 := hall 1 (by omega)
    rw [hpw_len, hbr_mid (l + 1 - 1) (by omega) (by omega)] at h1
    omega
  have hlt_yx : subtreeCountAt T_S x_S < subtreeCountAt T_S y_S := lt_of_le_of_ne hle_yx hne_yx
  -- Reroute `S_reroute` from `y` to `x`.
  let T' := rerouteEdges T y x S_reroute
  have hT'_lt : subtreeCount T' < subtreeCount T :=
    rerouteEdges_subtreeCount_lt hT hyx hS_ne hS_adj hx_not_br hlt_yx
  have hT'_tree : T'.IsTree := isTree_rerouteEdges hT hyx hS_adj hx_not_br
  have hdeg_y' : T'.degree y = 1 := by
    rw [degree_rerouteEdges_u hyx hS_adj hx_not_br, hdeg_nl y hy_nl', hS_card]; omega
  have hdeg_x' : T'.degree x = q := by
    rw [degree_rerouteEdges_v hyx hS_adj hx_not_br, isLeaf_iff_degree_eq_one.mp hx_leaf, hS_card]
    omega
  have hnl_eq' : nonLeafFinset T' = insert x ((nonLeafFinset T).erase y) := by
    ext z
    simp only [mem_nonLeafFinset, isNonLeaf_iff_two_le_degree, Finset.mem_insert,
      Finset.mem_erase, mem_nonLeafFinset]
    by_cases hzx : z = x
    · subst z
      simp [hdeg_x', show 2 ≤ q by omega]
    · by_cases hzy : z = y
      · subst z; simp [hzx, hdeg_y']
      · rw [degree_rerouteEdges_of_ne hyx hzy hzx hS_adj hx_not_br]; simp [hzx, hzy]
  have hA' : IsCompleteQAryTree T' n q := by
    refine ⟨hT'_tree, ?_, ?_⟩
    · have hx_not_er : x ∉ (nonLeafFinset T).erase y := fun h ↦
        (mem_nonLeafFinset.mp (Finset.mem_of_mem_erase h)).not_isLeaf hx_leaf
      rw [hnl_eq', Finset.card_insert_of_notMem hx_not_er,
        Finset.card_erase_of_mem hy_nl', hcard_nl]; omega
    · intro z hz
      rw [hnl_eq', Finset.mem_insert, Finset.mem_erase] at hz
      rcases hz with rfl | ⟨hzy, hz_nl⟩
      · exact hdeg_x'
      · have hzx : z ≠ x := fun h ↦ (mem_nonLeafFinset.mp hz_nl).not_isLeaf (h ▸ hx_leaf)
        rw [degree_rerouteEdges_of_ne hyx hzy hzx hS_adj hx_not_br]; exact hdeg_nl z hz_nl
  exact ⟨T', hA', hT'_lt⟩

end QAryExtremal

/-! ### 2. Theorem 1.4 and Corollary 6.1 -/

section MainTheorems

variable {V : Type*}

/-- **Theorem 1.4 (Li and Wang, `arXiv:1204.6152v1`)**: among all complete `q`-ary trees with
`n ≥ 1` non-leaf vertices (`q ≥ 2`), the `q`-ary caterpillar `\hat{T}_n^q` minimizes the total
number of subtrees, and is the unique extremal tree up to graph isomorphism. -/
theorem IsCompleteQAryTree.subtreeCount_qAryCaterpillar_le_and_eq_iff [Fintype V]
    {T : SimpleGraph V} {n q : ℕ} (hA : IsCompleteQAryTree T n q) (hn : 1 ≤ n) (hq : 2 ≤ q) :
    subtreeCount (qAryCaterpillar n q) ≤ subtreeCount T ∧
      (subtreeCount T = subtreeCount (qAryCaterpillar n q) ↔
        Nonempty (T ≃g qAryCaterpillar n q)) := by
  by_cases hq2 : q = 2
  · subst hq2
    have hcard : 2 ≤ Fintype.card V := by
      obtain ⟨v₀, hv₀⟩ :=
        Finset.card_pos.mp (by rw [hA.2.1]; omega : 0 < (nonLeafFinset T).card)
      have h3 : 3 ≤ Fintype.card V := by
        simpa [Nat.card_eq_fintype_card] using three_le_card_of_isNonLeaf (mem_nonLeafFinset.mp hv₀)
      omega
    obtain ⟨hl, hV⟩ := IsCompleteQAryTree.card_leafFinset_eq hA hcard le_rfl
    obtain ⟨e⟩ := IsTree.nonempty_iso_pathGraph_of_card_leafFinset_eq_two hA.1 hcard
      (by simpa using hl)
    have hVn : Fintype.card V = n + 2 := by simpa using hV
    let eCat : T ≃g qAryCaterpillar n 2 :=
      (e.trans (hVn ▸ Iso.refl)).trans (qAryCaterpillarTwoIsoPathGraph n).symm
    exact ⟨le_of_eq (Iso.subtreeCount_eq eCat).symm,
      ⟨fun _ ↦ ⟨eCat⟩, fun ⟨e'⟩ ↦ Iso.subtreeCount_eq e'⟩⟩
  · have hq3 : 3 ≤ q := by omega
    suffices h_ind : ∀ m : ℕ, ∀ {T : SimpleGraph V},
        IsCompleteQAryTree T n q → subtreeCount T = m →
        subtreeCount (qAryCaterpillar n q) ≤ subtreeCount T ∧
          (subtreeCount T = subtreeCount (qAryCaterpillar n q) →
            Nonempty (T ≃g qAryCaterpillar n q)) by
      obtain ⟨hle, hmp⟩ := h_ind (subtreeCount T) hA rfl
      exact ⟨hle, ⟨hmp, fun ⟨e⟩ ↦ Iso.subtreeCount_eq e⟩⟩
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro T hA' hm
      have _ : Nonempty V := hA'.1.connected.nonempty
      obtain ⟨x, y, p, hp, hmax⟩ := exists_longest_path hA'.1
      have hbounds := length_longest_path_bounds hA' hn hq hp hmax
      rcases eq_or_lt_of_le hbounds.2 with hlen_eq | hlen_lt
      · obtain ⟨e⟩ := isCompleteQAryTree_iso_of_longest_path_eq hA' hn hp hlen_eq
        exact ⟨le_of_eq (Iso.subtreeCount_eq e).symm, fun _ ↦ ⟨e⟩⟩
      · obtain ⟨T', hA'', hlt⟩ :=
          exists_reroute_strict_lt_of_longest_path_le hA' hn hq3 hp hmax (by omega)
        obtain ⟨ih_le, _⟩ := ih (subtreeCount T') (hm ▸ hlt) hA'' rfl
        exact ⟨le_trans ih_le (le_of_lt hlt), fun heq ↦ by omega⟩

/-- **Theorem 1.4 (Lower bound)**: `F(\hat{T}_n^q) ≤ F(T)` for every `T ∈ \mathscr{A}_n^q`
(`1 ≤ n`, `2 ≤ q`). -/
theorem IsCompleteQAryTree.subtreeCount_qAryCaterpillar_le [Fintype V]
    {T : SimpleGraph V} {n q : ℕ} (hA : IsCompleteQAryTree T n q) (hn : 1 ≤ n) (hq : 2 ≤ q) :
    subtreeCount (qAryCaterpillar n q) ≤ subtreeCount T :=
  (IsCompleteQAryTree.subtreeCount_qAryCaterpillar_le_and_eq_iff hA hn hq).1

/-- **Theorem 1.4 (Uniqueness)**: `F(T) = F(\hat{T}_n^q)` iff `T ≃g \hat{T}_n^q` for
`T ∈ \mathscr{A}_n^q` (`1 ≤ n`, `2 ≤ q`). -/
theorem IsCompleteQAryTree.subtreeCount_eq_qAryCaterpillar_iff [Fintype V]
    {T : SimpleGraph V} {n q : ℕ} (hA : IsCompleteQAryTree T n q) (hn : 1 ≤ n) (hq : 2 ≤ q) :
    subtreeCount T = subtreeCount (qAryCaterpillar n q) ↔
      Nonempty (T ≃g qAryCaterpillar n q) :=
  (IsCompleteQAryTree.subtreeCount_qAryCaterpillar_le_and_eq_iff hA hn hq).2

/-- Graph isomorphism `\hat{T}_0^3 ≃g P_2` (`2`-leaf binary caterpillar at `n = 2`). -/
private def qAryCaterpillarZeroThreeIsoPathTwo : qAryCaterpillar 0 3 ≃g pathGraph 2 where
  toFun := fun | Sum.inl i => i | Sum.inr ⟨k, _⟩ => Fin.elim0 k
  invFun := Sum.inl
  left_inv := fun | Sum.inl _ => rfl | Sum.inr ⟨k, _⟩ => Fin.elim0 k
  right_inv := fun _ => rfl
  map_rel_iff' := fun {a b} ↦ by
    rcases a with i | ⟨k, _⟩ <;> rcases b with j | ⟨l, _⟩
    · rw [qAryCaterpillar_adj]; simp [pathGraph_adj]
    · exact Fin.elim0 l
    · exact Fin.elim0 k
    · exact Fin.elim0 k

/-- **Corollary 6.1 (Subtree count of the `n`-leaf binary caterpillar `\hat{T}_{n-2}^3`)**:
for any `n ≥ 2`, `F(\hat{T}_{n-2}^3) = 2^{n+1} + 2^{n-2} - n - 4`. -/
theorem subtreeCount_binaryCaterpillar {n : ℕ} (hn : 2 ≤ n) :
    subtreeCount (qAryCaterpillar (n - 2) 3) = 2 ^ (n + 1) + 2 ^ (n - 2) - n - 4 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [Iso.subtreeCount_eq qAryCaterpillarZeroThreeIsoPathTwo, subtreeCount_pathGraph]; decide
  · have hcl := subtreeCount_qAryCaterpillar_cleared (n := n - 2) (by omega) (q := 3) (by omega)
    simp only [show (3 : ℕ) - 2 = 1 by rfl, show (3 : ℕ) - 1 = 2 by rfl, pow_one,
      one_pow, one_mul, mul_one] at hcl
    have hconst : 2 * (2 ^ 2 - 1) ^ 2 = 18 ∧ 2 ^ 3 + (n - 2) * 3 - 3 * (n - 2) = 8 :=
      ⟨by norm_num, by omega⟩
    rw [hconst.1, hconst.2] at hcl
    have hpow1 : 2 ^ (n + 1) = 8 * 2 ^ (n - 2) := by
      rw [show n + 1 = 3 + (n - 2) by omega, pow_add]; norm_num
    have hpow2 : 2 ^ (n - 2 - 1) * 2 = 2 ^ (n - 2) := by
      have hn2 : (n - 2 - 1) + 1 = n - 2 := by omega
      calc 2 ^ (n - 2 - 1) * 2 = 2 ^ ((n - 2 - 1) + 1) := (pow_succ 2 (n - 2 - 1)).symm
        _ = 2 ^ (n - 2) := by rw [hn2]
    have hp1 : 1 ≤ 2 ^ (n - 2 - 1) := Nat.one_le_two_pow
    have hp2 : 2 ≤ 2 ^ (n - 2) := by omega
    omega

/-- **Corollary 6.1 (Complete `3`-ary form, `n ≥ 2`)**: for any `n ≥ 2` and any tree `T` on at
least `2` vertices satisfying `IsCompleteQAryTree T (n - 2) 3`, the binary caterpillar
`\hat{T}_{n-2}^3` minimizes the total number of subtrees with value `2^{n+1} + 2^{n-2} - n - 4`. -/
theorem IsCompleteQAryTree.subtreeCount_binaryCaterpillar_le [Fintype V]
    {T : SimpleGraph V} {n : ℕ} (hA : IsCompleteQAryTree T (n - 2) 3)
    (hcard : 2 ≤ Fintype.card V) (hn : 2 ≤ n) :
    2 ^ (n + 1) + 2 ^ (n - 2) - n - 4 ≤ subtreeCount T := by
  rw [← subtreeCount_binaryCaterpillar hn]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · obtain ⟨hl, hV⟩ := hA.card_leafFinset_eq hcard (by omega : 2 ≤ 3)
    have hiso := IsTree.nonempty_iso_pathGraph_of_card_leafFinset_eq_two hA.1 hcard (by omega)
    rw [show Fintype.card V = 2 by omega] at hiso
    obtain ⟨e⟩ := hiso
    rw [Iso.subtreeCount_eq (e.trans qAryCaterpillarZeroThreeIsoPathTwo.symm)]
  · exact IsCompleteQAryTree.subtreeCount_qAryCaterpillar_le hA (by omega) (by omega)

/-- **Corollary 6.1 (Complete `3`-ary uniqueness, `n ≥ 2`)**: for any `n ≥ 2` and any tree `T` on
at least `2` vertices satisfying `IsCompleteQAryTree T (n - 2) 3`,
`F(T) = 2^{n+1} + 2^{n-2} - n - 4` iff `T ≃g \hat{T}_{n-2}^3`. -/
theorem IsCompleteQAryTree.subtreeCount_eq_binaryCaterpillar_iff [Fintype V]
    {T : SimpleGraph V} {n : ℕ} (hA : IsCompleteQAryTree T (n - 2) 3)
    (hcard : 2 ≤ Fintype.card V) (hn : 2 ≤ n) :
    subtreeCount T = 2 ^ (n + 1) + 2 ^ (n - 2) - n - 4 ↔
      Nonempty (T ≃g qAryCaterpillar (n - 2) 3) := by
  rw [← subtreeCount_binaryCaterpillar hn]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · obtain ⟨hl, hV⟩ := hA.card_leafFinset_eq hcard (by omega : 2 ≤ 3)
    have hiso := IsTree.nonempty_iso_pathGraph_of_card_leafFinset_eq_two hA.1 hcard (by omega)
    rw [show Fintype.card V = 2 by omega] at hiso
    obtain ⟨e⟩ := hiso
    exact ⟨fun _ ↦ ⟨e.trans qAryCaterpillarZeroThreeIsoPathTwo.symm⟩,
      fun ⟨e'⟩ ↦ Iso.subtreeCount_eq e'⟩
  · exact IsCompleteQAryTree.subtreeCount_eq_qAryCaterpillar_iff hA (by omega) (by omega)

/-- **Corollary 6.1 (Li and Wang, `arXiv:1204.6152v1`; Székely and Wang)**: for any `n ≥ 2`, among
all `n`-leaf binary trees (`IsNLeafBinaryTree T n`), the `n`-leaf binary caterpillar
`\hat{T}_{n-2}^3` minimizes the total number of subtrees with value
`2^{n+1} + 2^{n-2} - n - 4`. -/
theorem IsNLeafBinaryTree.subtreeCount_binaryCaterpillar_le [Fintype V]
    {T : SimpleGraph V} {n : ℕ} (hB : IsNLeafBinaryTree T n) (hn : 2 ≤ n) :
    2 ^ (n + 1) + 2 ^ (n - 2) - n - 4 ≤ subtreeCount T := by
  obtain ⟨hA, hcard⟩ := (isNLeafBinaryTree_iff_isCompleteQAryTree hn).mp hB
  exact hA.subtreeCount_binaryCaterpillar_le hcard hn

/-- **Corollary 6.1 (Uniqueness)**: for any `n ≥ 2` and any `n`-leaf binary tree `T`
(`IsNLeafBinaryTree T n`), `F(T) = 2^{n+1} + 2^{n-2} - n - 4` if and only if
`T ≃g \hat{T}_{n-2}^3`. -/
theorem IsNLeafBinaryTree.subtreeCount_eq_binaryCaterpillar_iff [Fintype V]
    {T : SimpleGraph V} {n : ℕ} (hB : IsNLeafBinaryTree T n) (hn : 2 ≤ n) :
    subtreeCount T = 2 ^ (n + 1) + 2 ^ (n - 2) - n - 4 ↔
      Nonempty (T ≃g qAryCaterpillar (n - 2) 3) := by
  obtain ⟨hA, hcard⟩ := (isNLeafBinaryTree_iff_isCompleteQAryTree hn).mp hB
  exact hA.subtreeCount_eq_binaryCaterpillar_iff hcard hn

end MainTheorems

end Papers.arxiv_1204_6152
