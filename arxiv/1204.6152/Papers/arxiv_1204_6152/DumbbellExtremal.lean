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
# Extremal Subtree Lower Bound for Trees with Prescribed Leaves (`P_{n-k}(⌊k/2⌋, ⌈k/2⌉)`)

Formalizes Section 3 (`Claim 2` and `Theorem 1.1(ii)`) of Li and Wang, *Further analysis on the
total number of subtrees of trees* (`arXiv:1204.6152v1`):

- Exact subtree count of dumbbell trees `dumbbellTree m a b` (`P_m(a, b)`) and strict convexity
  under unbalanced pendant distributions (`Claim 2`).
- Extremal minimization and uniqueness of `dumbbellTree (n - k) (k / 2) ((k + 1) / 2)` among
  `n`-vertex trees with `k` leaves (`2 ≤ k ≤ n - 1`), via longest-path unimodal branch rerouting
  (`Claim 1`, using `IsTree.exists_unimodal_index_of_isPath` and `rerouteEdges_subtreeCount_lt`).

See `Papers.arxiv_1204_6152.SpiderAndDumbbell` for `Theorem 1.1(i)` (the extremal upper bound
attained by `T_n^k`).

## Main declarations

- `subtreeCount_dumbbellTree`, `subtreeCount_dumbbellTree_gt_of_two_le_sub`,
  `subtreeCount_balancedDumbbell`
- `IsTree.subtreeCount_dumbbellTree_le`, `IsTree.subtreeCount_eq_dumbbellTree_iff`

## Source correspondence

Corresponds to Theorem 1.1(ii) and Section 3 (Claims 1–2) of
`MS.tex` (`arXiv:1204.6152v1`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 1. Claim 2: Exact Subtree Count and Balancing of Dumbbell Trees `P_m(a, b)` -/

section DumbbellCount

private lemma dumbbellTree_adj_inl_inl (m a b : ℕ) (i j : Fin m) :
    (dumbbellTree m a b).Adj (Sum.inl i) (Sum.inl j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

private lemma dumbbellTree_adj_inl_inr_inl (m a b : ℕ) (i : Fin m) (p : Fin a) :
    (dumbbellTree m a b).Adj (Sum.inl i) (Sum.inr (Sum.inl p)) ↔ i.val = 0 := Iff.rfl

private lemma dumbbellTree_adj_inr_inl_inl (m a b : ℕ) (p : Fin a) (i : Fin m) :
    (dumbbellTree m a b).Adj (Sum.inr (Sum.inl p)) (Sum.inl i) ↔ i.val = 0 := Iff.rfl

private lemma dumbbellTree_adj_inl_inr_inr (m a b : ℕ) (i : Fin m) (q : Fin b) :
    (dumbbellTree m a b).Adj (Sum.inl i) (Sum.inr (Sum.inr q)) ↔ i.val + 1 = m := Iff.rfl

private lemma dumbbellTree_adj_inr_inr_inl (m a b : ℕ) (q : Fin b) (i : Fin m) :
    (dumbbellTree m a b).Adj (Sum.inr (Sum.inr q)) (Sum.inl i) ↔ i.val + 1 = m := Iff.rfl

private lemma dumbbellTree_adj_inr_inr (m a b : ℕ) (x y : Fin a ⊕ Fin b) :
    (dumbbellTree m a b).Adj (Sum.inr x) (Sum.inr y) ↔ False := by
  cases x <;> cases y <;> exact Iff.rfl

private lemma wedgeGraph_adj_inl_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ : V₁) (u₂ : V₂) (x y : V₁) :
    (wedgeGraph G₁ G₂ u₁ u₂).Adj (Sum.inl x) (Sum.inl y) ↔ G₁.Adj x y := Iff.rfl

private lemma wedgeGraph_adj_inr_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ : V₁) (u₂ : V₂) (x y : {z : V₂ // z ≠ u₂}) :
    (wedgeGraph G₁ G₂ u₁ u₂).Adj (Sum.inr x) (Sum.inr y) ↔ G₂.Adj x.1 y.1 := Iff.rfl

private lemma wedgeGraph_adj_inl_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ : V₁) (u₂ : V₂) (x : V₁) (y : {z : V₂ // z ≠ u₂}) :
    (wedgeGraph G₁ G₂ u₁ u₂).Adj (Sum.inl x) (Sum.inr y) ↔ x = u₁ ∧ G₂.Adj u₂ y.1 := Iff.rfl

private lemma wedgeGraph_adj_inr_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ : V₁) (u₂ : V₂) (x : {z : V₂ // z ≠ u₂}) (y : V₁) :
    (wedgeGraph G₁ G₂ u₁ u₂).Adj (Sum.inr x) (Sum.inl y) ↔ y = u₁ ∧ G₂.Adj u₂ x.1 := Iff.rfl

/-- When `m = 1`, `dumbbellTree 1 a b` is isomorphic to `starGraph (none : Option (Fin a ⊕ Fin b))`.
-/
private def dumbbellTreeOneIsoStarGraph (a b : ℕ) :
    dumbbellTree 1 a b ≃g starGraph (none : Option (Fin a ⊕ Fin b)) where
  toFun
    | Sum.inl _ => none
    | Sum.inr x => some x
  invFun
    | none => Sum.inl 0
    | some x => Sum.inr x
  left_inv
    | Sum.inl i => by fin_cases i; rfl
    | Sum.inr _ => rfl
  right_inv
    | none => rfl
    | some _ => rfl
  map_rel_iff' {x y} := by
    rcases x with i | (p | q) <;> rcases y with j | (p' | q')
    · fin_cases i; fin_cases j; rw [dumbbellTree_adj_inl_inl]; simp
    · fin_cases i; simp [dumbbellTree_adj_inl_inr_inl]
    · fin_cases i; simp [dumbbellTree_adj_inl_inr_inr]
    · fin_cases j; simp [dumbbellTree_adj_inr_inl_inl]
    · simp [dumbbellTree_adj_inr_inr]
    · simp [dumbbellTree_adj_inr_inr]
    · fin_cases j; simp [dumbbellTree_adj_inr_inr_inl]
    · simp [dumbbellTree_adj_inr_inr]
    · simp [dumbbellTree_adj_inr_inr]

/-- For `2 ≤ m`, `dumbbellTree m a b` is isomorphic to attaching `starGraph none` of size `a + 1`
at `0` and `starGraph none` of size `b + 1` at `m - 1` on `pathGraph m`. -/
private def dumbbellTreeIsoDoubleWedge {m : ℕ} (hm : 2 ≤ m) (a b : ℕ) :
    dumbbellTree m a b ≃g
      doubleWedge (pathGraph m)
        (starGraph (none : Option (Fin a))) (starGraph (none : Option (Fin b)))
        ⟨0, by omega⟩ ⟨m - 1, by omega⟩ none none where
  toEquiv :=
    { toFun := fun
        | Sum.inl i => Sum.inl (Sum.inl i)
        | Sum.inr (Sum.inl p) => Sum.inl (Sum.inr ⟨some p, Option.some_ne_none _⟩)
        | Sum.inr (Sum.inr q) => Sum.inr ⟨some q, Option.some_ne_none _⟩
      invFun := fun
        | Sum.inl (Sum.inl i) => Sum.inl i
        | Sum.inl (Sum.inr ⟨none, h⟩) => (h rfl).elim
        | Sum.inl (Sum.inr ⟨some p, _⟩) => Sum.inr (Sum.inl p)
        | Sum.inr ⟨none, h⟩ => (h rfl).elim
        | Sum.inr ⟨some q, _⟩ => Sum.inr (Sum.inr q)
      left_inv := fun
        | Sum.inl _ | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl
      right_inv := fun
        | Sum.inl (Sum.inl _) | Sum.inl (Sum.inr ⟨some _, _⟩) | Sum.inr ⟨some _, _⟩ => rfl
        | Sum.inl (Sum.inr ⟨none, h⟩) | Sum.inr ⟨none, h⟩ => (h rfl).elim }
  map_rel_iff' {x y} := by
    dsimp only [Equiv.coe_fn_mk]
    rcases x with i | (p | q) <;> rcases y with j | (p' | q')
    · rw [doubleWedge_def, dumbbellTree_adj_inl_inl, wedgeGraph_adj_inl_inl,
        wedgeGraph_adj_inl_inl, pathGraph_adj]
    · rw [doubleWedge_def, dumbbellTree_adj_inl_inr_inl, wedgeGraph_adj_inl_inl,
        wedgeGraph_adj_inl_inr]
      simp [Fin.ext_iff]
    · rw [doubleWedge_def, dumbbellTree_adj_inl_inr_inr, wedgeGraph_adj_inl_inr]
      simp only [Sum.inl.injEq, Fin.ext_iff, starGraph_adj, Option.some_ne_none,
        ne_eq, not_false_eq_true, reduceCtorEq, or_false, and_true]
      have := i.isLt; omega
    · rw [doubleWedge_def, dumbbellTree_adj_inr_inl_inl, wedgeGraph_adj_inl_inl,
        wedgeGraph_adj_inr_inl]
      simp [Fin.ext_iff]
    · rw [doubleWedge_def, dumbbellTree_adj_inr_inr, wedgeGraph_adj_inl_inl,
        wedgeGraph_adj_inr_inr]
      simp
    · rw [doubleWedge_def, dumbbellTree_adj_inr_inr, wedgeGraph_adj_inl_inr]
      simp
    · rw [doubleWedge_def, dumbbellTree_adj_inr_inr_inl, wedgeGraph_adj_inr_inl]
      simp only [Sum.inl.injEq, Fin.ext_iff, starGraph_adj, Option.some_ne_none,
        ne_eq, not_false_eq_true, reduceCtorEq, or_false, and_true]
      have := j.isLt; omega
    · rw [doubleWedge_def, dumbbellTree_adj_inr_inr, wedgeGraph_adj_inr_inl]
      simp
    · rw [doubleWedge_def, dumbbellTree_adj_inr_inr, wedgeGraph_adj_inr_inr]
      simp

private lemma subtreeCountContaining_pathGraph_ends {m : ℕ} (hm : 2 ≤ m) :
    subtreeCountContaining (pathGraph m) ⟨0, by omega⟩ ⟨m - 1, by omega⟩ = 1 := by
  classical
  have heq : (subtreeSets (pathGraph m)).filter
      (fun S ↦ (⟨0, by omega⟩ : Fin m) ∈ S ∧ (⟨m - 1, by omega⟩ : Fin m) ∈ S) = {Finset.univ} := by
    ext S
    simp only [Finset.mem_filter, mem_subtreeSets_iff, isSubtreeSet_pathGraph_iff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, b, _, hS⟩, h0, hm1⟩
      have ha0 : a.val = 0 := by have := ((hS _).mp h0).1; change a.val ≤ 0 at this; omega
      have hbm : b.val = m - 1 := by
        have := ((hS _).mp hm1).2; change m - 1 ≤ b.val at this; have := b.isLt; omega
      ext x; simp only [Finset.mem_univ, iff_true]
      exact (hS x).mpr ⟨by change a.val ≤ x.val; omega, by change x.val ≤ b.val; omega⟩
    · rintro rfl
      exact ⟨⟨⟨0, by omega⟩, ⟨m - 1, by omega⟩, by simp, fun x ↦ by
        simp only [Finset.mem_univ, true_iff]
        constructor <;> simp only [Fin.le_iff_val_le_val] <;> have := x.isLt <;> omega⟩,
        Finset.mem_univ _, Finset.mem_univ _⟩
  rw [subtreeCountContaining_def, Finset.card_eq_one]
  refine ⟨Finset.univ, ?_⟩
  ext S
  simp only [Finset.mem_filter, Finset.mem_singleton]
  simpa only [Finset.mem_filter, Finset.mem_singleton] using Finset.ext_iff.mp heq S

/-- **Claim 2 (exact subtree count)**: for `1 ≤ m`,
`F(P_m(a, b)) = (2 ^ a + 2 ^ b) * (m - 1) + 2 ^ (a + b) + (a + b) + (m - 1).choose 2`. -/
theorem subtreeCount_dumbbellTree {m : ℕ} (hm : 1 ≤ m) (a b : ℕ) :
    subtreeCount (dumbbellTree m a b) =
      (2 ^ a + 2 ^ b) * (m - 1) + 2 ^ (a + b) + (a + b) + (m - 1).choose 2 := by
  by_cases hm1 : m = 1
  · subst hm1
    rw [Iso.subtreeCount_eq (dumbbellTreeOneIsoStarGraph a b), subtreeCount_starGraph]
    simp [add_assoc]
  · have hm2 : 2 ≤ m := by omega
    rw [Iso.subtreeCount_eq (dumbbellTreeIsoDoubleWedge hm2 a b)]
    let P := pathGraph m
    let Sa := starGraph (none : Option (Fin a))
    let Sb := starGraph (none : Option (Fin b))
    let v0 : Fin m := ⟨0, by omega⟩
    let v1 : Fin m := ⟨m - 1, by omega⟩
    have hW1 := subtreeCount_wedgeGraph P Sa v0 none
    have hW2 := subtreeCount_wedgeGraph (wedgeGraph P Sa v0 none) Sb (Sum.inl v1) none
    have hfat := subtreeCountAt_wedgeGraph_inl P Sa v0 v1 none
    have hv1 := subtreeCountAt_eq_containing_add_avoiding P v1 v0
    have hcomm := subtreeCountContaining_comm P v0 v1
    have hcont : subtreeCountContaining P v0 v1 = 1 := subtreeCountContaining_pathGraph_ends hm2
    have hP0 : subtreeCountAt P v0 = m := by rw [subtreeCountAt_pathGraph]; simp [v0]
    have hP1 : subtreeCountAt P v1 = m := by
      rw [subtreeCountAt_pathGraph]
      simp only [v1, show m - 1 + 1 = m by omega, show m - (m - 1) = 1 by omega, mul_one]
    have hPtot : subtreeCount P = 2 * m - 1 + (m - 1).choose 2 := by
      rw [subtreeCount_pathGraph]
      have h1 : (m + 1).choose 2 = m + m.choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have h2 : m.choose 2 = (m - 1) + (m - 1).choose 2 := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      omega
    have hSa_at : subtreeCountAt Sa none = 2 ^ a := by
      rw [subtreeCountAt_starGraph_center]; simp
    have hSb_at : subtreeCountAt Sb none = 2 ^ b := by
      rw [subtreeCountAt_starGraph_center]; simp
    have hSa_tot : subtreeCount Sa = 2 ^ a + a := by
      rw [subtreeCount_starGraph]; simp
    have hSb_tot : subtreeCount Sb = 2 ^ b + b := by
      rw [subtreeCount_starGraph]; simp
    have hpow : (2 ^ a + 2 ^ b) * (m - 1) + 2 ^ (a + b) + 2 ^ a + 2 ^ b =
        m * 2 ^ a + m * 2 ^ b + 2 ^ a * 2 ^ b := by
      have h1 : 2 ^ (a + b) = 2 ^ a * 2 ^ b := pow_add 2 a b
      rw [h1]; zify [hm]; ring
    rw [doubleWedge_def]
    rw [hfat, ← hcomm, hcont] at hW2
    rw [← hcomm, hcont] at hv1
    rw [hP0, hPtot, hSa_at, hSa_tot] at hW1
    rw [hSa_at, hSb_at, hSb_tot] at hW2
    rw [hP1] at hv1
    dsimp only [P, Sa, Sb, v0, v1] at hW1 hW2 hv1
    simp only [one_mul] at hW2
    zify [hm2, show 1 ≤ 2 * m by omega] at hW1 hW2 hv1 hpow ⊢
    nlinarith

/-- **Claim 2 (strict convexity)**: for `2 ≤ m` and `b + 2 ≤ a`,
`F(P_m(a - 1, b + 1)) < F(P_m(a, b))`. -/
theorem subtreeCount_dumbbellTree_gt_of_two_le_sub {m a b : ℕ} (hm : 2 ≤ m) (hab : b + 2 ≤ a) :
    subtreeCount (dumbbellTree m (a - 1) (b + 1)) < subtreeCount (dumbbellTree m a b) := by
  rw [subtreeCount_dumbbellTree (by omega) a b,
    subtreeCount_dumbbellTree (by omega) (a - 1) (b + 1)]
  have hsum : a - 1 + (b + 1) = a + b := by omega
  have hpow_a : 2 ^ a = 2 * 2 ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega]
    rw [pow_succ', mul_comm]
  have hpow_b : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ', mul_comm]
  have hlt : 2 ^ b < 2 ^ (a - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hm1 : 0 < m - 1 := by omega
  rw [hsum]
  zify [hm1] at hpow_a hpow_b hlt ⊢
  nlinarith

/-- Exact subtree count of the balanced dumbbell `P_{n - k}(⌊k / 2⌋, ⌈k / 2⌉)` (`2 ≤ k ≤ n - 1`).
-/
theorem subtreeCount_balancedDumbbell {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    subtreeCount (dumbbellTree (n - k) (k / 2) ((k + 1) / 2)) =
      (2 ^ (k / 2) + 2 ^ ((k + 1) / 2)) * (n - k - 1) + 2 ^ k + k + (n - k - 1).choose 2 := by
  rw [subtreeCount_dumbbellTree (by omega)]
  have hsum : k / 2 + (k + 1) / 2 = k := by omega
  rw [hsum]

end DumbbellCount

/-! ### 2. Theorem 1.1(ii): Extremal Minimization and Uniqueness of `P_{n-k}(⌊k/2⌋, ⌈k/2⌉)` -/

section DumbbellExtremal

private lemma nonempty_iso_of_card_leafFinset_eq_two {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hV : Fintype.card V = Fintype.card W) (h2 : 2 ≤ Fintype.card V)
    (hl₁ : T₁.leafFinset.card = 2) (hl₂ : T₂.leafFinset.card = 2) :
    Nonempty (T₁ ≃g T₂) := by
  obtain ⟨e₁⟩ := IsTree.nonempty_iso_pathGraph_of_card_leafFinset_eq_two hT₁ h2 hl₁
  obtain ⟨e₂⟩ := IsTree.nonempty_iso_pathGraph_of_card_leafFinset_eq_two hT₂ (hV ▸ h2) hl₂
  exact ⟨e₁.trans ((hV ▸ e₂ : T₂ ≃g pathGraph (Fintype.card V)).symm)⟩

private lemma nonempty_iso_of_card_leafFinset_eq_pred {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hV : Fintype.card V = Fintype.card W) (h2 : 2 ≤ Fintype.card V)
    (hl₁ : T₁.leafFinset.card = Fintype.card V - 1)
    (hl₂ : T₂.leafFinset.card = Fintype.card W - 1) :
    Nonempty (T₁ ≃g T₂) := by
  classical
  obtain ⟨r₁, ⟨e₁⟩⟩ := IsTree.exists_iso_starGraph_of_card_leafFinset_eq_pred hT₁ h2 hl₁
  obtain ⟨r₂, ⟨e₂⟩⟩ := IsTree.exists_iso_starGraph_of_card_leafFinset_eq_pred hT₂ (hV ▸ h2) hl₂
  have hc_compl : Fintype.card {x : V // x ≠ r₁} = Fintype.card {y : W // y ≠ r₂} := by
    rw [Fintype.card_subtype_compl,
      show Fintype.card {x : V // x = r₁} = 1 from Fintype.card_unique,
      Fintype.card_subtype_compl,
      show Fintype.card {y : W // y = r₂} = 1 from Fintype.card_unique]
    omega
  let ec := Fintype.equivOfCardEq hc_compl
  let f : V ≃ W :=
    { toFun := fun x ↦ if hx : x = r₁ then r₂ else (ec ⟨x, hx⟩).1
      invFun := fun y ↦ if hy : y = r₂ then r₁ else (ec.symm ⟨y, hy⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x = r₁
        · subst hx; simp
        · simp only [hx, ↓reduceDIte, (ec ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun y ↦ by
        by_cases hy : y = r₂
        · subst hy; simp
        · simp only [hy, ↓reduceDIte, (ec.symm ⟨y, hy⟩).2, Subtype.coe_eta,
            Equiv.apply_symm_apply] }
  have hf_r : ∀ x : V, f x = r₂ ↔ x = r₁ := fun x ↦ by
    dsimp [f]; split_ifs with hx
    · exact iff_of_true rfl hx
    · exact iff_of_false (ec ⟨x, hx⟩).2 hx
  let es : starGraph r₁ ≃g starGraph r₂ :=
    { toEquiv := f
      map_rel_iff' := fun {a b} ↦ by
        simp only [starGraph_adj, f.injective.ne_iff, hf_r] }
  exact ⟨(e₁.trans es).trans e₂.symm⟩

private lemma card_leafFinset_starGraph {V : Type*} [Fintype V]
    (h3 : 3 ≤ Fintype.card V) (c : V) :
    (starGraph c).leafFinset.card = Fintype.card V - 1 := by
  classical
  have heq : (starGraph c).leafFinset = Finset.univ.erase c := by
    ext x
    simp only [mem_leafFinset, isLeaf_iff_degree_eq_one, Finset.mem_erase, Finset.mem_univ,
      and_true, ← card_neighborFinset_eq_degree]
    by_cases hxc : x = c
    · subst hxc
      have hnb : (starGraph x).neighborFinset x = Finset.univ.erase x := by
        ext y; simp [starGraph_adj, ne_comm]
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rcases hc : Fintype.card V with _ | _ | _ | k <;> simp_all
    · have hnb : (starGraph c).neighborFinset x = {c} := by
        ext y; simp only [mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
        exact ⟨fun ⟨_, hor⟩ ↦ hor.resolve_left hxc, fun h ↦ by subst h; exact ⟨hxc, Or.inr rfl⟩⟩
      simp [hxc, hnb]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- Reversing the central spine of `P_m(a, b)` swaps the two end-star sizes `(a, b) ↔ (b, a)`. -/
private def dumbbellTreeSymmIso (m a b : ℕ) : dumbbellTree m a b ≃g dumbbellTree m b a where
  toEquiv :=
    { toFun := fun
        | Sum.inl i => Sum.inl (Fin.rev i)
        | Sum.inr (Sum.inl p) => Sum.inr (Sum.inr p)
        | Sum.inr (Sum.inr q) => Sum.inr (Sum.inl q)
      invFun := fun
        | Sum.inl i => Sum.inl (Fin.rev i)
        | Sum.inr (Sum.inl q) => Sum.inr (Sum.inr q)
        | Sum.inr (Sum.inr p) => Sum.inr (Sum.inl p)
      left_inv := fun
        | Sum.inl i => by simp
        | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl
      right_inv := fun
        | Sum.inl i => by simp
        | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl }
  map_rel_iff' {x y} := by
    dsimp only [Equiv.coe_fn_mk]
    rcases x with i | (p | q) <;> rcases y with j | (p' | q')
    · rw [dumbbellTree_adj_inl_inl, dumbbellTree_adj_inl_inl]
      simp only [Fin.val_rev]
      have := i.isLt; have := j.isLt; omega
    · rw [dumbbellTree_adj_inl_inr_inl, dumbbellTree_adj_inl_inr_inr]
      simp only [Fin.val_rev]; have := i.isLt; omega
    · rw [dumbbellTree_adj_inl_inr_inr, dumbbellTree_adj_inl_inr_inl]
      simp only [Fin.val_rev]; have := i.isLt; omega
    · rw [dumbbellTree_adj_inr_inl_inl, dumbbellTree_adj_inr_inr_inl]
      simp only [Fin.val_rev]; have := j.isLt; omega
    · simp [dumbbellTree_adj_inr_inr]
    · simp [dumbbellTree_adj_inr_inr]
    · rw [dumbbellTree_adj_inr_inr_inl, dumbbellTree_adj_inr_inl_inl]
      simp only [Fin.val_rev]; have := j.isLt; omega
    · simp [dumbbellTree_adj_inr_inr]
    · simp [dumbbellTree_adj_inr_inr]

private lemma isLeaf_start_of_longest_path {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) (hlen : 1 ≤ p.length)
    (hmax : ∀ u v : V, T.dist u v ≤ p.length) : T.IsLeaf x := by
  classical
  refine ⟨p.getVert 1, by simpa using p.adj_getVert_succ hlen, fun w hxw ↦ ?_⟩
  by_cases hw : w ∈ p.support
  · let q := p.takeUntil w hw
    have hq : q.IsPath := hp.takeUntil hw
    have hp1 : (Walk.cons hxw Walk.nil : T.Walk x w).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hxw.ne])
    have heq : Walk.cons hxw Walk.nil = q := congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path x w).elim ⟨Walk.cons hxw Walk.nil, hp1⟩ ⟨q, hq⟩)
    have h1 : p.getVert 1 = (q.append (p.dropUntil w hw)).getVert 1 := by rw [p.take_spec hw]
    rw [h1, ← heq]; simp
  · have hlen_le := hT.dist_eq_length_of_isPath (Walk.IsPath.cons (h := hxw.symm) hp hw) ▸ hmax w y
    rw [Walk.length_cons] at hlen_le; omega

private lemma isLeaf_end_of_longest_path {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) (hlen : 1 ≤ p.length)
    (hmax : ∀ u v : V, T.dist u v ≤ p.length) : T.IsLeaf y :=
  isLeaf_start_of_longest_path hT hp.reverse (by simpa using hlen) fun u v ↦ by
    rw [Walk.length_reverse]; exact hmax u v

private lemma three_le_length_of_longest_path {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {n k : ℕ} (hcard : Fintype.card V = n) (hleaves : T.leafFinset.card = k)
    (hk : 2 < k) (hkn : k < n - 1) {x y : V} {p : T.Walk x y} (hp : p.IsPath)
    (hmax : ∀ u v : V, T.dist u v ≤ p.length) : 3 ≤ p.length := by
  classical
  by_contra hlt
  rcases (by omega : p.length = 0 ∨ p.length = 1 ∨ p.length = 2) with hr0 | hr1 | hr2
  · have hsub : Subsingleton V := ⟨fun u v ↦ by
      have hd := hmax u v; rw [hr0, Nat.le_zero, (hT.connected u v).dist_eq_zero_iff] at hd
      exact hd⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub; omega
  · have hx := isLeaf_start_of_longest_path hT hp (by omega) hmax
    have hxy_adj : T.Adj x y := by
      have h := p.adj_getVert_succ (i := 0) (by omega)
      simp only [Walk.getVert_zero, zero_add] at h
      rwa [show (1 : ℕ) = p.length by omega, Walk.getVert_length] at h
    have hsub : (Finset.univ : Finset V) ⊆ {x, y} := fun z _ ↦ by
      have hd := hmax x z; rw [hr1] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (by omega : T.dist x z = 0 ∨ T.dist x z = 1) with hd0 | hd1
      · exact Or.inl ((hT.connected x z).dist_eq_zero_iff.mp hd0).symm
      · exact Or.inr (hx.eq_of_adj (dist_eq_one_iff_adj.mp hd1) hxy_adj)
    have := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le x {y})
    simp only [Finset.card_univ, Finset.card_singleton] at this
    omega
  · have hx := isLeaf_start_of_longest_path hT hp (by omega) hmax
    have hy := isLeaf_end_of_longest_path hT hp (by omega) hmax
    let c := p.getVert 1
    have hxc : T.Adj x c := by simpa [c] using p.adj_getVert_succ (i := 0) (by omega)
    have hcy : T.Adj c y := by
      have h := p.adj_getVert_succ (i := 1) (by omega)
      rwa [show 1 + 1 = p.length by omega, Walk.getVert_length] at h
    have hadj_c : ∀ z : V, z ≠ c → T.Adj c z := fun z hzc ↦ by
      by_cases hzx : z = x
      · exact hzx ▸ hxc.symm
      · by_cases hzy : z = y
        · exact hzy ▸ hcy
        · let q := (hT.connected c z).some.toPath
          have hx_not : x ∉ q.1.support := fun hxq ↦ by
            have hq_take : (q.1.takeUntil x hxq).IsPath := q.2.takeUntil hxq
            have hp1 : (Walk.cons hxc.symm Walk.nil : T.Walk c x).IsPath :=
              Walk.IsPath.cons Walk.IsPath.nil (by simp [hxc.ne.symm])
            have heq : Walk.cons hxc.symm Walk.nil = q.1.takeUntil x hxq := congrArg Subtype.val
              ((hT.isAcyclic.subsingleton_path c x).elim ⟨_, hp1⟩ ⟨_, hq_take⟩)
            have hq1 : q.1.getVert 1 = x := by
              have h1 : q.1.getVert 1 =
                  ((q.1.takeUntil x hxq).append (q.1.dropUntil x hxq)).getVert 1 := by
                rw [q.1.take_spec hxq]
              rw [h1, ← heq]; simp
            have hqlen : 2 ≤ q.1.length := by
              by_contra hq1_le
              rcases (by omega : q.1.length = 0 ∨ q.1.length = 1) with hq0 | hq1'
              · exact hzc ((hT.connected c z).dist_eq_zero_iff.mp
                  (by rw [hT.dist_eq_length_of_isPath q.2, hq0])).symm
              · exact hzx (by rw [← q.1.getVert_length, hq1', hq1])
            have hq2c : q.1.getVert 2 = c := hx.eq_of_adj
              (by simpa [hq1] using q.1.adj_getVert_succ (i := 1) (by omega)) hxc
            have := q.2.getVert_injOn (by dsimp; omega) (by dsimp; omega)
              (hq2c.trans q.1.getVert_zero.symm); omega
          have hlen_le :=
            hT.dist_eq_length_of_isPath (Walk.IsPath.cons (h := hxc) q.2 hx_not) ▸ hmax x z
          rw [Walk.length_cons, hr2] at hlen_le
          have hq1 : q.1.length = 1 := by
            by_contra hq0
            exact hzc ((hT.connected c z).dist_eq_zero_iff.mp
              (by rw [hT.dist_eq_length_of_isPath q.2]; omega)).symm
          have hadj := q.1.adj_getVert_succ (i := 0) (by omega)
          simp only [Walk.getVert_zero, zero_add] at hadj
          rwa [show (1 : ℕ) = q.1.length by omega, Walk.getVert_length] at hadj
    have hstar : T = starGraph c := by
      ext u v; simp only [starGraph_adj]
      refine ⟨fun huv ↦ ⟨huv.ne, ?_⟩, fun ⟨hne, hor⟩ ↦ ?_⟩
      · by_contra hnor; push Not at hnor
        have hp1 : (Walk.cons huv Walk.nil : T.Walk u v).IsPath :=
          Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne])
        have hp2 : (Walk.cons (hadj_c u hnor.1).symm
            (Walk.cons (hadj_c v hnor.2) Walk.nil) : T.Walk u v).IsPath :=
          Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [(hadj_c v hnor.2).ne]))
            (by simp [hnor.1, huv.ne])
        have := congrArg Walk.length (congrArg Subtype.val
          ((hT.isAcyclic.subsingleton_path u v).elim ⟨_, hp1⟩ ⟨_, hp2⟩))
        simp at this
      · rcases hor with rfl | rfl
        · exact hadj_c v hne.symm
        · exact (hadj_c u hne).symm
    have : T.leafFinset.card = Fintype.card V - 1 := by
      rw [hstar, card_leafFinset_starGraph (by omega)]
    omega

private lemma getVert_mem_branchSet_prev {V : Type*} {T : SimpleGraph V}
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) {i m : ℕ} (hi : i ≤ p.length) (hm : m < i) :
    p.getVert m ∈ branchSet T (p.getVert i) (p.getVert (i - 1)) := by
  have huprev : T.Adj (p.getVert i) (p.getVert (i - 1)) := by
    have h := (p.adj_getVert_succ (i := i - 1) (by omega)).symm
    rwa [show i - 1 + 1 = i by omega] at h
  obtain ⟨d, hd⟩ : ∃ d, m + d = i - 1 := ⟨i - 1 - m, by omega⟩
  induction d generalizing m with
  | zero =>
    have hm_eq : m = i - 1 := by omega
    rw [hm_eq]; exact mem_branchSet_self huprev
  | succ d ih =>
    exact mem_branchSet_of_adj (ih (by omega) (by omega))
      (p.adj_getVert_succ (i := m) (by omega)).symm fun h ↦ by
        have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) h; omega

private lemma getVert_mem_branchSet_next {V : Type*} {T : SimpleGraph V}
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) {i m : ℕ} (hi : i < m) (hm : m ≤ p.length) :
    p.getVert m ∈ branchSet T (p.getVert i) (p.getVert (i + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, i + 1 + d = m := ⟨m - (i + 1), by omega⟩
  induction d generalizing m with
  | zero =>
    have hm_eq : m = i + 1 := by omega
    rw [hm_eq]; exact mem_branchSet_self (p.adj_getVert_succ (i := i) (by omega))
  | succ d ih =>
    have hadj : T.Adj (p.getVert (m - 1)) (p.getVert m) := by
      have h := p.adj_getVert_succ (i := m - 1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at h
    exact mem_branchSet_of_adj (ih (by omega) (by omega) (by omega)) hadj fun h ↦ by
      have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) h; omega

private lemma length_induce_eq {V : Type*} {G : SimpleGraph V} (s : Set V) {u v : V}
    (q : G.Walk u v) (hq : ∀ z ∈ q.support, z ∈ s) : (q.induce s hq).length = q.length := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private lemma getVert_induce_val {V : Type*} {G : SimpleGraph V} (s : Set V) {u v : V}
    (q : G.Walk u v) (hq : ∀ z ∈ q.support, z ∈ s) (j : ℕ) :
    ((q.induce s hq).getVert j).1 = q.getVert j := by
  induction q generalizing j with
  | nil => simp
  | cons _ _ ih => cases j with | zero => simp | succ j => simp [ih]

private lemma isPath_induce_of {V : Type*} {G : SimpleGraph V} (s : Set V) {u v : V}
    {q : G.Walk u v} (hq_path : q.IsPath) (hq : ∀ z ∈ q.support, z ∈ s) :
    (q.induce s hq).IsPath := by
  rw [Walk.isPath_def]
  refine List.Nodup.of_map Subtype.val ?_
  have hsupp : (q.induce s hq).support.map Subtype.val = q.support := by
    induction q with
    | nil => rfl
    | cons _ _ => simp
  rw [hsupp]; exact hq_path.support_nodup

private lemma two_le_degree_getVert_of_isPath {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {x y : V} {p : T.Walk x y} (hp : p.IsPath) {j : ℕ}
    (hj0 : 0 < j) (hjr : j < p.length) : 2 ≤ T.degree (p.getVert j) := by
  classical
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
    _ = T.degree (p.getVert j) := card_neighborFinset_eq_degree T _

private lemma reroute_interior_branch_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hleaves : T.leafFinset.card = k)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) (hlen : 3 ≤ p.length)
    (hx : T.IsLeaf x) (hy : T.IsLeaf y)
    (hex : ∃ i, 2 ≤ i ∧ i ≤ p.length - 2 ∧ 3 ≤ T.degree (p.getVert i)) :
    ∃ T' : SimpleGraph V,
      T'.IsTree ∧ T'.leafFinset.card = k ∧ subtreeCount T' < subtreeCount T := by
  classical
  let i := Nat.find hex
  obtain ⟨hi2, hir, hdeg_i⟩ := Nat.find_spec hex
  let u := p.getVert i
  let u_prev := p.getVert (i - 1)
  let u_next := p.getVert (i + 1)
  have hdeg_u : 3 ≤ T.degree u := by convert hdeg_i
  have huprev : T.Adj u u_prev := by
    have h := (p.adj_getVert_succ (i := i - 1) (by omega)).symm
    rwa [show i - 1 + 1 = i by omega] at h
  have hunext : T.Adj u u_next := p.adj_getVert_succ (i := i) (by omega)
  have hprev_ne_next : u_prev ≠ u_next := fun h ↦ by
    have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) h; omega
  let S : Finset V := ((T.neighborFinset u).erase u_prev).erase u_next
  have hS_card : S.card = T.degree u - 2 := by
    have h1 : u_prev ∈ T.neighborFinset u := (mem_neighborFinset T u u_prev).mpr huprev
    have h2 : u_next ∈ (T.neighborFinset u).erase u_prev :=
      Finset.mem_erase.mpr ⟨hprev_ne_next.symm, (mem_neighborFinset T u u_next).mpr hunext⟩
    simp only [S, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
      card_neighborFinset_eq_degree]; omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_adj : ∀ w ∈ S, T.Adj u w := fun w hw ↦
    (mem_neighborFinset T u w).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
  have hS_ne_prev : ∀ w ∈ S, w ≠ u_prev := fun w hw ↦
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
  have hS_ne_next : ∀ w ∈ S, w ≠ u_next := fun w hw ↦ (Finset.mem_erase.mp hw).1
  have hp_core : ∀ z ∈ p.support, z ∈ rerouteCore T u S := fun z hz ↦ by
    obtain ⟨m, hmz, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rw [← hmz]
    rcases Nat.lt_trichotomy m i with hlt | rfl | hgt
    · intro hB; obtain ⟨w, hwS, hwz⟩ := Set.mem_iUnion₂.mp hB
      exact Set.disjoint_left.mp (IsTree.disjoint_branchSet hT (hS_adj w hwS) huprev
        (hS_ne_prev w hwS)) hwz (getVert_mem_branchSet_prev hp (by omega) hlt)
    · exact mem_rerouteCore_self T u S
    · intro hB; obtain ⟨w, hwS, hwz⟩ := Set.mem_iUnion₂.mp hB
      exact Set.disjoint_left.mp (IsTree.disjoint_branchSet hT (hS_adj w hwS) hunext
        (hS_ne_next w hwS)) hwz (getVert_mem_branchSet_next hp hgt hm_le)
  let T₀ := T.induce (rerouteCore T u S)
  have hT₀ : T₀.IsTree := isTree_induce_rerouteCore hT u S
  let p₀ := p.induce (rerouteCore T u S) hp_core
  have hp₀_len : p₀.length = p.length := length_induce_eq _ p hp_core
  have hp₀_len' := hp₀_len
  have hget₀ : ∀ j, (p₀.getVert j).1 = p.getVert j := getVert_induce_val _ p hp_core
  have hp₀ : p₀.IsPath := isPath_induce_of _ hp hp_core
  have hxy_ne : x ≠ y := fun h ↦ by
    have h0l := hp.getVert_injOn (x₁ := 0) (x₂ := p.length) (by dsimp; omega) (by dsimp; omega)
      (by simpa [Walk.getVert_zero, Walk.getVert_length] using h)
    omega
  have hcard₀ : 2 ≤ Fintype.card (rerouteCore T u S) := Fintype.one_lt_card_iff.mpr
    ⟨⟨x, hp_core x p.start_mem_support⟩, ⟨y, hp_core y p.end_mem_support⟩,
      fun h ↦ hxy_ne (congrArg Subtype.val h)⟩
  have hleaf₀ : ∀ z (hz : z ∈ rerouteCore T u S), T.IsLeaf z → T₀.IsLeaf ⟨z, hz⟩ :=
    fun z hz hzl ↦ by
      rw [isLeaf_iff_degree_eq_one]
      have h1 := IsTree.one_le_degree hT₀ hcard₀ ⟨z, hz⟩
      have h2 : T₀.degree ⟨z, hz⟩ ≤ T.degree z := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact Finset.card_le_card_of_injOn Subtype.val
          (fun a ha ↦ (mem_neighborFinset T z a.1).mpr ((mem_neighborFinset T₀ _ a).mp ha))
          (fun _ _ _ _ h ↦ Subtype.ext h)
      rw [isLeaf_iff_degree_eq_one.mp hzl] at h2; omega
  obtain ⟨t, _, htr, hmono, _, hanti⟩ :=
    IsTree.exists_unimodal_index_of_isPath hT₀ hp₀ (by omega)
      (hleaf₀ x _ hx) (hleaf₀ y _ hy)
  rw [hp₀_len] at htr hanti
  have hstep : ∀ (v : V) (huv : u ≠ v) (hv_mem : v ∈ rerouteCore T u S)
      (_hv_deg : 2 ≤ T.degree v),
      subtreeCountAt T₀ ⟨v, hv_mem⟩ < subtreeCountAt T₀ ⟨u, mem_rerouteCore_self T u S⟩ →
      ∃ T' : SimpleGraph V,
        T'.IsTree ∧ T'.leafFinset.card = k ∧ subtreeCount T' < subtreeCount T := by
    intro v huv hv_mem hv_deg hlt_at
    have hv_not : ∀ w ∈ S, v ∉ branchSet T u w := fun w hw hB ↦
      hv_mem (Set.mem_iUnion₂.mpr ⟨w, hw, hB⟩)
    let T' := rerouteEdges T u v S
    refine ⟨T', isTree_rerouteEdges hT huv hS_adj hv_not, ?_,
      rerouteEdges_subtreeCount_lt hT huv hS_ne hS_adj hv_not hlt_at⟩
    have hEq : T'.leafFinset = T.leafFinset := by
      ext z; simp only [mem_leafFinset, isLeaf_iff_degree_eq_one]
      by_cases hzu : z = u
      · subst hzu; rw [degree_rerouteEdges_u huv hS_adj hv_not]; omega
      · by_cases hzv : z = v
        · subst hzv; rw [degree_rerouteEdges_v huv hS_adj hv_not]; omega
        · rw [degree_rerouteEdges_of_ne huv hzu hzv hS_adj hv_not]
    rw [hEq, hleaves]
  by_cases hti : t < i
  · let v := p.getVert (p.length - 1)
    have huv : u ≠ v := fun h ↦ by
      have heq := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) h; omega
    have hv_mem : v ∈ rerouteCore T u S := hp_core v (p.getVert_mem_support _)
    have hdesc : ∀ d, i + d ≤ p.length - 1 →
        subtreeCountAt T₀ (p₀.getVert (i + d)) ≤ subtreeCountAt T₀ (p₀.getVert i) := fun d ↦ by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := hanti (i + d) (by omega) (by omega)
        have h2 := ih (by omega)
        rw [show i + (d + 1) = i + d + 1 by omega]
        exact le_trans h1.le h2
    have hlt_strict : subtreeCountAt T₀ (p₀.getVert (p.length - 1)) <
        subtreeCountAt T₀ (p₀.getVert i) := by
      have h1 := hanti (p.length - 2) (by omega) (by omega)
      have h2 := hdesc (p.length - 2 - i) (by omega)
      have heq1 : i + (p.length - 2 - i) = p.length - 2 := by omega
      have heq2 : p.length - 2 + 1 = p.length - 1 := by omega
      rw [heq1] at h2; rw [heq2] at h1
      exact lt_of_lt_of_le h1 h2
    rw [show p₀.getVert (p.length - 1) = ⟨v, hv_mem⟩ from Subtype.ext (hget₀ (p.length - 1)),
      show p₀.getVert i = ⟨u, mem_rerouteCore_self T u S⟩ from Subtype.ext (hget₀ i)] at hlt_strict
    exact hstep v huv hv_mem
      (two_le_degree_getVert_of_isPath hp (by omega) (by omega)) hlt_strict
  · let v := p.getVert 1
    have huv : u ≠ v := fun h ↦ by
      have heq := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) h; omega
    have hv_mem : v ∈ rerouteCore T u S := hp_core v (p.getVert_mem_support _)
    have hasc : ∀ d, 1 + d ≤ i →
        subtreeCountAt T₀ (p₀.getVert 1) ≤ subtreeCountAt T₀ (p₀.getVert (1 + d)) := fun d ↦ by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := hmono (1 + d) (by omega)
        have h2 := ih (by omega)
        rw [show 1 + (d + 1) = 1 + d + 1 by omega]
        exact le_trans h2 h1.le
    have hlt_strict : subtreeCountAt T₀ (p₀.getVert 1) < subtreeCountAt T₀ (p₀.getVert i) := by
      have h1 := hmono (i - 1) (by omega)
      have h2 := hasc (i - 1 - 1) (by omega)
      have heq1 : 1 + (i - 1 - 1) = i - 1 := by omega
      have heq2 : i - 1 + 1 = i := by omega
      rw [heq1] at h2; rw [heq2] at h1
      exact lt_of_le_of_lt h2 h1
    rw [show p₀.getVert 1 = ⟨v, hv_mem⟩ from Subtype.ext (hget₀ 1),
      show p₀.getVert i = ⟨u, mem_rerouteCore_self T u S⟩ from Subtype.ext (hget₀ i)] at hlt_strict
    exact hstep v huv hv_mem
      (two_le_degree_getVert_of_isPath hp (by omega) (by omega)) hlt_strict

private def takeWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y) (k : ℕ), G.Walk x (p.getVert k)
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, Walk.cons _ _, 0 => Walk.nil
  | _, _, Walk.cons h q, k + 1 => Walk.cons h (takeWalk q k)

private def dropWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y) (k : ℕ), G.Walk (p.getVert k) y
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, Walk.cons h q, 0 => Walk.cons h q
  | _, _, Walk.cons _ q, k + 1 => dropWalk q k

private lemma length_takeWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y) (k : ℕ) (_hk : k ≤ p.length), (takeWalk p k).length = k
  | _, _, Walk.nil, 0, _ => rfl
  | _, _, Walk.cons _ _, 0, _ => rfl
  | _, _, Walk.cons _ q, k + 1, hk => by
    simp [takeWalk, length_takeWalk q k (Nat.succ_le_succ_iff.mp hk)]

private lemma length_dropWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y) (k : ℕ), (dropWalk p k).length = p.length - k
  | _, _, Walk.nil, _ => by simp [dropWalk]
  | _, _, Walk.cons _ _, 0 => rfl
  | _, _, Walk.cons _ q, k + 1 => by simp [dropWalk, length_dropWalk q k]

private lemma getVert_dropWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y) (k m : ℕ), (dropWalk p k).getVert m = p.getVert (k + m)
  | _, _, Walk.nil, _, _ => by simp [dropWalk]
  | _, _, Walk.cons _ _, 0, _ => by simp only [dropWalk, Nat.zero_add]; rfl
  | _, _, Walk.cons _ q, k + 1, m => by
    simp only [dropWalk, Nat.succ_add]
    exact getVert_dropWalk q k m

private lemma support_takeWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y) (k : ℕ) (_hk : k ≤ p.length),
      (takeWalk p k).support = p.support.take (k + 1)
  | _, _, Walk.nil, 0, _ => rfl
  | _, _, Walk.cons _ _, 0, _ => rfl
  | _, _, Walk.cons _ q, k + 1, hk => by
    simp [takeWalk, support_takeWalk q k (Nat.succ_le_succ_iff.mp hk)]

private lemma support_dropWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y) (k : ℕ) (_hk : k ≤ p.length),
      (dropWalk p k).support = p.support.drop k
  | _, _, Walk.nil, 0, _ => rfl
  | _, _, Walk.cons _ _, 0, _ => rfl
  | _, _, Walk.cons _ q, k + 1, hk => by
    simp [dropWalk, support_dropWalk q k (Nat.succ_le_succ_iff.mp hk)]

private def subwalk {V : Type*} {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    (i j : ℕ) (hij : i ≤ j) (_hj : j ≤ p.length) : G.Walk (p.getVert i) (p.getVert j) :=
  (takeWalk (dropWalk p i) (j - i)).copy
    rfl
    (by rw [getVert_dropWalk]; congr 1; omega)

private lemma length_subwalk {V : Type*} {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) : (subwalk p i j hij hj).length = j - i := by
  simp only [subwalk, Walk.length_copy]
  exact length_takeWalk _ _ (by rw [length_dropWalk]; omega)

private lemma support_subwalk_subset {V : Type*} {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) : (subwalk p i j hij hj).support ⊆ p.support := by
  intro z hz
  simp only [subwalk, Walk.support_copy] at hz
  rw [support_takeWalk _ _ (by rw [length_dropWalk]; omega),
    support_dropWalk _ _ (by omega)] at hz
  exact (List.drop_sublist _ _).subset ((List.take_sublist _ _).subset hz)

private lemma isPath_subwalk {V : Type*} {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    (subwalk p i j hij hj).IsPath := by
  rw [Walk.isPath_def]
  simp only [subwalk, Walk.support_copy]
  rw [support_takeWalk _ _ (by rw [length_dropWalk]; omega),
    support_dropWalk _ _ (by omega)]
  exact ((List.take_sublist _ _).trans (List.drop_sublist _ _)).nodup hp.support_nodup

private lemma exists_path_between_getVert {V : Type*} {G : SimpleGraph V} {x y : V}
    {p : G.Walk x y} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j),
      q.IsPath ∧ q.length = ((i : ℤ) - j).natAbs ∧ q.support ⊆ p.support := by
  by_cases hij : i ≤ j
  · exact ⟨subwalk p i j hij hj, isPath_subwalk hp i j hij hj,
      by rw [length_subwalk]; omega, support_subwalk_subset p i j hij hj⟩
  · exact ⟨(subwalk p j i (by omega) hi).reverse, (isPath_subwalk hp j i (by omega) hi).reverse,
      by rw [Walk.length_reverse, length_subwalk]; omega,
      fun a ha ↦ support_subwalk_subset p j i (by omega) hi (by simpa using ha)⟩

private lemma support_eq_cons_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : 1 ≤ w.length) :
    w.support = u :: w.support.tail := by
  cases w with
  | nil => simp at hw
  | cons _ _ => rfl

private lemma exists_dumbbell_of_no_interior_branch {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {n k : ℕ} (hcard : Fintype.card V = n)
    (hleaves : T.leafFinset.card = k) (_hk : 2 < k) (_hkn : k < n - 1)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) (hlen : 3 ≤ p.length)
    (hmax : ∀ u v : V, T.dist u v ≤ p.length) (hx : T.IsLeaf x) (hy : T.IsLeaf y)
    (hno_br : ∀ i, 2 ≤ i → i ≤ p.length - 2 → T.degree (p.getVert i) ≤ 2) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = k ∧ Nonempty (T ≃g dumbbellTree (n - k) a b) := by
  classical
  let r := p.length
  have hr_len : r = p.length := rfl
  have hr3 : 3 ≤ r := hlen
  have hout : ∀ z : V, z ∉ p.support →
      T.IsLeaf z ∧ (T.Adj (p.getVert 1) z ∨ T.Adj (p.getVert (r - 1)) z) := by
    intro z hz_not
    let q := (hT.connected x z).some.toPath
    let I := (Finset.range (r + 1)).filter (fun m ↦ p.getVert m ∈ q.1.support)
    have h0I : 0 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩
    let m := I.max' ⟨0, h0I⟩
    have hm_mem := Finset.max'_mem I ⟨0, h0I⟩
    have hm_r : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have hm_q : p.getVert m ∈ q.1.support := (Finset.mem_filter.mp hm_mem).2
    have hm_max : ∀ j ≤ r, p.getVert j ∈ q.1.support → j ≤ m := fun j hj hjq ↦
      Finset.le_max' I j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjq⟩)
    let q' := q.1.dropUntil (p.getVert m) hm_q
    have hq'_path : q'.IsPath := q.2.dropUntil hm_q
    have hq'_pos : 1 ≤ q'.length := by
      by_contra h0
      exact hz_not ((by rw [← q'.getVert_length, show q'.length = 0 by omega,
        Walk.getVert_zero] : z = p.getVert m) ▸ p.getVert_mem_support m)
    have hq'_disj : ∀ w ∈ q'.support, w ≠ p.getVert m → w ∉ p.support := fun w hw hw_ne hwp ↦ by
      obtain ⟨j, hzj, hjr⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
      subst hzj
      rcases Nat.lt_trichotomy j m with hlt | rfl | hgt
      · let pt := (subwalk p 0 j (Nat.zero_le j) (by omega)).copy (Walk.getVert_zero p) rfl
        let pm := subwalk p j m (by omega) hm_r
        have hpm_path : (pt.append pm).IsPath := by
          rw [Walk.isPath_def]
          have hsupp : (pt.append pm).support = (subwalk p 0 m (Nat.zero_le m) hm_r).support := by
            rw [Walk.support_append]
            dsimp only [pt, pm, subwalk]
            rw [Walk.support_copy, Walk.support_copy, Walk.support_copy, Walk.support_copy,
              support_takeWalk _ _ (by rw [length_dropWalk]; omega),
              support_dropWalk _ _ (by omega),
              support_takeWalk _ _ (by rw [length_dropWalk]; omega),
              support_dropWalk _ _ (by omega),
              support_takeWalk _ _ (by rw [length_dropWalk]; omega),
              support_dropWalk _ _ (Nat.zero_le _),
              List.drop_zero]
            have htail : (List.take (m - j + 1) (List.drop j p.support)).tail =
                List.drop (j + 1) (List.take (m + 1) p.support) := by
              rw [← List.drop_one, List.drop_take, List.drop_drop,
                show j + 1 = 1 + j by omega, show m - j + 1 - 1 = m + 1 - (1 + j) by omega,
                ← List.drop_take]
            rw [htail, show j - 0 = j by omega, show m - 0 = m by omega]
            conv_rhs => rw [← List.take_append_drop (j + 1) (List.take (m + 1) p.support)]
            rw [List.take_take, Nat.min_eq_left (by omega : j + 1 ≤ m + 1)]
          rw [hsupp]; exact (isPath_subwalk hp 0 m (Nat.zero_le m) hm_r).support_nodup
        have hq_take_path : (q.1.takeUntil (p.getVert m) hm_q).IsPath := q.2.takeUntil hm_q
        have htake_eq : q.1.takeUntil (p.getVert m) hm_q = pt.append pm := congrArg Subtype.val
          ((hT.isAcyclic.subsingleton_path x (p.getVert m)).elim ⟨_, hq_take_path⟩ ⟨_, hpm_path⟩)
        have hw_take : p.getVert j ∈ (q.1.takeUntil (p.getVert m) hm_q).support := by
          rw [htake_eq, Walk.support_append]; exact List.mem_append_left _ pt.end_mem_support
        have hspec : q.1.support =
            (q.1.takeUntil (p.getVert m) hm_q).support ++ q'.support.tail := by
          have h := congrArg Walk.support (q.1.take_spec hm_q)
          rw [Walk.support_append] at h; exact h.symm
        have hnodup := q.2.support_nodup; rw [hspec, List.nodup_append] at hnodup
        have hw_tail : p.getVert j ∈ q'.support.tail := by
          rw [support_eq_cons_tail q' hq'_pos, List.mem_cons] at hw
          exact hw.resolve_left hw_ne
        exact hnodup.2.2 _ hw_take _ hw_tail rfl
      · exact hw_ne rfl
      · have := hm_max j hjr (q.1.support_dropUntil_subset_support hm_q hw); omega
    let w₁ := q'.getVert 1
    have hadj_mw₁ : T.Adj (p.getVert m) w₁ := by
      simpa [w₁] using q'.adj_getVert_succ (i := 0) (by omega)
    have hw₁_not : w₁ ∉ p.support := hq'_disj w₁ (q'.getVert_mem_support 1) hadj_mw₁.ne.symm
    have hm_ends : m = 1 ∨ m = r - 1 := by
      by_cases hm0 : m = 0
      · have hw1 : w₁ = p.getVert 1 :=
          hx.eq_of_adj (by simpa [hm0, Walk.getVert_zero] using hadj_mw₁)
            (by simpa using p.adj_getVert_succ (i := 0) (by omega))
        exact (hw₁_not (hw1 ▸ p.getVert_mem_support 1)).elim
      · by_cases hmr : m = r
        · have hy_adj : T.Adj y (p.getVert (r - 1)) := by
            have h := (p.adj_getVert_succ (i := r - 1) (by omega)).symm
            rwa [show r - 1 + 1 = r by omega, Walk.getVert_length] at h
          have hadj_yw₁ : T.Adj y w₁ := by
            have h := hadj_mw₁
            rw [hmr, Walk.getVert_length] at h
            exact h
          have hw1 : w₁ = p.getVert (r - 1) := hy.eq_of_adj hadj_yw₁ hy_adj
          exact (hw₁_not (hw1 ▸ p.getVert_mem_support (r - 1))).elim
        · by_cases hm1 : m = 1
          · exact Or.inl hm1
          · by_cases hmr1 : m = r - 1
            · exact Or.inr hmr1
            · have hdegm := hno_br m (by omega) (by omega)
              have h1 : T.Adj (p.getVert m) (p.getVert (m - 1)) := by
                have h := (p.adj_getVert_succ (i := m - 1) (by omega)).symm
                rwa [show m - 1 + 1 = m by omega] at h
              have h2 := p.adj_getVert_succ (i := m) (by omega)
              have hne : p.getVert (m - 1) ≠ p.getVert (m + 1) := fun h ↦ by
                have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) h; omega
              have hsub : {p.getVert (m - 1), p.getVert (m + 1)} ⊆
                  T.neighborFinset (p.getVert m) := by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl <;> exact (mem_neighborFinset T _ _).mpr ‹_›
              have heq_nb := Finset.eq_of_subset_of_card_le hsub (by
                rw [Finset.card_pair hne, card_neighborFinset_eq_degree]; omega)
              have hw1_nb : w₁ ∈ ({p.getVert (m - 1), p.getVert (m + 1)} : Finset V) := by
                rw [heq_nb]; exact (mem_neighborFinset T _ _).mpr hadj_mw₁
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_nb
              rcases hw1_nb with h | h
              · exact (hw₁_not (h ▸ p.getVert_mem_support (m - 1))).elim
              · exact (hw₁_not (h ▸ p.getVert_mem_support (m + 1))).elim
    have hq'_len1 : q'.length = 1 := by
      rcases hm_ends with hm1 | hmr1
      · let q1 : T.Walk z (p.getVert 1) := q'.reverse.copy rfl (by simp only [hm1])
        let pd := (subwalk p 1 r (by omega) le_rfl).copy rfl (Walk.getVert_length p)
        have hw_zy_path : (q1.append pd).IsPath := by
          rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
          refine ⟨by simp only [q1, Walk.support_copy]; exact hq'_path.reverse.support_nodup, by
            rw [Walk.support_copy]
            exact (isPath_subwalk hp 1 r (by omega) le_rfl).support_nodup.tail, ?_⟩
          intro a ha b hb hab; subst hab
          simp only [q1, Walk.support_copy, Walk.support_reverse, List.mem_reverse] at ha
          have hb' : a ∈ p.support := by
            rw [Walk.support_copy] at hb
            exact support_subwalk_subset p 1 r (by omega) le_rfl (List.mem_of_mem_tail hb)
          have ha_ne : a ≠ p.getVert m := by
            have hne1 : a ≠ p.getVert 1 := by
              intro h1
              have hpd_nd : pd.support.Nodup := by
                rw [Walk.support_copy]
                exact (isPath_subwalk hp 1 r (by omega) le_rfl).support_nodup
              have hpd_len : 1 ≤ pd.length := by
                rw [Walk.length_copy, length_subwalk]; omega
              rw [support_eq_cons_tail pd hpd_len, List.nodup_cons] at hpd_nd
              subst h1
              exact hpd_nd.1 hb
            rwa [hm1]
          exact hq'_disj a ha ha_ne hb'
        have hlen_le := hT.dist_eq_length_of_isPath hw_zy_path ▸ hmax z y
        rw [Walk.length_append, Walk.length_copy, Walk.length_reverse, Walk.length_copy,
          length_subwalk] at hlen_le
        omega
      · let pt2 := subwalk p 0 (r - 1) (Nat.zero_le _) (by omega)
        let q2 : T.Walk (p.getVert (r - 1)) z := q'.copy (by simp only [hmr1]) rfl
        have hw_xz_path : (pt2.append q2).IsPath := by
          rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
          refine ⟨(isPath_subwalk hp 0 (r - 1) (Nat.zero_le _) (by omega)).support_nodup, by
            simp only [q2, Walk.support_copy]
            exact hq'_path.support_nodup.tail, ?_⟩
          intro a ha b hb hab; subst hab
          simp only [q2, Walk.support_copy] at hb
          have hb_ne : a ≠ p.getVert m := by
            have hner : a ≠ p.getVert (r - 1) := by
              intro h1
              have hnd := hq'_path.support_nodup
              rw [support_eq_cons_tail q' hq'_pos, List.nodup_cons] at hnd
              subst h1
              rw [← hmr1] at hb
              exact hnd.1 hb
            rwa [hmr1]
          exact hq'_disj a (List.mem_of_mem_tail hb) hb_ne
            (support_subwalk_subset p 0 (r - 1) (Nat.zero_le _) (by omega) ha)
        have hmax0 : T.dist (p.getVert 0) z ≤ p.length := by
          simpa [Walk.getVert_zero] using hmax x z
        have hlen_le := hT.dist_eq_length_of_isPath hw_xz_path ▸ hmax0
        rw [Walk.length_append, Walk.length_copy, length_subwalk] at hlen_le; omega
    have hadj_mz : T.Adj (p.getVert m) z :=
      (by rw [← q'.getVert_length, hq'_len1] : z = w₁) ▸ hadj_mw₁
    have hz_leaf : T.IsLeaf z := by
      refine ⟨p.getVert m, hadj_mz.symm, fun u' hzu' ↦ ?_⟩
      by_contra hu'_ne
      have hu'_not : u' ∉ p.support := fun hu'p ↦ by
        obtain ⟨j, hzj, hjr⟩ := Walk.mem_support_iff_exists_getVert.mp hu'p
        subst hzj
        have hjm : j ≠ m := fun h ↦ hu'_ne (by rw [h])
        have hp1 : (Walk.cons hadj_mz (Walk.cons hzu' Walk.nil) :
            T.Walk (p.getVert m) (p.getVert j)).IsPath :=
          Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hzu'.ne]))
            (by
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false, not_or]
              exact ⟨hadj_mz.ne, fun heq ↦
                hjm (hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) heq.symm)⟩)
        obtain ⟨q_mj, hq_mj, _, hq_mj_p⟩ := exists_path_between_getVert hp hm_r hjr
        have heq : (Walk.cons hadj_mz (Walk.cons hzu' Walk.nil) :
            T.Walk (p.getVert m) (p.getVert j)) = q_mj :=
          congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp1⟩ ⟨q_mj, hq_mj⟩)
        have hz_mem : z ∈ (Walk.cons hadj_mz (Walk.cons hzu' Walk.nil)).support := by simp
        rw [heq] at hz_mem; exact hz_not (hq_mj_p hz_mem)
      rcases hm_ends with hm1 | hmr1
      · have hadj_1z : T.Adj (p.getVert 1) z := hm1 ▸ hadj_mz
        let pd := (subwalk p 1 r (by omega) le_rfl).copy rfl (Walk.getVert_length p)
        have hpd_path : pd.IsPath := by
          rw [Walk.isPath_def, Walk.support_copy]
          exact (isPath_subwalk hp 1 r (by omega) le_rfl).support_nodup
        have hpd_sub : pd.support ⊆ p.support := fun a ha ↦ by
          rw [Walk.support_copy] at ha; exact support_subwalk_subset p 1 r (by omega) le_rfl ha
        have hw_path : (Walk.cons hzu'.symm (Walk.cons hadj_1z.symm pd)).IsPath :=
          Walk.IsPath.cons (Walk.IsPath.cons hpd_path fun h ↦ hz_not (hpd_sub h))
            (by
              simp only [Walk.support_cons, List.mem_cons, not_or]
              exact ⟨hzu'.ne.symm, fun h ↦ hu'_not (hpd_sub h)⟩)
        have hlen_le := hT.dist_eq_length_of_isPath hw_path ▸ hmax u' y
        rw [Walk.length_cons, Walk.length_cons, Walk.length_copy, length_subwalk] at hlen_le; omega
      · have hadj_rz : T.Adj (p.getVert (r - 1)) z := hmr1 ▸ hadj_mz
        let pt2 := subwalk p 0 (r - 1) (Nat.zero_le _) (by omega)
        have hw_path : (pt2.append (Walk.cons hadj_rz (Walk.cons hzu' Walk.nil))).IsPath := by
          rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
          refine ⟨(isPath_subwalk hp 0 (r - 1) (Nat.zero_le _) (by omega)).support_nodup,
            by simp [hzu'.ne], ?_⟩
          intro a ha b hb hab; subst hab
          simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
            List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact hz_not (support_subwalk_subset p 0 (r - 1) (Nat.zero_le _) (by omega) ha)
          · exact hu'_not (support_subwalk_subset p 0 (r - 1) (Nat.zero_le _) (by omega) ha)
        have hmax0 : T.dist (p.getVert 0) u' ≤ p.length := by
          simpa [Walk.getVert_zero] using hmax x u'
        have hlen_le := hT.dist_eq_length_of_isPath hw_path ▸ hmax0
        rw [Walk.length_append, length_subwalk] at hlen_le; simp at hlen_le; omega
    rcases hm_ends with hm1 | hmr1
    · exact ⟨hz_leaf, Or.inl (hm1 ▸ hadj_mz)⟩
    · exact ⟨hz_leaf, Or.inr (hmr1 ▸ hadj_mz)⟩
  let A_set : Finset V := Finset.univ.filter (fun z : V ↦ T.Adj (p.getVert 1) z ∧ z ≠ p.getVert 2)
  let B_set : Finset V :=
    Finset.univ.filter (fun z : V ↦ T.Adj (p.getVert (r - 1)) z ∧ z ≠ p.getVert (r - 2))
  have hxA : x ∈ A_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa using (p.adj_getVert_succ (i := 0) (by omega)).symm, fun h ↦ by
      have h02 := hp.getVert_injOn (x₁ := 0) (x₂ := 2) (by dsimp; omega) (by dsimp; omega)
        (by rw [Walk.getVert_zero]; exact h)
      omega⟩
  have hyB : y ∈ B_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have h := p.adj_getVert_succ (i := r - 1) (by omega)
    rwa [show r - 1 + 1 = r by omega, Walk.getVert_length] at h, fun h ↦ by
      have hrr := hp.getVert_injOn (x₁ := p.length) (x₂ := r - 2)
        (by dsimp; omega) (by dsimp; omega) (by rw [Walk.getVert_length]; exact h)
      omega⟩
  have hA_mem : ∀ z ∈ A_set, z = x ∨ z ∉ p.support := fun z hzA ↦ by
    by_cases hzp : z ∈ p.support
    · obtain ⟨j, hzj, hjr⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
      subst hzj
      obtain ⟨_, h1j, hj2⟩ := Finset.mem_filter.mp hzA
      have hj2' : j ≠ 2 := fun h ↦ hj2 (by rw [h])
      rcases (by omega : j = 0 ∨ j = 1 ∨ 3 ≤ j) with rfl | rfl | hj3
      · exact Or.inl (Walk.getVert_zero p)
      · exact (h1j.ne rfl).elim
      · have hp1 : (Walk.cons h1j Walk.nil : T.Walk (p.getVert 1) (p.getVert j)).IsPath :=
          Walk.IsPath.cons Walk.IsPath.nil (by simp [h1j.ne])
        obtain ⟨subp, hsubp, hsubp_len, _⟩ :=
          exists_path_between_getVert hp (i := 1) (j := j) (by omega) hjr
        have hlen_eq := congrArg Walk.length (congrArg Subtype.val
          ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp1⟩ ⟨subp, hsubp⟩))
        rw [Walk.length_cons, Walk.length_nil, hsubp_len] at hlen_eq
        omega
    · exact Or.inr hzp
  have hB_mem : ∀ z ∈ B_set, z = y ∨ z ∉ p.support := fun z hzB ↦ by
    by_cases hzp : z ∈ p.support
    · obtain ⟨j, hzj, hjr⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
      subst hzj
      obtain ⟨_, hrj, hjr2⟩ := Finset.mem_filter.mp hzB
      have hjr2' : j ≠ r - 2 := fun h ↦ hjr2 (by rw [h])
      rcases (by omega : j = r ∨ j = r - 1 ∨ j ≤ r - 3) with rfl | rfl | hj3
      · exact Or.inl (Walk.getVert_length p)
      · exact (hrj.ne rfl).elim
      · have hp1 : (Walk.cons hrj.symm Walk.nil :
            T.Walk (p.getVert j) (p.getVert (r - 1))).IsPath :=
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hrj.ne.symm])
        obtain ⟨subp, hsubp, hsubp_len, _⟩ :=
          exists_path_between_getVert hp (i := j) (j := r - 1) hjr (by omega)
        have hlen_eq := congrArg Walk.length (congrArg Subtype.val
          ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp1⟩ ⟨subp, hsubp⟩))
        rw [Walk.length_cons, Walk.length_nil, hsubp_len] at hlen_eq
        omega
    · exact Or.inr hzp
  have hAB_disj : Disjoint A_set B_set := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
    by_cases hzp : z ∈ p.support
    · have hzx := (hA_mem z hzA).resolve_right (not_not.mpr hzp)
      have hzy := (hB_mem z hzB).resolve_right (not_not.mpr hzp)
      have h0l := hp.getVert_injOn (x₁ := 0) (x₂ := p.length) (by dsimp; omega) (by dsimp; omega)
        (by rw [Walk.getVert_zero, Walk.getVert_length]; exact hzx.symm.trans hzy)
      omega
    · obtain ⟨_, h1z, _⟩ := Finset.mem_filter.mp hzA
      obtain ⟨_, hrz, _⟩ := Finset.mem_filter.mp hzB
      have heq := (hout z hzp).1.eq_of_adj h1z.symm hrz.symm
      have h1r := hp.getVert_injOn (x₁ := 1) (x₂ := r - 1) (by dsimp; omega) (by dsimp; omega) heq
      omega
  have hAB_leaf : ∀ z : V, z ∈ A_set ∨ z ∈ B_set → T.IsLeaf z := fun z hz ↦ by
    by_cases hzp : z ∈ p.support
    · rcases hz with hzA | hzB
      · exact (hA_mem z hzA).resolve_right (not_not.mpr hzp) ▸ hx
      · exact (hB_mem z hzB).resolve_right (not_not.mpr hzp) ▸ hy
    · exact (hout z hzp).1
  have hleaf_eq : T.leafFinset = A_set ∪ B_set := by
    ext z; simp only [mem_leafFinset, Finset.mem_union]
    refine ⟨fun hzl ↦ ?_, hAB_leaf z⟩
    by_cases hzp : z ∈ p.support
    · obtain ⟨j, hzj, hjr⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
      subst hzj
      rcases (by omega : j = 0 ∨ j = r ∨ (0 < j ∧ j < r)) with rfl | rfl | ⟨hj0, hjr'⟩
      · exact Or.inl (by simpa using hxA)
      · rw [Walk.getVert_length]; exact Or.inr hyB
      · have := two_le_degree_getVert_of_isPath hp hj0 hjr'
        rw [isLeaf_iff_degree_eq_one.mp hzl] at this; omega
    · rcases (hout z hzp).2 with h1z | hrz
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1z, fun h ↦
          hzp (h ▸ p.getVert_mem_support 2)⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrz, fun h ↦
          hzp (h ▸ p.getVert_mem_support (r - 2))⟩)
  let a := A_set.card; let b := B_set.card
  have ha1 : 1 ≤ a := Finset.card_pos.mpr ⟨x, hxA⟩
  have hb1 : 1 ≤ b := Finset.card_pos.mpr ⟨y, hyB⟩
  have hab_k : a + b = k := by rw [← hleaves, hleaf_eq, Finset.card_union_of_disjoint hAB_disj]
  let Spine : Finset V := (Finset.range (r - 1)).image (fun i ↦ p.getVert (i + 1))
  have hSpine_card : Spine.card = r - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij; simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) hij; omega
  have hSpine_disj : Disjoint Spine (A_set ∪ B_set) := Finset.disjoint_left.mpr fun z hzS hzAB ↦ by
    have hzl := hAB_leaf z (Finset.mem_union.mp hzAB)
    obtain ⟨j, hj, hzj⟩ := Finset.mem_image.mp hzS; subst hzj; rw [Finset.mem_range] at hj
    have := two_le_degree_getVert_of_isPath hp (j := j + 1) (by omega) (by omega)
    rw [isLeaf_iff_degree_eq_one.mp hzl] at this; omega
  have huniv_eq : (Finset.univ : Finset V) = Spine ∪ (A_set ∪ B_set) := by
    ext z; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    by_cases hzp : z ∈ p.support
    · obtain ⟨j, hzj, hjr⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
      subst hzj
      rcases (by omega : j = 0 ∨ j = r ∨ (0 < j ∧ j < r)) with rfl | rfl | ⟨hj0, hjr'⟩
      · exact Or.inr (Or.inl (by simpa using hxA))
      · rw [Walk.getVert_length]; exact Or.inr (Or.inr hyB)
      · exact Or.inl (Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega),
          by congr 1; omega⟩)
    · exact Or.inr (Finset.mem_union.mp (hleaf_eq ▸ mem_leafFinset.mpr (hout z hzp).1))
  have hr_eq : r - 1 = n - k := by
    have hc := congrArg Finset.card huniv_eq
    rw [Finset.card_univ, hcard, Finset.card_union_of_disjoint hSpine_disj,
      Finset.card_union_of_disjoint hAB_disj, hSpine_card] at hc; omega
  let eA : A_set ≃ Fin a := A_set.equivFin; let eB : B_set ≃ Fin b := B_set.equivFin
  let f : DumbbellVert (n - k) a b → V := fun
    | Sum.inl i => p.getVert (i.val + 1)
    | Sum.inr (Sum.inl u) => (eA.symm u).1
    | Sum.inr (Sum.inr v) => (eB.symm v).1
  have hmem_S : ∀ i : Fin (n - k), p.getVert (i.val + 1) ∈ Spine := fun i ↦
    Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr (by omega), rfl⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    rcases u with i | (u' | u') <;> rcases v with j | (v' | v') <;> dsimp [f] at huv
    · have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) huv
      exact congrArg Sum.inl (Fin.ext (by omega))
    · exact (Finset.disjoint_left.mp hSpine_disj (hmem_S i)
        (Finset.mem_union_left _ (huv ▸ (eA.symm v').2))).elim
    · exact (Finset.disjoint_left.mp hSpine_disj (hmem_S i)
        (Finset.mem_union_right _ (huv ▸ (eB.symm v').2))).elim
    · exact (Finset.disjoint_left.mp hSpine_disj (hmem_S j)
        (Finset.mem_union_left _ (huv.symm ▸ (eA.symm u').2))).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (eA.symm.injective (Subtype.ext huv))
    · exact (Finset.disjoint_left.mp hAB_disj (eA.symm u').2 (huv ▸ (eB.symm v').2)).elim
    · exact (Finset.disjoint_left.mp hSpine_disj (hmem_S j)
        (Finset.mem_union_right _ (huv.symm ▸ (eB.symm u').2))).elim
    · exact (Finset.disjoint_left.mp hAB_disj (huv ▸ (eA.symm v').2) (eB.symm u').2).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (eB.symm.injective (Subtype.ext huv))
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [card_dumbbellVert, hcard]; omega⟩
  have hno_AB_adj : ∀ {u v : V},
      (u ∈ A_set ∨ u ∈ B_set) → (v ∈ A_set ∨ v ∈ B_set) → ¬ T.Adj u v := by
    intro u v hu hv hadj
    have hnb : ∀ {w : V}, (w ∈ A_set ∨ w ∈ B_set) → ∃ z ∈ Spine, T.Adj w z := fun {w} hw ↦ by
      rcases hw with hwA | hwB
      · obtain ⟨_, h1w, _⟩ := Finset.mem_filter.mp hwA
        exact ⟨p.getVert 1,
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩, h1w.symm⟩
      · obtain ⟨_, hrw, _⟩ := Finset.mem_filter.mp hwB
        exact ⟨p.getVert (r - 1), Finset.mem_image.mpr
          ⟨r - 2, Finset.mem_range.mpr (by omega), by congr 1; omega⟩, hrw.symm⟩
    obtain ⟨z, hzS, huz⟩ := hnb hu
    have hvz : v = z := (hAB_leaf u hu).eq_of_adj hadj huz
    exact Finset.disjoint_left.mp hSpine_disj (hvz ▸ hzS) (Finset.mem_union.mpr hv)
  have hAdj_iff : ∀ u v : DumbbellVert (n - k) a b,
      T.Adj (f u) (f v) ↔ (dumbbellTree (n - k) a b).Adj u v := fun u v ↦ by
    rcases u with i | (u' | u') <;> rcases v with j | (v' | v')
    · rw [dumbbellTree_adj_inl_inl]; dsimp [f]
      refine ⟨fun hadj ↦ ?_, fun hor ↦ ?_⟩
      · have hij : i.val ≠ j.val := fun h ↦ hadj.ne (by congr 2)
        by_contra hnot
        have hp1 : (Walk.cons hadj Walk.nil :
            T.Walk (p.getVert (i.val + 1)) (p.getVert (j.val + 1))).IsPath :=
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
        obtain ⟨subp, hsubp, hsubp_len, _⟩ := exists_path_between_getVert hp
          (i := i.val + 1) (j := j.val + 1) (by omega) (by omega)
        have := congrArg Walk.length (congrArg Subtype.val
          ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp1⟩ ⟨subp, hsubp⟩))
        simp [hsubp_len] at this; omega
      · rcases hor with h | h
        · have hadj := p.adj_getVert_succ (i := i.val + 1) (by omega)
          rwa [show i.val + 1 + 1 = j.val + 1 by omega] at hadj
        · have hadj := (p.adj_getVert_succ (i := j.val + 1) (by omega)).symm
          rwa [show j.val + 1 + 1 = i.val + 1 by omega] at hadj
    · rw [dumbbellTree_adj_inl_inr_inl]; dsimp [f]
      obtain ⟨_, h1u, _⟩ := Finset.mem_filter.mp (eA.symm v').2
      refine ⟨fun hadj ↦ ?_, fun hi0 ↦ by rw [show i.val + 1 = 1 by omega]; exact h1u⟩
      have heq := (hAB_leaf _ (Or.inl (eA.symm v').2)).eq_of_adj hadj.symm h1u.symm
      have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) heq; omega
    · rw [dumbbellTree_adj_inl_inr_inr]; dsimp [f]
      obtain ⟨_, hru, _⟩ := Finset.mem_filter.mp (eB.symm v').2
      refine ⟨fun hadj ↦ ?_, fun hir ↦ by rw [show i.val + 1 = r - 1 by omega]; exact hru⟩
      have heq := (hAB_leaf _ (Or.inr (eB.symm v').2)).eq_of_adj hadj.symm hru.symm
      have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) heq; omega
    · rw [dumbbellTree_adj_inr_inl_inl]; dsimp [f]
      obtain ⟨_, h1u, _⟩ := Finset.mem_filter.mp (eA.symm u').2
      refine ⟨fun hadj ↦ ?_, fun hj0 ↦ by rw [show j.val + 1 = 1 by omega]; exact h1u.symm⟩
      have heq := (hAB_leaf _ (Or.inl (eA.symm u').2)).eq_of_adj hadj h1u.symm
      have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) heq; omega
    · exact ⟨fun h ↦ hno_AB_adj (Or.inl (eA.symm u').2) (Or.inl (eA.symm v').2) h, False.elim⟩
    · exact ⟨fun h ↦ hno_AB_adj (Or.inl (eA.symm u').2) (Or.inr (eB.symm v').2) h, False.elim⟩
    · rw [dumbbellTree_adj_inr_inr_inl]; dsimp [f]
      obtain ⟨_, hru, _⟩ := Finset.mem_filter.mp (eB.symm u').2
      refine ⟨fun hadj ↦ ?_, fun hjr ↦ by rw [show j.val + 1 = r - 1 by omega]; exact hru.symm⟩
      have heq := (hAB_leaf _ (Or.inr (eB.symm u').2)).eq_of_adj hadj hru.symm
      have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) heq; omega
    · exact ⟨fun h ↦ hno_AB_adj (Or.inr (eB.symm u').2) (Or.inl (eA.symm v').2) h, False.elim⟩
    · exact ⟨fun h ↦ hno_AB_adj (Or.inr (eB.symm u').2) (Or.inr (eB.symm v').2) h, False.elim⟩
  let iso : dumbbellTree (n - k) a b ≃g T :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := fun {u v} ↦ by simp only [Equiv.ofBijective_apply]; exact hAdj_iff u v }
  exact ⟨a, b, ha1, hb1, hab_k, ⟨iso.symm⟩⟩

private lemma exists_tree_lt_of_not_iso_balancedDumbbell {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {n k : ℕ} (hcard : Fintype.card V = n)
    (hleaves : T.leafFinset.card = k) (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    (hnot : ¬ Nonempty (T ≃g dumbbellTree (n - k) (k / 2) ((k + 1) / 2))) :
    ∃ (W : Type) (_ : Fintype W) (T' : SimpleGraph W),
      T'.IsTree ∧ Fintype.card W = n ∧ T'.leafFinset.card = k ∧
      subtreeCount T' < subtreeCount T := by
  classical
  by_cases hkn_eq : k = n - 1
  · exfalso; apply hnot
    have hnk1 : n - k = 1 := by omega
    rw [hnk1]
    have hstar_leaf : (dumbbellTree 1 (k / 2) ((k + 1) / 2)).leafFinset.card = n - 1 := by
      rw [Iso.card_leafFinset_eq (dumbbellTreeOneIsoStarGraph (k / 2) ((k + 1) / 2)),
        card_leafFinset_starGraph (by simp; omega), Fintype.card_option, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin]; omega
    exact nonempty_iso_of_card_leafFinset_eq_pred hT (isTree_dumbbellTree le_rfl _ _)
      (by rw [hcard, card_dumbbellVert]; omega) (by omega)
      (by rw [hcard, hleaves, hkn_eq]) (by rw [card_dumbbellVert, hstar_leaf]; omega)
  · by_cases hk2 : k = 2
    · exfalso; apply hnot; subst hk2
      exact nonempty_iso_of_card_leafFinset_eq_two hT (isTree_dumbbellTree (by omega) 1 1)
        (by rw [hcard, card_dumbbellVert]; omega) (by omega) hleaves
        (card_leafFinset_dumbbellTree (by omega) le_rfl le_rfl)
    · have hk_gt : 2 < k := by omega
      have hkn_lt : k < n - 1 := by omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      obtain ⟨⟨x, y⟩, _, hmax_pair⟩ := Finset.univ.exists_max_image
        (fun z : V × V ↦ T.dist z.1 z.2) ⟨(v₀, v₀), Finset.mem_univ _⟩
      let p := (hT.connected x y).some.toPath
      have hmax : ∀ u v : V, T.dist u v ≤ p.1.length := fun u v ↦ by
        have h1 := hmax_pair (u, v) (Finset.mem_univ _)
        rwa [hT.dist_eq_length_of_isPath p.2] at h1
      have hlen3 := three_le_length_of_longest_path hT hcard hleaves hk_gt hkn_lt p.2 hmax
      have hx := isLeaf_start_of_longest_path hT p.2 (by omega) hmax
      have hy := isLeaf_end_of_longest_path hT p.2 (by omega) hmax
      by_cases hex : ∃ i, 2 ≤ i ∧ i ≤ p.1.length - 2 ∧ 3 ≤ T.degree (p.1.getVert i)
      · obtain ⟨T', hT', hleaves', hlt⟩ := reroute_interior_branch_lt hT hleaves p.2 hlen3 hx hy hex
        let φ := Fintype.equivOfCardEq
          (by rw [hcard, Fintype.card_fin] : Fintype.card V = Fintype.card (Fin n))
        exact ⟨Fin n, inferInstance, T'.comap φ.symm,
          (Iso.comap φ.symm T').symm.isTree_iff.mp hT', Fintype.card_fin n,
          (Iso.card_leafFinset_eq (Iso.comap φ.symm T')).trans hleaves',
          (Iso.subtreeCount_eq (Iso.comap φ.symm T')).trans_lt hlt⟩
      · push Not at hex
        obtain ⟨a, b, ha1, hb1, hab_k, ⟨e⟩⟩ :=
          exists_dumbbell_of_no_interior_branch hT hcard hleaves hk_gt hkn_lt p.2 hlen3 hmax hx hy
            fun i hi1 hi2 ↦ Nat.lt_succ_iff.mp (hex i hi1 hi2)
        have hnk2 : 2 ≤ n - k := by omega
        by_cases ha_mid : a = k / 2
        · have hb_mid : b = (k + 1) / 2 := by omega
          exact (hnot ⟨ha_mid ▸ hb_mid ▸ e⟩).elim
        · by_cases hb_mid : b = k / 2
          · have ha_mid' : a = (k + 1) / 2 := by omega
            exact (hnot ⟨(ha_mid' ▸ hb_mid ▸ e).trans (dumbbellTreeSymmIso (n - k) _ _)⟩).elim
          · rcases (by omega : b + 2 ≤ a ∨ a + 2 ≤ b) with hab2 | hba2
            · refine ⟨DumbbellVert (n - k) (a - 1) (b + 1), inferInstance,
                dumbbellTree (n - k) (a - 1) (b + 1), isTree_dumbbellTree (by omega) _ _,
                by rw [card_dumbbellVert]; omega,
                card_leafFinset_dumbbellTree hnk2 (by omega) (by omega) |>.trans (by omega), ?_⟩
              rw [Iso.subtreeCount_eq e]; exact subtreeCount_dumbbellTree_gt_of_two_le_sub hnk2 hab2
            · refine ⟨DumbbellVert (n - k) (b - 1) (a + 1), inferInstance,
                dumbbellTree (n - k) (b - 1) (a + 1), isTree_dumbbellTree (by omega) _ _,
                by rw [card_dumbbellVert]; omega,
                card_leafFinset_dumbbellTree hnk2 (by omega) (by omega) |>.trans (by omega), ?_⟩
              rw [Iso.subtreeCount_eq (e.trans (dumbbellTreeSymmIso (n - k) a b))]
              exact subtreeCount_dumbbellTree_gt_of_two_le_sub hnk2 hba2

/-- **Theorem 1.1(ii) (extremal lower bound)**: among all `n`-vertex trees with `k` leaves
(`2 ≤ k ≤ n - 1`), the balanced dumbbell `P_{n - k}(⌊k / 2⌋, ⌈k / 2⌉)` minimizes the total
number of subtrees:
`F(P_{n - k}(⌊k / 2⌋, ⌈k / 2⌉)) ≤ F(T)`. -/
theorem IsTree.subtreeCount_dumbbellTree_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    {n k : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n)
    (hleaves : T.leafFinset.card = k) (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    subtreeCount (dumbbellTree (n - k) (k / 2) ((k + 1) / 2)) ≤ subtreeCount T := by
  let φ := Fintype.equivOfCardEq
    (by rw [hcard, Fintype.card_fin] : Fintype.card V = Fintype.card (Fin n))
  let eIso : T ≃g T.comap φ.symm := (Iso.comap φ.symm T).symm
  rw [Iso.subtreeCount_eq eIso]
  suffices h : ∀ d : ℕ, ∀ {W : Type} [Fintype W] (T' : SimpleGraph W),
      T'.IsTree → Fintype.card W = n → T'.leafFinset.card = k → subtreeCount T' = d →
      subtreeCount (dumbbellTree (n - k) (k / 2) ((k + 1) / 2)) ≤ d from
    h (subtreeCount (T.comap φ.symm)) (T.comap φ.symm)
      (eIso.isTree_iff.mp hT) (Fintype.card_fin n)
      ((Iso.card_leafFinset_eq eIso).symm.trans hleaves) rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro W _ T' hT' hcard' hleaves' hd'
    by_cases hiso : Nonempty (T' ≃g dumbbellTree (n - k) (k / 2) ((k + 1) / 2))
    · obtain ⟨e'⟩ := hiso; rw [← hd', Iso.subtreeCount_eq e']
    · obtain ⟨W₁, _, T₁, hT₁, hcard₁, hleaves₁, hlt⟩ :=
        exists_tree_lt_of_not_iso_balancedDumbbell hT' hcard' hleaves' hk hkn hiso
      rw [hd'] at hlt
      exact le_trans (ih (subtreeCount T₁) hlt T₁ hT₁ hcard₁ hleaves₁ rfl) hlt.le

/-- **Theorem 1.1(ii) (uniqueness)**: an `n`-vertex tree `T` with `k` leaves (`2 ≤ k ≤ n - 1`)
attains the minimum subtree count `F(P_{n - k}(⌊k / 2⌋, ⌈k / 2⌉))` if and only if `T` is
isomorphic to `P_{n - k}(⌊k / 2⌋, ⌈k / 2⌉)`. -/
theorem IsTree.subtreeCount_eq_dumbbellTree_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    {n k : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n)
    (hleaves : T.leafFinset.card = k) (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    subtreeCount T = subtreeCount (dumbbellTree (n - k) (k / 2) ((k + 1) / 2)) ↔
      Nonempty (T ≃g dumbbellTree (n - k) (k / 2) ((k + 1) / 2)) := by
  refine ⟨fun heq ↦ by_contra fun hnot ↦ ?_, fun ⟨e⟩ ↦ Iso.subtreeCount_eq e⟩
  obtain ⟨W₁, _, T₁, hT₁, hcard₁, hleaves₁, hlt⟩ :=
    exists_tree_lt_of_not_iso_balancedDumbbell hT hcard hleaves hk hkn hnot
  have hle := IsTree.subtreeCount_dumbbellTree_le hT₁ hcard₁ hleaves₁ hk hkn
  omega

end DumbbellExtremal

end Papers.arxiv_1204_6152
