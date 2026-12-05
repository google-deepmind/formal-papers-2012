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
# Bipartition Subtree Minimization (`P_{2p-1}(⌊(n-2p+1)/2⌋, ⌈(n-2p+1)/2⌉)`)

Formalizes `Theorem 1.3(iii)` (`MS.tex` lines 222–225) and `Claim 3` (`MS.tex` lines 766–814) of
Li and Wang, *Further analysis on the total number of subtrees of trees* (`arXiv:1204.6152v1`):

- Exact subtree count of the extremal bipartite minimizer
  `P_{2p-1}(\lfloor(n-2p+1)/2\rfloor, \lceil(n-2p+1)/2\rceil)`
  (`subtreeCount_bipartiteMinDumbbell`).
- Extremal lower bound and uniqueness among `\mathscr{P}_n^{p,q}` (`1 ≤ p ≤ q`, `p + q = n`):
  `IsTree.subtreeCount_bipartiteMinDumbbell_le` and
  `IsTree.subtreeCount_eq_bipartiteMinDumbbell_iff`.

## Main declarations

- `subtreeCount_bipartiteMinDumbbell`
- `IsTree.subtreeCount_bipartiteMinDumbbell_le`
- `IsTree.subtreeCount_eq_bipartiteMinDumbbell_iff`

## Source correspondence

Corresponds to Theorem 1.3(iii) in Section 1 (`MS.tex` lines 222–225) and Claim 3 / proof of
Theorem 1.3(iii) in Section 5 (`MS.tex` lines 766–814) of `MS.tex`
(`arXiv:1204.6152v1`).

## Formalization notes

In `MS.tex` line 223, the printed closed-form subtree count of
`P_{2p-1}(\lfloor(n-2p+1)/2\rfloor, \lceil(n-2p+1)/2\rceil)` writes
`(2p - 1)(2^{\lfloor(n-2p+1)/2\rfloor} + 2^{\lceil(n-2p+1)/2\rceil}) + \binom{n - 2p + 1}{2} +
2^{n - 2p + 1} + n - 2p + 1`, whereas the true spine coefficient and spine-pair binomial term are
`2p - 2` and `\binom{2p - 2}{2}` (see `README.md` (`## Formalization Notes`) and
`Papers.arxiv_1204_6152.erratum_thm1_3_iii_binomial`). `subtreeCount_bipartiteMinDumbbell`
proves the exact formula under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 1. Exact Subtree Count of `P_{2p-1}(⌊(n-2p+1)/2⌋, ⌈(n-2p+1)/2⌉)` -/

section BipartiteMinCount
private lemma dumbbellTree_adj_iff {m a b : ℕ} (u v : DumbbellVert m a b) :
    (dumbbellTree m a b).Adj u v ↔
      match u, v with
      | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
      | Sum.inl i, Sum.inr (Sum.inl _) => i.val = 0
      | Sum.inr (Sum.inl _), Sum.inl i => i.val = 0
      | Sum.inl i, Sum.inr (Sum.inr _) => i.val + 1 = m
      | Sum.inr (Sum.inr _), Sum.inl i => i.val + 1 = m
      | Sum.inr _, Sum.inr _ => False := dumbbellTree_adj m a b u v
private lemma wedgeGraph_adj_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u₁ : V₁} {u₂ : V₂} (a b : WedgeVert V₁ V₂ u₂) :
    (wedgeGraph G₁ G₂ u₁ u₂).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inl y => G₁.Adj x y
      | Sum.inr x, Sum.inr y => G₂.Adj x.1 y.1
      | Sum.inl x, Sum.inr y => x = u₁ ∧ G₂.Adj u₂ y.1
      | Sum.inr x, Sum.inl y => y = u₁ ∧ G₂.Adj u₂ x.1 := Iff.rfl
private def dumbbellTreeOneIsoStar (a b : ℕ) :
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
    rcases x with i | (p | q) <;> rcases y with j | (p' | q') <;> rw [dumbbellTree_adj_iff]
    · fin_cases i; fin_cases j; simp
    · fin_cases i; simp [starGraph_adj]
    · fin_cases i; simp [starGraph_adj]
    · fin_cases j; simp [starGraph_adj]
    · simp [starGraph_adj]
    · simp [starGraph_adj]
    · fin_cases j; simp [starGraph_adj]
    · simp [starGraph_adj]
    · simp [starGraph_adj]
private def dumbbellTreeDoubleWedgeIso {m : ℕ} (hm : 2 ≤ m) (a b : ℕ) :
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
    rcases x with i | (p | q) <;> rcases y with j | (p' | q') <;>
      rw [dumbbellTree_adj_iff, doubleWedge_def, wedgeGraph_adj_iff] <;>
      dsimp only [Equiv.coe_fn_mk]
    · rw [wedgeGraph_adj_iff]; exact pathGraph_adj
    · rw [wedgeGraph_adj_iff]; simp [Fin.ext_iff, starGraph_adj]
    · simp [Fin.ext_iff, starGraph_adj]; have := i.isLt; omega
    · rw [wedgeGraph_adj_iff]; simp [Fin.ext_iff, starGraph_adj]
    · rw [wedgeGraph_adj_iff]; simp [starGraph_adj]
    · simp
    · simp [Fin.ext_iff, starGraph_adj]; have := j.isLt; omega
    · simp
    · simp [starGraph_adj]
private lemma subtreeCountContaining_pathEnds {m : ℕ} (hm : 2 ≤ m) :
    subtreeCountContaining (pathGraph m) ⟨0, by omega⟩ ⟨m - 1, by omega⟩ = 1 := by
  classical
  have heq : (subtreeSets (pathGraph m)).filter
      (fun S ↦ (⟨0, by omega⟩ : Fin m) ∈ S ∧ (⟨m - 1, by omega⟩ : Fin m) ∈ S) =
      {Finset.univ} := by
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
  ext S; simpa only [Finset.mem_filter, Finset.mem_singleton] using Finset.ext_iff.mp heq S
private lemma subtreeCount_dumbbell_eq {m : ℕ} (hm : 1 ≤ m) (a b : ℕ) :
    subtreeCount (dumbbellTree m a b) =
      (2 ^ a + 2 ^ b) * (m - 1) + 2 ^ (a + b) + (a + b) + (m - 1).choose 2 := by
  by_cases hm1 : m = 1
  · subst hm1; rw [Iso.subtreeCount_eq (dumbbellTreeOneIsoStar a b), subtreeCount_starGraph]
    simp [add_assoc]
  · have hm2 : 2 ≤ m := by omega
    rw [Iso.subtreeCount_eq (dumbbellTreeDoubleWedgeIso hm2 a b)]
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
    have hcont : subtreeCountContaining P v0 v1 = 1 := subtreeCountContaining_pathEnds hm2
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
    have hSa_at : subtreeCountAt Sa none = 2 ^ a := by rw [subtreeCountAt_starGraph_center]; simp
    have hSb_at : subtreeCountAt Sb none = 2 ^ b := by rw [subtreeCountAt_starGraph_center]; simp
    have hSa_tot : subtreeCount Sa = 2 ^ a + a := by rw [subtreeCount_starGraph]; simp
    have hSb_tot : subtreeCount Sb = 2 ^ b + b := by rw [subtreeCount_starGraph]; simp
    have hpow : (2 ^ a + 2 ^ b) * (m - 1) + 2 ^ (a + b) + 2 ^ a + 2 ^ b =
        m * 2 ^ a + m * 2 ^ b + 2 ^ a * 2 ^ b := by rw [pow_add 2 a b]; zify [hm]; ring
    rw [doubleWedge_def]
    rw [hfat, ← hcomm, hcont] at hW2; rw [← hcomm, hcont] at hv1
    rw [hP0, hPtot, hSa_at, hSa_tot] at hW1; rw [hSa_at, hSb_at, hSb_tot] at hW2
    rw [hP1] at hv1
    dsimp only [P, Sa, Sb, v0, v1] at hW1 hW2 hv1; simp only [one_mul] at hW2
    zify [hm2, show 1 ≤ 2 * m by omega] at hW1 hW2 hv1 hpow ⊢; nlinarith
private lemma subtreeCount_dumbbell_strict_convex {m a b : ℕ} (hm : 2 ≤ m) (hab : b + 2 ≤ a) :
    subtreeCount (dumbbellTree m (a - 1) (b + 1)) < subtreeCount (dumbbellTree m a b) := by
  rw [subtreeCount_dumbbell_eq (by omega) a b, subtreeCount_dumbbell_eq (by omega) (a - 1) (b + 1)]
  have hsum : a - 1 + (b + 1) = a + b := by omega
  have hpow_a : 2 ^ a = 2 * 2 ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega]; rw [pow_succ']
  have hpow_b : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
  have hlt : 2 ^ b < 2 ^ (a - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hm1 : 0 < m - 1 := by omega
  rw [hsum]; zify [hm1] at hpow_a hpow_b hlt ⊢; nlinarith
private def dumbbellSymmIso (m a b : ℕ) : dumbbellTree m a b ≃g dumbbellTree m b a where
  toEquiv :=
    { toFun := fun
        | Sum.inl i => Sum.inl (Fin.rev i)
        | Sum.inr (Sum.inl p) => Sum.inr (Sum.inr p)
        | Sum.inr (Sum.inr q) => Sum.inr (Sum.inl q)
      invFun := fun
        | Sum.inl i => Sum.inl (Fin.rev i)
        | Sum.inr (Sum.inl q) => Sum.inr (Sum.inr q)
        | Sum.inr (Sum.inr p) => Sum.inr (Sum.inl p)
      left_inv := fun | Sum.inl _ => by simp | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl
      right_inv := fun | Sum.inl _ => by simp | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl }
  map_rel_iff' {x y} := by
    rcases x with i | (p | q) <;> rcases y with j | (p' | q') <;>
      rw [dumbbellTree_adj_iff, dumbbellTree_adj_iff]
    · simp only [Equiv.coe_fn_mk, Fin.val_rev]; have := i.isLt; have := j.isLt; omega
    · simp only [Equiv.coe_fn_mk, Fin.val_rev]; have := i.isLt; omega
    · simp only [Equiv.coe_fn_mk, Fin.val_rev]; have := i.isLt; omega
    · simp only [Equiv.coe_fn_mk, Fin.val_rev]; have := j.isLt; omega
    · rfl
    · rfl
    · simp only [Equiv.coe_fn_mk, Fin.val_rev]; have := j.isLt; omega
    · rfl
    · rfl

/-- **Exact subtree count of the extremal bipartite minimizer**
`P_{2p-1}(\lfloor(n-2p+1)/2\rfloor, \lceil(n-2p+1)/2\rceil)` for `1 ≤ p` and `2 * p - 1 ≤ n`:
`F(P_{2p-1}(⌊(n-2p+1)/2⌋, ⌈(n-2p+1)/2⌉)) =
  (2p - 2)(2^{⌊(n-2p+1)/2⌋} + 2^{⌈(n-2p+1)/2⌉}) + \binom{2p - 2}{2} + 2^{n - 2p + 1} + n - 2p + 1`.
-/
theorem subtreeCount_bipartiteMinDumbbell {n p : ℕ} (hp : 1 ≤ p) (hnp : 2 * p - 1 ≤ n) :
    subtreeCount (dumbbellTree (2 * p - 1) ((n - 2 * p + 1) / 2) ((n - 2 * p + 2) / 2)) =
      (2 * p - 2) * (2 ^ ((n - 2 * p + 1) / 2) + 2 ^ ((n - 2 * p + 2) / 2)) +
        (2 * p - 2).choose 2 + 2 ^ (n - 2 * p + 1) + (n - 2 * p + 1) := by
  have _ := hnp; rw [subtreeCount_dumbbell_eq (by omega)]
  have hm1 : 2 * p - 1 - 1 = 2 * p - 2 := by omega
  have hsum : (n - 2 * p + 1) / 2 + (n - 2 * p + 2) / 2 = n - 2 * p + 1 := by omega
  rw [hm1, hsum]; ring

end BipartiteMinCount

/-! ### 2. Boundary Cases (`p = 1`, `q = p`, `q = p + 1`) and Even-Spine Dumbbell Reduction -/

section BipartiteHelpers
private lemma nonempty_iso_dumbbellOne_of_hasBipartitionSize_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} (hcard : Fintype.card V = n) (hn : 2 ≤ n)
    (hbip : HasBipartitionSize T 1 (n - 1)) :
    Nonempty (T ≃g dumbbellTree 1 ((n - 1) / 2) (n / 2)) := by
  classical
  obtain ⟨V₁, _, _, _, hV1, _, hbipW⟩ := hbip
  obtain ⟨r, hrV1⟩ := Finset.card_eq_one.mp hV1
  have hstar : T = starGraph r := by
    ext u v; simp only [starGraph_adj]
    refine ⟨fun huv ↦ ⟨huv.ne, ?_⟩, fun ⟨hne, hor⟩ ↦ ?_⟩
    · rcases hbipW.mem_of_adj huv with ⟨hu1, _⟩ | ⟨_, hv1⟩
      · left; exact Finset.mem_singleton.mp (hrV1 ▸ Finset.mem_coe.mp hu1)
      · right; exact Finset.mem_singleton.mp (hrV1 ▸ Finset.mem_coe.mp hv1)
    · have hadj_r : ∀ z : V, z ≠ r → T.Adj r z := fun z hzr ↦ by
        have hdeg : 1 ≤ T.degree z := hT.one_le_degree (by omega) z
        obtain ⟨w, hzw⟩ := Finset.card_pos.mp ((card_neighborFinset_eq_degree T z).symm ▸ hdeg)
        have hzw' : T.Adj z w := (mem_neighborFinset T z w).mp hzw
        rcases hbipW.mem_of_adj hzw' with ⟨hz1, _⟩ | ⟨_, hw1⟩
        · exact absurd (Finset.mem_singleton.mp (hrV1 ▸ Finset.mem_coe.mp hz1)) hzr
        · exact (Finset.mem_singleton.mp (hrV1 ▸ Finset.mem_coe.mp hw1)) ▸ hzw'.symm
      rcases hor with rfl | rfl
      · exact hadj_r v hne.symm
      · exact (hadj_r u hne).symm
  have hc_compl : Fintype.card {x : V // x ≠ r} =
      Fintype.card {y : Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2)) // y ≠ none} := by
    rw [Fintype.card_subtype_compl,
      show Fintype.card {x : V // x = r} = 1 from Fintype.card_unique,
      Fintype.card_subtype_compl,
      show Fintype.card {y : Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2)) // y = none} = 1 from
        Fintype.card_unique,
      Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  let ec := Fintype.equivOfCardEq hc_compl
  let f : V ≃ Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2)) :=
    { toFun := fun x ↦ if hx : x = r then none else (ec ⟨x, hx⟩).1
      invFun := fun y ↦ if hy : y = none then r else (ec.symm ⟨y, hy⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x = r
        · subst hx; simp
        · simp only [hx, ↓reduceDIte, (ec ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun y ↦ by
        by_cases hy : y = none
        · subst hy; simp
        · simp only [hy, ↓reduceDIte, (ec.symm ⟨y, hy⟩).2, Subtype.coe_eta,
            Equiv.apply_symm_apply] }
  have hf_r : ∀ x : V, f x = none ↔ x = r := fun x ↦ by
    dsimp [f]; split_ifs with hx
    · exact iff_of_true rfl hx
    · exact iff_of_false (ec ⟨x, hx⟩).2 hx
  let es : starGraph r ≃g starGraph (none : Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2))) :=
    { toEquiv := f
      map_rel_iff' := fun {a b} ↦ by simp only [starGraph_adj, f.injective.ne_iff, hf_r] }
  exact ⟨((hstar ▸ es : T ≃g starGraph none)).trans
    (dumbbellTreeOneIsoStar ((n - 1) / 2) (n / 2)).symm⟩
private def dumbbellZeroOneIsoPath {p : ℕ} (hp : 1 ≤ p) :
    dumbbellTree (2 * p - 1) 0 1 ≃g pathGraph (2 * p) where
  toEquiv :=
    { toFun := fun
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr (Sum.inl a) => Fin.elim0 a
        | Sum.inr (Sum.inr _) => ⟨2 * p - 1, by omega⟩
      invFun := fun j ↦
        if hj : j.val < 2 * p - 1 then Sum.inl ⟨j.val, hj⟩ else Sum.inr (Sum.inr ⟨0, by omega⟩)
      left_inv := fun
        | Sum.inl i => by simp [i.isLt]
        | Sum.inr (Sum.inl a) => Fin.elim0 a
        | Sum.inr (Sum.inr b) => by fin_cases b; simp
      right_inv := fun j ↦ by
        by_cases hj : j.val < 2 * p - 1
        · simp [hj]
        · simp only [hj, ↓reduceDIte]; apply Fin.ext; dsimp; omega }
  map_rel_iff' {a b} := by
    rcases a with i | (a | a) <;> rcases b with j | (b | b) <;>
      rw [dumbbellTree_adj_iff] <;> dsimp only
    · simp [pathGraph_adj]
    · exact Fin.elim0 b
    · simp [pathGraph_adj]; omega
    · exact Fin.elim0 a
    · exact Fin.elim0 a
    · exact Fin.elim0 a
    · simp [pathGraph_adj]; omega
    · exact Fin.elim0 b
    · simp
private def dumbbellOneOneIsoPath {p : ℕ} (hp : 1 ≤ p) :
    dumbbellTree (2 * p - 1) 1 1 ≃g pathGraph (2 * p + 1) where
  toEquiv :=
    { toFun := fun
        | Sum.inl i => ⟨i.val + 1, by omega⟩
        | Sum.inr (Sum.inl _) => ⟨0, by omega⟩
        | Sum.inr (Sum.inr _) => ⟨2 * p, by omega⟩
      invFun := fun j ↦
        if hj0 : j.val = 0 then Sum.inr (Sum.inl ⟨0, by omega⟩)
        else if hj : j.val < 2 * p then Sum.inl ⟨j.val - 1, by omega⟩
        else Sum.inr (Sum.inr ⟨0, by omega⟩)
      left_inv := fun
        | Sum.inl i => by
          have hi := i.isLt
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            show i.val + 1 < 2 * p by omega]
          congr 1
        | Sum.inr (Sum.inl a) => by fin_cases a; simp
        | Sum.inr (Sum.inr b) => by fin_cases b; simp [show 2 * p ≠ 0 by omega]
      right_inv := fun j ↦ by
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceDIte]; ext; exact hj0.symm
        · by_cases hj : j.val < 2 * p
          · simp only [hj0, hj, ↓reduceDIte]; ext; dsimp; omega
          · simp only [hj0, hj, ↓reduceDIte]; ext; dsimp; omega }
  map_rel_iff' {a b} := by
    rcases a with i | (a | a) <;> rcases b with j | (b | b) <;>
      rw [dumbbellTree_adj_iff] <;> dsimp only
    · simp [pathGraph_adj]
    · simp [pathGraph_adj]
    · have hi := i.isLt; simp [pathGraph_adj]; omega
    · simp [pathGraph_adj]
    · simp
    · simp [pathGraph_adj]; omega
    · have hj := j.isLt; simp [pathGraph_adj]; omega
    · simp [pathGraph_adj]; omega
    · simp
private lemma exists_bipartition_dumbbell_even {k : ℕ} (hk : 1 ≤ k) (a b : ℕ) :
    ∃ (W₁ W₂ : Finset (DumbbellVert (2 * k) a b)),
      Disjoint W₁ W₂ ∧ (W₁ : Set (DumbbellVert (2 * k) a b)) ∪ (W₂ : Set _) = Set.univ ∧
      W₁.card = k + b ∧ W₂.card = k + a ∧
      (dumbbellTree (2 * k) a b).IsBipartiteWith (W₁ : Set _) (W₂ : Set _) ∧
      Sum.inl ⟨2 * k - 1, by omega⟩ ∈ W₂ ∧ ∀ p : Fin a, Sum.inr (Sum.inl p) ∈ W₂ := by
  classical
  let W₁ : Finset (DumbbellVert (2 * k) a b) := Finset.univ.filter (fun
    | Sum.inl i => i.val % 2 = 0 | Sum.inr (Sum.inl _) => False | Sum.inr (Sum.inr _) => True)
  let W₂ : Finset (DumbbellVert (2 * k) a b) := Finset.univ.filter (fun
    | Sum.inl i => i.val % 2 = 1 | Sum.inr (Sum.inl _) => True | Sum.inr (Sum.inr _) => False)
  have hdisj : Disjoint W₁ W₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    simp only [W₁, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    rcases z with i | _ | _ <;> [dsimp at hz1 hz2; exact hz1; exact hz2]; omega
  have hcov : (W₁ : Set (DumbbellVert (2 * k) a b)) ∪ (W₂ : Set _) = Set.univ := by
    ext z; simp only [Set.mem_union, Finset.mem_coe, W₁, W₂, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_univ, iff_true]
    rcases z with i | _ | _ <;> [dsimp; right; left] <;> first | omega | trivial
  have hcard2 : W₂.card = k + a := by
    let e : Fin k ⊕ Fin a ↪ DumbbellVert (2 * k) a b :=
      ⟨fun | Sum.inl r => Sum.inl ⟨2 * r.val + 1, by have := r.isLt; omega⟩
           | Sum.inr p => Sum.inr (Sum.inl p),
       fun x y h ↦ by
        rcases x with r | p <;> rcases y with s | q
        · congr 1; ext; have := congrArg Fin.val (Sum.inl_injective h); dsimp at this; omega
        · exact (Sum.inl_ne_inr h).elim
        · exact (Sum.inr_ne_inl h).elim
        · exact congrArg Sum.inr (Sum.inl_injective (Sum.inr_injective h))⟩
    have hEq : W₂ = Finset.univ.map e := by
      ext z; simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      rcases z with i | (p | q)
      · refine ⟨fun hi ↦ ⟨Sum.inl ⟨i.val / 2, by have := i.isLt; omega⟩,
          congrArg Sum.inl (Fin.ext (by dsimp; omega))⟩, fun ⟨x, hx⟩ ↦ ?_⟩
        rcases x with r | _
        · have := congrArg Fin.val (Sum.inl_injective hx); dsimp at this; omega
        · exact (Sum.inr_ne_inl hx).elim
      · exact ⟨fun _ ↦ ⟨Sum.inr p, rfl⟩, fun _ ↦ trivial⟩
      · exact ⟨False.elim, fun ⟨x, hx⟩ ↦ by cases x with
          | inl _ => exact Sum.inl_ne_inr hx
          | inr _ => exact Sum.inl_ne_inr (Sum.inr_injective hx)⟩
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  have hcard1 : W₁.card = k + b := by
    have hunion : W₁ ∪ W₂ = Finset.univ := by
      ext z; have hz : z ∈ (W₁ : Set _) ∪ (W₂ : Set _) := hcov ▸ Set.mem_univ z
      simpa [Finset.mem_union] using hz
    have hsum := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, card_dumbbellVert, hcard2] at hsum
    omega
  refine ⟨W₁, W₂, hdisj, hcov, hcard1, hcard2, ⟨Finset.disjoint_coe.mpr hdisj, fun u v hadj ↦ ?_⟩,
    by simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega, fun p ↦ by simp [W₂]⟩
  rcases u with i | (p | q) <;> rcases v with j | (p' | q') <;>
    rw [dumbbellTree_adj_iff] at hadj <;> dsimp only at hadj
  · rcases (by omega : i.val % 2 = 0 ∧ j.val % 2 = 1 ∨ i.val % 2 = 1 ∧ j.val % 2 = 0) with
      ⟨hi, hj⟩ | ⟨hi, hj⟩
    · left; exact ⟨by simp [W₁, hi], by simp [W₂, hj]⟩
    · right; exact ⟨by simp [W₂, hi], by simp [W₁, hj]⟩
  · left; exact ⟨by simp [W₁, hadj], by simp [W₂]⟩
  · have : i.val % 2 = 1 := by omega
    right; exact ⟨by simp [W₂, this], by simp [W₁]⟩
  · right; exact ⟨by simp [W₂], by simp [W₁, hadj]⟩
  · have : j.val % 2 = 1 := by omega
    left; exact ⟨by simp [W₁], by simp [W₂, this]⟩
private lemma two_mul_le_two_pow {m : ℕ} (hm : 1 ≤ m) : 2 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ']; have h2 : 2 ≤ 2 ^ k := le_trans (by omega) ih; omega
private lemma exists_tree_lt_of_even_dumbbell {k a b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b)
    (hab2 : b + 2 ≤ a) :
    ∃ (W : Type) (_ : Fintype W) (T' : SimpleGraph W),
      T'.IsTree ∧ Fintype.card W = 2 * k + a + b ∧ HasBipartitionSize T' (k + b) (k + a) ∧
      subtreeCount T' < subtreeCount (dumbbellTree (2 * k) a b) := by
  have hbip3 : HasBipartitionSize (dumbbellTree (2 * (k + b) - 1) 1 (a - b)) (k + b) (k + a) := by
    have h := hasBipartitionSize_dumbbellTree_odd (p := k + b) (by omega) 1 (a - b)
    rwa [show k + b - 1 + 1 + (a - b) = k + a by omega] at h
  refine ⟨DumbbellVert (2 * (k + b) - 1) 1 (a - b), inferInstance,
    dumbbellTree (2 * (k + b) - 1) 1 (a - b),
    isTree_dumbbellTree (by omega) _ _, by rw [card_dumbbellVert]; omega, hbip3, ?_⟩
  rw [subtreeCount_dumbbell_eq (by omega) 1 (a - b), subtreeCount_dumbbell_eq (by omega) a b]
  set m := 2 * k - 1; set d := 2 * b - 1
  have hm1 : 1 ≤ m := by omega
  have hd1 : 1 ≤ d := by omega
  have hsub_eq : 2 * (k + b) - 1 - 1 = m + d := by omega
  have h_ev : ∀ x : ℕ, 2 * x.choose 2 = x * (x - 1) := fun x ↦ by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self x))
  have hchoose : (m + d).choose 2 = m.choose 2 + m * d + d.choose 2 := by
    have h2 : 2 * (m + d).choose 2 = 2 * (m.choose 2 + m * d + d.choose 2) := by
      rw [h_ev, mul_add, mul_add, h_ev, h_ev]; zify [show 1 ≤ m + d by omega, hm1, hd1]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2
  have hb_pow : 2 * b ≤ 2 ^ b := two_mul_le_two_pow hb
  have ha_sub : 2 ^ (a - b) + 1 ≤ 2 ^ a := by
    have : 2 ^ (a - b) < 2 ^ a := Nat.pow_lt_pow_right (by omega) (by omega); omega
  have hm_term : m * (2 ^ 1 + 2 ^ (a - b)) + m * d ≤ (2 ^ a + 2 ^ b) * m := by
    have h1 : 2 ^ 1 + d = 2 * b + 1 := by simp only [pow_one]; omega
    calc m * (2 ^ 1 + 2 ^ (a - b)) + m * d = m * ((2 ^ 1 + d) + 2 ^ (a - b)) := by ring
      _ = m * (2 * b + (2 ^ (a - b) + 1)) := by rw [h1]; ring
      _ ≤ m * (2 ^ b + 2 ^ a) := Nat.mul_le_mul_left m (by omega)
      _ = (2 ^ a + 2 ^ b) * m := by ring
  have hd_lin : d * (2 ^ 1) + d.choose 2 ≤ 2 ^ (a + b - 2) := by
    have hc_le : d.choose 2 ≤ d * (d - 1) := by
      rw [Nat.choose_two_right]; exact Nat.div_le_self _ 2
    have hsq : d * (2 ^ 1) + d * (d - 1) ≤ (2 * b) * (2 * b) := by
      have heq : d * (2 ^ 1) + d * (d - 1) = d * (d + 1) := by
        simp only [pow_one]; cases d with | zero => simp | succ d' => simp; ring
      exact heq ▸ Nat.mul_le_mul (by omega) (by omega)
    calc d * (2 ^ 1) + d.choose 2 ≤ 2 ^ b * 2 ^ b :=
          le_trans (by omega) (Nat.mul_le_mul hb_pow hb_pow)
      _ = 2 ^ (2 * b) := by rw [← pow_add, show b + b = 2 * b by omega]
      _ ≤ 2 ^ (a + b - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hd_exp : d * 2 ^ (a - b) + 2 ^ (1 + (a - b)) ≤ 3 * 2 ^ (a + b - 2) := by
    have h1 : d * 2 ^ (a - b) + 2 ^ (1 + (a - b)) = (2 * b + 1) * 2 ^ (a - b) := by
      rw [pow_add, pow_one]; have : d + 2 = 2 * b + 1 := by omega
      calc d * 2 ^ (a - b) + 2 * 2 ^ (a - b) = (d + 2) * 2 ^ (a - b) := by ring
        _ = (2 * b + 1) * 2 ^ (a - b) := by rw [this]
    rw [h1]
    by_cases hb1' : b = 1
    · subst hb1'; simp only [Nat.reduceMul, Nat.reduceAdd]; rw [show a + 1 - 2 = a - 1 by omega]
    · have h2b1 : 2 * b + 1 ≤ 3 * 2 ^ (b - 1) := by
        have hbp : 2 ^ b = 2 * 2 ^ (b - 1) := by
          conv_lhs => rw [show b = (b - 1) + 1 by omega]; rw [pow_succ']
        have h1_le : 1 ≤ 2 ^ (b - 1) := Nat.one_le_pow _ 2 (by omega)
        omega
      calc (2 * b + 1) * 2 ^ (a - b) ≤ (3 * 2 ^ (b - 1)) * 2 ^ (a - b) :=
            Nat.mul_le_mul_right _ h2b1
        _ = 3 * 2 ^ (a - 1) := by
            rw [mul_assoc, ← pow_add, show b - 1 + (a - b) = a - 1 by omega]
        _ ≤ 3 * 2 ^ (a + b - 2) :=
            Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega) (by omega))
  have hpow_ab : 2 ^ (a + b) = 4 * 2 ^ (a + b - 2) := by
    rw [show a + b = (a + b - 2) + 2 by omega, pow_add]; norm_num; ring
  have hexp_split : (2 ^ 1 + 2 ^ (a - b)) * (m + d) =
      m * (2 ^ 1 + 2 ^ (a - b)) + d * 2 ^ 1 + d * 2 ^ (a - b) := by ring
  rw [hsub_eq, hchoose, hexp_split, hpow_ab]; omega

end BipartiteHelpers

/-! ### 3. Claim 3 and Theorem 1.3(iii): Bipartition Minimization and Uniqueness -/

section BipartiteMin
private lemma walk_getVert_bipartite_parity {V : Type*} {G : SimpleGraph V}
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hcov : (V₁ : Set V) ∪ (V₂ : Set V) = Set.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) {x y : V} (p : G.Walk x y) :
    ∀ j ≤ p.length, p.getVert j ∈ V₁ ↔ if j % 2 = 0 then x ∈ V₁ else x ∈ V₂ := by
  have hnot1 : ∀ z : V, z ∉ V₁ ↔ z ∈ V₂ := fun z ↦ by
    refine ⟨fun h1 ↦ ?_, fun h2 h1 ↦ Finset.disjoint_left.mp hdisj h1 h2⟩
    rcases (hcov ▸ Set.mem_univ z : z ∈ (V₁ : Set V) ∪ (V₂ : Set V)) with hz1 | hz2
    · exact absurd (Finset.mem_coe.mp hz1) h1
    · exact Finset.mem_coe.mp hz2
  have hadj_iff : ∀ {u v : V}, G.Adj u v → (v ∈ V₁ ↔ u ∉ V₁) := fun {u v} huv ↦ by
    rcases hbip.mem_of_adj huv with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
    · exact iff_of_false (Finset.disjoint_right.mp hdisj hv2) (fun h ↦ h (Finset.mem_coe.mp hu1))
    · exact iff_of_true (Finset.mem_coe.mp hv1) (Finset.disjoint_right.mp hdisj hu2)
  intro j; induction j with
  | zero => intro _; simp [Walk.getVert_zero]
  | succ j ih =>
    intro hj; rw [hadj_iff (p.adj_getVert_succ (by omega)), ih (by omega)]
    by_cases hmod : j % 2 = 0
    · have hmod' : ¬ (j + 1) % 2 = 0 := by omega
      simp only [hmod, hmod', ↓reduceIte, hnot1]
    · have hmod' : (j + 1) % 2 = 0 := by omega
      simp only [hmod, hmod', ↓reduceIte]; by_cases hx1 : x ∈ V₁ <;> simp [hx1, ← hnot1]
private lemma isLeaf_start_longest_path {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) (hlen : 1 ≤ p.length)
    (hmax : ∀ u v : V, T.dist u v ≤ p.length) : T.IsLeaf x := by
  classical
  refine ⟨p.getVert 1, by simpa using p.adj_getVert_succ hlen, fun w hxw ↦ ?_⟩
  by_cases hw : w ∈ p.support
  · have hp1 : (Walk.cons hxw Walk.nil : T.Walk x w).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hxw.ne])
    have heq : Walk.cons hxw Walk.nil = p.takeUntil w hw := congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path x w).elim ⟨_, hp1⟩ ⟨_, hp.takeUntil hw⟩)
    have h1 : p.getVert 1 = ((p.takeUntil w hw).append (p.dropUntil w hw)).getVert 1 := by
      rw [p.take_spec hw]
    rw [h1, ← heq]; simp
  · have hlen_le := hT.dist_eq_length_of_isPath (Walk.IsPath.cons (h := hxw.symm) hp hw) ▸ hmax w y
    rw [Walk.length_cons] at hlen_le; omega
private lemma isLeaf_end_longest_path {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) (hlen : 1 ≤ p.length)
    (hmax : ∀ u v : V, T.dist u v ≤ p.length) : T.IsLeaf y :=
  isLeaf_start_longest_path hT hp.reverse (by simpa using hlen) (fun u v ↦ by simpa using hmax u v)
private lemma three_le_length_and_le_two_mul_p {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {n p q : ℕ} (hcard : Fintype.card V = n) (hbip : HasBipartitionSize T p q)
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hnpq : p + q = n) {x y : V} {w : T.Walk x y}
    (hw : w.IsPath) (hmax : ∀ u v : V, T.dist u v ≤ w.length) :
    3 ≤ w.length ∧ w.length ≤ 2 * p := by
  classical
  refine ⟨?_, ?_⟩
  · by_contra hlt
    rcases (by omega : w.length = 0 ∨ w.length = 1 ∨ w.length = 2) with hr0 | hr1 | hr2
    · have hsub : Subsingleton V := ⟨fun u v ↦ by
        have hd := hmax u v; rw [hr0, Nat.le_zero, (hT.connected u v).dist_eq_zero_iff] at hd
        exact hd⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub; omega
    · have hx := isLeaf_start_longest_path hT hw (by omega) hmax
      have hxy_adj : T.Adj x y := by
        have h := w.adj_getVert_succ (i := 0) (by omega)
        rwa [Walk.getVert_zero, show 0 + 1 = w.length by omega, Walk.getVert_length] at h
      have hsub : (Finset.univ : Finset V) ⊆ {x, y} := fun z _ ↦ by
        have hd := hmax x z; rw [hr1] at hd; simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases (by omega : T.dist x z = 0 ∨ T.dist x z = 1) with hd0 | hd1
        · exact Or.inl ((hT.connected x z).dist_eq_zero_iff.mp hd0).symm
        · exact Or.inr (hx.eq_of_adj (dist_eq_one_iff_adj.mp hd1) hxy_adj)
      have := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le x {y}); simp at this; omega
    · have hx := isLeaf_start_longest_path hT hw (by omega) hmax
      let c := w.getVert 1
      have hxc : T.Adj x c := by simpa [c] using w.adj_getVert_succ (i := 0) (by omega)
      have hcy : T.Adj c y := by
        have h := w.adj_getVert_succ (i := 1) (by omega)
        rwa [show 1 + 1 = w.length by omega, Walk.getVert_length] at h
      have hadj_c : ∀ z : V, z ≠ c → T.Adj c z := fun z hzc ↦ by
        by_cases hzx : z = x
        · exact hzx ▸ hxc.symm
        · by_cases hzy : z = y
          · exact hzy ▸ hcy
          · let r := (hT.connected c z).some.toPath
            have hx_not : x ∉ r.1.support := fun hxr ↦ by
              have hp1 : (Walk.cons hxc.symm Walk.nil : T.Walk c x).IsPath :=
                Walk.IsPath.cons Walk.IsPath.nil (by simp [hxc.ne.symm])
              have heq : Walk.cons hxc.symm Walk.nil = r.1.takeUntil x hxr := congrArg Subtype.val
                ((hT.isAcyclic.subsingleton_path c x).elim ⟨_, hp1⟩ ⟨_, r.2.takeUntil hxr⟩)
              have hr1' : r.1.getVert 1 = x := by
                have h1 : r.1.getVert 1 =
                    ((r.1.takeUntil x hxr).append (r.1.dropUntil x hxr)).getVert 1 := by
                  rw [r.1.take_spec hxr]
                rw [h1, ← heq]; simp
              have hrlen : 2 ≤ r.1.length := by
                by_contra hr1_le
                rcases (by omega : r.1.length = 0 ∨ r.1.length = 1) with hr0 | hr1''
                · exact hzc ((hT.connected c z).dist_eq_zero_iff.mp
                    (by rw [hT.dist_eq_length_of_isPath r.2, hr0])).symm
                · exact hzx (by rw [← r.1.getVert_length, hr1'', hr1'])
              have hr2c : r.1.getVert 2 = c := hx.eq_of_adj
                (by simpa [hr1'] using r.1.adj_getVert_succ (i := 1) (by omega)) hxc
              have := r.2.getVert_injOn (by dsimp; omega) (by dsimp; omega)
                (hr2c.trans r.1.getVert_zero.symm); omega
            have hwalk_xz : (Walk.cons hxc r.1 : T.Walk x z).IsPath :=
              Walk.IsPath.cons r.2 hx_not
            have hlen_le := hT.dist_eq_length_of_isPath hwalk_xz ▸ hmax x z
            rw [Walk.length_cons, hr2] at hlen_le
            have hr1' : r.1.length = 1 := by
              by_contra hr0
              exact hzc ((hT.connected c z).dist_eq_zero_iff.mp
                (by rw [hT.dist_eq_length_of_isPath r.2]; omega)).symm
            have hadj := r.1.adj_getVert_succ (i := 0) (by omega)
            rwa [Walk.getVert_zero, show 0 + 1 = r.1.length by omega, Walk.getVert_length] at hadj
      let V₁ : Finset V := {c}; let V₂ : Finset V := Finset.univ.erase c
      have hbip_star : HasBipartitionSize T 1 (n - 1) := by
        refine ⟨V₁, V₂, Finset.disjoint_singleton_left.mpr (Finset.notMem_erase c _), ?_,
          Finset.card_singleton c, by rw [Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, hcard], Finset.disjoint_coe.mpr
            (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase c _)), fun u v huv ↦ ?_⟩
        · ext z; simp only [V₁, V₂, Finset.coe_singleton, Finset.coe_erase, Set.mem_union,
            Set.mem_singleton_iff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_univ, true_and,
            Set.mem_univ, iff_true]; exact em (z = c)
        · by_cases huc : u = c
          · subst huc; left; exact ⟨by simp [V₁], by simp [V₂, huv.ne.symm]⟩
          · by_cases hvc : v = c
            · subst hvc; right; exact ⟨by simp [V₂, huc], by simp [V₁]⟩
            · have hp1 : (Walk.cons huv Walk.nil : T.Walk u v).IsPath :=
                Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne])
              have hp2' : (Walk.cons (hadj_c u huc).symm
                  (Walk.cons (hadj_c v hvc) Walk.nil) : T.Walk u v).IsPath :=
                Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [(hadj_c v hvc).ne]))
                  (by simp [huc, huv.ne])
              have := congrArg Walk.length (congrArg Subtype.val
                ((hT.isAcyclic.subsingleton_path u v).elim ⟨_, hp1⟩ ⟨_, hp2'⟩))
              simp at this
      have huniq := Preconnected.hasBipartitionSize_unique hT.connected.preconnected
        (by omega : 1 ≤ n - 1) hpq hbip_star hbip
      omega
  · by_contra hgt
    obtain ⟨V₁, V₂, hdisj, hcov, hV1, _, hbipW⟩ := hbip
    have hpar := walk_getVert_bipartite_parity hdisj hcov hbipW w
    have hcard_le : ∀ shift : ℕ, shift ≤ 1 →
        (∀ k : Fin (p + 1), w.getVert (2 * k.val + shift) ∈ V₁) → False := fun shift hsh hmem ↦ by
      let e : Fin (p + 1) ↪ V₁ := ⟨fun k ↦ ⟨w.getVert (2 * k.val + shift), hmem k⟩,
        fun a b h ↦ Fin.ext (by
          have := hw.getVert_injOn (by dsimp; have := a.isLt; omega)
            (by dsimp; have := b.isLt; omega) (congrArg Subtype.val h); omega)⟩
      have hle : (Finset.univ.map e).card ≤ V₁.card :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_coe V₁)
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hV1] at hle; omega
    rcases (hcov ▸ Set.mem_univ x : x ∈ (V₁ : Set V) ∪ (V₂ : Set V)) with hx1 | hx2
    · exact hcard_le 0 (by omega) fun k ↦
        (hpar (2 * k.val) (by have := k.isLt; omega)).mpr (by simp [Finset.mem_coe.mp hx1])
    · exact hcard_le 1 le_rfl fun k ↦
        (hpar (2 * k.val + 1) (by have := k.isLt; omega)).mpr (by simp [Finset.mem_coe.mp hx2])
private lemma getVert_mem_branchSet_prev {V : Type*} {T : SimpleGraph V}
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) {i m : ℕ} (hi : i ≤ p.length) (hm : m < i) :
    p.getVert m ∈ branchSet T (p.getVert i) (p.getVert (i - 1)) := by
  have huprev : T.Adj (p.getVert i) (p.getVert (i - 1)) := by
    have h := (p.adj_getVert_succ (i := i - 1) (by omega)).symm
    rwa [show i - 1 + 1 = i by omega] at h
  obtain ⟨d, hd⟩ : ∃ d, m + d = i - 1 := ⟨i - 1 - m, by omega⟩
  induction d generalizing m with
  | zero => rw [show m = i - 1 by omega]; exact mem_branchSet_self huprev
  | succ d ih =>
    exact mem_branchSet_of_adj (ih (by omega) (by omega))
      (p.adj_getVert_succ (i := m) (by omega)).symm fun h ↦ by
        have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) h; omega
private lemma getVert_mem_branchSet_next {V : Type*} {T : SimpleGraph V}
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) {i m : ℕ} (hi : i < m) (hm : m ≤ p.length) :
    p.getVert m ∈ branchSet T (p.getVert i) (p.getVert (i + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, i + 1 + d = m := ⟨m - (i + 1), by omega⟩
  induction d generalizing m with
  | zero => rw [show m = i + 1 by omega]; exact mem_branchSet_self (p.adj_getVert_succ (by omega))
  | succ d ih =>
    have hadj : T.Adj (p.getVert (m - 1)) (p.getVert m) := by
      have h := p.adj_getVert_succ (i := m - 1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at h
    exact mem_branchSet_of_adj (ih (by omega) (by omega) (by omega)) hadj fun h ↦ by
      have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) h; omega
private lemma reroute_interior_branch_bipartite_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {p q : ℕ} (hbip : HasBipartitionSize T p q)
    {x y : V} {w : T.Walk x y} (hw : w.IsPath) (hlen : 3 ≤ w.length)
    (hx : T.IsLeaf x) (hy : T.IsLeaf y)
    (hex : ∃ i, 2 ≤ i ∧ i ≤ w.length - 2 ∧ 3 ≤ T.degree (w.getVert i)) :
    ∃ T' : SimpleGraph V, T'.IsTree ∧ HasBipartitionSize T' p q ∧
      subtreeCount T' < subtreeCount T := by
  classical
  obtain ⟨V₁, V₂, hdisj, hcov, hV1, hV2, hbipW⟩ := hbip
  have hpar := walk_getVert_bipartite_parity hdisj hcov hbipW w
  set i := Nat.find hex
  obtain ⟨hi2, hir, hdeg_i⟩ :
      2 ≤ i ∧ i ≤ w.length - 2 ∧ 3 ≤ T.degree (w.getVert i) := Nat.find_spec hex
  clear_value i
  let u := w.getVert i; let u_prev := w.getVert (i - 1); let u_next := w.getVert (i + 1)
  have huprev : T.Adj u u_prev := by
    have h := (w.adj_getVert_succ (i := i - 1) (by omega)).symm
    rwa [show i - 1 + 1 = i by omega] at h
  have hunext : T.Adj u u_next := w.adj_getVert_succ (i := i) (by omega)
  have hprev_ne_next : u_prev ≠ u_next := fun h ↦ by
    have := hw.getVert_injOn (by dsimp; omega) (by dsimp; omega) h; omega
  let S : Finset V := ((T.neighborFinset u).erase u_prev).erase u_next
  have hS_card : S.card = T.degree u - 2 := by
    have h1 : u_prev ∈ T.neighborFinset u := (mem_neighborFinset T u u_prev).mpr huprev
    have h2 : u_next ∈ (T.neighborFinset u).erase u_prev :=
      Finset.mem_erase.mpr ⟨hprev_ne_next.symm, (mem_neighborFinset T u u_next).mpr hunext⟩
    simp only [S, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
      card_neighborFinset_eq_degree]; omega
  have hS_ne : S.Nonempty := by dsimp [u] at hS_card; exact Finset.card_pos.mp (by omega)
  have hS_adj : ∀ z ∈ S, T.Adj u z := fun z hz ↦
    (mem_neighborFinset T u z).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
  have hS_ne_prev : ∀ z ∈ S, z ≠ u_prev := fun z hz ↦
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
  have hS_ne_next : ∀ z ∈ S, z ≠ u_next := fun z hz ↦ (Finset.mem_erase.mp hz).1
  have hw_core : ∀ z ∈ w.support, z ∈ rerouteCore T u S := fun z hz ↦ by
    obtain ⟨m, hmz, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz; subst hmz
    rcases Nat.lt_trichotomy m i with hlt | rfl | hgt
    · intro hB; obtain ⟨z', hzS, hzz⟩ := Set.mem_iUnion₂.mp hB
      exact Set.disjoint_left.mp (IsTree.disjoint_branchSet hT (hS_adj z' hzS) huprev
        (hS_ne_prev z' hzS)) hzz (getVert_mem_branchSet_prev hw (by omega) hlt)
    · exact mem_rerouteCore_self T u S
    · intro hB; obtain ⟨z', hzS, hzz⟩ := Set.mem_iUnion₂.mp hB
      exact Set.disjoint_left.mp (IsTree.disjoint_branchSet hT (hS_adj z' hzS) hunext
        (hS_ne_next z' hzS)) hzz (getVert_mem_branchSet_next hw hgt hm_le)
  let T₀ := T.induce (rerouteCore T u S)
  have hT₀ : T₀.IsTree := isTree_induce_rerouteCore hT u S
  have hind_props : ∀ {u' v' : V} (p' : T.Walk u' v')
      (hp'_core : ∀ z ∈ p'.support, z ∈ rerouteCore T u S),
      (p'.induce (rerouteCore T u S) hp'_core).length = p'.length ∧
      (∀ j, ((p'.induce (rerouteCore T u S) hp'_core).getVert j).1 = p'.getVert j) ∧
      (p'.induce (rerouteCore T u S) hp'_core).support.map Subtype.val = p'.support := by
    intro u' v' p'
    induction p' with
    | nil => intro _; exact ⟨rfl, fun _ ↦ rfl, rfl⟩
    | cons _ _ ih =>
      intro hp'_core
      obtain ⟨hl, hg, hs⟩ := ih fun z hz ↦ hp'_core z (List.mem_cons_of_mem _ hz)
      exact ⟨congrArg Nat.succ hl, fun | 0 => rfl | j + 1 => hg j, congrArg (List.cons _) hs⟩
  let w₀ := w.induce (rerouteCore T u S) hw_core
  obtain ⟨hw₀_len, hget₀, hw₀_supp⟩ := hind_props w hw_core
  have hw₀ : w₀.IsPath := by
    rw [Walk.isPath_def]; exact List.Nodup.of_map Subtype.val (hw₀_supp ▸ hw.support_nodup)
  have hxy_ne : x ≠ y := fun h ↦ by
    have h0 : w.getVert 0 = w.getVert w.length := by
      rw [Walk.getVert_zero, Walk.getVert_length]; exact h
    have := hw.getVert_injOn (by simp) (by simp) h0; omega
  have hcard₀ : 2 ≤ Fintype.card (rerouteCore T u S) := Fintype.one_lt_card_iff.mpr
    ⟨⟨x, hw_core x w.start_mem_support⟩, ⟨y, hw_core y w.end_mem_support⟩,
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
  obtain ⟨t, _, htr, hmono, _, hanti⟩ := IsTree.exists_unimodal_index_of_isPath
    hT₀ hw₀ (by rw [hw₀_len]; omega) (hleaf₀ x _ hx) (hleaf₀ y _ hy)
  rw [hw₀_len] at htr hanti
  have hstep : ∀ (j : ℕ) (hj : j ≤ w.length) (hji : j ≠ i) (hmod : j % 2 = i % 2),
      subtreeCountAt T₀ (w₀.getVert j) < subtreeCountAt T₀ (w₀.getVert i) →
      ∃ T' : SimpleGraph V, T'.IsTree ∧ HasBipartitionSize T' p q ∧
        subtreeCount T' < subtreeCount T := by
    intro j hj hji hmod hlt_at
    let v := w.getVert j
    have huv : u ≠ v := fun h ↦ hji (hw.getVert_injOn (by dsimp; omega) (by dsimp; omega) h.symm)
    have hv_mem : v ∈ rerouteCore T u S := hw_core v (w.getVert_mem_support _)
    have hv_not : ∀ z ∈ S, v ∉ branchSet T u z := fun z hz hB ↦
      hv_mem (Set.mem_iUnion₂.mpr ⟨z, hz, hB⟩)
    have hlt_at' : subtreeCountAt T₀ ⟨v, hv_mem⟩ <
        subtreeCountAt T₀ ⟨u, mem_rerouteCore_self T u S⟩ := by
      rwa [show w₀.getVert j = ⟨v, hv_mem⟩ from Subtype.ext (hget₀ j),
        show w₀.getVert i = ⟨u, mem_rerouteCore_self T u S⟩ from Subtype.ext (hget₀ i)] at hlt_at
    refine ⟨rerouteEdges T u v S, isTree_rerouteEdges hT huv hS_adj hv_not, ?_,
      rerouteEdges_subtreeCount_lt hT huv hS_ne hS_adj hv_not hlt_at'⟩
    have hv_iff_u : v ∈ V₁ ↔ u ∈ V₁ := by
      rw [hpar j hj, hpar i (by omega)]
      by_cases hmod_i : i % 2 = 0
      · have hmod_j : j % 2 = 0 := by omega
        simp [hmod_i, hmod_j]
      · have hmod_j : ¬ j % 2 = 0 := by omega
        simp [hmod_i, hmod_j]
    rcases (hcov ▸ Set.mem_univ u : u ∈ (V₁ : Set V) ∪ (V₂ : Set V)) with hu1 | hu2
    · exact hasBipartitionSize_rerouteEdges hdisj hcov hV1 hV2 hbipW
        (Finset.mem_coe.mp hu1) (hv_iff_u.mpr (Finset.mem_coe.mp hu1))
    · have hu2' : u ∈ V₂ := Finset.mem_coe.mp hu2
      have hv2' : v ∈ V₂ := by
        rcases (hcov ▸ Set.mem_univ v : v ∈ (V₁ : Set V) ∪ (V₂ : Set V)) with hv1 | hv2
        · exact absurd (hv_iff_u.mp (Finset.mem_coe.mp hv1)) (Finset.disjoint_right.mp hdisj hu2')
        · exact Finset.mem_coe.mp hv2
      exact hasBipartitionSize_comm.mp (hasBipartitionSize_rerouteEdges hdisj.symm
        (Set.union_comm _ _ ▸ hcov) hV2 hV1 hbipW.symm hu2' hv2')
  by_cases hti : t < i
  · have hdesc : ∀ d, i + d ≤ w.length →
        subtreeCountAt T₀ (w₀.getVert (i + d)) ≤ subtreeCountAt T₀ (w₀.getVert i) := fun d ↦ by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd; have h1 := hanti (i + d) (by omega) (by omega); have h2 := ih (by omega)
        rw [show i + (d + 1) = i + d + 1 by omega]; linarith
    have hlt_r1 : subtreeCountAt T₀ (w₀.getVert (w.length - 1)) <
        subtreeCountAt T₀ (w₀.getVert i) := by
      have h1 := hanti (w.length - 2) (by omega) (by omega)
      have h2 := hdesc (w.length - 2 - i) (by omega)
      rw [show i + (w.length - 2 - i) = w.length - 2 by omega] at h2
      rw [show w.length - 2 + 1 = w.length - 1 by omega] at h1; linarith
    have hlt_r : subtreeCountAt T₀ (w₀.getVert w.length) < subtreeCountAt T₀ (w₀.getVert i) := by
      have h1 := hanti (w.length - 1) (by omega) (by omega)
      rw [show w.length - 1 + 1 = w.length by omega] at h1; linarith
    by_cases hmod : w.length % 2 = i % 2
    · exact hstep w.length le_rfl (by omega) hmod hlt_r
    · have hpar_r1 : (w.length - 1) % 2 = i % 2 := by
        rcases Nat.mod_two_eq_zero_or_one w.length with hw0 | hw1 <;>
          rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1 <;> omega
      exact hstep (w.length - 1) (by omega) (by omega) hpar_r1 hlt_r1
  · have hasc : ∀ a b, a ≤ b → b ≤ t →
        subtreeCountAt T₀ (w₀.getVert a) ≤ subtreeCountAt T₀ (w₀.getVert b) := fun a b hab hbt ↦ by
      obtain ⟨d, rfl⟩ : ∃ d, a + d = b := ⟨b - a, by omega⟩
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := hmono (a + d) (by omega); have h2 := ih (by omega) (by omega)
        rw [show a + (d + 1) = a + d + 1 by omega]; linarith
    have hlt_1 : subtreeCountAt T₀ (w₀.getVert 1) < subtreeCountAt T₀ (w₀.getVert i) := by
      have h1 := hmono (i - 1) (by omega); have h2 := hasc 1 (i - 1) (by omega) (by omega)
      have hi1 : i - 1 + 1 = i := by omega
      rw [hi1] at h1; linarith
    have hlt_0 : subtreeCountAt T₀ (w₀.getVert 0) < subtreeCountAt T₀ (w₀.getVert i) := by
      have h01 := hmono 0 (by omega); linarith
    by_cases hmod : 0 = i % 2
    · exact hstep 0 (Nat.zero_le _) (by omega) (by simpa using hmod) hlt_0
    · have hpar_1 : 1 % 2 = i % 2 := by
        rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1 <;> omega
      exact hstep 1 (by omega) (by omega) hpar_1 hlt_1
private lemma exists_path_between_getVert {V : Type*} {G : SimpleGraph V} {x y : V}
    {p : G.Walk x y} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j),
      q.IsPath ∧ q.length = ((i : ℤ) - j).natAbs ∧ q.support ⊆ p.support := by
  have hle : ∀ {u v : V} (w : G.Walk u v) (hw : w.IsPath) {a b : ℕ} (hab : a ≤ b)
      (hb : b ≤ w.length), ∃ q : G.Walk (w.getVert a) (w.getVert b),
        q.IsPath ∧ q.length = b - a ∧ q.support ⊆ w.support := by
    intro u v w
    induction w with
    | nil =>
      intro _ a b hab hb; simp at hb
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      exact ⟨.nil, .nil, rfl, List.Subset.refl _⟩
    | @cons u' v' w' h p' ih =>
      intro hw a b hab hb
      cases a with
      | zero =>
        cases b with
        | zero => exact ⟨.nil, .nil, rfl, fun z hz ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; simp⟩
        | succ b' =>
          have hb' : b' ≤ p'.length := by simp at hb; omega
          obtain ⟨q, hq, hq_len, hq_sub⟩ := ih (Walk.IsPath.of_cons hw) (Nat.zero_le _) hb'
          let q' : G.Walk v' (p'.getVert b') := q.copy (Walk.getVert_zero p') rfl
          have hq'_supp : q'.support = q.support := Walk.support_copy q (Walk.getVert_zero p') rfl
          have hq'_len : q'.length = q.length := Walk.length_copy q (Walk.getVert_zero p') rfl
          refine ⟨.cons h q',
            Walk.IsPath.cons (by rw [Walk.isPath_def, hq'_supp]; exact hq.support_nodup)
              (fun hu ↦ (List.nodup_cons.mp hw.support_nodup).1 (hq_sub (hq'_supp ▸ hu))),
            by change (Walk.cons h q').length = b' + 1 - 0
               rw [Walk.length_cons, hq'_len, hq_len]; omega,
            fun z hz ↦ ?_⟩
          change z ∈ u' :: q'.support at hz
          rw [hq'_supp, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hq_sub hz')
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          have hb' : b' ≤ p'.length := by simp at hb; omega
          obtain ⟨q, hq, hq_len, hq_sub⟩ :=
            ih (Walk.IsPath.of_cons hw) (Nat.le_of_succ_le_succ hab) hb'
          exact ⟨q, hq, by simp; omega, fun z hz ↦ List.mem_cons_of_mem _ (hq_sub hz)⟩
  by_cases hij : i ≤ j
  · obtain ⟨q, hq, hq_len, hq_sub⟩ := hle p hp hij hj
    exact ⟨q, hq, by rw [hq_len]; omega, hq_sub⟩
  · have hji : j ≤ i := by omega
    obtain ⟨q, hq, hq_len, hq_sub⟩ := hle p hp hji hi
    exact ⟨q.reverse, hq.reverse, by rw [Walk.length_reverse, hq_len]; omega,
      fun z hz ↦ hq_sub (by simpa using hz)⟩
private lemma getVert_mem_takeUntil_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) {j m : ℕ} (hjm : j < m) (hm : m ≤ p.length)
    (hm_p : p.getVert m ∈ p.support) :
    p.getVert j ∈ (p.takeUntil (p.getVert m) hm_p).support := by
  induction p generalizing j m with
  | nil => simp at hm; omega
  | @cons u v w h p' ih =>
    cases m with
    | zero => omega
    | succ m' =>
      have hne : u ≠ p'.getVert m' := fun heq ↦
        (List.nodup_cons.mp hp.support_nodup).1 (heq ▸ p'.getVert_mem_support m')
      have hm' : m' ≤ p'.length := by simp at hm; omega
      simp only [Walk.getVert_cons_succ, Walk.takeUntil, hne, ↓reduceDIte]
      cases j with
      | zero => exact List.mem_cons_self
      | succ j' =>
        have hj'm' : j' < m' := Nat.lt_of_succ_lt_succ hjm
        exact List.mem_cons_of_mem _ (ih (Walk.IsPath.of_cons hp) hj'm' hm' _)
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
private lemma exists_dumbbell_of_no_interior_branch_len {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {n : ℕ} (hcard : Fintype.card V = n)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) (hlen : 3 ≤ p.length)
    (hmax : ∀ u v : V, T.dist u v ≤ p.length) (hx : T.IsLeaf x) (hy : T.IsLeaf y)
    (hno_br : ∀ i, 2 ≤ i → i ≤ p.length - 2 → T.degree (p.getVert i) ≤ 2) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ (p.length - 1) + a + b = n ∧
      Nonempty (T ≃g dumbbellTree (p.length - 1) a b) := by
  classical
  set r := p.length with hr_def
  clear_value r
  have hr3 : 3 ≤ r := by omega
  have hlen_y : p.getVert r = y := by rw [hr_def, Walk.getVert_length]
  have hnot_mem_tail : ∀ {u v : V} (w : T.Walk u v), w.IsPath → u ∉ w.support.tail := by
    intro u v w hw; cases w with
    | nil => simp
    | cons _ _ => simp [(List.nodup_cons.mp hw.support_nodup).1]
  have hadj_dist1 : ∀ {k j : ℕ} (hk : k ≤ r) (hj : j ≤ r),
      T.Adj (p.getVert k) (p.getVert j) → ((k : ℤ) - j).natAbs = 1 := by
    intro k j hk hj hadj
    have hp1 : (Walk.cons hadj Walk.nil : T.Walk (p.getVert k) (p.getVert j)).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
    obtain ⟨subp, hsubp, hsubp_len, _⟩ :=
      exists_path_between_getVert hp (i := k) (j := j) (by omega) (by omega)
    have := congrArg Walk.length (congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp1⟩ ⟨subp, hsubp⟩))
    simpa [hsubp_len] using this.symm
  have htwo_step : ∀ {k j : ℕ} (hk : k ≤ r) (hj : j ≤ r) (hkj : k ≠ j) (w : V),
      T.Adj (p.getVert k) w → T.Adj w (p.getVert j) → ((k : ℤ) - j).natAbs = 2 := by
    intro k j hk hj hkj w hkw hwj
    have hne : p.getVert k ≠ p.getVert j := fun h ↦
      hkj (hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) h)
    have hp1 : (Walk.cons hkw (Walk.cons hwj Walk.nil) :
        T.Walk (p.getVert k) (p.getVert j)).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hwj.ne]))
        (by simp [hkw.ne, hne])
    obtain ⟨subp, hsubp, hsubp_len, _⟩ :=
      exists_path_between_getVert hp (i := k) (j := j) (by omega) (by omega)
    have := congrArg Walk.length (congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp1⟩ ⟨subp, hsubp⟩))
    simpa [hsubp_len] using this.symm
  have hout : ∀ z : V, z ∉ p.support →
      T.IsLeaf z ∧ (T.Adj (p.getVert 1) z ∨ T.Adj (p.getVert (r - 1)) z) := by
    intro z hz_not
    let q := (hT.connected x z).some.toPath
    let I := (Finset.range (r + 1)).filter (fun m ↦ p.getVert m ∈ q.1.support)
    have h0I : 0 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      simp [q.1.start_mem_support]⟩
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
      obtain ⟨j, hzj, hjr⟩ := Walk.mem_support_iff_exists_getVert.mp hwp; subst hzj
      rcases Nat.lt_trichotomy j m with hlt | rfl | hgt
      · have hm_p : p.getVert m ∈ p.support := p.getVert_mem_support m
        have htake_eq : q.1.takeUntil (p.getVert m) hm_q = p.takeUntil (p.getVert m) hm_p :=
          congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x (p.getVert m)).elim
            ⟨_, q.2.takeUntil hm_q⟩ ⟨_, hp.takeUntil hm_p⟩)
        have hw_take : p.getVert j ∈ (q.1.takeUntil (p.getVert m) hm_q).support := by
          rw [htake_eq]; exact getVert_mem_takeUntil_support hp hlt (by omega) hm_p
        have hspec : q.1.support =
            (q.1.takeUntil (p.getVert m) hm_q).support ++ q'.support.tail := by
          have h := congrArg Walk.support (q.1.take_spec hm_q)
          rw [Walk.support_append] at h; exact h.symm
        have hnodup := q.2.support_nodup; rw [hspec, List.nodup_append] at hnodup
        have hw_tail : p.getVert j ∈ q'.support.tail := by
          cases hs : q'.support with
          | nil => rw [hs] at hw; simp at hw
          | cons a tl =>
            have ha : a = p.getVert m := by
              have := q'.start_mem_support; rw [hs, List.mem_cons] at this
              rcases this with rfl | htl
              · rfl
              · have htail : p.getVert m ∈ q'.support.tail := by rw [hs]; exact htl
                exact absurd htail (hnot_mem_tail q' hq'_path)
            rw [hs, List.mem_cons] at hw
            rcases hw with h1 | h2
            · exact (hw_ne (h1.trans ha)).elim
            · simp [h2]
        exact hnodup.2.2 _ hw_take _ hw_tail rfl
      · exact hw_ne rfl
      · have := hm_max j (by omega) (q.1.support_dropUntil_subset_support hm_q hw); omega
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
            rwa [show r - 1 + 1 = r by omega, hlen_y] at h
          have hw1 : w₁ = p.getVert (r - 1) :=
            hy.eq_of_adj (by simpa [hmr, hlen_y] using hadj_mw₁) hy_adj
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
                  T.neighborFinset (p.getVert m) := fun u hu ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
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
      rcases hm_ends with hm_eq | hm_eq
      · let q1 : T.Walk (p.getVert 1) z := q'.copy (by rw [hm_eq]) rfl
        obtain ⟨pd, hpd_path, hpd_len, hpd_sub⟩ :=
          exists_path_between_getVert hp (i := 1) (j := r) (by omega) (by omega)
        have hq1_path : q1.IsPath := by
          rw [Walk.isPath_def, Walk.support_copy]; exact hq'_path.support_nodup
        have hw_zy_path : (q1.reverse.append pd).IsPath := by
          rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
          refine ⟨hq1_path.reverse.support_nodup, hpd_path.support_nodup.tail, ?_⟩
          intro a ha b hb hab; subst hab
          have ha' : a ∈ q'.support := by
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at ha; exact ha
          exact hq'_disj a ha' (fun h ↦ hnot_mem_tail pd hpd_path ((hm_eq ▸ h) ▸ hb))
            (hpd_sub (List.mem_of_mem_tail hb))
        have hlen_le := hT.dist_eq_length_of_isPath hw_zy_path ▸ hmax z (p.getVert r)
        rw [Walk.length_append, Walk.length_reverse, Walk.length_copy, hpd_len] at hlen_le; omega
      · let q1 : T.Walk (p.getVert (r - 1)) z := q'.copy (by rw [hm_eq]) rfl
        obtain ⟨pt2, hpt2_path, hpt2_len, hpt2_sub⟩ :=
          exists_path_between_getVert hp (i := 0) (j := r - 1) (Nat.zero_le _) (by omega)
        have hq1_path : q1.IsPath := by
          rw [Walk.isPath_def, Walk.support_copy]; exact hq'_path.support_nodup
        have hw_xz_path : (pt2.append q1).IsPath := by
          rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
          refine ⟨hpt2_path.support_nodup, hq1_path.support_nodup.tail, ?_⟩
          intro a ha b hb hab; subst hab
          have hb' : a ∈ q'.support := by
            have := List.mem_of_mem_tail hb; rwa [Walk.support_copy] at this
          exact hq'_disj a hb' (fun h ↦ hnot_mem_tail q1 hq1_path ((hm_eq ▸ h) ▸ hb)) (hpt2_sub ha)
        have hlen_le := hT.dist_eq_length_of_isPath hw_xz_path ▸ hmax (p.getVert 0) z
        rw [Walk.length_append, Walk.length_copy, hpt2_len] at hlen_le; omega
    have hadj_mz : T.Adj (p.getVert m) z :=
      (by rw [← q'.getVert_length, hq'_len1] : z = w₁) ▸ hadj_mw₁
    have hz_leaf : T.IsLeaf z := by
      refine ⟨p.getVert m, hadj_mz.symm, fun u' hzu' ↦ ?_⟩
      by_contra hu'_ne
      have hu'_not : u' ∉ p.support := fun hu'p ↦ by
        obtain ⟨j, hju', hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu'p; subst hju'
        have hp1 : (Walk.cons hadj_mz (Walk.cons hzu' Walk.nil) :
            T.Walk (p.getVert m) (p.getVert j)).IsPath :=
          Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hzu'.ne]))
            (by simp [hadj_mz.ne, Ne.symm hu'_ne])
        obtain ⟨subp, hsubp, _, hsubp_sub⟩ :=
          exists_path_between_getVert hp (i := m) (j := j) (by omega) hj_le
        have heq := congrArg (fun w ↦ w.getVert 1) (congrArg Subtype.val
          ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp1⟩ ⟨subp, hsubp⟩))
        simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at heq
        exact hz_not (hsubp_sub (heq ▸ subp.getVert_mem_support 1))
      rcases hm_ends with hm_eq | hm_eq
      · have hadj_1z : T.Adj (p.getVert 1) z := hm_eq ▸ hadj_mz
        obtain ⟨pd, hpd_path, hpd_len, hpd_sub⟩ :=
          exists_path_between_getVert hp (i := 1) (j := r) (by omega) (by omega)
        have hw_path : (Walk.cons hzu'.symm (Walk.cons hadj_1z.symm pd)).IsPath :=
          Walk.IsPath.cons (Walk.IsPath.cons hpd_path (fun h ↦ hz_not (hpd_sub h))) (by
            simp only [Walk.support_cons, List.mem_cons, not_or]
            exact ⟨hzu'.ne.symm, fun h ↦ hu'_not (hpd_sub h)⟩)
        have hlen_le := hT.dist_eq_length_of_isPath hw_path ▸ hmax u' (p.getVert r)
        rw [Walk.length_cons, Walk.length_cons, hpd_len] at hlen_le; omega
      · have hadj_rz : T.Adj (p.getVert (r - 1)) z := hm_eq ▸ hadj_mz
        obtain ⟨pt2, hpt2_path, hpt2_len, hpt2_sub⟩ :=
          exists_path_between_getVert hp (i := 0) (j := r - 1) (Nat.zero_le _) (by omega)
        have hw_path : (pt2.append (Walk.cons hadj_rz (Walk.cons hzu' Walk.nil))).IsPath := by
          rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
          refine ⟨hpt2_path.support_nodup, by simp [hzu'.ne], ?_⟩
          intro a ha b hb hab; subst hab
          simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
            List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact hz_not (hpt2_sub ha)
          · exact hu'_not (hpt2_sub ha)
        have hlen_le := hT.dist_eq_length_of_isPath hw_path ▸ hmax (p.getVert 0) u'
        rw [Walk.length_append, hpt2_len] at hlen_le; simp at hlen_le; omega
    rcases hm_ends with hm_eq | hm_eq
    · exact ⟨hz_leaf, Or.inl (hm_eq ▸ hadj_mz)⟩
    · exact ⟨hz_leaf, Or.inr (hm_eq ▸ hadj_mz)⟩
  let A_set : Finset V := Finset.univ.filter (fun z : V ↦ T.Adj (p.getVert 1) z ∧ z ≠ p.getVert 2)
  let B_set : Finset V :=
    Finset.univ.filter (fun z : V ↦ T.Adj (p.getVert (r - 1)) z ∧ z ≠ p.getVert (r - 2))
  have hxA : x ∈ A_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa using (p.adj_getVert_succ (i := 0) (by omega)).symm, fun h ↦ by
      have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) ((Walk.getVert_zero p).trans h)
      omega⟩
  have hyB : y ∈ B_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have h := p.adj_getVert_succ (i := r - 1) (by omega)
    rwa [show r - 1 + 1 = r by omega, hlen_y] at h, fun h ↦ by
      have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) (hlen_y.trans h)
      omega⟩
  have hAB_disj : Disjoint A_set B_set := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
    obtain ⟨_, h1z, hz2⟩ := Finset.mem_filter.mp hzA; obtain ⟨_, hrz, _⟩ := Finset.mem_filter.mp hzB
    have hlen_eq := htwo_step (by omega) (by omega) (by omega) z h1z hrz.symm
    have h_eq : ((1 : ℕ) : ℤ) - ↑(r - 1) = -((r - 2 : ℕ) : ℤ) := by omega
    rw [h_eq, Int.natAbs_neg, Int.natAbs_natCast] at hlen_eq
    have hne : p.getVert 1 ≠ p.getVert (r - 1) := fun h ↦ by
      have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) h; omega
    have hp1 : (Walk.cons h1z (Walk.cons hrz.symm Walk.nil) :
        T.Walk (p.getVert 1) (p.getVert (r - 1))).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hrz.ne.symm]))
        (by simp [h1z.ne, hne])
    have h12 : T.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (i := 1) (by omega)
    have h2r : T.Adj (p.getVert 2) (p.getVert (r - 1)) := by
      have h := p.adj_getVert_succ (i := 2) (by omega)
      rwa [show 2 + 1 = r - 1 by omega] at h
    have hp2 : (Walk.cons h12 (Walk.cons h2r Walk.nil) :
        T.Walk (p.getVert 1) (p.getVert (r - 1))).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h2r.ne]))
        (by simp [h12.ne, hne])
    exact hz2 (congrArg (fun w ↦ w.getVert 1) (congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp1⟩ ⟨_, hp2⟩)))
  have hAB_leaf : ∀ z : V, z ∈ A_set ∨ z ∈ B_set → T.IsLeaf z := fun z hz ↦ by
    by_cases hzp : z ∈ p.support
    · obtain ⟨j, hzj, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzp; subst hzj
      rcases hz with hzA | hzB
      · obtain ⟨_, h1j, hj2⟩ := Finset.mem_filter.mp hzA
        rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hjge
        · simpa using hx
        · exact (h1j.ne rfl).elim
        · have hd := hadj_dist1 (by omega) (by omega) h1j
          have h_eq : ((1 : ℕ) : ℤ) - ↑j = -((j - 1 : ℕ) : ℤ) := by omega
          rw [h_eq, Int.natAbs_neg, Int.natAbs_natCast] at hd
          exact (hj2 (congrArg p.getVert (by omega))).elim
      · obtain ⟨_, hrj, hjr2⟩ := Finset.mem_filter.mp hzB
        rcases (by omega : j = r ∨ j = r - 1 ∨ j ≤ r - 2) with rfl | rfl | hjle
        · rwa [hlen_y]
        · exact (hrj.ne rfl).elim
        · have hd := hadj_dist1 (by omega) (by omega) hrj.symm
          have h_eq : (↑j : ℤ) - ↑(r - 1) = -((r - 1 - j : ℕ) : ℤ) := by omega
          rw [h_eq, Int.natAbs_neg, Int.natAbs_natCast] at hd
          exact (hjr2 (congrArg p.getVert (by omega))).elim
    · exact (hout z hzp).1
  let a := A_set.card; let b := B_set.card
  have ha1 : 1 ≤ a := Finset.card_pos.mpr ⟨x, hxA⟩
  have hb1 : 1 ≤ b := Finset.card_pos.mpr ⟨y, hyB⟩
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
    · obtain ⟨j, hzj, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzp; subst hzj
      rcases (by omega : j = 0 ∨ j = r ∨ (0 < j ∧ j < r)) with rfl | rfl | ⟨hj0, hjr'⟩
      · exact Or.inr (Or.inl (by simpa using hxA))
      · exact Or.inr (Or.inr (by rwa [hlen_y]))
      · exact Or.inl (Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega),
          by congr 1; omega⟩)
    · rcases (hout z hzp).2 with h1z | hrz
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1z, fun h ↦
          hzp (h ▸ p.getVert_mem_support 2)⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrz, fun h ↦
          hzp (h ▸ p.getVert_mem_support (r - 2))⟩))
  have hsum_n : (r - 1) + a + b = n := by
    have hc := congrArg Finset.card huniv_eq
    rw [Finset.card_univ, hcard, Finset.card_union_of_disjoint hSpine_disj,
      Finset.card_union_of_disjoint hAB_disj, hSpine_card] at hc; omega
  let eA : A_set ≃ Fin a := A_set.equivFin; let eB : B_set ≃ Fin b := B_set.equivFin
  let f : DumbbellVert (r - 1) a b → V := fun
    | Sum.inl i => p.getVert (i.val + 1)
    | Sum.inr (Sum.inl u) => (eA.symm u).1
    | Sum.inr (Sum.inr v) => (eB.symm v).1
  have hmem_S : ∀ i : Fin (r - 1), p.getVert (i.val + 1) ∈ Spine := fun i ↦
    Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr (by omega), rfl⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    rcases u with i | (u' | u') <;> rcases v with j | (v' | v') <;> dsimp [f] at huv
    · exact congrArg Sum.inl (Fin.ext (by
        have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) huv; omega))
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
    rcases hu with huA | huB
    · obtain ⟨_, h1u, _⟩ := Finset.mem_filter.mp huA
      exact Finset.disjoint_left.mp hSpine_disj ((hAB_leaf u (Or.inl huA)).eq_of_adj hadj h1u.symm ▸
        Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩) (Finset.mem_union.mpr hv)
    · obtain ⟨_, hru, _⟩ := Finset.mem_filter.mp huB
      exact Finset.disjoint_left.mp hSpine_disj ((hAB_leaf u (Or.inr huB)).eq_of_adj hadj hru.symm ▸
        Finset.mem_image.mpr ⟨r - 2, Finset.mem_range.mpr (by omega), by congr 1; omega⟩)
        (Finset.mem_union.mpr hv)
  have hadj_spine_leaf : ∀ (i : Fin (r - 1)) {z : V} (hz : z ∈ A_set ∨ z ∈ B_set) (k : ℕ)
      (hk1 : k = 1 ∨ k = r - 1) (hkz : T.Adj (p.getVert k) z),
      T.Adj (p.getVert (i.val + 1)) z ↔ i.val + 1 = k := by
    intro i z hz k hk1 hkz
    refine ⟨fun hadj ↦ ?_, fun hi ↦ hi ▸ hkz⟩
    have heq := (hAB_leaf z hz).eq_of_adj hadj.symm hkz.symm
    exact hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) heq
  have hAdj_iff : ∀ u v : DumbbellVert (r - 1) a b,
      T.Adj (f u) (f v) ↔ (dumbbellTree (r - 1) a b).Adj u v := fun u v ↦ by
    rcases u with i | (u' | u') <;> rcases v with j | (v' | v') <;>
      rw [dumbbellTree_adj_iff] <;> dsimp only
    · dsimp only [f]
      refine ⟨fun hadj ↦ ?_, fun hor ↦ ?_⟩
      · have hd := hadj_dist1 (by omega) (by omega) hadj; omega
      · rcases hor with h | h
        · have hadj := p.adj_getVert_succ (i := i.val + 1) (by omega)
          rwa [show i.val + 1 + 1 = j.val + 1 by omega] at hadj
        · have hadj := (p.adj_getVert_succ (i := j.val + 1) (by omega)).symm
          rwa [show j.val + 1 + 1 = i.val + 1 by omega] at hadj
    · dsimp only [f]; obtain ⟨_, h1u, _⟩ := Finset.mem_filter.mp (eA.symm v').2
      rw [hadj_spine_leaf i (Or.inl (eA.symm v').2) 1 (Or.inl rfl) h1u]; omega
    · dsimp only [f]; obtain ⟨_, hru, _⟩ := Finset.mem_filter.mp (eB.symm v').2
      rw [hadj_spine_leaf i (Or.inr (eB.symm v').2) (r - 1) (Or.inr rfl) hru]
    · dsimp only [f]; obtain ⟨_, h1u, _⟩ := Finset.mem_filter.mp (eA.symm u').2
      rw [adj_comm, hadj_spine_leaf j (Or.inl (eA.symm u').2) 1 (Or.inl rfl) h1u]; omega
    · exact ⟨fun h ↦ hno_AB_adj (Or.inl (eA.symm u').2) (Or.inl (eA.symm v').2) h, False.elim⟩
    · exact ⟨fun h ↦ hno_AB_adj (Or.inl (eA.symm u').2) (Or.inr (eB.symm v').2) h, False.elim⟩
    · dsimp only [f]; obtain ⟨_, hru, _⟩ := Finset.mem_filter.mp (eB.symm u').2
      rw [adj_comm, hadj_spine_leaf j (Or.inr (eB.symm u').2) (r - 1) (Or.inr rfl) hru]
    · exact ⟨fun h ↦ hno_AB_adj (Or.inr (eB.symm u').2) (Or.inl (eA.symm v').2) h, False.elim⟩
    · exact ⟨fun h ↦ hno_AB_adj (Or.inr (eB.symm u').2) (Or.inr (eB.symm v').2) h, False.elim⟩
  let iso : dumbbellTree (r - 1) a b ≃g T :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := fun {u v} ↦ by simp only [Equiv.ofBijective_apply]; exact hAdj_iff u v }
  exact ⟨a, b, ha1, hb1, hsum_n, ⟨iso.symm⟩⟩
private lemma normalize_bipartite_tree {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} {n p q : ℕ}
    (hG : G.IsTree) (hW : Fintype.card W = n) (hbipG : HasBipartitionSize G p q)
    (hltG : subtreeCount G < subtreeCount T) :
    ∃ T' : SimpleGraph (Fin n), T'.IsTree ∧ HasBipartitionSize T' p q ∧
      subtreeCount T' < subtreeCount T := by
  let φ := Fintype.equivOfCardEq
    (by rw [hW, Fintype.card_fin] : Fintype.card W = Fintype.card (Fin n))
  let e := (Iso.comap φ.symm G).symm
  exact ⟨G.comap φ.symm, e.isTree_iff.mp hG, (Iso.hasBipartitionSize_iff e).mp hbipG,
    (Iso.subtreeCount_eq e).symm.trans_lt hltG⟩
private lemma exists_bipartite_tree_lt_of_not_iso {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {n p q : ℕ} (hcard : Fintype.card V = n) (hbip : HasBipartitionSize T p q)
    (hp2 : 2 ≤ p) (hpq2 : p + 2 ≤ q) (hnpq : p + q = n)
    (hnot : ¬ Nonempty
      (T ≃g dumbbellTree (2 * p - 1) ((n - 2 * p + 1) / 2) ((n - 2 * p + 2) / 2))) :
    ∃ T' : SimpleGraph (Fin n), T'.IsTree ∧ HasBipartitionSize T' p q ∧
      subtreeCount T' < subtreeCount T := by
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨⟨x, y⟩, _, hmax_pair⟩ := Finset.univ.exists_max_image
    (fun z : V × V ↦ T.dist z.1 z.2) ⟨(v₀, v₀), Finset.mem_univ _⟩
  let w := (hT.connected x y).some.toPath
  have hmax : ∀ u v : V, T.dist u v ≤ w.1.length := fun u v ↦ by
    have h1 := hmax_pair (u, v) (Finset.mem_univ _)
    rwa [hT.dist_eq_length_of_isPath w.2] at h1
  obtain ⟨hlen3, hlen_up⟩ := three_le_length_and_le_two_mul_p hT hcard hbip hp2 (by omega) hnpq
    w.2 hmax
  have hx := isLeaf_start_longest_path hT w.2 (by omega) hmax
  have hy := isLeaf_end_longest_path hT w.2 (by omega) hmax
  by_cases hex : ∃ i, 2 ≤ i ∧ i ≤ w.1.length - 2 ∧ 3 ≤ T.degree (w.1.getVert i)
  · obtain ⟨T', hT', hbip', hlt'⟩ :=
      reroute_interior_branch_bipartite_lt hT hbip w.2 hlen3 hx hy hex
    exact normalize_bipartite_tree hT' hcard hbip' hlt'
  · push Not at hex
    obtain ⟨a, b, ha1, hb1, hsum_n, ⟨e⟩⟩ := exists_dumbbell_of_no_interior_branch_len hT hcard
      w.2 hlen3 hmax hx hy (fun i hi1 hi2 ↦ Nat.lt_succ_iff.mp (hex i hi1 hi2))
    have hbipD : HasBipartitionSize (dumbbellTree (w.1.length - 1) a b) p q :=
      (Iso.hasBipartitionSize_iff e).mp hbip
    rcases Nat.even_or_odd (w.1.length - 1) with ⟨k, hk_eq⟩ | ⟨k, hk_eq⟩
    · have hk_pos : 1 ≤ k := by omega
      have h2k : w.1.length - 1 = 2 * k := by omega
      have hbipD' : HasBipartitionSize (dumbbellTree (2 * k) a b) p q := by rwa [h2k] at hbipD
      have h_even_step : ∀ {a' b' : ℕ}, 1 ≤ b' → b' ≤ a' → 2 * k + a' + b' = n →
          HasBipartitionSize (dumbbellTree (2 * k) a' b') p q →
          (T ≃g dumbbellTree (2 * k) a' b') →
          ∃ T' : SimpleGraph (Fin n), T'.IsTree ∧ HasBipartitionSize T' p q ∧
            subtreeCount T' < subtreeCount T := by
        intro a' b' hb' hba' hsum' hbip_ab e_ab
        obtain ⟨W₁, W₂, hdisj, hcov, hW1, hW2, hbipW, _, _⟩ :=
          exists_bipartition_dumbbell_even hk_pos a' b'
        obtain ⟨hp_eq, hq_eq⟩ := Preconnected.hasBipartitionSize_unique
          (isTree_dumbbellTree (by omega) a' b').connected.preconnected
          (by omega : p ≤ q) (by omega : k + b' ≤ k + a') hbip_ab
          ⟨W₁, W₂, hdisj, hcov, hW1, hW2, hbipW⟩
        have hab2' : b' + 2 ≤ a' := by omega
        subst hp_eq hq_eq
        obtain ⟨W, _, T', hT', hW, hbip', hlt'⟩ :=
          exists_tree_lt_of_even_dumbbell hk_pos hb' hab2'
        exact normalize_bipartite_tree hT' (by rw [hW]; exact hsum') hbip'
          ((Iso.subtreeCount_eq e_ab).symm ▸ hlt')
      by_cases hba : b ≤ a
      · exact h_even_step hb1 hba (by omega) hbipD' (h2k ▸ e)
      · exact h_even_step ha1 (by omega) (by omega)
          ((Iso.hasBipartitionSize_iff (dumbbellSymmIso (2 * k) a b)).mp hbipD')
          ((h2k ▸ e).trans (dumbbellSymmIso (2 * k) a b))
    · have hodd_eq : w.1.length - 1 = 2 * (k + 1) - 1 := by omega
      have huniq := Preconnected.hasBipartitionSize_unique
        (isTree_dumbbellTree (by omega) a b).connected.preconnected
        (by omega : p ≤ q) (by omega : k + 1 ≤ k + 1 - 1 + a + b)
        (hodd_eq ▸ hbipD) (hasBipartitionSize_dumbbellTree_odd (by omega) a b)
      have hspine_eq : w.1.length - 1 = 2 * p - 1 := by omega
      have e_p : T ≃g dumbbellTree (2 * p - 1) a b := hspine_eq ▸ e
      have hab_sum : a + b = n - 2 * p + 1 := by omega
      by_cases ha_mid : a = (n - 2 * p + 1) / 2
      · rw [ha_mid, show b = (n - 2 * p + 2) / 2 by omega] at e_p; exact (hnot ⟨e_p⟩).elim
      · by_cases hb_mid : b = (n - 2 * p + 1) / 2
        · rw [show a = (n - 2 * p + 2) / 2 by omega, hb_mid] at e_p
          exact (hnot ⟨e_p.trans (dumbbellSymmIso (2 * p - 1) _ _)⟩).elim
        · have h_conv_step : ∀ {a' b' : ℕ}, b' + 2 ≤ a' → a' + b' = n - 2 * p + 1 →
              (T ≃g dumbbellTree (2 * p - 1) a' b') →
              ∃ T' : SimpleGraph (Fin n), T'.IsTree ∧ HasBipartitionSize T' p q ∧
                subtreeCount T' < subtreeCount T := by
            intro a' b' hab' hsum' e_ab
            have hbip' : HasBipartitionSize (dumbbellTree (2 * p - 1) (a' - 1) (b' + 1)) p q := by
              have h := hasBipartitionSize_dumbbellTree_odd (p := p) (by omega) (a' - 1) (b' + 1)
              rwa [show p - 1 + (a' - 1) + (b' + 1) = q by omega] at h
            refine normalize_bipartite_tree (isTree_dumbbellTree (by omega) _ _)
              (by rw [card_dumbbellVert (2 * p - 1) (a' - 1) (b' + 1)]; omega) hbip' ?_
            rw [Iso.subtreeCount_eq e_ab]; exact subtreeCount_dumbbell_strict_convex (by omega) hab'
          rcases (by omega : b + 2 ≤ a ∨ a + 2 ≤ b) with hab2 | hba2
          · exact h_conv_step hab2 hab_sum e_p
          · exact h_conv_step hba2 (by omega) (e_p.trans (dumbbellSymmIso (2 * p - 1) a b))
private lemma bipartiteMinDumbbell_boundary_cases {V : Type*} [Fintype V]
    {T : SimpleGraph V} {n p q : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n)
    (hbip : HasBipartitionSize T p q) (hp : 1 ≤ p) (hpq : p ≤ q) (hnpq : p + q = n)
    (hbnd : p = 1 ∨ q = p ∨ q = p + 1) :
    (subtreeCount (dumbbellTree (2 * p - 1) ((n - 2 * p + 1) / 2) ((n - 2 * p + 2) / 2)) ≤
      subtreeCount T) ∧
    (subtreeCount T =
      subtreeCount (dumbbellTree (2 * p - 1) ((n - 2 * p + 1) / 2) ((n - 2 * p + 2) / 2)) →
      Nonempty (T ≃g dumbbellTree (2 * p - 1) ((n - 2 * p + 1) / 2) ((n - 2 * p + 2) / 2))) := by
  have hpath_case : ∀ {a b m : ℕ} (hm : n = m) (ha : (n - 2 * p + 1) / 2 = a)
      (hb : (n - 2 * p + 2) / 2 = b) (eP : dumbbellTree (2 * p - 1) a b ≃g pathGraph m),
      (subtreeCount (dumbbellTree (2 * p - 1) ((n - 2 * p + 1) / 2) ((n - 2 * p + 2) / 2)) ≤
        subtreeCount T) ∧
      (subtreeCount T =
        subtreeCount (dumbbellTree (2 * p - 1) ((n - 2 * p + 1) / 2) ((n - 2 * p + 2) / 2)) →
        Nonempty (T ≃g dumbbellTree (2 * p - 1) ((n - 2 * p + 1) / 2) ((n - 2 * p + 2) / 2))) := by
    intro a b m hm ha hb eP; rw [ha, hb]; refine ⟨?_, fun heq ↦ ?_⟩
    · rw [Iso.subtreeCount_eq eP, ← hm, ← hcard]; exact IsTree.subtreeCount_pathGraph_le hT
    · rw [Iso.subtreeCount_eq eP, ← hm, ← hcard] at heq
      obtain ⟨e⟩ := (IsTree.subtreeCount_eq_subtreeCount_pathGraph_iff hT).mp heq
      exact ⟨e.trans ((hcard.trans hm) ▸ eP.symm)⟩
  rcases hbnd with hp1 | hqp | hqp1
  · rw [hp1] at hbip ⊢
    obtain ⟨e⟩ := nonempty_iso_dumbbellOne_of_hasBipartitionSize_one hT hcard (by omega)
      (by convert hbip using 2; omega)
    rw [show 2 * 1 - 1 = 1 by omega, show (n - 2 * 1 + 1) / 2 = (n - 1) / 2 by congr 1; omega,
      show (n - 2 * 1 + 2) / 2 = n / 2 by congr 1; omega]
    exact ⟨(Iso.subtreeCount_eq e).ge, fun _ ↦ ⟨e⟩⟩
  · exact hpath_case (by omega) (by omega) (by omega) (dumbbellZeroOneIsoPath hp)
  · exact hpath_case (by omega) (by omega) (by omega) (dumbbellOneOneIsoPath hp)

/-- **Theorem 1.3(iii) (extremal lower bound)**: among all `n`-vertex trees `T` with
`(p, q)`-bipartition (`1 ≤ p ≤ q`, `p + q = n`), the dumbbell tree
`P_{2p-1}(\lfloor(n-2p+1)/2\rfloor, \lceil(n-2p+1)/2\rceil)` minimizes the total number of
subtrees:
`F(P_{2p-1}(⌊(n-2p+1)/2⌋, ⌈(n-2p+1)/2⌉)) ≤ F(T)`. -/
theorem IsTree.subtreeCount_bipartiteMinDumbbell_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} {n p q : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n)
    (hbip : HasBipartitionSize T p q) (hp : 1 ≤ p) (hpq : p ≤ q) (hnpq : p + q = n) :
    subtreeCount (dumbbellTree (2 * p - 1) ((n - 2 * p + 1) / 2) ((n - 2 * p + 2) / 2)) ≤
      subtreeCount T := by
  by_cases hbnd : p = 1 ∨ q = p ∨ q = p + 1
  · exact (bipartiteMinDumbbell_boundary_cases hT hcard hbip hp hpq hnpq hbnd).1
  · let φ := Fintype.equivOfCardEq
      (by rw [hcard, Fintype.card_fin] : Fintype.card V = Fintype.card (Fin n))
    let eIso : T ≃g T.comap φ.symm := (Iso.comap φ.symm T).symm
    rw [Iso.subtreeCount_eq eIso]
    suffices h : ∀ d : ℕ, ∀ (T' : SimpleGraph (Fin n)), T'.IsTree →
        HasBipartitionSize T' p q → subtreeCount T' = d →
        subtreeCount
          (dumbbellTree (2 * p - 1) ((n - 2 * p + 1) / 2) ((n - 2 * p + 2) / 2)) ≤ d from
      h _ _ (eIso.isTree_iff.mp hT) ((Iso.hasBipartitionSize_iff eIso).mp hbip) rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro T' hT' hbip' hd'
      by_cases hiso : Nonempty
          (T' ≃g dumbbellTree (2 * p - 1) ((n - 2 * p + 1) / 2) ((n - 2 * p + 2) / 2))
      · obtain ⟨e'⟩ := hiso; rw [← hd', Iso.subtreeCount_eq e']
      · obtain ⟨T₁, hT₁, hbip₁, hlt⟩ := exists_bipartite_tree_lt_of_not_iso
          hT' (Fintype.card_fin n) hbip' (by omega) (by omega) hnpq hiso
        exact hd' ▸ le_trans (ih (subtreeCount T₁) (hd' ▸ hlt) T₁ hT₁ hbip₁ rfl) hlt.le

/-- **Theorem 1.3(iii) (uniqueness)**: an `n`-vertex tree `T` with `(p, q)`-bipartition
(`1 ≤ p ≤ q`, `p + q = n`) attains the minimum subtree count
`F(P_{2p-1}(⌊(n-2p+1)/2⌋, ⌈(n-2p+1)/2⌉))` if and only if `T` is isomorphic to
`P_{2p-1}(⌊(n-2p+1)/2⌋, ⌈(n-2p+1)/2⌉)`. -/
theorem IsTree.subtreeCount_eq_bipartiteMinDumbbell_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} {n p q : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n)
    (hbip : HasBipartitionSize T p q) (hp : 1 ≤ p) (hpq : p ≤ q) (hnpq : p + q = n) :
    subtreeCount T =
      subtreeCount (dumbbellTree (2 * p - 1) ((n - 2 * p + 1) / 2) ((n - 2 * p + 2) / 2)) ↔
      Nonempty (T ≃g dumbbellTree (2 * p - 1) ((n - 2 * p + 1) / 2) ((n - 2 * p + 2) / 2)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ Iso.subtreeCount_eq e⟩
  by_cases hbnd : p = 1 ∨ q = p ∨ q = p + 1
  · exact (bipartiteMinDumbbell_boundary_cases hT hcard hbip hp hpq hnpq hbnd).2 heq
  · by_contra hnot
    obtain ⟨T₁, hT₁, hbip₁, hlt⟩ := exists_bipartite_tree_lt_of_not_iso
      hT hcard hbip (by omega) (by omega) hnpq hnot
    have hle := IsTree.subtreeCount_bipartiteMinDumbbell_le
      hT₁ (Fintype.card_fin n) hbip₁ hp hpq hnpq
    omega

end BipartiteMin

end Papers.arxiv_1204_6152
