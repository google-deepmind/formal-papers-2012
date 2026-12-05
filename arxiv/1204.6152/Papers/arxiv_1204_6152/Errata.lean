module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuchao Li, Shujing Wang, "Further analysis on the total number of subtrees of trees",
arXiv:1204.6152 (v1), https://arxiv.org/abs/1204.6152. Original paper copyright (c) 2012 the
author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1204_6152.BipartiteMax
public import Papers.arxiv_1204_6152.WedgeSum

/-!
# Formalization Counterexamples (`arXiv:1204.6152v1`)

This module provides compiling Lean 4 counterexamples on genuine tree carriers satisfying all
standing and local hypotheses of Li and Wang, *Further analysis on the total number of subtrees
of trees* (`arXiv:1204.6152v1`), documenting five discrepancies in
`MS.tex`:

1. **`erratum_thm1_2_product_vs_sum`** (Theorem 1.2, `MS.tex` line 186): the closed-form subtree
   count of `\hat{T}_{n, i}^d` prints a product `\binom{\lfloor d/2 \rfloor + 1}{2}
   \binom{\lceil d/2 \rceil + 1}{2}` instead of the sum `\binom{\lfloor d/2 \rfloor + 1}{2} +
   \binom{\lceil d/2 \rceil + 1}{2}`. At `n = 4, d = 3`, `pathStarTree 3 0 ⟨1, _⟩` is a `4`-vertex
   tree of diameter `3` with `10` subtrees, whereas the printed formula evaluates to `9`.
2. **`erratum_thm1_3_iii_binomial`** (Theorem 1.3(iii), `MS.tex` line 223): the closed-form
   subtree count of `P_{2p-1}(\lfloor(n-2p+1)/2\rfloor, \lceil(n-2p+1)/2\rceil)` writes
   `\binom{n - 2p + 1}{2}` and `(2p - 1)(2^a + 2^b)` instead of `\binom{2p - 2}{2}` and
   `(2p - 2)(2^a + 2^b)`. At `p = 3, q = 3, n = 6`, `dumbbellTree 5 0 1` (`P_5(0, 1)`) is a
   `6`-vertex tree with `(3, 3)`-bipartition and `21` subtrees, whereas the printed formula
   evaluates to `18` (and `(2 * 3 - 1) * (2 ^ 0 + 2 ^ 0) + ...` evaluates to `13`).
3. **`erratum_thm1_4_q_eq_two`** (Theorem 1.4, `MS.tex` lines 228–251): the theorem states
   `q ≥ 2` without excluding `q = 2` from the closed-form formula, whose denominators
   `(2^{q - 2} - 1)^2` and `2^{q - 2} - 1` vanish at `q = 2` (`2^0 - 1 = 0`). At `n = 1, q = 2`,
   `qAryCaterpillar 1 2` is a complete `2`-ary tree with `1` non-leaf vertex and `6` subtrees, and
   at `n = 2, q = 2`, `qAryCaterpillar 2 2` has `10` subtrees while the `ℕ`-truncated expression
   evaluates to `5`.
4. **`erratum_lem2_10_nonleaf_endpoints`** (Lemma 2.10, `MS.tex` lines 401–406): states that along
   any path `P_r = v_1 ... v_r` in a tree `T`, there exists an interior vertex
   `v_i ∈ V(P_r) \ {v_1, v_r}` with `f_T(v_1) < ... < f_T(v_i) ≥ f_T(v_{i+1}) > ... > f_T(v_r)`,
   omitting the hypothesis that `v_1` and `v_r` are leaves of `T` (as well as `r ≥ 3`). On
   `T = pathStarTree 4 4 ⟨2, _⟩` (`P_5` with `4` pendant leaves at `v_2`), along `P_3 = v_0 v_1 v_2`
   (`v_2` non-leaf), `f_T(v_0) = 50 < 98 = f_T(v_1) < 144 = f_T(v_2)`.
5. **`erratum_thm1_3_ii_p_eq_q_eq_two`** (Theorem 1.3(ii), `MS.tex` lines 198–200 & 218–221):
   states `q ≥ p ≥ 2` for `B(p, q)` maximizing `F(T)` over `\mathscr{P}_n^{p,q} \setminus
   \{D(p, q)\}`, without excluding `(p, q) = (2, 2)` (`n = 4`). At `p = q = 2`,
   `B(2, 2) ≃g P_4 ≃g D(2, 2)` and every `4`-vertex tree with a `(2, 2)`-bipartition is isomorphic
   to `D(2, 2)`, so `\mathscr{P}_4^{2,2} \setminus \{D(2, 2)\} = ∅` and `B(2, 2)` does not belong
   to `\mathscr{P}_4^{2,2} \setminus \{D(2, 2)\}`.

## Main declarations

- `erratum_thm1_2_product_vs_sum`
- `erratum_thm1_3_iii_binomial`
- `erratum_thm1_4_q_eq_two`
- `erratum_lem2_10_nonleaf_endpoints`
- `IsTree.nonempty_iso_doubleStarTree_two_two`
- `erratum_thm1_3_ii_p_eq_q_eq_two`

## Source correspondence

Corresponds to Theorem 1.2, Theorem 1.3(ii)–(iii), Theorem 1.4, and Lemma 2.10 of
`MS.tex` (`arXiv:1204.6152v1`).

## Formalization notes

All five items above are documented in `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 1. Witness Graph Isomorphisms and Subtree Count Evaluations -/

section WitnessHelpers

/-- `pathStarTree 3 0 k` is isomorphic to `pathGraph 4`. -/
private def pathStarTreeThreeZeroIsoPathFour (k : Fin 4) :
    pathStarTree 3 0 k ≃g pathGraph 4 where
  toFun
    | Sum.inl i => i
    | Sum.inr t => Fin.elim0 t
  invFun i := Sum.inl i
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr t => Fin.elim0 t
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rcases a with i | t <;> rcases b with j | s
    · rw [pathStarTree_adj]; simp [pathGraph_adj]
    · exact Fin.elim0 s
    · exact Fin.elim0 t
    · exact Fin.elim0 t

/-- `dumbbellTree 5 0 1` (`P_5(0, 1)`) is isomorphic to `pathGraph 6`. -/
private def dumbbellTreeFiveZeroOneIsoPathSix :
    dumbbellTree 5 0 1 ≃g pathGraph 6 where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr (Sum.inl a) => Fin.elim0 a
    | Sum.inr (Sum.inr _) => ⟨5, by omega⟩
  invFun j :=
    if hj : j.val < 5 then Sum.inl ⟨j.val, hj⟩ else Sum.inr (Sum.inr ⟨0, by omega⟩)
  left_inv
    | Sum.inl i => by simp [i.isLt]
    | Sum.inr (Sum.inl a) => Fin.elim0 a
    | Sum.inr (Sum.inr b) => by fin_cases b; rfl
  right_inv j := by
    by_cases hj : j.val < 5
    · simp [hj]
    · simp only [hj, ↓reduceDIte]
      apply Fin.ext
      dsimp
      omega
  map_rel_iff' {a b} := by
    rcases a with i | (a | a) <;> rcases b with j | (b | b)
    · rw [dumbbellTree_adj]; simp [pathGraph_adj]
    · exact Fin.elim0 b
    · rw [dumbbellTree_adj]; simp only [pathGraph_adj]
      dsimp; omega
    · exact Fin.elim0 a
    · exact Fin.elim0 a
    · exact Fin.elim0 a
    · rw [dumbbellTree_adj]; simp only [pathGraph_adj]
      dsimp; omega
    · exact Fin.elim0 b
    · rw [dumbbellTree_adj]; simp

/-- `qAryCaterpillar n 2` is isomorphic to `pathGraph (n + 2)`. -/
private def qAryCatTwoIsoPath (n : ℕ) : qAryCaterpillar n 2 ≃g pathGraph (n + 2) where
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

/-- `pathStarTree d r k` is the wedge sum of `pathGraph (d + 1)` at `k` and
`starGraph (none : Option (Fin r))` at `none`. -/
private def pathStarTreeIsoWedge (d r : ℕ) (k : Fin (d + 1)) :
    pathStarTree d r k ≃g
      wedgeGraph (pathGraph (d + 1)) (starGraph (none : Option (Fin r))) k none where
  toFun
    | Sum.inl i => Sum.inl i
    | Sum.inr t => Sum.inr ⟨some t, Option.some_ne_none _⟩
  invFun
    | Sum.inl i => Sum.inl i
    | Sum.inr ⟨none, h⟩ => absurd rfl h
    | Sum.inr ⟨some t, _⟩ => Sum.inr t
  left_inv
    | Sum.inl _ | Sum.inr _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨none, h⟩ => absurd rfl h
    | Sum.inr ⟨some _, _⟩ => rfl
  map_rel_iff' {a b} := by
    rcases a with i | t <;> rcases b with j | s
    · rw [pathStarTree_adj, wedgeGraph_adj]; simp [pathGraph_adj]
    · rw [pathStarTree_adj, wedgeGraph_adj]; simp
    · rw [pathStarTree_adj, wedgeGraph_adj]; simp
    · rw [pathStarTree_adj, wedgeGraph_adj]; simp

/-- In `pathGraph n`, for `i ≤ k : Fin n`, `f_{P_n}(i / k) = (i + 1) * (k - i)` and
`f_{P_n}(i * k) = (i + 1) * (n - k)`. -/
private lemma subtreeCount_pathGraph_avoiding_and_containing {n : ℕ} {i k : Fin n} (hik : i ≤ k) :
    subtreeCountAvoiding (pathGraph n) i k = (i.val + 1) * (k.val - i.val) ∧
      subtreeCountContaining (pathGraph n) i k = (i.val + 1) * (n - k.val) := by
  classical
  have hcont : subtreeCountContaining (pathGraph n) i k = (i.val + 1) * (n - k.val) := by
    let L : Finset (Fin n) := Finset.univ.filter (fun a : Fin n ↦ a ≤ i)
    let R : Finset (Fin n) := Finset.univ.filter (fun b : Fin n ↦ k ≤ b)
    have hL : L.card = i.val + 1 := by
      let e : Fin (i.val + 1) ↪ Fin n := ⟨fun x ↦ ⟨x.val, by omega⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hEq : L = Finset.univ.map e := by
        ext a; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        exact ⟨fun ha ↦ ⟨⟨a.val, by change a.val ≤ i.val at ha; omega⟩, Fin.ext rfl⟩,
          by rintro ⟨x, rfl⟩; change x.val ≤ i.val; omega⟩
      rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hR : R.card = n - k.val := by
      let e : Fin (n - k.val) ↪ Fin n := ⟨fun x ↦ ⟨k.val + x.val, by omega⟩,
        fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hEq : R = Finset.univ.map e := by
        ext b; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        exact ⟨fun hb ↦ ⟨⟨b.val - k.val, by change k.val ≤ b.val at hb; omega⟩,
          Fin.ext (by change k.val + (b.val - k.val) = b.val; change k.val ≤ b.val at hb; omega)⟩,
          by rintro ⟨x, rfl⟩; change k.val ≤ k.val + x.val; omega⟩
      rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hprod_card : (L ×ˢ R).card = (i.val + 1) * (n - k.val) := by
      rw [Finset.card_product, hL, hR]
    rw [subtreeCountContaining_def, ← hprod_card]
    let interval (a b : Fin n) : Finset (Fin n) :=
      Finset.univ.filter (fun x : Fin n ↦ a ≤ x ∧ x ≤ b)
    refine (Finset.card_bij (fun p _ ↦ interval p.1 p.2) ?_ ?_ ?_).symm
    · intro ⟨a, b⟩ hp; rw [Finset.mem_product] at hp
      have ha : a ≤ i := (Finset.mem_filter.mp hp.1).2
      have hb : k ≤ b := (Finset.mem_filter.mp hp.2).2
      convert Finset.mem_filter.mpr ?_
      rw [mem_subtreeSets_iff, isSubtreeSet_pathGraph_iff]
      refine ⟨⟨a, b, ha.trans (hik.trans hb), fun x ↦ by simp [interval]⟩, ?_⟩
      simp [interval, ha, hik.trans hb, ha.trans hik, hb]
    · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hEq; rw [Finset.mem_product] at hp₁ hp₂
      have hab₁ : a₁ ≤ b₁ := ((Finset.mem_filter.mp hp₁.1).2.trans hik).trans
        (Finset.mem_filter.mp hp₁.2).2
      have hab₂ : a₂ ≤ b₂ := ((Finset.mem_filter.mp hp₂.1).2.trans hik).trans
        (Finset.mem_filter.mp hp₂.2).2
      have ha1 : a₁ ∈ interval a₂ b₂ := hEq ▸ by simp [interval, hab₁]
      have ha2 : a₂ ∈ interval a₁ b₁ := hEq.symm ▸ by simp [interval, hab₂]
      have hb1 : b₁ ∈ interval a₂ b₂ := hEq ▸ by simp [interval, hab₁]
      have hb2 : b₂ ∈ interval a₁ b₁ := hEq.symm ▸ by simp [interval, hab₂]
      simp only [interval, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2 hb1 hb2
      exact Prod.ext (le_antisymm ha2.1 ha1.1) (le_antisymm hb1.2 hb2.2)
    · intro S hS
      have hS' : S ∈ subtreeSets (pathGraph n) ∧ i ∈ S ∧ k ∈ S := by
        simpa only [Finset.mem_filter] using hS
      obtain ⟨hS_mem, hiS, hkS⟩ := hS'
      obtain ⟨a, b, _, hS_iff⟩ := (isSubtreeSet_pathGraph_iff S).mp
        ((mem_subtreeSets_iff).mp hS_mem)
      refine ⟨(a, b), Finset.mem_product.mpr
        ⟨by simp [L, ((hS_iff i).mp hiS).1], by simp [R, ((hS_iff k).mp hkS).2]⟩, ?_⟩
      ext x; simp [interval, hS_iff x]
  have htot := subtreeCountAt_eq_containing_add_avoiding (pathGraph n) i k
  rw [subtreeCountAt_pathGraph, hcont] at htot
  have hle : i.val ≤ k.val := hik
  have hkn : k.val ≤ n := by omega
  have hsub : (i.val + 1) * (n - i.val) =
      (i.val + 1) * (n - k.val) + (i.val + 1) * (k.val - i.val) := by
    zify [hle, hkn, show i.val ≤ n by omega]; ring
  exact ⟨by omega, hcont⟩

/-- Closed-form rooted subtree count on `pathStarTree d r k` at `Sum.inl i` (`i ≤ k`). -/
private lemma subtreeCountAt_pathStarTree_inl_of_le (d r : ℕ) {i k : Fin (d + 1)} (hik : i ≤ k) :
    subtreeCountAt (pathStarTree d r k) (Sum.inl i) =
      (i.val + 1) * (k.val - i.val) + (i.val + 1) * (d + 1 - k.val) * 2 ^ r := by
  have hiso := Iso.subtreeCountAt_eq (pathStarTreeIsoWedge d r k) (Sum.inl i)
  change subtreeCountAt (pathStarTree d r k) (Sum.inl i) =
    subtreeCountAt (wedgeGraph (pathGraph (d + 1)) (starGraph (none : Option (Fin r))) k none)
      (Sum.inl i) at hiso
  rw [hiso, subtreeCountAt_wedgeGraph_inl,
    (subtreeCount_pathGraph_avoiding_and_containing hik).1,
    (subtreeCount_pathGraph_avoiding_and_containing hik).2,
    subtreeCountAt_starGraph_center]
  simp

end WitnessHelpers

/-! ### 2. Formalized Errata Counterexamples (`arXiv:1204.6152v1`) -/

section ErrataCounterexamples

/-- **Erratum 1 (Theorem 1.2, `MS.tex` line 186)**: at `n = 4, d = 3`, `pathStarTree 3 0 ⟨1, _⟩`
is a `4`-vertex tree of diameter `3` with `subtreeCount = 10`, whereas the printed product
formula evaluates to `9 ≠ 10` (the second term should be a sum rather than a product). -/
theorem erratum_thm1_2_product_vs_sum :
    let T := pathStarTree 3 0 ⟨1, by omega⟩
    T.IsTree ∧
      Fintype.card (PathStarVert 3 0) = 4 ∧
      T.diam = 3 ∧
      subtreeCount T = 10 ∧
      2 ^ (4 - 3 - 1) * (3 / 2 + 1) * ((3 + 1) / 2 + 1) +
        (3 / 2 + 1).choose 2 * ((3 + 1) / 2 + 1).choose 2 + (4 - 3 - 1) = 9 ∧
      subtreeCount T ≠ 9 ∧
      2 ^ (4 - 3 - 1) * (3 / 2 + 1) * ((3 + 1) / 2 + 1) +
        ((3 / 2 + 1).choose 2 + ((3 + 1) / 2 + 1).choose 2) + (4 - 3 - 1) = 10 := by
  intro T
  have hcount : subtreeCount T = 10 := by
    rw [Iso.subtreeCount_eq (pathStarTreeThreeZeroIsoPathFour ⟨1, by omega⟩),
      subtreeCount_pathGraph]
    decide
  refine ⟨isTree_pathStarTree 3 0 ⟨1, by omega⟩, card_pathStarVert 3 0,
    diam_pathStarTree 3 0 ⟨1, by omega⟩ (Or.inl rfl), hcount, by decide, ?_, by decide⟩
  omega

/-- **Erratum 2 (Theorem 1.3(iii), `MS.tex` line 223)**: at `p = 3, q = 3, n = 6`, the extremal
graph `P_5(0, 1)` (`dumbbellTree 5 0 1`) is a `6`-vertex tree with `(3, 3)`-bipartition and
`subtreeCount = 21`, whereas the printed formula evaluates to `18 ≠ 21` (and with both floor
exponents set to `0` evaluates to `13 ≠ 21`; the spine terms should use `2p - 2` rather than
`2p - 1` and `\binom{2p - 2}{2}` rather than `\binom{n - 2p + 1}{2}`). -/
theorem erratum_thm1_3_iii_binomial :
    let T := dumbbellTree 5 0 1
    T.IsTree ∧
      Fintype.card (DumbbellVert 5 0 1) = 6 ∧
      HasBipartitionSize T 3 3 ∧
      subtreeCount T = 21 ∧
      (2 * 3 - 1) * (2 ^ ((6 - 2 * 3 + 1) / 2) + 2 ^ ((6 - 2 * 3 + 1 + 1) / 2)) +
        (6 - 2 * 3 + 1).choose 2 + 2 ^ (6 - 2 * 3 + 1) + (6 - 2 * 3 + 1) = 18 ∧
      (2 * 3 - 1) * (2 ^ 0 + 2 ^ 0) +
        (6 - 2 * 3 + 1).choose 2 + 2 ^ (6 - 2 * 3 + 1) + (6 - 2 * 3 + 1) = 13 ∧
      subtreeCount T ≠ 18 ∧
      subtreeCount T ≠ 13 ∧
      (2 * 3 - 2) * (2 ^ ((6 - 2 * 3 + 1) / 2) + 2 ^ ((6 - 2 * 3 + 1 + 1) / 2)) +
        (2 * 3 - 2).choose 2 + 2 ^ (6 - 2 * 3 + 1) + (6 - 2 * 3 + 1) = 21 := by
  intro T
  have hbip : HasBipartitionSize T 3 3 := by
    simpa [T] using hasBipartitionSize_dumbbellTree_odd (p := 3) (by omega) 0 1
  have hcount : subtreeCount T = 21 := by
    rw [Iso.subtreeCount_eq dumbbellTreeFiveZeroOneIsoPathSix, subtreeCount_pathGraph]
    decide
  refine ⟨isTree_dumbbellTree (by omega) 0 1, card_dumbbellVert 5 0 1, hbip, hcount,
    by decide, by decide, ?_, ?_, by decide⟩
  · omega
  · omega

/-- **Erratum 3 (Theorem 1.4, `MS.tex` lines 228–251)**: at `q = 2`, the denominator
`2 ^ (q - 2) - 1` vanishes (`2 ^ 0 - 1 = 0`). At `n = 1, q = 2`, `qAryCaterpillar 1 2` is a
complete `2`-ary tree with `1` non-leaf vertex and `subtreeCount = 6`; at `n = 2, q = 2`,
`qAryCaterpillar 2 2` has `subtreeCount = 10` while the `ℕ`-truncated closed form gives
`5 ≠ 10`. -/
theorem erratum_thm1_4_q_eq_two :
    IsCompleteQAryTree (qAryCaterpillar 1 2) 1 2 ∧
      subtreeCount (qAryCaterpillar 1 2) = 6 ∧
      2 ^ (2 - 2) - 1 = 0 ∧
      IsCompleteQAryTree (qAryCaterpillar 2 2) 2 2 ∧
      subtreeCount (qAryCaterpillar 2 2) = 10 ∧
      (2 ^ (2 - 2) * (2 ^ (2 - 1) - 1) ^ 2 * (2 ^ ((2 - 1) * (2 - 2)) - 1)) /
        ((2 ^ (2 - 2) - 1) ^ 2) + (2 ^ 2 + 2 * 2 - 3 * 2 + 3) -
        (2 - 1) / (2 ^ (2 - 2) - 1) = 5 := by
  have hc1 : subtreeCount (qAryCaterpillar 1 2) = 6 := by
    rw [Iso.subtreeCount_eq (qAryCatTwoIsoPath 1), subtreeCount_pathGraph]; decide
  have hc2 : subtreeCount (qAryCaterpillar 2 2) = 10 := by
    rw [Iso.subtreeCount_eq (qAryCatTwoIsoPath 2), subtreeCount_pathGraph]; decide
  exact ⟨isCompleteQAryTree_qAryCaterpillar 1 (by omega), hc1, by decide,
    isCompleteQAryTree_qAryCaterpillar 2 (by omega), hc2, by decide⟩

/-- **Erratum 4 (Lemma 2.10, `MS.tex` lines 401–406)**: on `T = pathStarTree 4 4 ⟨2, _⟩`
(`P_5` with `4` pendant leaves attached to `v_2`), along the path `P_3 = v_0 v_1 v_2`
(`p.length = 2`, `v_2` non-leaf), `f_T(v_0) = 50 < 98 = f_T(v_1) < 144 = f_T(v_2)`, so no
interior vertex `i ∈ {1}` satisfies `f_T(v_i) ≥ f_T(v_{i+1})`. -/
theorem erratum_lem2_10_nonleaf_endpoints :
    let T := pathStarTree 4 4 ⟨2, by omega⟩
    T.IsTree ∧
      ¬ T.IsLeaf (Sum.inl ⟨2, by omega⟩) ∧
      subtreeCountAt T (Sum.inl ⟨0, by omega⟩) = 50 ∧
      subtreeCountAt T (Sum.inl ⟨1, by omega⟩) = 98 ∧
      subtreeCountAt T (Sum.inl ⟨2, by omega⟩) = 144 ∧
      subtreeCountAt T (Sum.inl ⟨0, by omega⟩) < subtreeCountAt T (Sum.inl ⟨1, by omega⟩) ∧
      subtreeCountAt T (Sum.inl ⟨1, by omega⟩) < subtreeCountAt T (Sum.inl ⟨2, by omega⟩) := by
  intro T
  have hT : T.IsTree := isTree_pathStarTree 4 4 ⟨2, by omega⟩
  have hnl2 : ¬ T.IsLeaf (Sum.inl ⟨2, by omega⟩) := by
    intro h
    have hadj3 : T.Adj (Sum.inl ⟨2, by omega⟩) (Sum.inl ⟨3, by omega⟩) := Or.inl rfl
    have hadj1 : T.Adj (Sum.inl ⟨2, by omega⟩) (Sum.inl ⟨1, by omega⟩) := Or.inr rfl
    have heq := h.eq_of_adj hadj3 hadj1
    simp at heq
  have hf0 : subtreeCountAt T (Sum.inl ⟨0, by omega⟩) = 50 := by
    rw [subtreeCountAt_pathStarTree_inl_of_le 4 4 (show (⟨0, by omega⟩ : Fin 5) ≤ ⟨2, by omega⟩
      from by decide)]
    decide
  have hf1 : subtreeCountAt T (Sum.inl ⟨1, by omega⟩) = 98 := by
    rw [subtreeCountAt_pathStarTree_inl_of_le 4 4 (show (⟨1, by omega⟩ : Fin 5) ≤ ⟨2, by omega⟩
      from by decide)]
    decide
  have hf2 : subtreeCountAt T (Sum.inl ⟨2, by omega⟩) = 144 := by
    rw [subtreeCountAt_pathStarTree_inl_of_le 4 4 (show (⟨2, by omega⟩ : Fin 5) ≤ ⟨2, by omega⟩
      from by decide)]
    decide
  refine ⟨hT, hnl2, hf0, hf1, hf2, ?_, ?_⟩ <;> omega

/-- Boundary classification at `(p, q) = (2, 2)` (`n = 4`): every `4`-vertex tree with a
`(2, 2)`-bipartition is isomorphic to `D(2, 2)` (`doubleStarTree 2 2`), so the class
`\mathscr{P}_4^{2,2} \setminus \{D(2, 2)\}` in Theorem 1.3(ii) is empty at `p = q = 2`. -/
theorem IsTree.nonempty_iso_doubleStarTree_two_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 4) (hbip : HasBipartitionSize T 2 2) :
    Nonempty (T ≃g doubleStarTree 2 2) := by
  have hmin : 10 ≤ subtreeCount T := by
    have h := IsTree.choose_le_subtreeCount hT
    rw [hcard] at h
    exact (by decide : (4 + 1).choose 2 = 10) ▸ h
  have hmax : subtreeCount T ≤ subtreeCount (doubleStarTree 2 2) :=
    IsTree.subtreeCount_le_doubleStarTree hT hcard hbip (by omega) le_rfl rfl
  have hd : subtreeCount (doubleStarTree 2 2) = 10 := by
    rw [subtreeCount_doubleStarTree (by omega) (by omega)]
    decide
  exact (IsTree.subtreeCount_eq_doubleStarTree_iff hT hcard hbip (by omega) le_rfl rfl).mp
    (by omega)

/-- **Erratum 5 (Theorem 1.3(ii), `MS.tex` lines 198–200 & 218–221)**: Theorem 1.3(ii) states
`q ≥ p ≥ 2` for `B(p, q)` maximizing `F(T)` over `\mathscr{P}_n^{p,q} \setminus \{D(p, q)\}`,
without excluding `(p, q) = (2, 2)` (`n = 4`). At `p = q = 2`, `B(2, 2)`
(`secondDoubleStarTree 2 2`) is a `4`-vertex tree with a `(2, 2)`-bipartition that is isomorphic
to both `P_4` (`pathGraph 4`) and `D(2, 2)` (`doubleStarTree 2 2`), and every `4`-vertex tree `T`
with a `(2, 2)`-bipartition is isomorphic to `D(2, 2)`, so `\mathscr{P}_4^{2,2} \setminus
\{D(2, 2)\}` is empty and does not contain `B(2, 2)`. -/
theorem erratum_thm1_3_ii_p_eq_q_eq_two :
    (secondDoubleStarTree 2 2).IsTree ∧
      Fintype.card (SecondDoubleStarVert 2 2) = 4 ∧
      HasBipartitionSize (secondDoubleStarTree 2 2) 2 2 ∧
      Nonempty (secondDoubleStarTree 2 2 ≃g pathGraph 4) ∧
      Nonempty (secondDoubleStarTree 2 2 ≃g doubleStarTree 2 2) ∧
      ∀ {V : Type*} [Fintype V] (T : SimpleGraph V),
        T.IsTree → Fintype.card V = 4 → HasBipartitionSize T 2 2 →
          Nonempty (T ≃g doubleStarTree 2 2) := by
  have hT : (secondDoubleStarTree 2 2).IsTree := isTree_secondDoubleStarTree 2 2
  have hcard : Fintype.card (SecondDoubleStarVert 2 2) = 4 :=
    card_secondDoubleStarVert le_rfl le_rfl
  have hbip : HasBipartitionSize (secondDoubleStarTree 2 2) 2 2 :=
    hasBipartitionSize_secondDoubleStarTree le_rfl le_rfl
  have hiso_path : Nonempty (secondDoubleStarTree 2 2 ≃g pathGraph 4) := by
    have hcnt : subtreeCount (secondDoubleStarTree 2 2) =
        (Fintype.card (SecondDoubleStarVert 2 2) + 1).choose 2 := by
      rw [subtreeCount_secondDoubleStarTree le_rfl le_rfl, hcard]
      decide
    have hp := (IsTree.subtreeCount_eq_choose_iff_iso_pathGraph hT).mp hcnt
    rwa [hcard] at hp
  exact ⟨hT, hcard, hbip, hiso_path,
    IsTree.nonempty_iso_doubleStarTree_two_two hT hcard hbip,
    fun {_} _ T hT' hcard' hbip' ↦ IsTree.nonempty_iso_doubleStarTree_two_two hT' hcard' hbip'⟩

end ErrataCounterexamples

end Papers.arxiv_1204_6152
