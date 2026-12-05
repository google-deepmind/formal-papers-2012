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
# Extremal Subtree Upper Bound for Trees with Prescribed Leaves (`T_n^k`)

Formalizes Section 3 (`Theorem 1.1(i)`) of Li and Wang, *Further analysis on the total number of
subtrees of trees* (`arXiv:1204.6152v1`):

- Exact subtree counts of general spiders `spiderGraph l` and balanced spiders `balancedSpider n k`
  (`T_n^k`).
- Extremal maximization and uniqueness of `balancedSpider n k` among `n`-vertex trees with `k`
  leaves (`2 ≤ k ≤ n - 1`), via branch rerouting (`IsTree.subtreeCount_lt_rerouteEdges_or`) and
  path-attachment monotonicity (`subtreeCount_attachToPath_strictMono`).

See `Papers.arxiv_1204_6152.DumbbellExtremal` for `Claim 2` and `Theorem 1.1(ii)` (the extremal
lower bound attained by `P_{n-k}(⌊k/2⌋, ⌈k/2⌉)`).

## Main declarations

- `subtreeCount_spiderGraph`, `subtreeCount_balancedSpider`, `subtreeCount_balancedSpider_of_eq`
- `IsTree.subtreeCount_le_balancedSpider`, `IsTree.subtreeCount_eq_balancedSpider_iff`

## Source correspondence

Corresponds to Theorem 1.1(i) and Section 3 of
`MS.tex` (`arXiv:1204.6152v1`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6152

open SimpleGraph

/-! ### 1. Exact Subtree Counts of Spider Graphs and Balanced Spiders `T_n^k` -/

section SpiderCount

/-- Splitting off the last arm of `spiderGraph l` on `Fin (k + 1)` expresses it as the wedge of
`spiderGraph (Fin.init l)` at `none` and `pathGraph (l (Fin.last k) + 1)` at `0`. -/
private def spiderGraphSnocIso {k : ℕ} (l : Fin (k + 1) → ℕ) :
    spiderGraph l ≃g
      wedgeGraph (spiderGraph (Fin.init l)) (pathGraph (l (Fin.last k) + 1)) none 0 where
  toEquiv :=
    { toFun := fun
        | none => Sum.inl none
        | some ⟨i, m⟩ =>
          if hi : i.val < k then Sum.inl (some ⟨⟨i.val, hi⟩, m⟩)
          else
            have hlast : i = Fin.last k :=
              Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
            Sum.inr ⟨⟨m.val + 1, by subst hlast; omega⟩, by simp [Fin.ext_iff]⟩
      invFun := fun
        | Sum.inl none => none
        | Sum.inl (some ⟨i, m⟩) => some ⟨i.castSucc, m⟩
        | Sum.inr ⟨m, hm⟩ =>
          have hm0 : m.val ≠ 0 := fun h ↦ hm (Fin.ext h)
          some ⟨Fin.last k, ⟨m.val - 1, by omega⟩⟩
      left_inv := fun
        | none => rfl
        | some ⟨i, m⟩ => by
          by_cases hi : i.val < k
          · simp [hi, Fin.castSucc_mk]
          · have hlast : i = Fin.last k :=
              Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
            subst hlast
            simp [Fin.val_last]
      right_inv := fun
        | Sum.inl none => rfl
        | Sum.inl (some ⟨i, m⟩) => by simp [i.isLt]
        | Sum.inr ⟨m, hm⟩ => by
          have hm0 : m.val ≠ 0 := fun h ↦ hm (Fin.ext h)
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq]
          exact Fin.ext (by dsimp; omega) }
  map_rel_iff' {x y} := by
    rw [wedgeGraph_adj]
    rcases x with _ | ⟨i₁, m₁⟩ <;> rcases y with _ | ⟨i₂, m₂⟩
    · simp
    · by_cases h₂ : i₂.val < k
      · simp [h₂, spiderGraph_adj_none_some]
      · have hl₂ : i₂ = Fin.last k :=
          Fin.ext (by simp only [Fin.val_last]; have := i₂.isLt; omega)
        subst hl₂; simp [Fin.val_last, spiderGraph_adj_none_some, pathGraph_adj]
    · by_cases h₁ : i₁.val < k
      · simp [h₁, spiderGraph_adj_some_none]
      · have hl₁ : i₁ = Fin.last k :=
          Fin.ext (by simp only [Fin.val_last]; have := i₁.isLt; omega)
        subst hl₁; simp [Fin.val_last, spiderGraph_adj_some_none, pathGraph_adj]
    · by_cases h₁ : i₁.val < k <;> by_cases h₂ : i₂.val < k
      · simp [h₁, h₂, spiderGraph_adj_some_some, Fin.ext_iff]
      · have hl₂ : i₂ = Fin.last k :=
          Fin.ext (by simp only [Fin.val_last]; have := i₂.isLt; omega)
        subst hl₂
        simp [h₁, spiderGraph_adj_some_some, Fin.ext_iff]
        omega
      · have hl₁ : i₁ = Fin.last k :=
          Fin.ext (by simp only [Fin.val_last]; have := i₁.isLt; omega)
        subst hl₁
        simp [h₂, spiderGraph_adj_some_some, Fin.ext_iff]
        omega
      · have hl₁ : i₁ = Fin.last k :=
          Fin.ext (by simp only [Fin.val_last]; have := i₁.isLt; omega)
        have hl₂ : i₂ = Fin.last k :=
          Fin.ext (by simp only [Fin.val_last]; have := i₂.isLt; omega)
        subst hl₁ hl₂
        simp [pathGraph_adj, spiderGraph_adj_some_some]

/-- Simultaneous evaluation of `f_{spiderGraph l}(none)` and `F(spiderGraph l)`. -/
private lemma subtreeCountAt_and_subtreeCount_spiderGraph :
    ∀ (k : ℕ) (l : Fin k → ℕ),
      subtreeCountAt (spiderGraph l) none = (∏ i : Fin k, (l i + 1)) ∧
        subtreeCount (spiderGraph l) =
          (∏ i : Fin k, (l i + 1)) + ∑ i : Fin k, (l i + 1).choose 2
  | 0, l => by
    have h1 : subtreeCountAt (spiderGraph l) none = 1 := subtreeCountAt_of_subsingleton _ _
    have h2 : subtreeCount (spiderGraph l) = 1 := subtreeCount_of_subsingleton _
    simp [h1, h2]
  | k + 1, l => by
    obtain ⟨ihAt, ihTot⟩ := subtreeCountAt_and_subtreeCount_spiderGraph k (Fin.init l)
    let e := spiderGraphSnocIso l
    let m := l (Fin.last k)
    have hAt : subtreeCountAt (spiderGraph l) none =
        subtreeCountAt (spiderGraph (Fin.init l)) none *
          subtreeCountAt (pathGraph (m + 1)) (0 : Fin (m + 1)) := by
      rw [Iso.subtreeCountAt_eq e none]
      exact subtreeCountAt_wedgeGraph_root _ _ none (0 : Fin (m + 1))
    have hW := subtreeCount_wedgeGraph (spiderGraph (Fin.init l)) (pathGraph (m + 1))
      none (0 : Fin (m + 1))
    rw [← Iso.subtreeCount_eq e] at hW
    have hP_at : subtreeCountAt (pathGraph (m + 1)) (0 : Fin (m + 1)) = m + 1 := by
      rw [subtreeCountAt_pathGraph]; simp
    have hP_tot : subtreeCount (pathGraph (m + 1)) = (m + 1) + (m + 1).choose 2 := by
      rw [subtreeCount_pathGraph, show m + 1 + 1 = m + 2 by omega, Nat.choose_succ_succ,
        Nat.choose_one_right, add_comm]
    rw [hP_at, ihAt] at hAt
    rw [hP_at, hP_tot, ihAt, ihTot] at hW
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    refine ⟨hAt, by dsimp [Fin.init, m] at hAt hW ⊢; omega⟩

/-- Exact subtree count of `spiderGraph l`: `∏ i, (l i + 1) + ∑ i, (l i + 1).choose 2`. -/
theorem subtreeCount_spiderGraph {k : ℕ} (l : Fin k → ℕ) :
    subtreeCount (spiderGraph l) =
      (∏ i : Fin k, (l i + 1)) + ∑ i : Fin k, (l i + 1).choose 2 :=
  (subtreeCountAt_and_subtreeCount_spiderGraph k l).2

/-- Exact subtree count of the balanced spider `T_n^k = balancedSpider n k` (`1 ≤ k`). -/
theorem subtreeCount_balancedSpider {n k : ℕ} (hk : 1 ≤ k) :
    subtreeCount (balancedSpider n k) =
      ((n - 1) / k + 1) ^ (k - (n - 1) % k) *
          ((n - 1 + k - 1) / k + 1) ^ ((n - 1) % k) +
        (k - (n - 1) % k) * ((n - 1) / k + 1).choose 2 +
        ((n - 1) % k) * ((n - 1 + k - 1) / k + 1).choose 2 := by
  rw [balancedSpider_def, subtreeCount_spiderGraph]
  let q := (n - 1) / k
  let r := (n - 1) % k
  let c := (n - 1 + k - 1) / k
  have hrk : r < k := Nat.mod_lt _ (by omega)
  have hceil : ∀ x : Fin k, x.val < r → c + 1 = q + 2 := fun x hx ↦ by
    have hr_pos : 1 ≤ r := by omega
    have hdiv : (n - 1 + k - 1) / k = q + 1 := by
      have h1 : n - 1 + k - 1 = (r + k - 1) + k * q := by
        have := Nat.div_add_mod (n - 1) k; dsimp [q, r]; omega
      rw [h1, Nat.add_mul_div_left _ _ (by omega),
        show (r + k - 1) / k = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
      omega
    dsimp [c]; omega
  let S := Finset.univ.filter (fun x : Fin k ↦ x.val < r)
  have hScard : S.card = r := by
    let emb : Fin r ↪ Fin k := ⟨fun i ↦ ⟨i.val, lt_trans i.2 hrk⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hEq : S = Finset.univ.map emb := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hScompl : (Finset.univ \ S).card = k - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hScard]
  have hprod : (∏ x : Fin k, (balancedLegLengths n k x + 1)) =
      (q + 1) ^ (k - r) * (c + 1) ^ r := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    have h1 : ∏ x ∈ S, (balancedLegLengths n k x + 1) = (c + 1) ^ r := by
      rw [← hScard, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx' : x.val < r := (Finset.mem_filter.mp hx).2
      have hceil' := hceil x hx'
      rw [balancedLegLengths_apply]; dsimp [q, r, c] at hceil' ⊢
      have hx'' : x.val < (n - 1) % k := hx'
      simp only [hx'', ↓reduceIte]
      exact hceil'.symm
    have h2 : ∏ x ∈ Finset.univ \ S, (balancedLegLengths n k x + 1) = (q + 1) ^ (k - r) := by
      rw [← hScompl, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx' : ¬ x.val < r := by simpa [S] using hx
      rw [balancedLegLengths_apply]; dsimp [q, r]
      have hx'' : ¬ x.val < (n - 1) % k := hx'
      simp only [hx'', ↓reduceIte, add_zero]
    rw [h1, h2, mul_comm]
  have hsum : (∑ x : Fin k, (balancedLegLengths n k x + 1).choose 2) =
      (k - r) * (q + 1).choose 2 + r * (c + 1).choose 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    have h1 : ∑ x ∈ S, (balancedLegLengths n k x + 1).choose 2 = r * (c + 1).choose 2 := by
      rw [← hScard, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x.val < r := (Finset.mem_filter.mp hx).2
      have hceil' := hceil x hx'
      rw [balancedLegLengths_apply]; dsimp [q, r, c] at hceil' ⊢
      have hx'' : x.val < (n - 1) % k := hx'
      simp only [hx'', ↓reduceIte]
      exact congrArg (Nat.choose · 2) hceil'.symm
    have h2 : ∑ x ∈ Finset.univ \ S, (balancedLegLengths n k x + 1).choose 2 =
        (k - r) * (q + 1).choose 2 := by
      rw [← hScompl, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : ¬ x.val < r := by simpa [S] using hx
      rw [balancedLegLengths_apply]; dsimp [q, r]
      have hx'' : ¬ x.val < (n - 1) % k := hx'
      simp only [hx'', ↓reduceIte, add_zero]
    rw [h1, h2, add_comm]
  rw [hprod, hsum, add_assoc]

/-- Parameterized subtree count of `balancedSpider n k` with `i + j = k` and
`n - 1 = k * ((n - 1) / k) + j`. -/
theorem subtreeCount_balancedSpider_of_eq {n k i j : ℕ} (hk : 1 ≤ k) (hij : i + j = k)
    (hn : n - 1 = k * ((n - 1) / k) + j) :
    subtreeCount (balancedSpider n k) =
      ((n - 1) / k + 1) ^ i * ((n - 1 + k - 1) / k + 1) ^ j +
        i * ((n - 1) / k + 1).choose 2 +
        j * ((n - 1 + k - 1) / k + 1).choose 2 := by
  have hmod : (n - 1) % k = j := by
    have := Nat.div_add_mod (n - 1) k
    omega
  have hi : k - j = i := by omega
  rw [subtreeCount_balancedSpider hk, hmod, hi]

end SpiderCount

/-! ### 2. Theorem 1.1(i): Extremal Maximization and Uniqueness of `T_n^k` -/

section SpiderExtremal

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

/-- Viewing `spiderGraph l` as attaching the remaining `k - 2` arms to position `l i₀` of the path
formed by legs `i₀` and `j₀` (`i₀ ≠ j₀`). -/
private def spiderGraphAttachIso {k : ℕ} (l : Fin k → ℕ) {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀) :
    spiderGraph l ≃g
      attachToPath (spiderGraph fun r : {r : Fin k // r ≠ i₀ ∧ r ≠ j₀} ↦ l r.1)
        none (l i₀ + l j₀ + 1) ⟨l i₀, by omega⟩ where
  toEquiv :=
    { toFun := fun
        | none => Sum.inl ⟨l i₀, by omega⟩
        | some ⟨i, m⟩ =>
          if hi : i = i₀ then Sum.inl ⟨l i₀ - 1 - m.val, by have := m.isLt; omega⟩
          else if hj : i = j₀ then Sum.inl ⟨l i₀ + 1 + m.val, by subst hj; have := m.isLt; omega⟩
          else Sum.inr ⟨some ⟨⟨i, ⟨hi, hj⟩⟩, m⟩, Option.some_ne_none _⟩
      invFun := fun
        | Sum.inl p =>
          if hp1 : p.val < l i₀ then some ⟨i₀, ⟨l i₀ - 1 - p.val, by omega⟩⟩
          else if hp2 : p.val = l i₀ then none
          else some ⟨j₀, ⟨p.val - (l i₀ + 1), by have := p.isLt; omega⟩⟩
        | Sum.inr ⟨none, h⟩ => (h rfl).elim
        | Sum.inr ⟨some ⟨r, m⟩, _⟩ => some ⟨r.1, m⟩
      left_inv := fun
        | none => by simp
        | some ⟨i, m⟩ => by
          by_cases hi : i = i₀
          · subst hi; have := m.isLt
            simp only [↓reduceDIte, show l i - 1 - m.val < l i by omega, Option.some.injEq]
            exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
          · by_cases hj : i = j₀
            · subst hj; have := m.isLt
              simp only [hi, ↓reduceDIte, show ¬ l i₀ + 1 + m.val < l i₀ by omega,
                show l i₀ + 1 + m.val ≠ l i₀ by omega, Option.some.injEq]
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
            · simp [hi, hj]
      right_inv := fun
        | Sum.inl p => by
          by_cases hp1 : p.val < l i₀
          · simp only [hp1, ↓reduceDIte, Sum.inl.injEq]
            exact Fin.ext (by dsimp; omega)
          · by_cases hp2 : p.val = l i₀
            · simp only [hp2, Nat.lt_irrefl, ↓reduceDIte, Sum.inl.injEq]
              exact Fin.ext hp2.symm
            · have := p.isLt
              simp only [hp1, hp2, ↓reduceDIte, hij.symm, Sum.inl.injEq]
              exact Fin.ext (by dsimp; omega)
        | Sum.inr ⟨none, h⟩ => (h rfl).elim
        | Sum.inr ⟨some ⟨r, m⟩, _⟩ => by simp [r.2.1, r.2.2] }
  map_rel_iff' {x y} := by
    rw [attachToPath_def, wedgeGraph_adj]
    rcases x with _ | ⟨i₁, m₁⟩ <;> rcases y with _ | ⟨i₂, m₂⟩
    · simp
    · by_cases h₂ : i₂ = i₀
      · subst h₂; have := m₂.isLt
        simp [pathGraph_adj, spiderGraph_adj_none_some]
        omega
      · by_cases h₂' : i₂ = j₀
        · subst h₂'; have := m₂.isLt
          simp [h₂, pathGraph_adj, spiderGraph_adj_none_some]
          omega
        · simp [h₂, h₂', spiderGraph_adj_none_some]
    · by_cases h₁ : i₁ = i₀
      · subst h₁; have := m₁.isLt
        simp [pathGraph_adj, spiderGraph_adj_some_none]
        omega
      · by_cases h₁' : i₁ = j₀
        · subst h₁'; have := m₁.isLt
          simp [h₁, pathGraph_adj, spiderGraph_adj_some_none]
          omega
        · simp [h₁, h₁', spiderGraph_adj_some_none]
    · by_cases h₁ : i₁ = i₀ <;> by_cases h₂ : i₂ = i₀
      · have hm₁ : m₁.val < l i₀ := h₁ ▸ m₁.isLt
        have hm₂ : m₂.val < l i₀ := h₂ ▸ m₂.isLt
        dsimp; simp only [h₁, h₂, ↓reduceDIte]
        simp only [pathGraph_adj, spiderGraph_adj_some_some, h₁, h₂, true_and]
        exact ⟨by omega, by omega⟩
      · by_cases h₂' : i₂ = j₀
        · subst h₁; subst h₂'
          have hm₁ : m₁.val < l i₁ := m₁.isLt
          dsimp; simp only [hij.symm, ↓reduceDIte, pathGraph_adj,
            spiderGraph_adj_some_some, hij, false_and, iff_false]
          exact fun h ↦ by omega
        · have hm₁ : m₁.val < l i₀ := h₁ ▸ m₁.isLt
          dsimp; simp only [h₁, h₂, h₂', ↓reduceDIte]
          simp [spiderGraph_adj_some_some, h₁, Fin.ext_iff]
          omega
      · by_cases h₁' : i₁ = j₀
        · subst h₁'; subst h₂
          have hm₂ : m₂.val < l i₂ := m₂.isLt
          dsimp; simp only [↓reduceDIte, pathGraph_adj,
            spiderGraph_adj_some_some, hij.symm, false_and, iff_false]
          exact fun h ↦ by omega
        · have hm₂ : m₂.val < l i₀ := h₂ ▸ m₂.isLt
          dsimp; simp only [h₁, h₂, h₁', ↓reduceDIte]
          simp [spiderGraph_adj_some_some, h₂, Fin.ext_iff]
          omega
      · by_cases h₁' : i₁ = j₀ <;> by_cases h₂' : i₂ = j₀
        · have hm₁ : m₁.val < l j₀ := h₁' ▸ m₁.isLt
          have hm₂ : m₂.val < l j₀ := h₂' ▸ m₂.isLt
          dsimp; simp only [h₁', h₂', hij.symm, ↓reduceDIte]
          simp only [pathGraph_adj, spiderGraph_adj_some_some, h₁', h₂', true_and]
          exact ⟨by omega, by omega⟩
        · have hm₁ : m₁.val < l j₀ := h₁' ▸ m₁.isLt
          dsimp; simp only [h₁', hij.symm, h₂, h₂', ↓reduceDIte]
          simp [spiderGraph_adj_some_some, h₁', Fin.ext_iff]
          omega
        · have hm₂ : m₂.val < l j₀ := h₂' ▸ m₂.isLt
          dsimp; simp only [h₁, h₁', h₂', hij.symm, ↓reduceDIte]
          simp [spiderGraph_adj_some_some, h₂', Fin.ext_iff]
          omega
        · simp [h₁, h₂, h₁', h₂', spiderGraph_adj_some_some, Subtype.ext_iff]

/-- Balancing two legs of a spider (`l j₀ + 2 ≤ l i₀`) strictly increases `subtreeCount`. -/
private lemma subtreeCount_spiderGraph_lt_balance {k : ℕ} (hk : 3 ≤ k) {l : Fin k → ℕ}
    (hl : ∀ i, 0 < l i) {i₀ j₀ : Fin k} (hab : l j₀ + 2 ≤ l i₀) :
    subtreeCount (spiderGraph l) <
      subtreeCount
        (spiderGraph (Function.update (Function.update l i₀ (l i₀ - 1)) j₀ (l j₀ + 1))) := by
  have hij : i₀ ≠ j₀ := fun h ↦ by subst h; omega
  let l' := Function.update (Function.update l i₀ (l i₀ - 1)) j₀ (l j₀ + 1)
  let Rest := {r : Fin k // r ≠ i₀ ∧ r ≠ j₀}
  let H := spiderGraph (fun r : Rest ↦ l r.1)
  have hH_tree : H.IsTree := isTree_spiderGraph _
  have hRest_ne : Nonempty Rest := by
    have hcard : 2 < (Finset.univ : Finset (Fin k)).card := by simp; omega
    obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({i₀, j₀} : Finset (Fin k))) (t := Finset.univ)
      (by rw [Finset.card_pair hij]; exact hcard)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact ⟨⟨r, hr⟩⟩
  have hH_card : 2 ≤ Fintype.card (Option (Σ r : Rest, Fin (l r.1))) := by
    obtain ⟨r⟩ := hRest_ne
    let _ : Nontrivial (Option (Σ r : Rest, Fin (l r.1))) :=
      ⟨⟨none, some ⟨r, ⟨0, hl r.1⟩⟩, (Option.some_ne_none _).symm⟩⟩
    exact Fintype.one_lt_card
  let s := l i₀ + l j₀ + 1
  have hs' : l' i₀ + l' j₀ + 1 = s := by
    dsimp [l', s]
    rw [Function.update_of_ne hij, Function.update_self, Function.update_self]
    omega
  have hl'i : l' i₀ = l i₀ - 1 := by
    dsimp [l']; rw [Function.update_of_ne hij, Function.update_self]
  have hRest_eq : (fun r : Rest ↦ l' r.1) = (fun r : Rest ↦ l r.1) := by
    funext r; dsimp [l']
    rw [Function.update_of_ne r.2.2, Function.update_of_ne r.2.1]
  have he1 : subtreeCount (spiderGraph l) =
      subtreeCount (attachToPath H none s ⟨l i₀, by dsimp [s]; omega⟩) :=
    Iso.subtreeCount_eq (spiderGraphAttachIso l hij)
  have he2_aux : ∀ (g : Rest → ℕ) (m : ℕ) (idx : Fin m)
      (hg : g = fun r : Rest ↦ l r.1) (hm : m = s) (hidx : idx.val = l i₀ - 1),
      subtreeCount (attachToPath (spiderGraph g) none m idx) =
        subtreeCount (attachToPath H none s ⟨l i₀ - 1, by dsimp [s]; omega⟩) := by
    rintro g m idx rfl rfl hidx
    exact congrArg (fun p : Fin s ↦ subtreeCount (attachToPath H none s p)) (Fin.ext hidx)
  have he2 : subtreeCount (spiderGraph l') =
      subtreeCount (attachToPath H none s ⟨l i₀ - 1, by dsimp [s]; omega⟩) :=
    (Iso.subtreeCount_eq (spiderGraphAttachIso l' hij)).trans
      (he2_aux _ _ _ hRest_eq hs' hl'i)
  rw [he1, he2, subtreeCount_attachToPath_symm H none s ⟨l i₀, by dsimp [s]; omega⟩,
    subtreeCount_attachToPath_symm H none s ⟨l i₀ - 1, by dsimp [s]; omega⟩]
  have hrev1 : (Fin.rev (⟨l i₀, by dsimp [s]; omega⟩ : Fin s)).val = l j₀ := by
    simp only [Fin.val_rev, s]; omega
  have hrev2 : (Fin.rev (⟨l i₀ - 1, by dsimp [s]; omega⟩ : Fin s)).val = l j₀ + 1 := by
    simp only [Fin.val_rev, s]; omega
  exact subtreeCount_attachToPath_strictMono hH_tree hH_card none _ _
    (by omega) (by dsimp [s]; omega)

/-- Any balanced leg-length vector summing to `n - 1` is a permutation of `balancedLegLengths n k`.
-/
private lemma exists_perm_balancedLegLengths {n k : ℕ} (hk : 1 ≤ k) {l : Fin k → ℕ}
    (hsum : ∑ i : Fin k, l i = n - 1) (hbal : ∀ i j : Fin k, l i ≤ l j + 1) :
    ∃ σ : Fin k ≃ Fin k, balancedLegLengths n k ∘ σ = l := by
  classical
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  let m := Finset.univ.inf' hne l
  obtain ⟨imin, _, hmin_eq⟩ := Finset.exists_mem_eq_inf' hne l
  have hm_le : ∀ i : Fin k, m ≤ l i := fun i ↦ Finset.inf'_le l (Finset.mem_univ i)
  have hle_m1 : ∀ i : Fin k, l i ≤ m + 1 := fun i ↦ by have := hbal i imin; omega
  let A := Finset.univ.filter (fun i : Fin k ↦ l i = m + 1)
  have hsum_A : ∑ i : Fin k, l i = k * m + A.card := by
    have hpt : ∀ i : Fin k, l i = m + if i ∈ A then 1 else 0 := fun i ↦ by
      have h1 := hm_le i; have h2 := hle_m1 i
      by_cases hi : l i = m + 1
      · simp [A, hi]
      · simp [A, hi]; omega
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_boole, Nat.cast_id,
      show (Finset.univ.filter fun i ↦ i ∈ A) = A by ext; simp]
  have hA_lt : A.card < k := by
    by_contra hge
    have hA_eq : A = Finset.univ := Finset.eq_univ_of_card A (by
      have := Finset.card_le_univ A; simp only [Fintype.card_fin] at this ⊢; omega)
    have hmem : imin ∈ A := hA_eq ▸ Finset.mem_univ imin
    have hm1 : l imin = m + 1 := (Finset.mem_filter.mp hmem).2
    omega
  have hm_div : m = (n - 1) / k := by
    rw [← hsum, hsum_A, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt hA_lt, add_zero]
  have hA_mod : A.card = (n - 1) % k := by
    rw [← hsum, hsum_A, Nat.mul_add_mod, Nat.mod_eq_of_lt hA_lt]
  let B := Finset.univ.filter (fun r : Fin k ↦ r.val < (n - 1) % k)
  have hrk : (n - 1) % k < k := Nat.mod_lt _ (by omega)
  have hB_card : B.card = (n - 1) % k := by
    let emb : Fin ((n - 1) % k) ↪ Fin k := ⟨fun i ↦ ⟨i.val, lt_trans i.2 hrk⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hEq : B = Finset.univ.map emb := by
      ext x; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hAB : Fintype.card A = Fintype.card B := by simp [hA_mod, hB_card]
  have hAcBc : Fintype.card ↥(Finset.univ \ A) = Fintype.card ↥(Finset.univ \ B) := by
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hA_mod, hB_card]
  let e1 := Fintype.equivOfCardEq hAB
  let e2 := Fintype.equivOfCardEq hAcBc
  let σ : Fin k ≃ Fin k :=
    { toFun := fun i ↦ if hi : i ∈ A then (e1 ⟨i, hi⟩).1
        else (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
      invFun := fun r ↦ if hr : r ∈ B then (e1.symm ⟨r, hr⟩).1
        else (e2.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i ∈ A
        · simp only [hi, ↓reduceDIte, (e1 ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hnot : (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1 ∉ B :=
            (Finset.mem_sdiff.mp (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2).2
          simp only [hi, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun r ↦ by
        by_cases hr : r ∈ B
        · simp only [hr, ↓reduceDIte, (e1.symm ⟨r, hr⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hnot : (e2.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩⟩).1 ∉ A :=
            (Finset.mem_sdiff.mp (e2.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩⟩).2).2
          simp only [hr, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨σ, funext fun i ↦ ?_⟩
  rw [Function.comp_apply, balancedLegLengths_apply]; dsimp [σ]
  by_cases hi : i ∈ A
  · have hmemB : (e1 ⟨i, hi⟩).1.val < (n - 1) % k := (Finset.mem_filter.mp (e1 ⟨i, hi⟩).2).2
    have hli : l i = m + 1 := (Finset.mem_filter.mp hi).2
    simp only [hi, hmemB, ↓reduceDIte, ↓reduceIte]; omega
  · have hnotB : ¬ (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1.val < (n - 1) % k := by
      have h1 := (Finset.mem_sdiff.mp (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2).2
      simpa [B] using h1
    have h1 := hm_le i; have h2 := hle_m1 i
    have hli : l i ≠ m + 1 := by simpa [A] using hi
    simp only [hi, hnotB, ↓reduceDIte, ↓reduceIte]; omega

/-- Single-step improvement for Theorem 1.1(i): any `n`-vertex tree `T` with `k` leaves
(`2 ≤ k ≤ n - 1`) not isomorphic to `balancedSpider n k` admits a tree `T'` on `V` with `k` leaves
and strictly larger `subtreeCount`. -/
private lemma exists_tree_gt_of_not_iso_balancedSpider {V : Type*} [Fintype V]
    {T : SimpleGraph V} {n k : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n)
    (hleaves : T.leafFinset.card = k) (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    (hnot : ¬ Nonempty (T ≃g balancedSpider n k)) :
    ∃ T' : SimpleGraph V,
      T'.IsTree ∧ T'.leafFinset.card = k ∧ subtreeCount T < subtreeCount T' := by
  classical
  have hcB := card_balancedSpider (by omega : 1 ≤ n) (by omega : 0 < k)
  have hlB := card_leafFinset_balancedSpider hk hkn
  by_cases hk2 : k = 2
  · exact absurd (nonempty_iso_of_card_leafFinset_eq_two hT (isTree_spiderGraph _)
      (hcard.trans hcB.symm) (by omega) (hleaves.trans hk2) (hlB.trans hk2)) hnot
  by_cases hkn1 : k = n - 1
  · exact absurd (nonempty_iso_of_card_leafFinset_eq_pred hT (isTree_spiderGraph _)
      (hcard.trans hcB.symm) (by omega) (by omega) (hlB.trans (by omega))) hnot
  by_cases hstar : T.IsStarlike
  · obtain ⟨r, arms, hpos, ⟨e⟩⟩ := hstar.exists_iso_spiderGraph
    have hcard_arms : 1 + ∑ i : Fin r, arms i = n := by
      have h1 := Fintype.card_congr e.toEquiv
      simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin] at h1
      omega
    have hr2 : 2 ≤ r := by
      by_contra hr_lt
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · simp at hcard_arms; omega
      · have hpos0 : 0 < arms 0 := hpos 0
        have h2 : (spiderGraph arms).leafFinset.card = 2 := by
          let ep : spiderGraph arms ≃g pathGraph (arms 0 + 1) :=
            { toEquiv :=
                { toFun := fun
                    | none => ⟨0, by omega⟩
                    | some ⟨i, m⟩ =>
                      ⟨m.val + 1, by fin_cases i; dsimp at m ⊢; have := m.isLt; omega⟩
                  invFun := fun p ↦
                    if hp : p.val = 0 then none else some ⟨0, ⟨p.val - 1, by omega⟩⟩
                  left_inv := fun
                    | none => by simp
                    | some ⟨i, m⟩ => by fin_cases i; simp
                  right_inv := fun p ↦ by
                    by_cases hp : p.val = 0
                    · simp only [hp, ↓reduceDIte]; exact Fin.ext hp.symm
                    · simp only [hp, ↓reduceDIte]; exact Fin.ext (by dsimp; omega) }
              map_rel_iff' := fun {a b} ↦ by
                rcases a with _ | ⟨i₁, m₁⟩ <;> rcases b with _ | ⟨i₂, m₂⟩
                · simp
                · fin_cases i₂
                  simp only [Equiv.coe_fn_mk, pathGraph_adj, spiderGraph_adj_none_some]
                  dsimp; omega
                · fin_cases i₁
                  simp only [Equiv.coe_fn_mk, pathGraph_adj, spiderGraph_adj_some_none]
                  dsimp; omega
                · fin_cases i₁; fin_cases i₂
                  simp only [Equiv.coe_fn_mk, pathGraph_adj, spiderGraph_adj_some_some, true_and]
                  dsimp; omega }
          have hleaf_p : (pathGraph (arms 0 + 1)).leafFinset =
              {⟨0, by omega⟩, ⟨arms 0, by omega⟩} := by
            ext x
            simp only [mem_leafFinset, isLeaf_iff_degree_eq_one, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]
            rw [← card_neighborFinset_eq_degree]
            by_cases hx0 : x.val = 0
            · have hnb : (pathGraph (arms 0 + 1)).neighborFinset x = {⟨1, by omega⟩} := by
                ext y; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton,
                  Fin.ext_iff]; omega
              simp [hx0, hnb]
            · by_cases hxm : x.val = arms 0
              · have hnb : (pathGraph (arms 0 + 1)).neighborFinset x =
                    {⟨arms 0 - 1, by omega⟩} := by
                  ext y; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton,
                    Fin.ext_iff]; omega
                simp [hxm, hnb]
              · have hsub : ({⟨x.val - 1, by omega⟩, ⟨x.val + 1, by omega⟩} :
                    Finset (Fin (arms 0 + 1))) ⊆ (pathGraph (arms 0 + 1)).neighborFinset x := by
                  intro y hy
                  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hy
                  simp only [mem_neighborFinset, pathGraph_adj]
                  have := x.isLt; omega
                have hne : (⟨x.val - 1, by omega⟩ : Fin (arms 0 + 1)) ≠ ⟨x.val + 1, by omega⟩ := by
                  simp [Fin.ext_iff]
                have h2le : 2 ≤ ((pathGraph (arms 0 + 1)).neighborFinset x).card := by
                  calc 2 = ({⟨x.val - 1, by omega⟩, ⟨x.val + 1, by omega⟩} :
                        Finset (Fin (arms 0 + 1))).card := (Finset.card_pair hne).symm
                    _ ≤ ((pathGraph (arms 0 + 1)).neighborFinset x).card :=
                        Finset.card_le_card hsub
                simp only [hx0, hxm, or_self, iff_false]; omega
          rw [Iso.card_leafFinset_eq ep, hleaf_p,
            Finset.card_pair (by simp [Fin.ext_iff]; omega)]
        rw [Iso.card_leafFinset_eq e, h2] at hleaves; omega
    have hrk : r = k := by
      rw [Iso.card_leafFinset_eq e, card_leafFinset_spiderGraph hr2 hpos] at hleaves
      exact hleaves
    subst hrk
    by_cases hbal : ∀ i j : Fin r, arms i ≤ arms j + 1
    · obtain ⟨σ, hσ⟩ := exists_perm_balancedLegLengths (by omega : 1 ≤ r)
        (by omega : ∑ i : Fin r, arms i = n - 1) hbal
      have hiso : spiderGraph arms ≃g balancedSpider n r := by
        rw [← hσ]; exact spiderGraphIsoOfEquiv σ (balancedLegLengths n r)
      exact absurd ⟨e.trans hiso⟩ hnot
    · push Not at hbal
      obtain ⟨i₀, j₀, hab⟩ := hbal
      let l' := Function.update (Function.update arms i₀ (arms i₀ - 1)) j₀ (arms j₀ + 1)
      have hij : i₀ ≠ j₀ := fun h ↦ by subst h; omega
      have hpos' : ∀ i : Fin r, 0 < l' i := fun i ↦ by
        dsimp [l']
        by_cases hj : i = j₀
        · subst hj; simp
        · rw [Function.update_of_ne hj]
          by_cases hi : i = i₀
          · subst hi; simp; omega
          · rw [Function.update_of_ne hi]; exact hpos i
      have hsum' : ∑ i : Fin r, l' i = n - 1 := by
        have h1 : ∑ i : Fin r, l' i + arms i₀ + arms j₀ =
            ∑ i : Fin r, arms i + (arms i₀ - 1) + (arms j₀ + 1) := by
          dsimp [l']
          have hu1 := Finset.add_sum_erase Finset.univ (Function.update (Function.update arms i₀
            (arms i₀ - 1)) j₀ (arms j₀ + 1)) (Finset.mem_univ j₀)
          rw [Function.update_self] at hu1
          have hu2 := Finset.add_sum_erase (Finset.univ.erase j₀)
            (Function.update arms i₀ (arms i₀ - 1)) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩)
          rw [Function.update_self] at hu2
          have hcongr1 : ∑ x ∈ Finset.univ.erase j₀,
              Function.update (Function.update arms i₀ (arms i₀ - 1)) j₀ (arms j₀ + 1) x =
              ∑ x ∈ Finset.univ.erase j₀, Function.update arms i₀ (arms i₀ - 1) x :=
            Finset.sum_congr rfl fun x hx ↦
              Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
          have hcongr2 : ∑ x ∈ (Finset.univ.erase j₀).erase i₀,
              Function.update arms i₀ (arms i₀ - 1) x =
              ∑ x ∈ (Finset.univ.erase j₀).erase i₀, arms x :=
            Finset.sum_congr rfl fun x hx ↦
              Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
          have ha1 := Finset.add_sum_erase Finset.univ arms (Finset.mem_univ j₀)
          have ha2 := Finset.add_sum_erase (Finset.univ.erase j₀) arms
            (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩)
          omega
        omega
      have hcard' : Fintype.card (Option (Σ i : Fin r, Fin (l' i))) = Fintype.card V := by
        simp [Fintype.card_option, Fintype.card_sigma, hsum', hcard]; omega
      let φ := Fintype.equivOfCardEq hcard'
      let T' := (spiderGraph l').comap φ.symm
      have hiso' : T' ≃g spiderGraph l' :=
        { toEquiv := φ.symm, map_rel_iff' := Iff.rfl }
      refine ⟨T', hiso'.isTree_iff.mpr (isTree_spiderGraph l'), ?_, ?_⟩
      · rw [Iso.card_leafFinset_eq hiso', card_leafFinset_spiderGraph hr2 hpos']
      · rw [Iso.subtreeCount_eq e, Iso.subtreeCount_eq hiso']
        exact subtreeCount_spiderGraph_lt_balance (by omega) hpos hab
  · obtain ⟨u, v, huv, hbu, hbv⟩ := (IsTree.not_isStarlike_iff_exists_ne_branchVertex hT).mp hstar
    have hdu : 3 ≤ T.degree u := isBranchVertex_iff_three_le_degree.mp hbu
    have hdv : 3 ≤ T.degree v := isBranchVertex_iff_three_le_degree.mp hbv
    obtain ⟨w₁, hvw₁, _⟩ := IsTree.existsUnique_neighbor_mem_branchSet hT huv.symm
    obtain ⟨w₂, huw₂, _⟩ := IsTree.existsUnique_neighbor_mem_branchSet hT huv
    have hex1 : ((T.neighborFinset u).erase w₁.1).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ((T.mem_neighborFinset _ _).mpr w₁.2),
        T.card_neighborFinset_eq_degree u]; omega)
    have hex2 : ((T.neighborFinset v).erase w₂.1).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ((T.mem_neighborFinset _ _).mpr w₂.2),
        T.card_neighborFinset_eq_degree v]; omega)
    obtain ⟨x, hx⟩ := hex1
    obtain ⟨y, hy⟩ := hex2
    have hxw₁ : x ≠ w₁.1 := (Finset.mem_erase.mp hx).1
    have hux : T.Adj u x := (T.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hx).2
    have hyw₂ : y ≠ w₂.1 := (Finset.mem_erase.mp hy).1
    have hvy : T.Adj v y := (T.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hy).2
    have hv_not_x : v ∉ branchSet T u x := fun hmem ↦
      Set.disjoint_left.mp (IsTree.disjoint_branchSet hT hux w₁.2 hxw₁) hmem hvw₁
    have hu_not_y : u ∉ branchSet T v y := fun hmem ↦
      Set.disjoint_left.mp (IsTree.disjoint_branchSet hT hvy w₂.2 hyw₂) hmem huw₂
    have preserve_leaves : ∀ {a b z : V} (hab : a ≠ b) (haz : T.Adj a z)
        (hb_not : b ∉ branchSet T a z) (hda : 3 ≤ T.degree a) (hdb : 3 ≤ T.degree b),
        (rerouteEdges T a b {z}).leafFinset.card = k := fun {a b z} hab haz hb_not hda hdb ↦ by
      have hEq : (rerouteEdges T a b {z}).leafFinset = T.leafFinset := by
        ext q
        simp only [mem_leafFinset, isLeaf_iff_degree_eq_one]
        by_cases hqa : q = a
        · subst hqa
          rw [degree_rerouteEdges_u hab (by simp [haz]) (by simp [hb_not]), Finset.card_singleton]
          omega
        · by_cases hqb : q = b
          · subst hqb
            rw [degree_rerouteEdges_v hab (by simp [haz]) (by simp [hb_not]),
              Finset.card_singleton]
            omega
          · rw [degree_rerouteEdges_of_ne hab hqa hqb (by simp [haz]) (by simp [hb_not])]
      rw [hEq, hleaves]
    rcases IsTree.subtreeCount_lt_rerouteEdges_or hT huv (Finset.singleton_nonempty x)
        (by simp [hux, hv_not_x]) (Finset.singleton_nonempty y) (by simp [hvy, hu_not_y]) with
      hlt | hlt
    · exact ⟨rerouteEdges T u v {x},
        isTree_rerouteEdges hT huv (by simp [hux]) (by simp [hv_not_x]),
        preserve_leaves huv hux hv_not_x hdu hdv, hlt⟩
    · exact ⟨rerouteEdges T v u {y},
        isTree_rerouteEdges hT huv.symm (by simp [hvy]) (by simp [hu_not_y]),
        preserve_leaves huv.symm hvy hu_not_y hdv hdu, hlt⟩

private lemma subtreeCount_le_two_pow_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    subtreeCount G ≤ 2 ^ Fintype.card V := by
  classical
  calc subtreeCount G = (subtreeSets G).card := rfl
    _ ≤ (Finset.univ : Finset V).powerset.card :=
      Finset.card_le_card fun S _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ S)
    _ = 2 ^ Fintype.card V := by simp

/-- **Theorem 1.1(i) (upper bound)**: among `n`-vertex trees with `k` leaves (`2 ≤ k ≤ n - 1`),
`balancedSpider n k` maximizes the total number of subtrees. -/
theorem IsTree.subtreeCount_le_balancedSpider {V : Type*} [Fintype V] {T : SimpleGraph V}
    {n k : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n) (hleaves : T.leafFinset.card = k)
    (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    subtreeCount T ≤ subtreeCount (balancedSpider n k) := by
  suffices h : ∀ (d : ℕ) {T' : SimpleGraph V},
      2 ^ n - subtreeCount T' = d → T'.IsTree → T'.leafFinset.card = k →
      subtreeCount T' ≤ subtreeCount (balancedSpider n k) from
    h (2 ^ n - subtreeCount T) rfl hT hleaves
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro T' hd hT' hl'
    by_cases hiso : Nonempty (T' ≃g balancedSpider n k)
    · obtain ⟨e⟩ := hiso; exact (Iso.subtreeCount_eq e).le
    · obtain ⟨T'', hT'', hl'', hlt⟩ :=
        exists_tree_gt_of_not_iso_balancedSpider hT' hcard hl' hk hkn hiso
      have hle2 := subtreeCount_le_two_pow_card T''
      rw [hcard] at hle2
      have hlt_d : 2 ^ n - subtreeCount T'' < d := by omega
      exact le_trans hlt.le (ih (2 ^ n - subtreeCount T'') hlt_d rfl hT'' hl'')

/-- **Theorem 1.1(i) (uniqueness)**: an `n`-vertex tree `T` with `k` leaves (`2 ≤ k ≤ n - 1`)
attains `subtreeCount (balancedSpider n k)` iff `T` is isomorphic to `balancedSpider n k`. -/
theorem IsTree.subtreeCount_eq_balancedSpider_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    {n k : ℕ} (hT : T.IsTree) (hcard : Fintype.card V = n) (hleaves : T.leafFinset.card = k)
    (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    subtreeCount T = subtreeCount (balancedSpider n k) ↔ Nonempty (T ≃g balancedSpider n k) := by
  refine ⟨fun heq ↦ by_contra fun hnot ↦ ?_, fun ⟨e⟩ ↦ Iso.subtreeCount_eq e⟩
  obtain ⟨T', hT', hl', hlt⟩ :=
    exists_tree_gt_of_not_iso_balancedSpider hT hcard hleaves hk hkn hnot
  have hle := IsTree.subtreeCount_le_balancedSpider hT' hcard hl' hk hkn
  omega

end SpiderExtremal

end Papers.arxiv_1204_6152
