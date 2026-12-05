module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, "Ascent sequences and
   3-nonnesting set partitions", arXiv:1208.1915, https://arxiv.org/abs/1208.1915. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.AscentSequence
public import PaperLib.Order.Partition.VacillatingTableau

/-!
# Shared Definitions and Canonical Bridges for `arXiv:1208.1915`

This module sets up the shared paper-specific types, predicates, and basic API lemmas for
Sherry H. F. Yan, *"Ascent sequences and 3-nonnesting set partitions"* (`arXiv:1208.1915`):

1. **Bounded-column vacillating sequences**: `VacillatingBoundedSeq n k` and the two-column
   specialization `VacillatingTwoColSeq n` (`\mathcal{V}_n`).
2. **Triangular Ferrers fillings and `N(Δ_n)`**: `IsRowExactFilling`, `IsAtMostOneRowColFilling`,
   `NoNEChainFilling`, `NSet n`, the coordinate representation `NCoord n`, and the explicit
   bijection `nSetEquivNCoord : NSet n ≃ NCoord n`.
3. **Interval partition bridge**: `finpartitionIccEquivFin n` identifying set partitions of
   `Finset.Icc 1 n` (`[n]`) with set partitions of `Fin n`, preserving `IsKNonnesting` and
   `IsKNoncrossing`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1208_1915.VacillatingBoundedSeq`,
  `Papers.arxiv_1208_1915.VacillatingTwoColSeq`,
  `Papers.arxiv_1208_1915.emptyVacillatingTwoColSeq`.
* `Papers.arxiv_1208_1915.IsRowExactFilling`,
  `Papers.arxiv_1208_1915.IsAtMostOneRowColFilling`,
  `Papers.arxiv_1208_1915.NoNEChainFilling`,
  `Papers.arxiv_1208_1915.NSet`, `Papers.arxiv_1208_1915.IsNCoord`,
  `Papers.arxiv_1208_1915.NCoord`, `Papers.arxiv_1208_1915.nSetEquivNCoord`.
* `Papers.arxiv_1208_1915.finToIccVal`,
  `Papers.arxiv_1208_1915.finpartitionIccEquivFin`,
  `Papers.arxiv_1208_1915.isKNonnesting_finpartitionIccEquivFin_iff`,
  `Papers.arxiv_1208_1915.isKNoncrossing_finpartitionIccEquivFin_iff`.

## Source correspondence

Source file: `main.tex` (`arXiv:1208.1915`):

* Section 1: `finpartitionIccEquivFin`,
  `isKNonnesting_finpartitionIccEquivFin_iff`, `isKNoncrossing_finpartitionIccEquivFin_iff`.
* Section 2 (lines 345–427): `VacillatingBoundedSeq`, `VacillatingTwoColSeq`,
  `IsRowExactFilling`, `IsAtMostOneRowColFilling`, `NoNEChainFilling`.
* Section 3 (line 437): `NSet`, `IsNCoord`, `NCoord`, `nSetEquivNCoord`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1208_1915

section VacillatingBounded

/-- Vacillating sequences of length `2 * n` whose diagrams each have at most `k` columns
(`rowLen 0 ≤ k`). -/
abbrev VacillatingBoundedSeq (n k : ℕ) : Type :=
  {V : YoungDiagram.VacillatingSeq n // ∀ t : Fin (2 * n + 1), (V.1 t).rowLen 0 ≤ k}

/-- Vacillating sequences of length `2 * n` whose diagrams each have at most `2` columns
(`\mathcal{V}_n`). -/
abbrev VacillatingTwoColSeq (n : ℕ) : Type :=
  VacillatingBoundedSeq n 2

/-- The constant empty vacillating sequence viewed inside `VacillatingBoundedSeq n k`. -/
def emptyVacillatingBoundedSeq (n k : ℕ) : VacillatingBoundedSeq n k :=
  ⟨YoungDiagram.emptyVacillatingSeq n, fun t ↦ by
    rw [YoungDiagram.emptyVacillatingSeq_apply_coe, YoungDiagram.rowLen_bot]
    exact Nat.zero_le k⟩

@[simp]
theorem emptyVacillatingBoundedSeq_apply_coe (n k : ℕ) :
    (emptyVacillatingBoundedSeq n k).1 = YoungDiagram.emptyVacillatingSeq n := by rfl

/-- The constant empty vacillating sequence inside `VacillatingTwoColSeq n`. -/
def emptyVacillatingTwoColSeq (n : ℕ) : VacillatingTwoColSeq n :=
  emptyVacillatingBoundedSeq n 2

@[simp]
theorem emptyVacillatingTwoColSeq_apply_coe (n : ℕ) :
    (emptyVacillatingTwoColSeq n).1 = YoungDiagram.emptyVacillatingSeq n := by rfl

end VacillatingBounded

section FillingPredicates

/-- A `01`-filling `M` of a Ferrers shape `F` in which every row of `F` contains exactly one
`1`. -/
def IsRowExactFilling (F : YoungDiagram) (M : ℕ → ℕ → ℕ) : Prop :=
  F.IsFerrersFilling M ∧ ∀ y < F.colLen 0, ∑ x ∈ Finset.range (F.rowLen y), M x y = 1

/-- Definitional formula for `IsRowExactFilling`. -/
theorem isRowExactFilling_def (F : YoungDiagram) (M : ℕ → ℕ → ℕ) :
    IsRowExactFilling F M =
      (F.IsFerrersFilling M ∧ ∀ y < F.colLen 0, ∑ x ∈ Finset.range (F.rowLen y), M x y = 1) := by
  rfl

@[simp, grind =]
theorem isRowExactFilling_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ} :
    IsRowExactFilling F M ↔
      F.IsFerrersFilling M ∧ ∀ y < F.colLen 0, ∑ x ∈ Finset.range (F.rowLen y), M x y = 1 := by
  rfl

/-- Underlying Ferrers `01`-filling property from `IsRowExactFilling`. -/
theorem IsRowExactFilling.isFerrersFilling {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (h : IsRowExactFilling F M) : F.IsFerrersFilling M :=
  h.1

/-- Entry upper bound `M x y ≤ 1` from `IsRowExactFilling`. -/
theorem IsRowExactFilling.le_one {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (h : IsRowExactFilling F M) (x y : ℕ) : M x y ≤ 1 :=
  h.1.le_one x y

/-- Row sum equality for `IsRowExactFilling`. -/
theorem IsRowExactFilling.row_sum_eq_one {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (h : IsRowExactFilling F M) {y : ℕ} (hy : y < F.colLen 0) :
    ∑ x ∈ Finset.range (F.rowLen y), M x y = 1 :=
  h.2 y hy

/-- Row sum bound `≤ 1` for every `y : ℕ` from `IsRowExactFilling`. -/
theorem IsRowExactFilling.row_sum_le_one {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (h : IsRowExactFilling F M) (y : ℕ) :
    ∑ x ∈ Finset.range (F.rowLen y), M x y ≤ 1 := by
  by_cases hy : y < F.colLen 0
  · exact (h.row_sum_eq_one hy).le
  · have hrow : F.rowLen y = 0 := by
      by_contra hne
      have hpos : 0 < F.rowLen y := Nat.pos_of_ne_zero hne
      have hmem : (y, 0) ∈ F := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
      exact hy (YoungDiagram.mem_iff_lt_colLen.mp hmem)
    rw [hrow, Finset.range_zero, Finset.sum_empty]
    exact Nat.zero_le 1

/-- Every row `y < F.colLen 0` of a row-exact filling contains a unique `1`. -/
theorem IsRowExactFilling.existsUnique_eq_one_in_row {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (h : IsRowExactFilling F M) {y : ℕ} (hy : y < F.colLen 0) :
    ∃! x : ℕ, x < F.rowLen y ∧ M x y = 1 := by
  have hsum := h.row_sum_eq_one hy
  have hex : ∃ x ∈ Finset.range (F.rowLen y), M x y = 1 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ x ∈ Finset.range (F.rowLen y), M x y = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hle := h.le_one x y
      have hne := hnone x hx
      omega
    omega
  obtain ⟨x, hx, hmx⟩ := hex
  refine ⟨x, ⟨Finset.mem_range.mp hx, hmx⟩, fun x' hx' ↦ ?_⟩
  by_contra hne
  have hsub : {x', x} ⊆ Finset.range (F.rowLen y) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_range.mpr hx'.1
    · rw [Finset.mem_singleton.mp hz']
      exact hx
  have hpair : ∑ z ∈ ({x', x} : Finset ℕ), M z y ≤ ∑ z ∈ Finset.range (F.rowLen y), M z y :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne, hx'.2, hmx] at hpair
  omega

/-- A `01`-filling `M` of a Ferrers shape `F` in which every column and every row contains at most
one `1`. -/
def IsAtMostOneRowColFilling (F : YoungDiagram) (M : ℕ → ℕ → ℕ) : Prop :=
  F.IsFerrersFilling M ∧
    (∀ x < F.rowLen 0, ∑ y ∈ Finset.range (F.colLen x), M x y ≤ 1) ∧
    (∀ y < F.colLen 0, ∑ x ∈ Finset.range (F.rowLen y), M x y ≤ 1)

/-- Definitional formula for `IsAtMostOneRowColFilling`. -/
theorem isAtMostOneRowColFilling_def (F : YoungDiagram) (M : ℕ → ℕ → ℕ) :
    IsAtMostOneRowColFilling F M =
      (F.IsFerrersFilling M ∧
        (∀ x < F.rowLen 0, ∑ y ∈ Finset.range (F.colLen x), M x y ≤ 1) ∧
        (∀ y < F.colLen 0, ∑ x ∈ Finset.range (F.rowLen y), M x y ≤ 1)) := by
  rfl

@[simp, grind =]
theorem isAtMostOneRowColFilling_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ} :
    IsAtMostOneRowColFilling F M ↔
      F.IsFerrersFilling M ∧
        (∀ x < F.rowLen 0, ∑ y ∈ Finset.range (F.colLen x), M x y ≤ 1) ∧
        (∀ y < F.colLen 0, ∑ x ∈ Finset.range (F.rowLen y), M x y ≤ 1) := by
  rfl

/-- Underlying Ferrers `01`-filling property from `IsAtMostOneRowColFilling`. -/
theorem IsAtMostOneRowColFilling.isFerrersFilling {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (h : IsAtMostOneRowColFilling F M) : F.IsFerrersFilling M :=
  h.1

/-- Column sum bound `≤ 1` for every `x : ℕ` from `IsAtMostOneRowColFilling`. -/
theorem IsAtMostOneRowColFilling.col_sum_le_one {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (h : IsAtMostOneRowColFilling F M) (x : ℕ) :
    ∑ y ∈ Finset.range (F.colLen x), M x y ≤ 1 := by
  by_cases hx : x < F.rowLen 0
  · exact h.2.1 x hx
  · have hcol : F.colLen x = 0 := by
      by_contra hne
      have hpos : 0 < F.colLen x := Nat.pos_of_ne_zero hne
      have hmem : (0, x) ∈ F := YoungDiagram.mem_iff_lt_colLen.mpr hpos
      exact hx (YoungDiagram.mem_iff_lt_rowLen.mp hmem)
    rw [hcol, Finset.range_zero, Finset.sum_empty]
    exact Nat.zero_le 1

/-- Row sum bound `≤ 1` for every `y : ℕ` from `IsAtMostOneRowColFilling`. -/
theorem IsAtMostOneRowColFilling.row_sum_le_one {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (h : IsAtMostOneRowColFilling F M) (y : ℕ) :
    ∑ x ∈ Finset.range (F.rowLen y), M x y ≤ 1 := by
  by_cases hy : y < F.colLen 0
  · exact h.2.2 y hy
  · have hrow : F.rowLen y = 0 := by
      by_contra hne
      have hpos : 0 < F.rowLen y := Nat.pos_of_ne_zero hne
      have hmem : (y, 0) ∈ F := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
      exact hy (YoungDiagram.mem_iff_lt_colLen.mp hmem)
    rw [hrow, Finset.range_zero, Finset.sum_empty]
    exact Nat.zero_le 1

/-- Absence of an NE-chain of length `k` in a filling `M` of Ferrers shape `F`. -/
def NoNEChainFilling (F : YoungDiagram) (k : ℕ) (M : ℕ → ℕ → ℕ) : Prop :=
  ¬ ∃ c, YoungDiagram.IsFerrersNEChain F M c ∧ c.length = k

/-- Definitional formula for `NoNEChainFilling`. -/
theorem noNEChainFilling_def (F : YoungDiagram) (k : ℕ) (M : ℕ → ℕ → ℕ) :
    NoNEChainFilling F k M = ¬ ∃ c, YoungDiagram.IsFerrersNEChain F M c ∧ c.length = k := by
  rfl

@[simp, grind =]
theorem noNEChainFilling_iff {F : YoungDiagram} {k : ℕ} {M : ℕ → ℕ → ℕ} :
    NoNEChainFilling F k M ↔ ¬ ∃ c, YoungDiagram.IsFerrersNEChain F M c ∧ c.length = k := by
  rfl

/-- Characterization of `NoNEChainFilling` via bounded first-row lengths along the boundary growth
diagram of `F`. -/
theorem noNEChainFilling_iff_forall_rowLen_lt {F : YoungDiagram} {k : ℕ} {M : ℕ → ℕ → ℕ}
    (hM : F.IsFerrersFilling M) :
    NoNEChainFilling F k M ↔
      ∀ i : Fin ((YoungDiagram.ferrersWord F).length + 1),
        (F.ferrersGrowthBoundary M i).rowLen 0 < k := by
  rw [noNEChainFilling_iff, YoungDiagram.exists_isFerrersNEChain_length_iff hM k]
  push Not
  rfl

end FillingPredicates

section NSetAndCoords

/-- The set `\mathcal{N}(\Delta_n)` of `01`-fillings of the staircase `Δ_n` in which every row
contains exactly one `1` and there is no NE-chain of length `3`. -/
abbrev NSet (n : ℕ) : Type :=
  {M : ℕ → ℕ → ℕ //
    IsRowExactFilling (YoungDiagram.staircase n) M ∧
      NoNEChainFilling (YoungDiagram.staircase n) 3 M}

/-- Coordinate tuple condition for `\mathcal{N}(\Delta_n)`: `1 ≤ a_i ≤ i` (`a i ≤ i.1 + 1` in
`0`-indexed coordinates) with no `i < j < k` satisfying `a_i ≥ a_j ≥ a_k`. -/
def IsNCoord (n : ℕ) (a : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 1 ≤ a i ∧ a i ≤ i.1 + 1) ∧
    ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ a k ≤ a j ∧ a j ≤ a i

/-- Definitional formula for `IsNCoord`. -/
theorem isNCoord_def (n : ℕ) (a : Fin n → ℕ) :
    IsNCoord n a =
      ((∀ i : Fin n, 1 ≤ a i ∧ a i ≤ i.1 + 1) ∧
        ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ a k ≤ a j ∧ a j ≤ a i) := by
  rfl

@[simp, grind =]
theorem isNCoord_iff {n : ℕ} {a : Fin n → ℕ} :
    IsNCoord n a ↔
      (∀ i : Fin n, 1 ≤ a i ∧ a i ≤ i.1 + 1) ∧
        ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ a k ≤ a j ∧ a j ≤ a i := by
  rfl

/-- Lower bound `1 ≤ a i` from `IsNCoord`. -/
theorem IsNCoord.one_le {n : ℕ} {a : Fin n → ℕ} (ha : IsNCoord n a) (i : Fin n) : 1 ≤ a i :=
  (ha.1 i).1

/-- Upper bound `a i ≤ i.1 + 1` from `IsNCoord`. -/
theorem IsNCoord.le_succ {n : ℕ} {a : Fin n → ℕ} (ha : IsNCoord n a) (i : Fin n) : a i ≤ i.1 + 1 :=
  (ha.1 i).2

/-- Avoidance of weakly decreasing triples `i < j < k`, `a k ≤ a j ≤ a i` from `IsNCoord`. -/
theorem IsNCoord.not_triple {n : ℕ} {a : Fin n → ℕ} (ha : IsNCoord n a) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) (hkj : a k ≤ a j) : ¬ a j ≤ a i :=
  fun hji ↦ ha.2 ⟨i, j, k, hij, hjk, hkj, hji⟩

/-- Coordinate tuple representation `{(1, a_1), …, (n, a_n)}` of `\mathcal{N}(\Delta_n)`. -/
abbrev NCoord (n : ℕ) : Type :=
  {a : Fin n → ℕ // IsNCoord n a}

private lemma staircase_colLen_row_lt {n : ℕ} (i : Fin n) :
    n - (i.1 + 1) < (YoungDiagram.staircase n).colLen 0 := by
  rw [YoungDiagram.colLen_staircase_eq, Nat.sub_zero]
  omega

private noncomputable def nSetToCoordFun (n : ℕ) (M : NSet n) (i : Fin n) : ℕ :=
  (M.2.1.existsUnique_eq_one_in_row (staircase_colLen_row_lt i)).exists.choose + 1

private lemma nSetToCoordFun_spec {n : ℕ} (M : NSet n) (i : Fin n) :
    1 ≤ nSetToCoordFun n M i ∧
      nSetToCoordFun n M i ≤ i.1 + 1 ∧
      M.1 (nSetToCoordFun n M i - 1) (n - (i.1 + 1)) = 1 := by
  have hex := (M.2.1.existsUnique_eq_one_in_row (staircase_colLen_row_lt i)).exists.choose_spec
  have hrow : (YoungDiagram.staircase n).rowLen (n - (i.1 + 1)) = i.1 + 1 := by
    rw [YoungDiagram.rowLen_staircase_eq]
    omega
  have hlt : (M.2.1.existsUnique_eq_one_in_row (staircase_colLen_row_lt i)).exists.choose <
      i.1 + 1 :=
    Nat.lt_of_lt_of_eq hex.1 hrow
  dsimp only [nSetToCoordFun]
  rw [Nat.add_sub_cancel]
  exact ⟨by omega, by omega, hex.2⟩

private lemma nSetToCoordFun_isNCoord (n : ℕ) (M : NSet n) :
    IsNCoord n (nSetToCoordFun n M) := by
  refine (isNCoord_iff).mpr ⟨fun i ↦ ?_, ?_⟩
  · have hs := nSetToCoordFun_spec M i
    exact ⟨hs.1, hs.2.1⟩
  · rintro ⟨i, j, k, hij, hjk, hkj, hji⟩
    have si := nSetToCoordFun_spec M i
    have sj := nSetToCoordFun_spec M j
    have sk := nSetToCoordFun_spec M k
    have hij' : i.1 < j.1 := hij
    have hjk' : j.1 < k.1 := hjk
    let p₁ : ℕ × ℕ := (nSetToCoordFun n M k - 1, n - (k.1 + 1))
    let p₂ : ℕ × ℕ := (nSetToCoordFun n M j - 1, n - (j.1 + 1))
    let p₃ : ℕ × ℕ := (nSetToCoordFun n M i - 1, n - (i.1 + 1))
    have hc : YoungDiagram.IsFerrersNEChain (YoungDiagram.staircase n) M.1 [p₁, p₂, p₃] := by
      rw [YoungDiagram.isFerrersNEChain_iff]
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨YoungDiagram.mem_staircase.mpr (by dsimp only [p₁]; omega), sk.2.2⟩
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · exact ⟨YoungDiagram.mem_staircase.mpr (by dsimp only [p₂]; omega), sj.2.2⟩
          · rw [List.mem_singleton.mp hp'']
            exact ⟨YoungDiagram.mem_staircase.mpr (by dsimp only [p₃]; omega), si.2.2⟩
      · refine List.isChain_cons_cons.mpr ⟨⟨by dsimp only [p₁, p₂]; omega,
            by dsimp only [p₁, p₂]; omega⟩, ?_⟩
        exact List.isChain_cons_cons.mpr ⟨⟨by dsimp only [p₂, p₃]; omega,
          by dsimp only [p₂, p₃]; omega⟩, List.isChain_singleton _⟩
    exact M.2.2 ⟨[p₁, p₂, p₃], hc, rfl⟩

private def nCoordToMatrixFun (n : ℕ) (a : Fin n → ℕ) (x y : ℕ) : ℕ :=
  if h : x + y < n then
    if x + 1 = a ⟨n - (y + 1), by omega⟩ then 1 else 0
  else 0

private lemma nCoordToMatrixFun_eq_one_iff {n : ℕ} {a : Fin n → ℕ} {x y : ℕ} :
    nCoordToMatrixFun n a x y = 1 ↔
      ∃ h : x + y < n, x + 1 = a ⟨n - (y + 1), by omega⟩ := by
  dsimp only [nCoordToMatrixFun]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩
  · constructor
    · intro h0; cases h0
    · rintro ⟨_, ha⟩; exact (h2 ha).elim
  · constructor
    · intro h0; cases h0
    · rintro ⟨hx, _⟩; exact (h1 hx).elim

private lemma nCoordToMatrixFun_le_one (n : ℕ) (a : Fin n → ℕ) (x y : ℕ) :
    nCoordToMatrixFun n a x y ≤ 1 := by
  dsimp only [nCoordToMatrixFun]
  split_ifs <;> omega

private lemma nCoordToMatrixFun_spec {n : ℕ} (a : NCoord n) :
    IsRowExactFilling (YoungDiagram.staircase n) (nCoordToMatrixFun n a.1) ∧
      NoNEChainFilling (YoungDiagram.staircase n) 3 (nCoordToMatrixFun n a.1) := by
  refine ⟨⟨(YoungDiagram.isFerrersFilling_iff).mpr
      ⟨nCoordToMatrixFun_le_one n a.1, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y h
    obtain ⟨hxy, -⟩ := nCoordToMatrixFun_eq_one_iff.mp h
    exact YoungDiagram.mem_staircase.mpr (by omega)
  · intro x y hnot
    rw [YoungDiagram.mem_staircase] at hnot
    dsimp only [nCoordToMatrixFun]
    split_ifs <;> first | rfl | (exfalso; dsimp only at hnot; omega)
  · intro y hy
    rw [YoungDiagram.colLen_staircase_eq, Nat.sub_zero] at hy
    rw [YoungDiagram.rowLen_staircase_eq]
    let idx : Fin n := ⟨n - (y + 1), by omega⟩
    let x₀ : ℕ := a.1 idx - 1
    have hx₀_bnd := a.2.1 idx
    dsimp only [idx] at hx₀_bnd
    have hx₀_lt : x₀ < n - y := by dsimp only [x₀, idx]; omega
    have hsum : ∑ x ∈ Finset.range (n - y), nCoordToMatrixFun n a.1 x y =
        ∑ x ∈ Finset.range (n - y), if x = x₀ then 1 else 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_lt : x < n - y := Finset.mem_range.mp hx
      have hxy : x + y < n := by omega
      dsimp only [nCoordToMatrixFun]
      split_ifs <;> first | rfl | (exfalso; dsimp only [x₀, idx] at *; omega)
    rw [hsum, Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr hx₀_lt]
  · rintro ⟨c, hc, hlen⟩
    rcases c with _ | ⟨p₁, c₁⟩
    · simp at hlen
    rcases c₁ with _ | ⟨p₂, c₂⟩
    · simp at hlen
    rcases c₂ with _ | ⟨p₃, c₃⟩
    · simp at hlen
    rcases c₃ with _ | ⟨p₄, c₄⟩
    · rw [YoungDiagram.isFerrersNEChain_iff] at hc
      have hm₁ := hc.1 p₁ (by simp)
      have hm₂ := hc.1 p₂ (by simp)
      have hm₃ := hc.1 p₃ (by simp)
      have hs₁ := YoungDiagram.mem_staircase.mp hm₁.1
      have hs₂ := YoungDiagram.mem_staircase.mp hm₂.1
      have hs₃ := YoungDiagram.mem_staircase.mp hm₃.1
      obtain ⟨hxy₁, ha₁⟩ := nCoordToMatrixFun_eq_one_iff.mp hm₁.2
      obtain ⟨hxy₂, ha₂⟩ := nCoordToMatrixFun_eq_one_iff.mp hm₂.2
      obtain ⟨hxy₃, ha₃⟩ := nCoordToMatrixFun_eq_one_iff.mp hm₃.2
      have h12 : p₁.1 ≤ p₂.1 ∧ p₁.2 < p₂.2 := (List.isChain_cons_cons.mp hc.2).1
      have h23 : p₂.1 ≤ p₃.1 ∧ p₂.2 < p₃.2 := (List.isChain_cons_cons.mp hc.2.tail).1
      let i : Fin n := ⟨n - (p₃.2 + 1), by omega⟩
      let j : Fin n := ⟨n - (p₂.2 + 1), by omega⟩
      let k : Fin n := ⟨n - (p₁.2 + 1), by omega⟩
      have hij : i < j := by change n - (p₃.2 + 1) < n - (p₂.2 + 1); omega
      have hjk : j < k := by change n - (p₂.2 + 1) < n - (p₁.2 + 1); omega
      exact a.2.2 ⟨i, j, k, hij, hjk, by dsimp only [k, j]; omega, by dsimp only [j, i]; omega⟩
    · simp at hlen

/-- Explicit bijection between `NSet n` (`01`-fillings of `Δ_n` with one `1` per row and no
NE-chain of length `3`) and coordinate tuples `NCoord n` (`{(1, a_1), …, (n, a_n)}`). -/
noncomputable def nSetEquivNCoord (n : ℕ) : NSet n ≃ NCoord n where
  toFun M := ⟨nSetToCoordFun n M, nSetToCoordFun_isNCoord n M⟩
  invFun a := ⟨nCoordToMatrixFun n a.1, nCoordToMatrixFun_spec a⟩
  left_inv M := by
    apply Subtype.ext
    funext x y
    change nCoordToMatrixFun n (nSetToCoordFun n M) x y = M.1 x y
    by_cases hxy : x + y < n
    · let i : Fin n := ⟨n - (y + 1), by omega⟩
      have hni : n - (i.1 + 1) = y := by dsimp only [i]; omega
      have hspec := nSetToCoordFun_spec M i
      have hm_i : M.1 (nSetToCoordFun n M i - 1) y = 1 := hni ▸ hspec.2.2
      have hle_i : nSetToCoordFun n M i ≤ n - y := by
        have := hspec.2.1
        dsimp only [i] at this
        omega
      have hy : y < (YoungDiagram.staircase n).colLen 0 := by
        rw [YoungDiagram.colLen_staircase_eq, Nat.sub_zero]; omega
      have huniq := M.2.1.existsUnique_eq_one_in_row hy
      by_cases hx1 : x + 1 = nSetToCoordFun n M i
      · have hxm : M.1 x y = 1 := by
          have hx_eq : x = nSetToCoordFun n M i - 1 := by omega
          rw [hx_eq]; exact hm_i
        have hcm : nCoordToMatrixFun n (nSetToCoordFun n M) x y = 1 :=
          nCoordToMatrixFun_eq_one_iff.mpr ⟨hxy, by change x + 1 = nSetToCoordFun n M i; exact hx1⟩
        rw [hcm, hxm]
      · have hm0 : M.1 x y = 0 := by
          by_contra hm_ne
          have hm1 : M.1 x y = 1 := by have := M.2.1.le_one x y; omega
          have hx_lt : x < (YoungDiagram.staircase n).rowLen y := by
            rw [YoungDiagram.rowLen_staircase_eq]; omega
          have hi_lt : nSetToCoordFun n M i - 1 < (YoungDiagram.staircase n).rowLen y := by
            rw [YoungDiagram.rowLen_staircase_eq]
            have := hspec.1
            omega
          have heq1 := huniq.unique ⟨hx_lt, hm1⟩ ⟨hi_lt, hm_i⟩
          have := hspec.1
          omega
        have hcm0 : nCoordToMatrixFun n (nSetToCoordFun n M) x y = 0 := by
          dsimp only [nCoordToMatrixFun]
          split_ifs
          rfl
        rw [hcm0, hm0]
    · have hm0 : M.1 x y = 0 :=
        M.2.1.isFerrersFilling.eq_zero_of_notMem (by rw [YoungDiagram.mem_staircase]; omega)
      have hcm0 : nCoordToMatrixFun n (nSetToCoordFun n M) x y = 0 := by
        dsimp only [nCoordToMatrixFun]
        split_ifs
        rfl
      rw [hcm0, hm0]
  right_inv a := by
    apply Subtype.ext
    funext i
    let M : NSet n := ⟨nCoordToMatrixFun n a.1, nCoordToMatrixFun_spec a⟩
    change nSetToCoordFun n M i = a.1 i
    have huniq := M.2.1.existsUnique_eq_one_in_row (staircase_colLen_row_lt i)
    have hspec := nSetToCoordFun_spec M i
    have hx_eq : nSetToCoordFun n M i - 1 = a.1 i - 1 := by
      refine huniq.unique ⟨?_, hspec.2.2⟩ ⟨?_, ?_⟩
      · rw [YoungDiagram.rowLen_staircase_eq]; omega
      · rw [YoungDiagram.rowLen_staircase_eq]; have := a.2.le_succ i; omega
      · refine nCoordToMatrixFun_eq_one_iff.mpr ⟨by have := a.2.le_succ i; omega, ?_⟩
        have hidx : (⟨n - (n - (i.1 + 1) + 1), by omega⟩ : Fin n) = i := by
          ext; dsimp only; omega
        rw [hidx]
        have := a.2.one_le i
        omega
    have := a.2.one_le i
    have := hspec.1
    omega

/-- Characterization of the coordinate image `(nSetEquivNCoord n M).1 i`. -/
@[simp]
theorem nSetEquivNCoord_apply_iff {n : ℕ} (M : NSet n) (i : Fin n) (k : ℕ) :
    (nSetEquivNCoord n M).1 i = k ↔
      1 ≤ k ∧ k ≤ i.1 + 1 ∧ M.1 (k - 1) (n - (i.1 + 1)) = 1 := by
  have huniq := M.2.1.existsUnique_eq_one_in_row (staircase_colLen_row_lt i)
  have hspec := nSetToCoordFun_spec M i
  change nSetToCoordFun n M i = k ↔ _
  constructor
  · rintro rfl; exact hspec
  · rintro ⟨hk1, hki, hmk⟩
    have heq := huniq.unique ⟨by rw [YoungDiagram.rowLen_staircase_eq]; omega, hspec.2.2⟩
      ⟨by rw [YoungDiagram.rowLen_staircase_eq]; omega, hmk⟩
    omega

/-- The inverse `(nSetEquivNCoord n).symm a` has `1` in row `y = n - (i + 1)` exactly at
column `x = a_i - 1`. -/
@[simp]
theorem nSetEquivNCoord_symm_apply_eq_one_iff {n : ℕ} (a : NCoord n) {x y : ℕ} :
    ((nSetEquivNCoord n).symm a).1 x y = 1 ↔
      ∃ h : x + y < n, x + 1 = a.1 ⟨n - (y + 1), by omega⟩ :=
  nCoordToMatrixFun_eq_one_iff

end NSetAndCoords

section IntervalPartitionBridge

/-- Canonical order-preserving embedding `i ↦ i + 1` from `Fin n` onto `Finset.Icc 1 n`. -/
def finToIccVal (n : ℕ) (i : Fin n) : ℕ := i.1 + 1

/-- Definitional formula for `finToIccVal`. -/
theorem finToIccVal_def (n : ℕ) (i : Fin n) : finToIccVal n i = i.1 + 1 := by rfl

/-- `finToIccVal n` is strictly monotone. -/
theorem strictMono_finToIccVal (n : ℕ) : StrictMono (finToIccVal n) :=
  fun _ _ h ↦ Nat.add_lt_add_right h 1

/-- `finToIccVal n` is injective. -/
theorem injective_finToIccVal (n : ℕ) : Function.Injective (finToIccVal n) :=
  (strictMono_finToIccVal n).injective

/-- The image of `Finset.univ : Finset (Fin n)` under `finToIccVal n` is `Finset.Icc 1 n`. -/
@[simp]
theorem image_finToIccVal (n : ℕ) :
    (Finset.univ : Finset (Fin n)).image (finToIccVal n) = Finset.Icc 1 n := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨i, rfl⟩; rw [finToIccVal_def]; omega
  · rintro ⟨hx1, hxn⟩; exact ⟨⟨x - 1, by omega⟩, by rw [finToIccVal_def]; dsimp only; omega⟩

private lemma comap_bot_le_finToIccVal (n : ℕ)
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    (⊥ : Finpartition ((Finset.univ : Finset (Fin n)).image (finToIccVal n))).comap
      (finToIccVal n) ≤ Q := by
  intro B hB
  rw [Finpartition.parts_comap, Finset.mem_image] at hB
  rcases hB with ⟨C, hC, rfl⟩
  rw [Finpartition.mem_bot_iff] at hC
  rcases hC with ⟨y, hy, rfl⟩
  rw [Finset.mem_image] at hy
  rcases hy with ⟨x, _, rfl⟩
  refine ⟨Q.part x, Q.part_mem.mpr (Finset.mem_univ x), fun z hz ↦ ?_⟩
  rw [Finset.mem_filter] at hz
  have hxz : z = x := injective_finToIccVal n (Finset.mem_singleton.mp hz.2)
  subst hxz
  exact Q.mem_part_self.mpr (Finset.mem_univ z)

/-- Canonical bijection between set partitions of `Finset.Icc 1 n` (`[n]`) and set partitions of
`Fin n`. -/
noncomputable def finpartitionIccEquivFin (n : ℕ) :
    Finpartition (Finset.Icc 1 n) ≃ Finpartition (Finset.univ : Finset (Fin n)) where
  toFun P := (P.copy (image_finToIccVal n).symm).comap (finToIccVal n)
  invFun Q :=
    (Q.pushforward (finToIccVal n) (comap_bot_le_finToIccVal n Q)).copy (image_finToIccVal n)
  left_inv P := by
    apply Finpartition.ext
    rw [Finpartition.copy_parts,
      Finpartition.pushforward_comap (P.copy (image_finToIccVal n).symm)
        (comap_bot_le_finToIccVal n _),
      Finpartition.copy_parts]
  right_inv Q := by
    apply Finpartition.ext
    rw [Finpartition.parts_comap, Finpartition.copy_parts, Finpartition.copy_parts,
      ← Finpartition.parts_comap]
    exact congrArg Finpartition.parts
      (Finpartition.comap_pushforward (f := finToIccVal n) (Q := Q)
        (comap_bot_le_finToIccVal n Q))

private lemma isKNoncrossing_copy_iff {α : Type*} [LinearOrder α] {s t : Finset α} (h : s = t)
    (P : Finpartition s) (k : ℕ) : (P.copy h).IsKNoncrossing k ↔ P.IsKNoncrossing k := by
  subst h
  rfl

private lemma isKNonnesting_copy_iff {α : Type*} [LinearOrder α] {s t : Finset α} (h : s = t)
    (P : Finpartition s) (k : ℕ) : (P.copy h).IsKNonnesting k ↔ P.IsKNonnesting k := by
  subst h
  rfl

/-- `finpartitionIccEquivFin n` preserves and reflects `k`-nonnesting partitions. -/
theorem isKNonnesting_finpartitionIccEquivFin_iff (n k : ℕ) (P : Finpartition (Finset.Icc 1 n)) :
    (finpartitionIccEquivFin n P).IsKNonnesting k ↔ P.IsKNonnesting k := by
  change ((P.copy (image_finToIccVal n).symm).comap (finToIccVal n)).IsKNonnesting k ↔
    P.IsKNonnesting k
  have hf : StrictMonoOn (finToIccVal n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_finToIccVal n).strictMonoOn _
  rw [Finpartition.isKNonnesting_comap_iff hf, isKNonnesting_copy_iff]

/-- `finpartitionIccEquivFin n` preserves and reflects `k`-noncrossing partitions. -/
theorem isKNoncrossing_finpartitionIccEquivFin_iff (n k : ℕ) (P : Finpartition (Finset.Icc 1 n)) :
    (finpartitionIccEquivFin n P).IsKNoncrossing k ↔ P.IsKNoncrossing k := by
  change ((P.copy (image_finToIccVal n).symm).comap (finToIccVal n)).IsKNoncrossing k ↔
    P.IsKNoncrossing k
  have hf : StrictMonoOn (finToIccVal n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_finToIccVal n).strictMonoOn _
  rw [Finpartition.isKNoncrossing_comap_iff hf, isKNoncrossing_copy_iff]

end IntervalPartitionBridge

end Papers.arxiv_1208_1915
