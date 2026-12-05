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

public import Papers.arxiv_1208_1915.StaircaseGrowth
public import Papers.arxiv_1208_1915.PrimitiveBijection

/-!
# Two-Column Horizontal Strips, Run Expansion, and Forward Bijection `ψ` (`arXiv:1208.1915`)

This module develops the first half of Section 3.2 of Sherry H. F. Yan, *"Ascent sequences and
3-nonnesting set partitions"* (`arXiv:1208.1915`, lines 587–637):

1. **Two-column horizontal strips (`TwoColHorizStrip`)**: cardinality and uniqueness lemmas for
   adding a horizontal strip of size `2` (`addTwoColHorizStrip`) inside `rowLen 0 ≤ 2` diagrams.
2. **Run-length prefix sums and Formula `\label{eq1}` (`RunExpansion`)**: `runPrefixSum`,
   `runIndexOf`, and `expandByRuns`.
3. **Forward map `ψ` (`ForwardMap`)**: `collapseTwoColSeq` (`μ^0, …, μ^{2k}`) and `psi :
   A_{n+1}(210) → \mathcal{V}_n`, together with the characterization `psi_active_iff` of active
   (non-constant-triple) indices.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1208_1915.addTwoColHorizStrip`: canonical two-column horizontal strip of size
  `2`, with uniqueness `eq_addTwoColHorizStrip_of_card_eq_add_two` and step lemmas.
* `Papers.arxiv_1208_1915.runPrefixSum`, `Papers.arxiv_1208_1915.runIndexOf`,
  `Papers.arxiv_1208_1915.expandByRuns`: run-interval indexing and Formula `\label{eq1}`.
* `Papers.arxiv_1208_1915.collapseTwoColSeq`, `Papers.arxiv_1208_1915.psi`,
  `Papers.arxiv_1208_1915.psi_active_iff`, `Papers.arxiv_1208_1915.psi_of_runLen_zero`:
  forward map `ψ` and its active-step characterization.

## Source correspondence

Source file: `main.tex` (`arXiv:1208.1915`), Section 3.2:

* Lines 592–636 and Formula (`\label{eq1}`, lines 617–623): `collapseTwoColSeq`, `expandByRuns`,
  `psi`, `psi_active_iff`, `psi_of_runLen_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1208_1915

section TwoColHorizStrip

private lemma colLen_eq_zero_of_rowLen_le_two {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ 2)
    {j : ℕ} (hj : 2 ≤ j) : μ.colLen j = 0 := by
  by_contra hne
  have hpos : 0 < μ.colLen j := Nat.pos_of_ne_zero hne
  have hmem : (0, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hpos
  have hj_lt : j < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
  omega

private lemma le_iff_forall_colLen_le {μ ν : YoungDiagram} :
    μ ≤ ν ↔ ∀ j : ℕ, μ.colLen j ≤ ν.colLen j := by
  rw [← YoungDiagram.transpose_le_iff, YoungDiagram.le_iff_forall_rowLen_le]
  simp only [YoungDiagram.rowLen_transpose]

private lemma ext_colLen {μ ν : YoungDiagram} (h : ∀ j : ℕ, μ.colLen j = ν.colLen j) :
    μ = ν :=
  le_antisymm (le_iff_forall_colLen_le.mpr fun j ↦ (h j).le)
    (le_iff_forall_colLen_le.mpr fun j ↦ (h j).ge)

/-- A Young diagram with at most two columns has cardinality equal to the sum of its first two
column lengths. -/
theorem card_eq_colLen_zero_add_one {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ 2) :
    μ.card = μ.colLen 0 + μ.colLen 1 := by
  rw [← YoungDiagram.card_transpose,
    YoungDiagram.card_eq_sum_range_rowLen μ.transpose (N := 2)
      (by rw [YoungDiagram.colLen_transpose]; exact hμ),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [YoungDiagram.rowLen_transpose]

/-- If `μ` has at most two columns and `μ.InterlacedBy ν`, then `μ` adds at most two squares to
`ν`. -/
theorem card_le_add_two_of_interlacedBy {μ ν : YoungDiagram} (hμ : μ.rowLen 0 ≤ 2)
    (h : μ.InterlacedBy ν) : ν.card ≤ μ.card ∧ μ.card ≤ ν.card + 2 := by
  have hc := interlacedBy_iff_colLen_le_and_le_succ.mp h
  have hle : ν ≤ μ := le_iff_forall_colLen_le.mpr fun j ↦ (hc j).1
  have hν : ν.rowLen 0 ≤ 2 := (YoungDiagram.rowLen_le_of_le hle 0).trans hμ
  rw [card_eq_colLen_zero_add_one hμ, card_eq_colLen_zero_add_one hν]
  have h0 := hc 0
  have h1 := hc 1
  omega

/-- If `μ` has at most two columns, `μ.InterlacedBy ν`, and `μ` does not add two squares to `ν`,
then `μ` adds at most one square to `ν`. -/
theorem isAddAtMostOne_of_interlacedBy_ne_add_two {μ ν : YoungDiagram} (hμ : μ.rowLen 0 ≤ 2)
    (h : μ.InterlacedBy ν) (hne : μ.card ≠ ν.card + 2) : YoungDiagram.IsAddAtMostOne ν μ := by
  have hc := interlacedBy_iff_colLen_le_and_le_succ.mp h
  have hle : ν ≤ μ := le_iff_forall_colLen_le.mpr fun j ↦ (hc j).1
  have hcard := (card_le_add_two_of_interlacedBy hμ h).2
  exact (YoungDiagram.isAddAtMostOne_iff ν μ).mpr ⟨hle, by omega⟩

/-- Adds a horizontal strip of two squares (one in column `0` and one in column `1`) to `ν`. -/
def addTwoColHorizStrip (ν : YoungDiagram) : YoungDiagram :=
  (YoungDiagram.ofRowLensFin (fun j : Fin 2 ↦ ν.colLen j.1 + 1) (by
    intro a b hab
    have hrow : ν.transpose.rowLen b.1 ≤ ν.transpose.rowLen a.1 :=
      ν.transpose.rowLen_anti a.1 b.1 hab
    simp only [YoungDiagram.rowLen_transpose] at hrow
    exact Nat.add_le_add_right hrow 1)).transpose

/-- Column `0` of `addTwoColHorizStrip ν` has length `ν.colLen 0 + 1`. -/
@[simp]
theorem colLen_zero_addTwoColHorizStrip (ν : YoungDiagram) :
    (addTwoColHorizStrip ν).colLen 0 = ν.colLen 0 + 1 := by
  dsimp only [addTwoColHorizStrip]
  rw [YoungDiagram.colLen_transpose]
  exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩

/-- Column `1` of `addTwoColHorizStrip ν` has length `ν.colLen 1 + 1`. -/
@[simp]
theorem colLen_one_addTwoColHorizStrip (ν : YoungDiagram) :
    (addTwoColHorizStrip ν).colLen 1 = ν.colLen 1 + 1 := by
  dsimp only [addTwoColHorizStrip]
  rw [YoungDiagram.colLen_transpose]
  exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨1, by decide⟩

/-- Columns `j ≥ 2` of `addTwoColHorizStrip ν` are empty. -/
theorem colLen_addTwoColHorizStrip_eq_zero_of_le (ν : YoungDiagram) {j : ℕ} (hj : 2 ≤ j) :
    (addTwoColHorizStrip ν).colLen j = 0 := by
  dsimp only [addTwoColHorizStrip]
  rw [YoungDiagram.colLen_transpose]
  exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hj

/-- `addTwoColHorizStrip ν` always has at most two columns. -/
theorem rowLen_zero_addTwoColHorizStrip_le (ν : YoungDiagram) :
    (addTwoColHorizStrip ν).rowLen 0 ≤ 2 := by
  dsimp only [addTwoColHorizStrip]
  rw [YoungDiagram.rowLen_transpose]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- When `ν.rowLen 0 ≤ 2`, `addTwoColHorizStrip ν` is obtained from `ν` by adding a horizontal
strip. -/
theorem interlacedBy_addTwoColHorizStrip {ν : YoungDiagram} (hν : ν.rowLen 0 ≤ 2) :
    (addTwoColHorizStrip ν).InterlacedBy ν := by
  refine interlacedBy_iff_colLen_le_and_le_succ.mpr fun j ↦ ?_
  by_cases hj0 : j = 0
  · subst hj0; rw [colLen_zero_addTwoColHorizStrip]; omega
  · by_cases hj1 : j = 1
    · subst hj1; rw [colLen_one_addTwoColHorizStrip]; omega
    · have hj2 : 2 ≤ j := by omega
      rw [colLen_addTwoColHorizStrip_eq_zero_of_le ν hj2, colLen_eq_zero_of_rowLen_le_two hν hj2]
      omega

/-- When `ν.rowLen 0 ≤ 2`, `addTwoColHorizStrip ν` has exactly `ν.card + 2` squares. -/
theorem card_addTwoColHorizStrip {ν : YoungDiagram} (hν : ν.rowLen 0 ≤ 2) :
    (addTwoColHorizStrip ν).card = ν.card + 2 := by
  rw [card_eq_colLen_zero_add_one (rowLen_zero_addTwoColHorizStrip_le ν),
    card_eq_colLen_zero_add_one hν, colLen_zero_addTwoColHorizStrip,
    colLen_one_addTwoColHorizStrip]
  omega

/-- Uniqueness of the two-column horizontal strip of size `ν.card + 2`. -/
theorem eq_addTwoColHorizStrip_of_card_eq_add_two {μ ν : YoungDiagram} (hμ : μ.rowLen 0 ≤ 2)
    (h : μ.InterlacedBy ν) (hcard : μ.card = ν.card + 2) : μ = addTwoColHorizStrip ν := by
  have hc := interlacedBy_iff_colLen_le_and_le_succ.mp h
  have hle : ν ≤ μ := le_iff_forall_colLen_le.mpr fun j ↦ (hc j).1
  have hν : ν.rowLen 0 ≤ 2 := (YoungDiagram.rowLen_le_of_le hle 0).trans hμ
  rw [card_eq_colLen_zero_add_one hμ, card_eq_colLen_zero_add_one hν] at hcard
  have h0 := hc 0
  have h1 := hc 1
  refine ext_colLen fun j ↦ ?_
  by_cases hj0 : j = 0
  · subst hj0; rw [colLen_zero_addTwoColHorizStrip]; omega
  · by_cases hj1 : j = 1
    · subst hj1; rw [colLen_one_addTwoColHorizStrip]; omega
    · have hj2 : 2 ≤ j := by omega
      rw [colLen_addTwoColHorizStrip_eq_zero_of_le ν hj2,
        colLen_eq_zero_of_rowLen_le_two hμ hj2]

/-- If `μ` has at most two columns, adds a horizontal strip of `2` squares to `ν`, and deletes
one square to form `ρ`, then `ρ` is obtained from `ν` by adding a single square. -/
theorem isSingleSquareAdd_of_interlacedBy_add_two {μ ν ρ : YoungDiagram} (hμ : μ.rowLen 0 ≤ 2)
    (h : μ.InterlacedBy ν) (hcard : μ.card = ν.card + 2)
    (hs : YoungDiagram.IsSingleSquareAdd ρ μ) : YoungDiagram.IsSingleSquareAdd ν ρ := by
  have hμ_eq := eq_addTwoColHorizStrip_of_card_eq_add_two hμ h hcard
  have hc_μ := interlacedBy_iff_colLen_le_and_le_succ.mp h
  have hν_le : ν ≤ μ := le_iff_forall_colLen_le.mpr fun j ↦ (hc_μ j).1
  have hν : ν.rowLen 0 ≤ 2 := (YoungDiagram.rowLen_le_of_le hν_le 0).trans hμ
  have hρ_μ := interlacedBy_iff_colLen_le_and_le_succ.mp hs.interlacedBy
  refine YoungDiagram.isSingleSquareAdd_iff.mpr ⟨le_iff_forall_colLen_le.mpr fun j ↦ ?_, ?_⟩
  · by_cases hj0 : j = 0
    · subst hj0
      have h0 := hρ_μ 0
      have hμ0 : μ.colLen 0 = ν.colLen 0 + 1 := by
        rw [hμ_eq, colLen_zero_addTwoColHorizStrip]
      omega
    · by_cases hj1 : j = 1
      · subst hj1
        have h1 := hρ_μ 1
        have hμ1 : μ.colLen 1 = ν.colLen 1 + 1 := by
          rw [hμ_eq, colLen_one_addTwoColHorizStrip]
        omega
      · have hj2 : 2 ≤ j := by omega
        rw [colLen_eq_zero_of_rowLen_le_two hν hj2]
        exact Nat.zero_le _
  · have hρ_card := hs.card_eq
    omega

/-- If `ρ` has at most two columns and is obtained from `ν` by adding a single square, then
`addTwoColHorizStrip ν` is obtained from `ρ` by adding a single square. -/
theorem isSingleSquareAdd_addTwoColHorizStrip {ν ρ : YoungDiagram} (hν : ν.rowLen 0 ≤ 2)
    (hρ : ρ.rowLen 0 ≤ 2) (hs : YoungDiagram.IsSingleSquareAdd ν ρ) :
    YoungDiagram.IsSingleSquareAdd ρ (addTwoColHorizStrip ν) := by
  have hρ_ν := interlacedBy_iff_colLen_le_and_le_succ.mp hs.interlacedBy
  refine YoungDiagram.isSingleSquareAdd_iff.mpr ⟨le_iff_forall_colLen_le.mpr fun j ↦ ?_, ?_⟩
  · by_cases hj0 : j = 0
    · subst hj0; have h0 := hρ_ν 0; rw [colLen_zero_addTwoColHorizStrip]; omega
    · by_cases hj1 : j = 1
      · subst hj1; have h1 := hρ_ν 1; rw [colLen_one_addTwoColHorizStrip]; omega
      · have hj2 : 2 ≤ j := by omega
        rw [colLen_eq_zero_of_rowLen_le_two hρ hj2,
          colLen_addTwoColHorizStrip_eq_zero_of_le ν hj2]
  · rw [card_addTwoColHorizStrip hν, hs.card_eq]

end TwoColHorizStrip

section RunExpansion

/-- Partial sum `∑_{j < i} c_j` of a run-multiplicity vector `c : Fin (k + 1) → ℕ`. -/
def runPrefixSum {k : ℕ} (c : Fin (k + 1) → ℕ) (i : ℕ) : ℕ :=
  ∑ j : Fin (k + 1), if j.1 < i then c j else 0

/-- Initial value `runPrefixSum c 0 = 0`. -/
@[simp]
theorem runPrefixSum_zero {k : ℕ} (c : Fin (k + 1) → ℕ) : runPrefixSum c 0 = 0 := by
  simp [runPrefixSum]

/-- Recurrence `runPrefixSum c (i + 1) = runPrefixSum c i + c i` for `i < k + 1`. -/
theorem runPrefixSum_succ {k : ℕ} (c : Fin (k + 1) → ℕ) {i : ℕ} (hi : i < k + 1) :
    runPrefixSum c (i + 1) = runPrefixSum c i + c ⟨i, hi⟩ := by
  simp only [runPrefixSum]
  have hterm : ∀ j : Fin (k + 1),
      (if j.1 < i + 1 then c j else 0) =
        (if j.1 < i then c j else 0) + if j = ⟨i, hi⟩ then c j else 0 := by
    intro j
    by_cases hji : j.1 < i
    · have hne : j ≠ ⟨i, hi⟩ := fun h ↦ by simp [h] at hji
      simp [hji, Nat.lt_succ_of_lt hji, hne]
    · by_cases heq : j = ⟨i, hi⟩
      · subst heq; simp
      · have hval : j.1 ≠ i := fun h ↦ heq (Fin.ext h)
        simp [hji, show ¬ j.1 < i + 1 by omega, heq]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp

/-- Full prefix sum equality for `k + 1 ≤ i`. -/
theorem runPrefixSum_ge {k : ℕ} (c : Fin (k + 1) → ℕ) {i : ℕ} (hi : k + 1 ≤ i) :
    runPrefixSum c i = ∑ j : Fin (k + 1), c j := by
  simp only [runPrefixSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact ite_eq_left_iff.mpr fun h ↦ absurd (j.isLt.trans_le hi) h

/-- Monotonicity of `runPrefixSum c`. -/
theorem runPrefixSum_mono {k : ℕ} (c : Fin (k + 1) → ℕ) {a b : ℕ} (hab : a ≤ b) :
    runPrefixSum c a ≤ runPrefixSum c b := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs <;> omega

/-- Strict step growth when `1 ≤ c i` for all `i`. -/
theorem runPrefixSum_lt_succ {k : ℕ} (c : Fin (k + 1) → ℕ) (hc : ∀ i, 1 ≤ c i)
    {i : ℕ} (hi : i < k + 1) : runPrefixSum c i < runPrefixSum c (i + 1) := by
  rw [runPrefixSum_succ c hi]
  have := hc ⟨i, hi⟩
  omega

/-- Strict monotonicity of `runPrefixSum c` on `[0, k + 1]` when `1 ≤ c i` for all `i`. -/
theorem runPrefixSum_strictMono {k : ℕ} (c : Fin (k + 1) → ℕ) (hc : ∀ i, 1 ≤ c i)
    {a b : ℕ} (hab : a < b) (hb : b ≤ k + 1) : runPrefixSum c a < runPrefixSum c b := by
  calc
    runPrefixSum c a ≤ runPrefixSum c (b - 1) := runPrefixSum_mono c (by omega)
    _ < runPrefixSum c b := by
      have hsucc := runPrefixSum_lt_succ c hc (i := b - 1) (by omega)
      rwa [show b - 1 + 1 = b by omega] at hsucc

/-- Unique run index `r : Fin (k + 1)` containing `t < n + 1`, i.e., satisfying
`runPrefixSum c r ≤ t < runPrefixSum c (r + 1)`. -/
noncomputable def runIndexOf {k n : ℕ} (c : Fin (k + 1) → ℕ) (hc_sum : ∑ i, c i = n + 1)
    (t : ℕ) (ht : t < n + 1) : Fin (k + 1) :=
  let hex : ∃ i, t < runPrefixSum c (i + 1) :=
    ⟨k, by rw [runPrefixSum_ge c le_rfl, hc_sum]; exact ht⟩
  ⟨Nat.find hex, Nat.lt_succ_iff.mpr
    (Nat.find_min' hex (by rw [runPrefixSum_ge c le_rfl, hc_sum]; exact ht))⟩

/-- Upper interval bound `t < runPrefixSum c ((runIndexOf c hc_sum t ht).1 + 1)`. -/
theorem lt_runPrefixSum_runIndexOf_succ {k n : ℕ} (c : Fin (k + 1) → ℕ)
    (hc_sum : ∑ i, c i = n + 1) {t : ℕ} (ht : t < n + 1) :
    t < runPrefixSum c ((runIndexOf c hc_sum t ht).1 + 1) :=
  Nat.find_spec (⟨k, by rw [runPrefixSum_ge c le_rfl, hc_sum]; exact ht⟩ :
    ∃ i, t < runPrefixSum c (i + 1))

/-- Lower interval bound `runPrefixSum c (runIndexOf c hc_sum t ht).1 ≤ t`. -/
theorem runPrefixSum_runIndexOf_le {k n : ℕ} (c : Fin (k + 1) → ℕ)
    (hc_sum : ∑ i, c i = n + 1) {t : ℕ} (ht : t < n + 1) :
    runPrefixSum c (runIndexOf c hc_sum t ht).1 ≤ t := by
  dsimp only [runIndexOf]
  generalize_proofs hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, runPrefixSum_zero]
    exact Nat.zero_le t
  · have hmin := Nat.find_min hex (Nat.sub_lt hpos Nat.zero_lt_one)
    rw [Nat.sub_add_cancel hpos] at hmin
    exact Nat.le_of_not_lt hmin

/-- Interval characterization of `runIndexOf`. -/
theorem runIndexOf_eq_iff {k n : ℕ} (c : Fin (k + 1) → ℕ) (hc_sum : ∑ i, c i = n + 1)
    {t : ℕ} (ht : t < n + 1) (r : Fin (k + 1)) :
    runIndexOf c hc_sum t ht = r ↔
      runPrefixSum c r.1 ≤ t ∧ t < runPrefixSum c (r.1 + 1) := by
  constructor
  · rintro rfl
    exact ⟨runPrefixSum_runIndexOf_le c hc_sum ht, lt_runPrefixSum_runIndexOf_succ c hc_sum ht⟩
  · rintro ⟨hr1, hr2⟩
    have h1 := runPrefixSum_runIndexOf_le c hc_sum ht
    have h2 := lt_runPrefixSum_runIndexOf_succ c hc_sum ht
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hmono := runPrefixSum_mono c (a := (runIndexOf c hc_sum t ht).1 + 1) (b := r.1)
        (by omega)
      omega
    · have hmono := runPrefixSum_mono c (a := r.1 + 1) (b := (runIndexOf c hc_sum t ht).1)
        (by omega)
      omega

/-- Formula `\label{eq1}` (`main.tex:617–622`): expands a sequence
`μ : Fin (2 * k + 1) → YoungDiagram` into a length-`2n` sequence by repeating each `μ (2i)`
`2 * c_i - 1` times on `[2 * S_i, 2 * S_{i+1} - 2]` and placing `μ (2i + 1)` at
`2 * S_{i+1} - 1`. -/
noncomputable def expandByRuns {k n : ℕ} (c : Fin (k + 1) → ℕ)
    (hc_sum : ∑ i, c i = n + 1) (μ : Fin (2 * k + 1) → YoungDiagram)
    (l : Fin (2 * n + 1)) : YoungDiagram :=
  let r := runIndexOf c hc_sum (l.1 / 2) (by omega)
  if h : l.1 = 2 * runPrefixSum c (r.1 + 1) - 1 ∧ r.1 < k then
    μ ⟨2 * r.1 + 1, by omega⟩
  else
    μ ⟨2 * r.1, by omega⟩

/-- Evaluation of `expandByRuns` on the constant block `2 * S_i ≤ l ≤ 2 * S_{i+1} - 2`. -/
theorem expandByRuns_eq_even_of_mem {k n : ℕ} {c : Fin (k + 1) → ℕ}
    (hc_pos : ∀ i, 1 ≤ c i) (hc_sum : ∑ i, c i = n + 1)
    (μ : Fin (2 * k + 1) → YoungDiagram) {l : Fin (2 * n + 1)} {i : Fin (k + 1)}
    (hl1 : 2 * runPrefixSum c i.1 ≤ l.1) (hl2 : l.1 ≤ 2 * runPrefixSum c (i.1 + 1) - 2) :
    expandByRuns c hc_sum μ l = μ ⟨2 * i.1, by omega⟩ := by
  have hS_pos : 1 ≤ runPrefixSum c (i.1 + 1) := by
    have := runPrefixSum_lt_succ c hc_pos i.isLt
    omega
  have hr : runIndexOf c hc_sum (l.1 / 2) (by omega) = i :=
    (runIndexOf_eq_iff c hc_sum (by omega) i).mpr ⟨by omega, by omega⟩
  dsimp only [expandByRuns]
  split_ifs with h
  · exfalso
    have heq := h.1
    rw [hr] at heq
    omega
  · exact congrArg μ (Fin.ext (by simp [hr]))

/-- Evaluation of `expandByRuns` at the transition index `l = 2 * S_{i+1} - 1` (`i < k`). -/
theorem expandByRuns_eq_odd_of_mem {k n : ℕ} {c : Fin (k + 1) → ℕ}
    (hc_pos : ∀ i, 1 ≤ c i) (hc_sum : ∑ i, c i = n + 1)
    (μ : Fin (2 * k + 1) → YoungDiagram) {l : Fin (2 * n + 1)} {i : Fin k}
    (hl : l.1 = 2 * runPrefixSum c (i.1 + 1) - 1) :
    expandByRuns c hc_sum μ l = μ ⟨2 * i.1 + 1, by omega⟩ := by
  have hlt := runPrefixSum_lt_succ c hc_pos (Nat.lt_succ_of_lt i.isLt)
  have hl_lt := l.isLt
  have hr : runIndexOf c hc_sum (l.1 / 2) (by omega) = i.castSucc := by
    refine (runIndexOf_eq_iff c hc_sum (by omega) i.castSucc).mpr ?_
    simp only [Fin.val_castSucc]
    omega
  dsimp only [expandByRuns]
  split_ifs with h
  · exact congrArg μ (Fin.ext (by simp [hr]))
  · exfalso
    apply h
    refine ⟨?_, ?_⟩
    · rw [hr]; exact hl
    · rw [hr]; exact i.isLt

end RunExpansion

section ForwardMap

/-- Converts a two-column row-add sequence `lam : RowAddBoundedSeq k 2` into a vacillating
sequence `μ` by replacing `λ^{2i+1}` with `λ^{2i+2}` whenever `λ^{2i+1}` adds a horizontal strip
of two squares to `λ^{2i}` (`main.tex:600`). -/
def collapseTwoColSeq (k : ℕ) (lam : RowAddBoundedSeq k 2) : Fin (2 * k + 1) → YoungDiagram :=
  fun t ↦
    if h : Even t.1 then
      lam.1.1 t
    else
      if (lam.1.1 t).card = (lam.1.1 ⟨t.1 - 1, by have := t.isLt; omega⟩).card + 2 then
        lam.1.1 ⟨t.1 + 1, by
          have := t.isLt
          have hne : t.1 ≠ 2 * k := fun he ↦ h ⟨k, by omega⟩
          omega⟩
      else
        lam.1.1 t

/-- At even indices `2i`, `collapseTwoColSeq` agrees with `lam`. -/
@[simp]
theorem collapseTwoColSeq_even (k : ℕ) (lam : RowAddBoundedSeq k 2) (i : Fin (k + 1)) :
    collapseTwoColSeq k lam ⟨2 * i.1, by have := i.isLt; omega⟩ =
      lam.1.1 ⟨2 * i.1, by have := i.isLt; omega⟩ := by
  dsimp only [collapseTwoColSeq]
  rw [dite_eq_left_iff.mpr fun h ↦ absurd ⟨i.1, two_mul i.1⟩ h]

/-- At odd indices `2i + 1`, `collapseTwoColSeq` replaces `λ^{2i+1}` by `λ^{2i+2}` iff
`(λ^{2i+1}).card = (λ^{2i}).card + 2`. -/
@[simp]
theorem collapseTwoColSeq_odd (k : ℕ) (lam : RowAddBoundedSeq k 2) (i : Fin k) :
    collapseTwoColSeq k lam ⟨2 * i.1 + 1, by omega⟩ =
      if (lam.1.1 ⟨2 * i.1 + 1, by omega⟩).card = (lam.1.1 ⟨2 * i.1, by omega⟩).card + 2 then
        lam.1.1 ⟨2 * i.1 + 2, by omega⟩
      else
        lam.1.1 ⟨2 * i.1 + 1, by omega⟩ := by
  dsimp only [collapseTwoColSeq]
  have hodd : ¬ Even (2 * i.1 + 1) := fun ⟨m, hm⟩ ↦ by omega
  simp only [hodd, ↓reduceDIte]
  have h0 : (⟨2 * i.1 + 1 - 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * i.1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have h1 : (⟨2 * i.1 + 1 + 1, by
      have hlt : 2 * i.1 + 1 < 2 * k + 1 := by omega
      have hne : 2 * i.1 + 1 ≠ 2 * k := fun he ↦ hodd ⟨k, by omega⟩
      omega⟩ : Fin (2 * k + 1)) = ⟨2 * i.1 + 2, by omega⟩ :=
    Fin.ext rfl
  rw [h0, h1]

/-- Every diagram in `collapseTwoColSeq k lam` has at most two columns. -/
theorem collapseTwoColSeq_rowLen_le_two (k : ℕ) (lam : RowAddBoundedSeq k 2)
    (t : Fin (2 * k + 1)) : (collapseTwoColSeq k lam t).rowLen 0 ≤ 2 := by
  dsimp only [collapseTwoColSeq]
  split_ifs <;> exact lam.2 _

/-- Initial empty diagram condition for `collapseTwoColSeq`. -/
@[simp]
theorem collapseTwoColSeq_zero (k : ℕ) (lam : RowAddBoundedSeq k 2) :
    collapseTwoColSeq k lam 0 = ⊥ := by
  have h0 : (0 : Fin (2 * k + 1)) = ⟨2 * (0 : Fin (k + 1)).1, by omega⟩ := Fin.ext rfl
  rw [h0, collapseTwoColSeq_even]
  exact lam.1.2.zero_eq_bot

/-- Final empty diagram condition for `collapseTwoColSeq`. -/
@[simp]
theorem collapseTwoColSeq_last (k : ℕ) (lam : RowAddBoundedSeq k 2) :
    collapseTwoColSeq k lam (Fin.last (2 * k)) = ⊥ := by
  have hlast : Fin.last (2 * k) = ⟨2 * (Fin.last k : Fin (k + 1)).1, by simp⟩ :=
    Fin.ext (by simp)
  rw [hlast, collapseTwoColSeq_even]
  have hlast2 : (⟨2 * (Fin.last k : Fin (k + 1)).1, by simp⟩ : Fin (2 * k + 1)) =
      Fin.last (2 * k) := Fin.ext (by simp)
  rw [hlast2]
  exact lam.1.2.last_eq_bot

/-- Case-split claim (`main.tex:629–633`) on consecutive triples `(μ^{2i}, μ^{2i+1}, μ^{2i+2})` of
`collapseTwoColSeq k lam`. -/
theorem collapseTwoColSeq_step (k : ℕ) (lam : RowAddBoundedSeq k 2) (i : Fin k) :
    let μ := collapseTwoColSeq k lam
    (YoungDiagram.IsAddAtMostOne (μ ⟨2 * i.1, by omega⟩) (μ ⟨2 * i.1 + 1, by omega⟩) ∧
        YoungDiagram.IsSingleSquareAdd (μ ⟨2 * i.1 + 2, by omega⟩) (μ ⟨2 * i.1 + 1, by omega⟩)) ∨
      (YoungDiagram.IsSingleSquareAdd (μ ⟨2 * i.1, by omega⟩) (μ ⟨2 * i.1 + 1, by omega⟩) ∧
        μ ⟨2 * i.1 + 2, by omega⟩ = μ ⟨2 * i.1 + 1, by omega⟩) := by
  intro μ
  dsimp only [μ]
  have h0 : (⟨2 * i.1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * i.castSucc.1, by omega⟩ := Fin.ext rfl
  have h2 : (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * i.succ.1, by simp⟩ :=
    Fin.ext (by simp; omega)
  rw [h0, h2, collapseTwoColSeq_even k lam i.castSucc, collapseTwoColSeq_odd k lam i,
    collapseTwoColSeq_even k lam i.succ]
  have h2' : (⟨2 * i.succ.1, by simp⟩ : Fin (2 * k + 1)) = ⟨2 * i.1 + 2, by omega⟩ := h2.symm
  simp only [Fin.val_castSucc]
  rw [h2']
  by_cases hcard : (lam.1.1 ⟨2 * i.1 + 1, by omega⟩).card =
      (lam.1.1 ⟨2 * i.1, by omega⟩).card + 2
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hcard).elim]
    refine Or.inr ⟨?_, rfl⟩
    exact isSingleSquareAdd_of_interlacedBy_add_two (lam.2 _) (lam.1.2.even_interlacedBy i) hcard
      (lam.1.2.odd_isSingleSquareAdd i)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hcard h).elim]
    refine Or.inl ⟨?_, lam.1.2.odd_isSingleSquareAdd i⟩
    exact isAddAtMostOne_of_interlacedBy_ne_add_two (lam.2 _) (lam.1.2.even_interlacedBy i) hcard

/-- `collapseTwoColSeq k lam` is a vacillating sequence. -/
theorem isVacillatingSeq_collapseTwoColSeq (k : ℕ) (lam : RowAddBoundedSeq k 2) :
    YoungDiagram.IsVacillatingSeq k (collapseTwoColSeq k lam) := by
  refine (YoungDiagram.isVacillatingSeq_iff k _).mpr
    ⟨collapseTwoColSeq_zero k lam, collapseTwoColSeq_last k lam, fun i ↦ ?_⟩
  rcases collapseTwoColSeq_step k lam i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, YoungDiagram.isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mpr (Or.inr h2)⟩
  · refine ⟨YoungDiagram.isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mpr (Or.inr h1), ?_⟩
    rw [h2]
    exact YoungDiagram.isAddAtMostOne_refl _

/-- No triple `(μ^{2i}, μ^{2i+1}, μ^{2i+2})` of `collapseTwoColSeq k lam` is constant. -/
theorem not_const_triple_collapseTwoColSeq (k : ℕ) (lam : RowAddBoundedSeq k 2) (i : Fin k) :
    let μ := collapseTwoColSeq k lam
    ¬ (μ ⟨2 * i.1, by omega⟩ = μ ⟨2 * i.1 + 1, by omega⟩ ∧
      μ ⟨2 * i.1 + 1, by omega⟩ = μ ⟨2 * i.1 + 2, by omega⟩) := by
  intro μ h
  have h1_eq : collapseTwoColSeq k lam ⟨2 * i.1, by omega⟩ =
      collapseTwoColSeq k lam ⟨2 * i.1 + 1, by omega⟩ := h.1
  have h2_eq : collapseTwoColSeq k lam ⟨2 * i.1 + 1, by omega⟩ =
      collapseTwoColSeq k lam ⟨2 * i.1 + 2, by omega⟩ := h.2
  rcases collapseTwoColSeq_step k lam i with ⟨_, h2⟩ | ⟨h1, _⟩
  · have hc := h2.card_eq
    rw [h2_eq] at hc
    omega
  · have hc := h1.card_eq
    rw [h1_eq] at hc
    omega

private lemma expandByRuns_triple_aux {n k : ℕ} (c : Fin (k + 1) → ℕ)
    (hc_pos : ∀ i, 1 ≤ c i) (hc_sum : ∑ i, c i = n + 1)
    (μ : Fin (2 * k + 1) → YoungDiagram) (j : Fin n) :
    let r := runIndexOf c hc_sum j.1 (by omega)
    if _h : j.1 + 1 < runPrefixSum c (r.1 + 1) then
      expandByRuns c hc_sum μ ⟨2 * j.1, by omega⟩ = μ ⟨2 * r.1, by omega⟩ ∧
        expandByRuns c hc_sum μ ⟨2 * j.1 + 1, by omega⟩ = μ ⟨2 * r.1, by omega⟩ ∧
        expandByRuns c hc_sum μ ⟨2 * j.1 + 2, by omega⟩ = μ ⟨2 * r.1, by omega⟩
    else
      ∃ hr : r.1 < k,
        expandByRuns c hc_sum μ ⟨2 * j.1, by omega⟩ = μ ⟨2 * r.1, by omega⟩ ∧
          expandByRuns c hc_sum μ ⟨2 * j.1 + 1, by omega⟩ = μ ⟨2 * r.1 + 1, by omega⟩ ∧
          expandByRuns c hc_sum μ ⟨2 * j.1 + 2, by omega⟩ = μ ⟨2 * r.1 + 2, by omega⟩ := by
  intro r
  have hj_lt := j.isLt
  have h1 : runPrefixSum c r.1 ≤ j.1 := runPrefixSum_runIndexOf_le c hc_sum (t := j.1) (by omega)
  have h2 : j.1 < runPrefixSum c (r.1 + 1) :=
    lt_runPrefixSum_runIndexOf_succ c hc_sum (t := j.1) (by omega)
  split_ifs with hj
  · refine ⟨?_, ?_, ?_⟩
    · exact expandByRuns_eq_even_of_mem hc_pos hc_sum μ (i := r) (by dsimp only; omega)
        (by dsimp only; omega)
    · exact expandByRuns_eq_even_of_mem hc_pos hc_sum μ (i := r) (by dsimp only; omega)
        (by dsimp only; omega)
    · exact expandByRuns_eq_even_of_mem hc_pos hc_sum μ (i := r) (by dsimp only; omega)
        (by dsimp only; omega)
  · have heq : j.1 + 1 = runPrefixSum c (r.1 + 1) := by omega
    have hrk : r.1 < k := by
      by_contra hnot
      have hr_eq : r.1 = k := by have := r.isLt; omega
      have hsum : runPrefixSum c (r.1 + 1) = n + 1 := by
        rw [hr_eq, runPrefixSum_ge c le_rfl, hc_sum]
      omega
    refine ⟨hrk, ?_, ?_, ?_⟩
    · exact expandByRuns_eq_even_of_mem hc_pos hc_sum μ (i := r) (by dsimp only; omega)
        (by dsimp only; omega)
    · exact expandByRuns_eq_odd_of_mem hc_pos hc_sum μ (i := ⟨r.1, hrk⟩) (by dsimp only; omega)
    · have hnext := runPrefixSum_lt_succ c hc_pos (i := r.1 + 1) (by omega)
      have hev := expandByRuns_eq_even_of_mem hc_pos hc_sum μ
        (l := ⟨2 * j.1 + 2, by omega⟩) (i := ⟨r.1 + 1, by omega⟩) (by dsimp only; omega)
        (by dsimp only; omega)
      convert hev using 2

private lemma isVacillatingSeq_expandByRuns_aux {n k : ℕ} (c : Fin (k + 1) → ℕ)
    (hc_pos : ∀ i, 1 ≤ c i) (hc_sum : ∑ i, c i = n + 1)
    (lam : RowAddBoundedSeq k 2) :
    YoungDiagram.IsVacillatingSeq n (expandByRuns c hc_sum (collapseTwoColSeq k lam)) := by
  let μ := collapseTwoColSeq k lam
  refine (YoungDiagram.isVacillatingSeq_iff n _).mpr ⟨?_, ?_, fun j ↦ ?_⟩
  · have hpos := hc_pos 0
    have hS1 : runPrefixSum c 1 = c 0 := by
      rw [runPrefixSum_succ c (Nat.succ_pos k), runPrefixSum_zero, Nat.zero_add]; rfl
    have hev := expandByRuns_eq_even_of_mem hc_pos hc_sum μ (l := (0 : Fin (2 * n + 1))) (i := 0)
      (by simp) (by simp only [Fin.val_zero]; rw [hS1]; omega)
    rw [hev]
    exact collapseTwoColSeq_zero k lam
  · have hpos := hc_pos (Fin.last k)
    have hS_last : runPrefixSum c (k + 1) = n + 1 := by rw [runPrefixSum_ge c le_rfl, hc_sum]
    have hS_prev : runPrefixSum c k + c (Fin.last k) = n + 1 := by
      have hsucc := runPrefixSum_succ c (Nat.lt_succ_self k)
      rw [hS_last] at hsucc
      exact hsucc.symm
    have hev := expandByRuns_eq_even_of_mem hc_pos hc_sum μ (l := Fin.last (2 * n))
      (i := Fin.last k) (by simp only [Fin.val_last]; omega)
      (by simp only [Fin.val_last]; rw [hS_last]; omega)
    rw [hev]
    have hlast : (⟨2 * (Fin.last k : Fin (k + 1)).1, by simp⟩ : Fin (2 * k + 1)) =
        Fin.last (2 * k) := Fin.ext (by simp)
    rw [hlast]
    exact collapseTwoColSeq_last k lam
  · have htr := expandByRuns_triple_aux c hc_pos hc_sum μ j
    dsimp only at htr
    split_ifs at htr with hj
    · rcases htr with ⟨h0, h1, h2⟩
      rw [h0, h1, h2]
      exact ⟨YoungDiagram.isAddAtMostOne_refl _, YoungDiagram.isAddAtMostOne_refl _⟩
    · rcases htr with ⟨hrk, h0, h1, h2⟩
      rw [h0, h1, h2]
      have hvac := (YoungDiagram.isVacillatingSeq_iff k μ).mp
        (isVacillatingSeq_collapseTwoColSeq k lam)
      exact hvac.2.2 ⟨_, hrk⟩

private noncomputable def psiRaw (n : ℕ)
    (x : {x : Combinatorics.AscentSequence (n + 1) // x.Avoids210}) :
    Fin (2 * n + 1) → YoungDiagram :=
  let p := Combinatorics.ascentSequenceRunEquiv n x.1
  let k := p.1.1
  let prim : {u : Combinatorics.PrimitiveAscentSequence (k + 1) // u.Avoids210} :=
    ⟨p.1.2.1, (Combinatorics.avoids210_ascentSequenceRunEquiv_iff n x.1).mpr x.2⟩
  let lam := nSetEquivRowAddTwoColSeq k (phi k prim)
  expandByRuns p.1.2.2 p.2.2 (collapseTwoColSeq k lam)

/-- Forward map `ψ : A_{n+1}(210) → \mathcal{V}_n` of Theorem 3.6. -/
noncomputable def psi (n : ℕ)
    (x : {x : Combinatorics.AscentSequence (n + 1) // x.Avoids210}) : VacillatingTwoColSeq n :=
  let p := Combinatorics.ascentSequenceRunEquiv n x.1
  let k := p.1.1
  let prim : {u : Combinatorics.PrimitiveAscentSequence (k + 1) // u.Avoids210} :=
    ⟨p.1.2.1, (Combinatorics.avoids210_ascentSequenceRunEquiv_iff n x.1).mpr x.2⟩
  let lam := nSetEquivRowAddTwoColSeq k (phi k prim)
  ⟨⟨psiRaw n x, isVacillatingSeq_expandByRuns_aux p.1.2.2 p.2.1 p.2.2 lam⟩, fun l ↦ by
    dsimp only [psiRaw, expandByRuns]
    split_ifs <;> exact collapseTwoColSeq_rowLen_le_two _ _ _⟩

/-- Explicit evaluation formula for `(psi n x).1.1` via `expandByRuns` and
`collapseTwoColSeq`. -/
theorem psi_apply_coe (n : ℕ)
    (x : {x : Combinatorics.AscentSequence (n + 1) // x.Avoids210}) :
    (psi n x).1.1 =
      let p := Combinatorics.ascentSequenceRunEquiv n x.1
      let k := p.1.1
      let prim : {u : Combinatorics.PrimitiveAscentSequence (k + 1) // u.Avoids210} :=
        ⟨p.1.2.1, (Combinatorics.avoids210_ascentSequenceRunEquiv_iff n x.1).mpr x.2⟩
      expandByRuns p.1.2.2 p.2.2
        (collapseTwoColSeq k (nSetEquivRowAddTwoColSeq k (phi k prim))) := by
  rfl

private lemma psi_active_aux {n k : ℕ} (c : Fin (k + 1) → ℕ)
    (hc_pos : ∀ i, 1 ≤ c i) (hc_sum : ∑ i, c i = n + 1) (lam : RowAddBoundedSeq k 2)
    (j : Fin n) :
    let V := expandByRuns c hc_sum (collapseTwoColSeq k lam)
    ¬ (V ⟨2 * j.1, by omega⟩ = V ⟨2 * j.1 + 1, by omega⟩ ∧
        V ⟨2 * j.1 + 1, by omega⟩ = V ⟨2 * j.1 + 2, by omega⟩) ↔
      ∃ i : Fin k, j.1 = runPrefixSum c (i.1 + 1) - 1 := by
  intro V
  let μ := collapseTwoColSeq k lam
  have htr := expandByRuns_triple_aux c hc_pos hc_sum μ j
  dsimp only at htr
  change ¬ (expandByRuns c hc_sum μ ⟨2 * j.1, _⟩ = expandByRuns c hc_sum μ ⟨2 * j.1 + 1, _⟩ ∧
      expandByRuns c hc_sum μ ⟨2 * j.1 + 1, _⟩ = expandByRuns c hc_sum μ ⟨2 * j.1 + 2, _⟩) ↔ _
  split_ifs at htr with hj
  · rcases htr with ⟨h0, h1, h2⟩
    rw [h0, h1, h2]
    constructor
    · intro hne; exact (hne ⟨rfl, rfl⟩).elim
    · rintro ⟨i, hi⟩
      let r := runIndexOf c hc_sum j.1 (by omega)
      have hr1 : runPrefixSum c r.1 ≤ j.1 :=
        runPrefixSum_runIndexOf_le c hc_sum (t := j.1) (by omega)
      have hr2 : j.1 < runPrefixSum c (r.1 + 1) :=
        lt_runPrefixSum_runIndexOf_succ c hc_sum (t := j.1) (by omega)
      have hSi := runPrefixSum_lt_succ c hc_pos (Nat.lt_succ_of_lt i.isLt)
      rcases lt_trichotomy i.1 r.1 with hir | hir | hir
      · have hle : runPrefixSum c (i.1 + 1) ≤ runPrefixSum c r.1 :=
          runPrefixSum_mono c (by omega)
        omega
      · rw [hir] at hi
        change j.1 + 1 < runPrefixSum c (r.1 + 1) at hj
        omega
      · have hle : runPrefixSum c (r.1 + 1) ≤ runPrefixSum c i.1 :=
          runPrefixSum_mono c (by omega)
        omega
  · rcases htr with ⟨hrk, h0, h1, h2⟩
    rw [h0, h1, h2]
    constructor
    · intro _
      refine ⟨⟨_, hrk⟩, ?_⟩
      dsimp only
      change ¬ j.1 + 1 < runPrefixSum c ((runIndexOf c hc_sum j.1 (by omega)).1 + 1) at hj
      have h2 := lt_runPrefixSum_runIndexOf_succ c hc_sum (t := j.1) (by omega)
      omega
    · intro _
      exact not_const_triple_collapseTwoColSeq k lam ⟨_, hrk⟩

/-- Characterization of active (non-constant-triple) indices in `psi n x`: `j < n` is active
if and only if `j = S_{i+1} - 1` for some `i < k`. -/
theorem psi_active_iff (n : ℕ)
    (x : {x : Combinatorics.AscentSequence (n + 1) // x.Avoids210}) (j : Fin n) :
    let p := Combinatorics.ascentSequenceRunEquiv n x.1
    let c := p.1.2.2
    ¬ ((psi n x).1.1 ⟨2 * j.1, by omega⟩ = (psi n x).1.1 ⟨2 * j.1 + 1, by omega⟩ ∧
        (psi n x).1.1 ⟨2 * j.1 + 1, by omega⟩ = (psi n x).1.1 ⟨2 * j.1 + 2, by omega⟩) ↔
      ∃ i : Fin p.1.1, j.1 = runPrefixSum c (i.1 + 1) - 1 := by
  let p := Combinatorics.ascentSequenceRunEquiv n x.1
  let prim : {u : Combinatorics.PrimitiveAscentSequence (p.1.1 + 1) // u.Avoids210} :=
    ⟨p.1.2.1, (Combinatorics.avoids210_ascentSequenceRunEquiv_iff n x.1).mpr x.2⟩
  exact psi_active_aux p.1.2.2 p.2.1 p.2.2 (nSetEquivRowAddTwoColSeq p.1.1 (phi p.1.1 prim)) j

private lemma expandByRuns_zero_run {n k : ℕ} (hk : k = 0) (c : Fin (k + 1) → ℕ)
    (hc_pos : ∀ i, 1 ≤ c i) (hc_sum : ∑ i, c i = n + 1)
    (lam : RowAddBoundedSeq k 2) (l : Fin (2 * n + 1)) :
    expandByRuns c hc_sum (collapseTwoColSeq k lam) l = ⊥ := by
  subst hk
  have hS : runPrefixSum c 1 = n + 1 := by
    rw [runPrefixSum_ge c le_rfl, hc_sum]
  have hev := expandByRuns_eq_even_of_mem hc_pos hc_sum (collapseTwoColSeq 0 lam) (l := l)
    (i := 0) (by simp) (by simp only [Fin.val_zero]; rw [hS]; exact Nat.le_pred_of_lt l.isLt)
  rw [hev]
  exact collapseTwoColSeq_zero 0 lam

/-- When `x` is constant (one run, `k = 0`), `psi n x = emptyVacillatingTwoColSeq n`
(`main.tex:594`). -/
theorem psi_of_runLen_zero (n : ℕ)
    (x : {x : Combinatorics.AscentSequence (n + 1) // x.Avoids210})
    (hk : (Combinatorics.ascentSequenceRunEquiv n x.1).1.1 = 0) :
    psi n x = emptyVacillatingTwoColSeq n := by
  apply Subtype.ext
  apply Subtype.ext
  funext l
  rw [emptyVacillatingTwoColSeq_apply_coe, YoungDiagram.emptyVacillatingSeq_apply_coe]
  let p := Combinatorics.ascentSequenceRunEquiv n x.1
  let prim : {u : Combinatorics.PrimitiveAscentSequence (p.1.1 + 1) // u.Avoids210} :=
    ⟨p.1.2.1, (Combinatorics.avoids210_ascentSequenceRunEquiv_iff n x.1).mpr x.2⟩
  exact expandByRuns_zero_run hk p.1.2.2 p.2.1 p.2.2
    (nSetEquivRowAddTwoColSeq p.1.1 (phi p.1.1 prim)) l

end ForwardMap

end Papers.arxiv_1208_1915
