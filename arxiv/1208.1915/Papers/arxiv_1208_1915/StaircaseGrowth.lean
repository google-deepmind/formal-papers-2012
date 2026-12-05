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

public import Papers.arxiv_1208_1915.Defs

/-!
# Growth Diagrams for `01`-Fillings of Ferrers Shapes and Staircase Bijections

This module formalizes Section 2 of Sherry H. F. Yan, *"Ascent sequences and 3-nonnesting set
partitions"* (`arXiv:1208.1915`, lines 170–427), building on `Papers/arxiv_1208_1915/Defs.lean`:

1. **Ferrers growth correspondence (Theorem 2.1)**: explicit bijection `ferrersFillingGrowthEquiv`
   between `01`-fillings of any Ferrers shape `F` and boundary growth sequences, together with the
   horizontal-strip (column-wise) and vertical-strip (row-wise) step characterizations.
2. **Longest NE- and SE-chain lengths at corners (Theorem 2.2)**: exact characterization and
   `sSup` / maximum-length equalities equating `lam.rowLen 0` (`\lambda_1`) and `lam.colLen 0`
   (`lam.transpose.rowLen 0`, `\lambda'_1`) to the longest NE- and SE-chains south-west of any
   corner.
3. **Local cell properties and single-square step lemma (Lemma 2.3)**: all six forward local cell
   properties `(a)`–`(f)` for `YoungDiagram.growthForward` and the global single-square addition
   and deletion characterizations on `.right` and `.down` boundary steps.
4. **Staircase growth bijections (Theorems 2.4–2.7)**: `IsRowAddSeq`, `RowAddSeq`,
   `RowAddBoundedSeq`, and bijections for row-exact fillings, at-most-one-per-row/column fillings,
   and their NE-chain-bounded restrictions on `YoungDiagram.staircase n`.
5. **`k`-nonnesting partitions and bounded fillings (Theorem 2.8)**: bijection
   `kNonnestingIccEquivAtMostOneNoNEChain` between `k`-nonnesting set partitions of `[n + 1]` and
   at-most-one-per-row/column fillings of `Δ_n` avoiding NE-chains of length `k`, plus the
   resulting reduction to `VacillatingTwoColSeq n`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1208_1915.ferrersFillingGrowthEquiv`,
  `Papers.arxiv_1208_1915.interlacedBy_iff_colLen_le_and_le_succ`,
  `Papers.arxiv_1208_1915.isVerticalStrip_iff_rowLen_le_and_le_succ`.
* `Papers.arxiv_1208_1915.rowLen_zero_rectGrowth_eq_sSup_neChain`,
  `Papers.arxiv_1208_1915.colLen_zero_rectGrowth_eq_sSup_seChain`,
  `Papers.arxiv_1208_1915.rowLen_zero_ferrersGrowthBoundary_eq_sSup_neChain`,
  `Papers.arxiv_1208_1915.colLen_zero_ferrersGrowthBoundary_eq_sSup_seChain`.
* `Papers.arxiv_1208_1915.growthForward_local_properties`,
  `Papers.arxiv_1208_1915.isSingleSquareAdd_ferrersGrowthBoundary_right_iff`,
  `Papers.arxiv_1208_1915.isSingleSquareAdd_ferrersGrowthBoundary_down_iff`.
* `Papers.arxiv_1208_1915.IsRowAddSeq`, `Papers.arxiv_1208_1915.RowAddSeq`,
  `Papers.arxiv_1208_1915.RowAddBoundedSeq`,
  `Papers.arxiv_1208_1915.rowExactFillingEquivRowAddSeq`,
  `Papers.arxiv_1208_1915.atMostOneRowColFillingEquivVacillating`,
  `Papers.arxiv_1208_1915.rowExactNoNEChainEquivRowAddBoundedSeq`,
  `Papers.arxiv_1208_1915.atMostOneRowColNoNEChainEquivVacillatingBounded`.
* `Papers.arxiv_1208_1915.kNonnestingIccEquivAtMostOneNoNEChain`,
  `Papers.arxiv_1208_1915.threeNonnestingIccEquivVacillatingTwoColSeq`.

## Source correspondence

Source file: `main.tex` (`arXiv:1208.1915`), Section 2:

* Theorem 2.1 (`\label{th1}`, lines 300–304): `ferrersFillingGrowthEquiv`,
  `isFerrersGrowthSeq_step_right`, `isFerrersGrowthSeq_step_down`,
  `interlacedBy_iff_colLen_le_and_le_succ`, `isVerticalStrip_iff_rowLen_le_and_le_succ`.
* Theorem 2.2 (`\label{th4}`, lines 311–313): `rowLen_zero_rectGrowth_isGreatest_neChain`,
  `rowLen_zero_rectGrowth_eq_sSup_neChain`, `colLen_zero_rectGrowth_isGreatest_seChain`,
  `colLen_zero_rectGrowth_eq_sSup_seChain`, `rowLen_zero_ferrersGrowthBoundary_eq_sSup_neChain`,
  `colLen_zero_ferrersGrowthBoundary_eq_sSup_seChain`,
  `transpose_rowLen_zero_ferrersGrowthBoundary_eq_sSup_seChain`.
* Lemma 2.3 (`\label{mainle}`, lines 318–343): `growthForward_eq_left_of_zero_eq`,
  `isSingleSquareAdd_growthForward_left_of_one_eq`,
  `isSingleSquareAdd_growthForward_left_of_zero_isSingleSquareAdd`,
  `growthForward_eq_right_of_zero_eq`, `isSingleSquareAdd_growthForward_right_of_one_eq`,
  `isSingleSquareAdd_growthForward_right_of_zero_isSingleSquareAdd`,
  `growthForward_local_properties`,
  `isSingleSquareAdd_ferrersGrowthBoundary_right_iff`,
  `isSingleSquareAdd_ferrersGrowthBoundary_down_iff`.
* Theorem 2.4 (`\label{th2}`, lines 349–352): `IsRowAddSeq`, `RowAddSeq`,
  `rowExactFillingEquivRowAddSeq`, `rowExactFillingEquivRowAddSeq_zero_apply`.
* Theorem 2.5 (`\label{th3}`, lines 356–359): `atMostOneRowColFillingEquivVacillating`.
* Theorem 2.6 (`\label{th5}`, lines 367–370): `RowAddBoundedSeq`,
  `rowExactNoNEChainEquivRowAddBoundedSeq`, `nSetEquivRowAddTwoColSeq`.
* Theorem 2.7 (`\label{th6}`, lines 372–375): `atMostOneRowColNoNEChainEquivVacillatingBounded`.
* Theorem 2.8 (`\label{th7}`, lines 377–427): `finpartitionIccEquivAtMostOneRowColFilling`,
  `isKNonnesting_iff_noNEChain_finpartitionIccEquivAtMostOneRowColFilling`,
  `kNonnestingIccEquivAtMostOneNoNEChain`, `kNonnestingIccEquivVacillatingBounded`,
  `threeNonnestingIccEquivVacillatingTwoColSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1208_1915

section FerrersGrowthSequences

/-- Horizontal strip (interlacing) characterized column-wise: `μ` is obtained from `ν` by doing
nothing or adding at most one square in each column. -/
theorem interlacedBy_iff_colLen_le_and_le_succ {μ ν : YoungDiagram} :
    μ.InterlacedBy ν ↔ ∀ j : ℕ, ν.colLen j ≤ μ.colLen j ∧ μ.colLen j ≤ ν.colLen j + 1 := by
  rw [← YoungDiagram.transpose_transpose μ, ← YoungDiagram.transpose_transpose ν,
    ← YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose, YoungDiagram.isVerticalStrip_iff]
  simp only [YoungDiagram.transpose_transpose, YoungDiagram.rowLen_transpose]

/-- Vertical strip characterized row-wise: `μ` is obtained from `ν` by doing nothing or adding at
most one square in each row (equivalently, `ν` deletes at most one square per row from `μ`). -/
theorem isVerticalStrip_iff_rowLen_le_and_le_succ {μ ν : YoungDiagram} :
    μ.IsVerticalStrip ν ↔ ∀ r : ℕ, ν.rowLen r ≤ μ.rowLen r ∧ μ.rowLen r ≤ ν.rowLen r + 1 :=
  YoungDiagram.isVerticalStrip_iff

/-- **Theorem 2.1**: For any Ferrers shape `F`, `01`-fillings of `F` are in
explicit bijection with Ferrers boundary growth sequences along `YoungDiagram.ferrersWord F`. -/
noncomputable def ferrersFillingGrowthEquiv (F : YoungDiagram) :
    {M : ℕ → ℕ → ℕ // F.IsFerrersFilling M} ≃
      {lam : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram //
        YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) lam} :=
  YoungDiagram.ferrersGrowthEquiv F

/-- Explicit formula for `ferrersFillingGrowthEquiv` as the Ferrers boundary growth sequence. -/
@[simp]
theorem ferrersFillingGrowthEquiv_apply_coe (F : YoungDiagram)
    (M : {M : ℕ → ℕ → ℕ // F.IsFerrersFilling M}) :
    (ferrersFillingGrowthEquiv F M :
        Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram) =
      F.ferrersGrowthBoundary M.1 :=
  YoungDiagram.ferrersGrowthEquiv_apply_coe F M

/-- Inverse identity for `ferrersFillingGrowthEquiv`: the boundary growth sequence of the
reconstructed filling recovers `lam`. -/
@[simp]
theorem ferrersGrowthBoundary_symm_ferrersFillingGrowthEquiv (F : YoungDiagram)
    (lam : {lam : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram //
      YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) lam}) :
    F.ferrersGrowthBoundary ((ferrersFillingGrowthEquiv F).symm lam).1 = lam.1 :=
  YoungDiagram.ferrersGrowthBoundary_symm_ferrersGrowthEquiv F lam

/-- Step-wise characterization at a `.right` boundary step of a Ferrers growth sequence:
`lam i.succ` equals `lam i.castSucc` or adds a horizontal strip (at most one cell per column). -/
theorem isFerrersGrowthSeq_step_right {F : YoungDiagram}
    {lam : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram}
    (hlam : YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) lam)
    {i : Fin (YoungDiagram.ferrersWord F).length}
    (hi : (YoungDiagram.ferrersWord F)[i] = .right) :
    (lam i.succ).InterlacedBy (lam i.castSucc) ∧
      ∀ j : ℕ, (lam i.castSucc).colLen j ≤ (lam i.succ).colLen j ∧
        (lam i.succ).colLen j ≤ (lam i.castSucc).colLen j + 1 := by
  have hstep := (YoungDiagram.isFerrersGrowthSeq_iff.mp hlam).2.2 i
  rw [hi] at hstep
  exact ⟨hstep, interlacedBy_iff_colLen_le_and_le_succ.mp hstep⟩

/-- Step-wise characterization at a `.down` boundary step of a Ferrers growth sequence:
`lam i.succ` equals `lam i.castSucc` or deletes a vertical strip (at most one cell per row). -/
theorem isFerrersGrowthSeq_step_down {F : YoungDiagram}
    {lam : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram}
    (hlam : YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) lam)
    {i : Fin (YoungDiagram.ferrersWord F).length}
    (hi : (YoungDiagram.ferrersWord F)[i] = .down) :
    (lam i.castSucc).IsVerticalStrip (lam i.succ) ∧
      ∀ r : ℕ, (lam i.succ).rowLen r ≤ (lam i.castSucc).rowLen r ∧
        (lam i.castSucc).rowLen r ≤ (lam i.succ).rowLen r + 1 := by
  have hstep := (YoungDiagram.isFerrersGrowthSeq_iff.mp hlam).2.2 i
  rw [hi] at hstep
  exact ⟨hstep, isVerticalStrip_iff_rowLen_le_and_le_succ.mp hstep⟩

end FerrersGrowthSequences

section ChainLengthsAtCorners

private lemma nat_eq_sSup_of_greatest {S : Set ℕ} {m : ℕ} (hm : m ∈ S)
    (hle : ∀ k ∈ S, k ≤ m) : m = sSup S :=
  le_antisymm (le_csSup ⟨m, hle⟩ hm) (csSup_le ⟨m, hm⟩ hle)

/-- **Theorem 2.2 (`\label{th4}`, rectangular NE-chain form)**: For any `01`-matrix `M` and corner
`(x, y)`, there exists an NE-chain of length `k` strictly south-west of `(x, y)` if and only if
`k ≤ (rectGrowth M x y).rowLen 0`. -/
theorem exists_isRectNEChain_length_iff {M : ℕ → ℕ → ℕ} (hM : ∀ x y, M x y ≤ 1)
    (x y k : ℕ) :
    (∃ c, YoungDiagram.IsRectNEChain M x y c ∧ c.length = k) ↔
      k ≤ (YoungDiagram.rectGrowth M x y).rowLen 0 :=
  YoungDiagram.exists_isRectNEChain_length_iff_le_rowLen_rectGrowth hM x y k

/-- **Theorem 2.2 (`\label{th4}`, maximum NE-chain at an arbitrary corner)**: The first row length
`(rectGrowth M x y).rowLen 0` is the maximum length of an NE-chain in `[0, x) × [0, y)`. -/
theorem rowLen_zero_rectGrowth_isGreatest_neChain {M : ℕ → ℕ → ℕ} (hM : ∀ x y, M x y ≤ 1)
    (x y : ℕ) :
    (∃ c, YoungDiagram.IsRectNEChain M x y c ∧
        c.length = (YoungDiagram.rectGrowth M x y).rowLen 0) ∧
      ∀ c, YoungDiagram.IsRectNEChain M x y c →
        c.length ≤ (YoungDiagram.rectGrowth M x y).rowLen 0 :=
  ⟨(exists_isRectNEChain_length_iff hM x y _).mpr le_rfl,
    fun c hc ↦ (exists_isRectNEChain_length_iff hM x y c.length).mp ⟨c, hc, rfl⟩⟩

/-- **Theorem 2.2 (`\label{th4}`, `sSup` NE-chain at an arbitrary corner)**:
`(rectGrowth M x y).rowLen 0` equals the supremum of lengths of NE-chains in `[0, x) × [0, y)`. -/
theorem rowLen_zero_rectGrowth_eq_sSup_neChain {M : ℕ → ℕ → ℕ} (hM : ∀ x y, M x y ≤ 1)
    (x y : ℕ) :
    (YoungDiagram.rectGrowth M x y).rowLen 0 =
      sSup {k : ℕ | ∃ c, YoungDiagram.IsRectNEChain M x y c ∧ c.length = k} := by
  have hmax := rowLen_zero_rectGrowth_isGreatest_neChain hM x y
  refine nat_eq_sSup_of_greatest hmax.1 ?_
  rintro k ⟨c, hc, rfl⟩
  exact hmax.2 c hc

/-- **Theorem 2.2 (`\label{th4}`, rectangular SE-chain form)**: For any `01`-matrix `M` and corner
`(x, y)`, there exists an SE-chain of length `k` strictly south-west of `(x, y)` if and only if
`k ≤ (rectGrowth M x y).colLen 0`. -/
theorem exists_isRectSEChain_length_iff {M : ℕ → ℕ → ℕ} (hM : ∀ x y, M x y ≤ 1)
    (x y k : ℕ) :
    (∃ c, YoungDiagram.IsRectSEChain M x y c ∧ c.length = k) ↔
      k ≤ (YoungDiagram.rectGrowth M x y).colLen 0 :=
  YoungDiagram.exists_isRectSEChain_length_iff_le_colLen_rectGrowth hM x y k

/-- **Theorem 2.2 (`\label{th4}`, maximum SE-chain at an arbitrary corner)**: The first column
height `(rectGrowth M x y).colLen 0` is the maximum length of an SE-chain in `[0, x) × [0, y)`. -/
theorem colLen_zero_rectGrowth_isGreatest_seChain {M : ℕ → ℕ → ℕ} (hM : ∀ x y, M x y ≤ 1)
    (x y : ℕ) :
    (∃ c, YoungDiagram.IsRectSEChain M x y c ∧
        c.length = (YoungDiagram.rectGrowth M x y).colLen 0) ∧
      ∀ c, YoungDiagram.IsRectSEChain M x y c →
        c.length ≤ (YoungDiagram.rectGrowth M x y).colLen 0 :=
  ⟨(exists_isRectSEChain_length_iff hM x y _).mpr le_rfl,
    fun c hc ↦ (exists_isRectSEChain_length_iff hM x y c.length).mp ⟨c, hc, rfl⟩⟩

/-- **Theorem 2.2 (`\label{th4}`, `sSup` SE-chain at an arbitrary corner)**:
`(rectGrowth M x y).colLen 0` equals the supremum of lengths of SE-chains in `[0, x) × [0, y)`. -/
theorem colLen_zero_rectGrowth_eq_sSup_seChain {M : ℕ → ℕ → ℕ} (hM : ∀ x y, M x y ≤ 1)
    (x y : ℕ) :
    (YoungDiagram.rectGrowth M x y).colLen 0 =
      sSup {k : ℕ | ∃ c, YoungDiagram.IsRectSEChain M x y c ∧ c.length = k} := by
  have hmax := colLen_zero_rectGrowth_isGreatest_seChain hM x y
  refine nat_eq_sSup_of_greatest hmax.1 ?_
  rintro k ⟨c, hc, rfl⟩
  exact hmax.2 c hc

/-- **Theorem 2.2 (`\label{th4}`, boundary NE-chain length iff)**: At boundary corner `i` of a
Ferrers shape `F` with coordinates `p`, there exists an NE-chain of length `k` in `[0, p.1) ×
[0, p.2)` if and only if `k ≤ (F.ferrersGrowthBoundary M i).rowLen 0`. -/
theorem exists_isRectNEChain_ferrersBoundaryCorner_length_iff (F : YoungDiagram)
    {M : ℕ → ℕ → ℕ} (hM : F.IsFerrersFilling M)
    (i : Fin ((YoungDiagram.ferrersWord F).length + 1)) (k : ℕ) :
    let p := (YoungDiagram.ferrersBoundaryCorners F)[i.1]'(i.isLt.trans_eq
      (by rw [YoungDiagram.length_ferrersBoundaryCorners, YoungDiagram.length_ferrersWord]))
    (∃ c, YoungDiagram.IsRectNEChain M p.1 p.2 c ∧ c.length = k) ↔
      k ≤ (F.ferrersGrowthBoundary M i).rowLen 0 :=
  YoungDiagram.exists_isRectNEChain_ferrersBoundaryCorner_iff F hM.le_one i k

/-- **Theorem 2.2 (`\label{th4}`, boundary maximum NE-chain)**: At boundary corner `i`,
`(F.ferrersGrowthBoundary M i).rowLen 0` is the maximum length of an NE-chain in
`[0, p.1) × [0, p.2)`. -/
theorem rowLen_zero_ferrersGrowthBoundary_isGreatest_neChain (F : YoungDiagram)
    {M : ℕ → ℕ → ℕ} (hM : F.IsFerrersFilling M)
    (i : Fin ((YoungDiagram.ferrersWord F).length + 1)) :
    let p := (YoungDiagram.ferrersBoundaryCorners F)[i.1]'(i.isLt.trans_eq
      (by rw [YoungDiagram.length_ferrersBoundaryCorners, YoungDiagram.length_ferrersWord]))
    (∃ c, YoungDiagram.IsRectNEChain M p.1 p.2 c ∧
        c.length = (F.ferrersGrowthBoundary M i).rowLen 0) ∧
      ∀ c, YoungDiagram.IsRectNEChain M p.1 p.2 c →
        c.length ≤ (F.ferrersGrowthBoundary M i).rowLen 0 := by
  intro p
  rw [YoungDiagram.ferrersGrowthBoundary_apply]
  exact rowLen_zero_rectGrowth_isGreatest_neChain hM.le_one p.1 p.2

/-- **Theorem 2.2 (`\label{th4}`, boundary `sSup` NE-chain)**: At boundary corner `i`,
`(F.ferrersGrowthBoundary M i).rowLen 0` equals the supremum of lengths of NE-chains in
`[0, p.1) × [0, p.2)`. -/
theorem rowLen_zero_ferrersGrowthBoundary_eq_sSup_neChain (F : YoungDiagram)
    {M : ℕ → ℕ → ℕ} (hM : F.IsFerrersFilling M)
    (i : Fin ((YoungDiagram.ferrersWord F).length + 1)) :
    let p := (YoungDiagram.ferrersBoundaryCorners F)[i.1]'(i.isLt.trans_eq
      (by rw [YoungDiagram.length_ferrersBoundaryCorners, YoungDiagram.length_ferrersWord]))
    (F.ferrersGrowthBoundary M i).rowLen 0 =
      sSup {k : ℕ | ∃ c, YoungDiagram.IsRectNEChain M p.1 p.2 c ∧ c.length = k} := by
  intro p
  rw [YoungDiagram.ferrersGrowthBoundary_apply]
  exact rowLen_zero_rectGrowth_eq_sSup_neChain hM.le_one p.1 p.2

/-- **Theorem 2.2 (`\label{th4}`, boundary SE-chain length iff)**: At boundary corner `i` of a
Ferrers shape `F` with coordinates `p`, there exists an SE-chain of length `k` in `[0, p.1) ×
[0, p.2)` if and only if `k ≤ (F.ferrersGrowthBoundary M i).colLen 0`. -/
theorem exists_isRectSEChain_ferrersBoundaryCorner_length_iff (F : YoungDiagram)
    {M : ℕ → ℕ → ℕ} (hM : F.IsFerrersFilling M)
    (i : Fin ((YoungDiagram.ferrersWord F).length + 1)) (k : ℕ) :
    let p := (YoungDiagram.ferrersBoundaryCorners F)[i.1]'(i.isLt.trans_eq
      (by rw [YoungDiagram.length_ferrersBoundaryCorners, YoungDiagram.length_ferrersWord]))
    (∃ c, YoungDiagram.IsRectSEChain M p.1 p.2 c ∧ c.length = k) ↔
      k ≤ (F.ferrersGrowthBoundary M i).colLen 0 :=
  YoungDiagram.exists_isRectSEChain_ferrersBoundaryCorner_iff F hM.le_one i k

/-- **Theorem 2.2 (`\label{th4}`, boundary maximum SE-chain)**: At boundary corner `i`,
`(F.ferrersGrowthBoundary M i).colLen 0` is the maximum length of an SE-chain in
`[0, p.1) × [0, p.2)`. -/
theorem colLen_zero_ferrersGrowthBoundary_isGreatest_seChain (F : YoungDiagram)
    {M : ℕ → ℕ → ℕ} (hM : F.IsFerrersFilling M)
    (i : Fin ((YoungDiagram.ferrersWord F).length + 1)) :
    let p := (YoungDiagram.ferrersBoundaryCorners F)[i.1]'(i.isLt.trans_eq
      (by rw [YoungDiagram.length_ferrersBoundaryCorners, YoungDiagram.length_ferrersWord]))
    (∃ c, YoungDiagram.IsRectSEChain M p.1 p.2 c ∧
        c.length = (F.ferrersGrowthBoundary M i).colLen 0) ∧
      ∀ c, YoungDiagram.IsRectSEChain M p.1 p.2 c →
        c.length ≤ (F.ferrersGrowthBoundary M i).colLen 0 := by
  intro p
  rw [YoungDiagram.ferrersGrowthBoundary_apply]
  exact colLen_zero_rectGrowth_isGreatest_seChain hM.le_one p.1 p.2

/-- **Theorem 2.2 (`\label{th4}`, boundary `sSup` SE-chain)**: At boundary corner `i`,
`(F.ferrersGrowthBoundary M i).colLen 0` equals the supremum of lengths of SE-chains in
`[0, p.1) × [0, p.2)`. -/
theorem colLen_zero_ferrersGrowthBoundary_eq_sSup_seChain (F : YoungDiagram)
    {M : ℕ → ℕ → ℕ} (hM : F.IsFerrersFilling M)
    (i : Fin ((YoungDiagram.ferrersWord F).length + 1)) :
    let p := (YoungDiagram.ferrersBoundaryCorners F)[i.1]'(i.isLt.trans_eq
      (by rw [YoungDiagram.length_ferrersBoundaryCorners, YoungDiagram.length_ferrersWord]))
    (F.ferrersGrowthBoundary M i).colLen 0 =
      sSup {k : ℕ | ∃ c, YoungDiagram.IsRectSEChain M p.1 p.2 c ∧ c.length = k} := by
  intro p
  rw [YoungDiagram.ferrersGrowthBoundary_apply]
  exact colLen_zero_rectGrowth_eq_sSup_seChain hM.le_one p.1 p.2

/-- **Theorem 2.2 (`\label{th4}`, conjugate first-part form)**: The first part `\lambda'_1` of
the conjugate partition `(F.ferrersGrowthBoundary M i).transpose.rowLen 0` equals the supremum of
lengths of SE-chains in `[0, p.1) × [0, p.2)`. -/
theorem transpose_rowLen_zero_ferrersGrowthBoundary_eq_sSup_seChain (F : YoungDiagram)
    {M : ℕ → ℕ → ℕ} (hM : F.IsFerrersFilling M)
    (i : Fin ((YoungDiagram.ferrersWord F).length + 1)) :
    let p := (YoungDiagram.ferrersBoundaryCorners F)[i.1]'(i.isLt.trans_eq
      (by rw [YoungDiagram.length_ferrersBoundaryCorners, YoungDiagram.length_ferrersWord]))
    (F.ferrersGrowthBoundary M i).transpose.rowLen 0 =
      sSup {k : ℕ | ∃ c, YoungDiagram.IsRectSEChain M p.1 p.2 c ∧ c.length = k} := by
  rw [YoungDiagram.rowLen_transpose]
  exact colLen_zero_ferrersGrowthBoundary_eq_sSup_seChain F hM i

end ChainLengthsAtCorners

section LocalPropertiesAndStepLemma

private lemma youngDiagram_eq_of_le_of_card_eq {μ ν : YoungDiagram} (hle : μ ≤ ν)
    (hcard : ν.card = μ.card) : ν = μ :=
  YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle hcard.le).symm

/-- **Lemma 2.3(a)**: When `m = 0` and `ρ = υ`, `growthForward ρ μ υ 0 = μ`. -/
theorem growthForward_eq_left_of_zero_eq {ρ μ υ : YoungDiagram} (hμ : μ.InterlacedBy ρ)
    (hρυ : ρ = υ) : YoungDiagram.growthForward ρ μ υ 0 = μ := by
  subst hρυ
  have hυ : ρ.IsVerticalStrip ρ := (YoungDiagram.isAddAtMostOne_refl ρ).isVerticalStrip
  have hvs := YoungDiagram.isVerticalStrip_growthForward hμ hυ (Nat.zero_le 1)
  have hcard := YoungDiagram.card_growthForward 0 hμ hυ
  exact youngDiagram_eq_of_le_of_card_eq hvs.le (by omega)

/-- **Lemma 2.3(b)**: When `m = 1` and `ρ = υ`, `growthForward ρ μ υ 1` adds a single square to
`μ`. -/
theorem isSingleSquareAdd_growthForward_left_of_one_eq {ρ μ υ : YoungDiagram}
    (hμ : μ.InterlacedBy ρ) (hρυ : ρ = υ) :
    YoungDiagram.IsSingleSquareAdd μ (YoungDiagram.growthForward ρ μ υ 1) := by
  subst hρυ
  have hυ : ρ.IsVerticalStrip ρ := (YoungDiagram.isAddAtMostOne_refl ρ).isVerticalStrip
  have hvs := YoungDiagram.isVerticalStrip_growthForward hμ hυ le_rfl
  have hcard := YoungDiagram.card_growthForward 1 hμ hυ
  exact YoungDiagram.isSingleSquareAdd_iff.mpr ⟨hvs.le, by omega⟩

/-- **Lemma 2.3(c)**: When `m = 0` and `υ` adds a single square to `ρ`, `growthForward ρ μ υ 0`
adds a single square to `μ`. -/
theorem isSingleSquareAdd_growthForward_left_of_zero_isSingleSquareAdd {ρ μ υ : YoungDiagram}
    (hμ : μ.InterlacedBy ρ) (hυ : YoungDiagram.IsSingleSquareAdd ρ υ) :
    YoungDiagram.IsSingleSquareAdd μ (YoungDiagram.growthForward ρ μ υ 0) := by
  have hvs := YoungDiagram.isVerticalStrip_growthForward hμ hυ.isVerticalStrip (Nat.zero_le 1)
  have hcard := YoungDiagram.card_growthForward 0 hμ hυ.isVerticalStrip
  have hυ_card := hυ.card_eq
  exact YoungDiagram.isSingleSquareAdd_iff.mpr ⟨hvs.le, by omega⟩

/-- **Lemma 2.3(d)**: When `m = 0` and `ρ = μ`, `growthForward ρ μ υ 0 = υ`. -/
theorem growthForward_eq_right_of_zero_eq {ρ μ υ : YoungDiagram} (hυ : υ.IsVerticalStrip ρ)
    (hρμ : ρ = μ) : YoungDiagram.growthForward ρ μ υ 0 = υ := by
  subst hρμ
  have hμ : ρ.InterlacedBy ρ := (YoungDiagram.isAddAtMostOne_refl ρ).interlacedBy
  have hint := YoungDiagram.interlacedBy_growthForward 0 hμ hυ
  have hcard := YoungDiagram.card_growthForward 0 hμ hυ
  exact youngDiagram_eq_of_le_of_card_eq hint.le (by omega)

/-- **Lemma 2.3(e)**: When `m = 1` and `ρ = μ`, `growthForward ρ μ υ 1` adds a single square to
`υ`. -/
theorem isSingleSquareAdd_growthForward_right_of_one_eq {ρ μ υ : YoungDiagram}
    (hυ : υ.IsVerticalStrip ρ) (hρμ : ρ = μ) :
    YoungDiagram.IsSingleSquareAdd υ (YoungDiagram.growthForward ρ μ υ 1) := by
  subst hρμ
  have hμ : ρ.InterlacedBy ρ := (YoungDiagram.isAddAtMostOne_refl ρ).interlacedBy
  have hint := YoungDiagram.interlacedBy_growthForward 1 hμ hυ
  have hcard := YoungDiagram.card_growthForward 1 hμ hυ
  exact YoungDiagram.isSingleSquareAdd_iff.mpr ⟨hint.le, by omega⟩

/-- **Lemma 2.3(f)**: When `m = 0` and `μ` adds a single square to `ρ`, `growthForward ρ μ υ 0`
adds a single square to `υ`. -/
theorem isSingleSquareAdd_growthForward_right_of_zero_isSingleSquareAdd {ρ μ υ : YoungDiagram}
    (hμ : YoungDiagram.IsSingleSquareAdd ρ μ) (hυ : υ.IsVerticalStrip ρ) :
    YoungDiagram.IsSingleSquareAdd υ (YoungDiagram.growthForward ρ μ υ 0) := by
  have hint := YoungDiagram.interlacedBy_growthForward 0 hμ.interlacedBy hυ
  have hcard := YoungDiagram.card_growthForward 0 hμ.interlacedBy hυ
  have hμ_card := hμ.card_eq
  exact YoungDiagram.isSingleSquareAdd_iff.mpr ⟨hint.le, by omega⟩

/-- **Lemma 2.3 (local cell properties `(a)`–`(f)`, `main.tex:324–331`)**: Under local growth
hypotheses `IsAddAtMostOne ρ μ` and `IsAddAtMostOne ρ υ`, all six single-cell transition cases
`(a)`–`(f)` hold for `YoungDiagram.growthForward ρ μ υ m`. -/
theorem growthForward_local_properties {ρ μ υ : YoungDiagram}
    (hμ : YoungDiagram.IsAddAtMostOne ρ μ) (hυ : YoungDiagram.IsAddAtMostOne ρ υ) :
    (ρ = υ → YoungDiagram.growthForward ρ μ υ 0 = μ) ∧
    (ρ = υ → YoungDiagram.IsSingleSquareAdd μ (YoungDiagram.growthForward ρ μ υ 1)) ∧
    (YoungDiagram.IsSingleSquareAdd ρ υ →
      YoungDiagram.IsSingleSquareAdd μ (YoungDiagram.growthForward ρ μ υ 0)) ∧
    (ρ = μ → YoungDiagram.growthForward ρ μ υ 0 = υ) ∧
    (ρ = μ → YoungDiagram.IsSingleSquareAdd υ (YoungDiagram.growthForward ρ μ υ 1)) ∧
    (YoungDiagram.IsSingleSquareAdd ρ μ →
      YoungDiagram.IsSingleSquareAdd υ (YoungDiagram.growthForward ρ μ υ 0)) :=
  ⟨fun h ↦ growthForward_eq_left_of_zero_eq hμ.interlacedBy h,
    fun h ↦ isSingleSquareAdd_growthForward_left_of_one_eq hμ.interlacedBy h,
    fun h ↦ isSingleSquareAdd_growthForward_left_of_zero_isSingleSquareAdd hμ.interlacedBy h,
    fun h ↦ growthForward_eq_right_of_zero_eq hυ.isVerticalStrip h,
    fun h ↦ isSingleSquareAdd_growthForward_right_of_one_eq hυ.isVerticalStrip h,
    fun h ↦ isSingleSquareAdd_growthForward_right_of_zero_isSingleSquareAdd h hυ.isVerticalStrip⟩

/-- **Lemma 2.3 (`\label{mainle}`, `.right` step)**: Along a `.right` boundary step `i` of a
`01`-filling `M` of `F`, `F.ferrersGrowthBoundary M i.succ` is obtained from
`F.ferrersGrowthBoundary M i.castSucc` by adding a single square if and only if the column below
the step contains exactly one `1`. -/
theorem isSingleSquareAdd_ferrersGrowthBoundary_right_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : F.IsFerrersFilling M) {i : Fin (YoungDiagram.ferrersWord F).length}
    (hi : (YoungDiagram.ferrersWord F)[i] = .right) :
    let x := ((YoungDiagram.ferrersBoundaryCorners F)[i.1]'(Nat.lt_succ_of_lt i.isLt |>.trans_eq
      (by rw [YoungDiagram.length_ferrersBoundaryCorners, YoungDiagram.length_ferrersWord]))).1
    YoungDiagram.IsSingleSquareAdd
        (F.ferrersGrowthBoundary M i.castSucc) (F.ferrersGrowthBoundary M i.succ) ↔
      ∑ y' ∈ Finset.range (F.colLen x), M x y' = 1 :=
  YoungDiagram.isSingleSquareAdd_ferrersGrowthBoundary_of_right_iff hM.le_one hi

/-- **Lemma 2.3 (`\label{mainle}`, `.down` step)**: Along a `.down` boundary step `i` of a
`01`-filling `M` of `F`, `F.ferrersGrowthBoundary M i.succ` is obtained from
`F.ferrersGrowthBoundary M i.castSucc` by deleting a single square (i.e., `IsSingleSquareAdd` in
the reverse direction) if and only if the row to the left of the step contains exactly one `1`. -/
theorem isSingleSquareAdd_ferrersGrowthBoundary_down_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : F.IsFerrersFilling M) {i : Fin (YoungDiagram.ferrersWord F).length}
    (hi : (YoungDiagram.ferrersWord F)[i] = .down) :
    let y := ((YoungDiagram.ferrersBoundaryCorners F)[i.1]'(Nat.lt_succ_of_lt i.isLt |>.trans_eq
      (by rw [YoungDiagram.length_ferrersBoundaryCorners,
        YoungDiagram.length_ferrersWord]))).2 - 1
    YoungDiagram.IsSingleSquareAdd
        (F.ferrersGrowthBoundary M i.succ) (F.ferrersGrowthBoundary M i.castSucc) ↔
      ∑ x' ∈ Finset.range (F.rowLen y), M x' y = 1 :=
  YoungDiagram.isSingleSquareAdd_ferrersGrowthBoundary_of_down_iff hM.le_one hi

/-- Companion to Lemma 2.3 on `.right` steps: the boundary diagram is unchanged if and only if
the corresponding column contains no `1`. -/
theorem ferrersGrowthBoundary_right_eq_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : F.IsFerrersFilling M) {i : Fin (YoungDiagram.ferrersWord F).length}
    (hi : (YoungDiagram.ferrersWord F)[i] = .right) :
    let x := ((YoungDiagram.ferrersBoundaryCorners F)[i.1]'(Nat.lt_succ_of_lt i.isLt |>.trans_eq
      (by rw [YoungDiagram.length_ferrersBoundaryCorners, YoungDiagram.length_ferrersWord]))).1
    F.ferrersGrowthBoundary M i.succ = F.ferrersGrowthBoundary M i.castSucc ↔
      ∑ y' ∈ Finset.range (F.colLen x), M x y' = 0 :=
  YoungDiagram.ferrersGrowthBoundary_succ_eq_castSucc_of_right_iff hM.le_one hi

/-- Companion to Lemma 2.3 on `.down` steps: the boundary diagram is unchanged if and only if
the corresponding row contains no `1`. -/
theorem ferrersGrowthBoundary_down_eq_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : F.IsFerrersFilling M) {i : Fin (YoungDiagram.ferrersWord F).length}
    (hi : (YoungDiagram.ferrersWord F)[i] = .down) :
    let y := ((YoungDiagram.ferrersBoundaryCorners F)[i.1]'(Nat.lt_succ_of_lt i.isLt |>.trans_eq
      (by rw [YoungDiagram.length_ferrersBoundaryCorners,
        YoungDiagram.length_ferrersWord]))).2 - 1
    F.ferrersGrowthBoundary M i.succ = F.ferrersGrowthBoundary M i.castSucc ↔
      ∑ x' ∈ Finset.range (F.rowLen y), M x' y = 0 :=
  YoungDiagram.ferrersGrowthBoundary_succ_eq_castSucc_of_down_iff hM.le_one hi

end LocalPropertiesAndStepLemma

section StaircaseGrowthBijections

/-- A **row-add growth sequence** of length `2 * n` is a sequence
`V : Fin (2 * n + 1) → YoungDiagram` with `V 0 = ⊥` and `V (Fin.last (2 * n)) = ⊥` such that
each even-to-odd step does nothing or adds a horizontal strip (`InterlacedBy`) and each
odd-to-next-even step deletes a single square
(`IsSingleSquareAdd (V (2 * i + 2)) (V (2 * i + 1))`). -/
def IsRowAddSeq (n : ℕ) (V : Fin (2 * n + 1) → YoungDiagram) : Prop :=
  V 0 = ⊥ ∧ V (Fin.last (2 * n)) = ⊥ ∧
    ∀ i : Fin n,
      (V ⟨2 * i.1 + 1, by omega⟩).InterlacedBy (V ⟨2 * i.1, by omega⟩) ∧
      YoungDiagram.IsSingleSquareAdd (V ⟨2 * i.1 + 2, by omega⟩) (V ⟨2 * i.1 + 1, by omega⟩)

/-- Definitional formula for `IsRowAddSeq`. -/
theorem isRowAddSeq_def (n : ℕ) (V : Fin (2 * n + 1) → YoungDiagram) :
    IsRowAddSeq n V =
      (V 0 = ⊥ ∧ V (Fin.last (2 * n)) = ⊥ ∧
        ∀ i : Fin n,
          (V ⟨2 * i.1 + 1, by omega⟩).InterlacedBy (V ⟨2 * i.1, by omega⟩) ∧
          YoungDiagram.IsSingleSquareAdd
            (V ⟨2 * i.1 + 2, by omega⟩) (V ⟨2 * i.1 + 1, by omega⟩)) := by
  rfl

@[simp, grind =]
theorem isRowAddSeq_iff {n : ℕ} {V : Fin (2 * n + 1) → YoungDiagram} :
    IsRowAddSeq n V ↔
      V 0 = ⊥ ∧ V (Fin.last (2 * n)) = ⊥ ∧
        ∀ i : Fin n,
          (V ⟨2 * i.1 + 1, by omega⟩).InterlacedBy (V ⟨2 * i.1, by omega⟩) ∧
          YoungDiagram.IsSingleSquareAdd
            (V ⟨2 * i.1 + 2, by omega⟩) (V ⟨2 * i.1 + 1, by omega⟩) := by
  rfl

/-- Initial empty diagram condition from `IsRowAddSeq`. -/
theorem IsRowAddSeq.zero_eq_bot {n : ℕ} {V : Fin (2 * n + 1) → YoungDiagram}
    (hV : IsRowAddSeq n V) : V 0 = ⊥ :=
  hV.1

/-- Final empty diagram condition from `IsRowAddSeq`. -/
theorem IsRowAddSeq.last_eq_bot {n : ℕ} {V : Fin (2 * n + 1) → YoungDiagram}
    (hV : IsRowAddSeq n V) : V (Fin.last (2 * n)) = ⊥ :=
  hV.2.1

/-- Horizontal-strip step at `2 * i → 2 * i + 1` from `IsRowAddSeq`. -/
theorem IsRowAddSeq.even_interlacedBy {n : ℕ} {V : Fin (2 * n + 1) → YoungDiagram}
    (hV : IsRowAddSeq n V) (i : Fin n) :
    (V ⟨2 * i.1 + 1, by omega⟩).InterlacedBy (V ⟨2 * i.1, by omega⟩) :=
  (hV.2.2 i).1

/-- Single-square deletion step at `2 * i + 1 → 2 * i + 2` from `IsRowAddSeq`. -/
theorem IsRowAddSeq.odd_isSingleSquareAdd {n : ℕ} {V : Fin (2 * n + 1) → YoungDiagram}
    (hV : IsRowAddSeq n V) (i : Fin n) :
    YoungDiagram.IsSingleSquareAdd (V ⟨2 * i.1 + 2, by omega⟩) (V ⟨2 * i.1 + 1, by omega⟩) :=
  (hV.2.2 i).2

/-- The type of row-add growth sequences of length `2 * n`. -/
abbrev RowAddSeq (n : ℕ) : Type :=
  {V : Fin (2 * n + 1) → YoungDiagram // IsRowAddSeq n V}

/-- Row-add growth sequences of length `2 * n` whose diagrams each have at most `k` columns
(`rowLen 0 ≤ k`). -/
abbrev RowAddBoundedSeq (n k : ℕ) : Type :=
  {V : RowAddSeq n // ∀ t : Fin (2 * n + 1), (V.1 t).rowLen 0 ≤ k}

private abbrev staircaseCastIdx (n : ℕ) (t : Fin (2 * n + 1)) :
    Fin ((YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length + 1) :=
  t.cast (by rw [YoungDiagram.length_ferrersWord_staircase])

private abbrev staircaseUncastIdx (n : ℕ)
    (i : Fin ((YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length + 1)) :
    Fin (2 * n + 1) :=
  i.cast (by rw [YoungDiagram.length_ferrersWord_staircase])

private lemma rowExact_to_rowAddSeq (n : ℕ)
    (M : {M : ℕ → ℕ → ℕ // IsRowExactFilling (YoungDiagram.staircase n) M}) :
    IsRowAddSeq n
      (fun t ↦ (YoungDiagram.staircase n).ferrersGrowthBoundary M.1 (staircaseCastIdx n t)) := by
  have hM := M.2.isFerrersFilling
  have hseq := YoungDiagram.isFerrersGrowthSeq_ferrersGrowthBoundary
    (F := YoungDiagram.staircase n) hM.le_one
  refine isRowAddSeq_iff.mpr ⟨?_, ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · have h0 : staircaseCastIdx n 0 = 0 := Fin.ext rfl
    rw [h0]
    exact YoungDiagram.ferrersGrowthBoundary_zero (YoungDiagram.staircase n) M.1
  · have hl : staircaseCastIdx n (Fin.last (2 * n)) =
        Fin.last (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length := by
      ext
      simp [staircaseCastIdx]
    rw [hl]
    exact YoungDiagram.ferrersGrowthBoundary_last (YoungDiagram.staircase n) M.1
  · let i : Fin (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length :=
      ⟨2 * k.1, by rw [YoungDiagram.length_ferrersWord_staircase]; omega⟩
    have hi : (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i] = .right :=
      YoungDiagram.ferrersWord_staircase_even n k.1 k.isLt
    have hstep := (YoungDiagram.isFerrersGrowthSeq_iff.mp hseq).2.2 i
    rw [hi] at hstep
    have h0 : staircaseCastIdx n ⟨2 * k.1, by omega⟩ = i.castSucc := Fin.ext rfl
    have h1 : staircaseCastIdx n ⟨2 * k.1 + 1, by omega⟩ = i.succ := Fin.ext rfl
    rwa [h0, h1]
  · let i : Fin (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length :=
      ⟨2 * k.1 + 1, by rw [YoungDiagram.length_ferrersWord_staircase]; omega⟩
    have hi : (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i] = .down :=
      YoungDiagram.ferrersWord_staircase_odd n k.1 k.isLt
    have hcorner : ((YoungDiagram.ferrersBoundaryCorners (YoungDiagram.staircase n))[i.1]'(
        Nat.lt_succ_of_lt i.isLt |>.trans_eq
          (by rw [YoungDiagram.length_ferrersBoundaryCorners,
            YoungDiagram.length_ferrersWord]))).2 - 1 = n - (k.1 + 1) := by
      dsimp only [i]
      rw [YoungDiagram.ferrersBoundaryCorners_staircase_odd n k.1 k.isLt]
      dsimp only
      omega
    have hy : n - (k.1 + 1) < (YoungDiagram.staircase n).colLen 0 := by
      rw [YoungDiagram.colLen_staircase_eq, Nat.sub_zero]
      omega
    have hsum := M.2.row_sum_eq_one hy
    have hstep := (isSingleSquareAdd_ferrersGrowthBoundary_down_iff hM hi).mpr
      (by rw [hcorner]; exact hsum)
    have h1 : staircaseCastIdx n ⟨2 * k.1 + 1, by omega⟩ = i.castSucc := Fin.ext rfl
    have h2 : staircaseCastIdx n ⟨2 * k.1 + 2, by omega⟩ = i.succ := Fin.ext rfl
    rwa [h1, h2]

private lemma rowAddSeq_to_ferrersGrowthSeq (n : ℕ) (V : RowAddSeq n) :
    YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord (YoungDiagram.staircase n))
      (fun i ↦ V.1 (staircaseUncastIdx n i)) := by
  refine YoungDiagram.isFerrersGrowthSeq_iff.mpr ⟨?_, ?_, fun i ↦ ?_⟩
  · have h0 : staircaseUncastIdx n 0 = 0 := Fin.ext rfl
    rw [h0]
    exact V.2.zero_eq_bot
  · have hl : staircaseUncastIdx n
        (Fin.last (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length) =
        Fin.last (2 * n) := by
      ext
      simp [staircaseUncastIdx]
    rw [hl]
    exact V.2.last_eq_bot
  · have hi_lt : i.1 < 2 * n :=
      i.isLt.trans_eq (YoungDiagram.length_ferrersWord_staircase n)
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' i.1
    · have hkn : k < n := by omega
      have hstep : (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i] = .right := by
        change (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i.1] = .right
        convert YoungDiagram.ferrersWord_staircase_even n k hkn using 2
      have h0 : staircaseUncastIdx n i.castSucc = ⟨2 * k, by omega⟩ := Fin.ext hk
      have h1 : staircaseUncastIdx n i.succ = ⟨2 * k + 1, by omega⟩ := by
        ext; change i.1 + 1 = 2 * k + 1; omega
      rw [hstep, h0, h1]
      exact V.2.even_interlacedBy ⟨k, hkn⟩
    · have hkn : k < n := by omega
      have hstep : (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i] = .down := by
        change (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i.1] = .down
        convert YoungDiagram.ferrersWord_staircase_odd n k hkn using 2
      have h0 : staircaseUncastIdx n i.castSucc = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
      have h1 : staircaseUncastIdx n i.succ = ⟨2 * k + 2, by omega⟩ := by
        ext; change i.1 + 1 = 2 * k + 2; omega
      rw [hstep, h0, h1]
      exact (V.2.odd_isSingleSquareAdd ⟨k, hkn⟩).isVerticalStrip

private lemma rowAddSeq_inverse_isRowExactFilling (n : ℕ) (V : RowAddSeq n) :
    let F := YoungDiagram.staircase n
    let lam : {l : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram //
        YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) l} :=
      ⟨fun i ↦ V.1 (staircaseUncastIdx n i), rowAddSeq_to_ferrersGrowthSeq n V⟩
    IsRowExactFilling F ((YoungDiagram.ferrersGrowthEquiv F).symm lam).1 := by
  intro F lam
  let M_sub := (YoungDiagram.ferrersGrowthEquiv F).symm lam
  have hM : F.IsFerrersFilling M_sub.1 := M_sub.2
  have hbound : F.ferrersGrowthBoundary M_sub.1 = lam.1 :=
    YoungDiagram.ferrersGrowthBoundary_symm_ferrersGrowthEquiv F lam
  refine isRowExactFilling_iff.mpr ⟨hM, fun y hy ↦ ?_⟩
  rw [YoungDiagram.colLen_staircase_eq, Nat.sub_zero] at hy
  let k := n - (y + 1)
  have hkn : k < n := by omega
  let i : Fin (YoungDiagram.ferrersWord F).length :=
    ⟨2 * k + 1, by rw [YoungDiagram.length_ferrersWord_staircase]; omega⟩
  have hstep : (YoungDiagram.ferrersWord F)[i] = .down :=
    YoungDiagram.ferrersWord_staircase_odd n k hkn
  have hsingle : YoungDiagram.IsSingleSquareAdd
      (F.ferrersGrowthBoundary M_sub.1 i.succ)
      (F.ferrersGrowthBoundary M_sub.1 i.castSucc) := by
    rw [hbound]
    have h0 : staircaseUncastIdx n i.castSucc = ⟨2 * k + 1, by omega⟩ := Fin.ext rfl
    have h1 : staircaseUncastIdx n i.succ = ⟨2 * k + 2, by omega⟩ := Fin.ext rfl
    dsimp only [lam]
    rw [h0, h1]
    exact V.2.odd_isSingleSquareAdd ⟨k, hkn⟩
  have hsum := (isSingleSquareAdd_ferrersGrowthBoundary_down_iff hM hstep).mp hsingle
  dsimp only [i, F, M_sub] at hsum
  rw [YoungDiagram.ferrersBoundaryCorners_staircase_odd n k hkn] at hsum
  dsimp only at hsum
  have hsub : n - k - 1 = y := by omega
  rwa [hsub] at hsum

/-- **Theorem 2.4**: `01`-fillings of `Δ_n` with exactly one `1` in every row are
in explicit bijection with `RowAddSeq n` (sequences from `⊥` to `⊥` adding a horizontal strip at
even steps and deleting a single square at odd steps). -/
noncomputable def rowExactFillingEquivRowAddSeq (n : ℕ) :
    {M : ℕ → ℕ → ℕ // IsRowExactFilling (YoungDiagram.staircase n) M} ≃ RowAddSeq n where
  toFun M :=
    ⟨fun t ↦ (YoungDiagram.staircase n).ferrersGrowthBoundary M.1 (staircaseCastIdx n t),
      rowExact_to_rowAddSeq n M⟩
  invFun V :=
    let F := YoungDiagram.staircase n
    let lam : {l : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram //
        YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) l} :=
      ⟨fun i ↦ V.1 (staircaseUncastIdx n i), rowAddSeq_to_ferrersGrowthSeq n V⟩
    ⟨((YoungDiagram.ferrersGrowthEquiv F).symm lam).1,
      rowAddSeq_inverse_isRowExactFilling n V⟩
  left_inv M := by
    apply Subtype.ext
    let F := YoungDiagram.staircase n
    let M_sub : {m : ℕ → ℕ → ℕ // F.IsFerrersFilling m} := ⟨M.1, M.2.isFerrersFilling⟩
    let lam : {l : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram //
        YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) l} :=
      ⟨fun i ↦ F.ferrersGrowthBoundary M.1 (staircaseCastIdx n (staircaseUncastIdx n i)),
        rowAddSeq_to_ferrersGrowthSeq n
          ⟨fun t ↦ F.ferrersGrowthBoundary M.1 (staircaseCastIdx n t),
            rowExact_to_rowAddSeq n M⟩⟩
    have hlam_eq : YoungDiagram.ferrersGrowthEquiv F M_sub = lam := by
      apply Subtype.ext
      funext i
      dsimp only [lam]
      rw [YoungDiagram.ferrersGrowthEquiv_apply_coe]
      exact congrArg (F.ferrersGrowthBoundary M.1) (Fin.ext rfl)
    have hinv := (YoungDiagram.ferrersGrowthEquiv F).left_inv M_sub
    change ((YoungDiagram.ferrersGrowthEquiv F).symm lam).1 = M.1
    rw [← hlam_eq]
    exact congrArg Subtype.val hinv
  right_inv V := by
    apply Subtype.ext
    funext t
    let F := YoungDiagram.staircase n
    let lam : {l : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram //
        YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) l} :=
      ⟨fun i ↦ V.1 (staircaseUncastIdx n i), rowAddSeq_to_ferrersGrowthSeq n V⟩
    have hbound := YoungDiagram.ferrersGrowthBoundary_symm_ferrersGrowthEquiv F lam
    have hval := congrFun hbound (staircaseCastIdx n t)
    dsimp only [lam] at hval
    have hid : staircaseUncastIdx n (staircaseCastIdx n t) = t := Fin.ext rfl
    rwa [hid] at hval

/-- Evaluation of `rowExactFillingEquivRowAddSeq` in terms of `ferrersGrowthBoundary`. -/
@[simp]
theorem rowExactFillingEquivRowAddSeq_apply_coe (n : ℕ)
    (M : {M : ℕ → ℕ → ℕ // IsRowExactFilling (YoungDiagram.staircase n) M})
    (t : Fin (2 * n + 1)) :
    (rowExactFillingEquivRowAddSeq n M).1 t =
      (YoungDiagram.staircase n).ferrersGrowthBoundary M.1
        (t.cast (by rw [YoungDiagram.length_ferrersWord_staircase])) := by
  rfl

/-- Inverse evaluation of `rowExactFillingEquivRowAddSeq`: the boundary growth sequence of
`(rowExactFillingEquivRowAddSeq n).symm V` recovers `V.1`. -/
@[simp]
theorem ferrersGrowthBoundary_symm_rowExactFillingEquivRowAddSeq (n : ℕ) (V : RowAddSeq n)
    (t : Fin (2 * n + 1)) :
    (YoungDiagram.staircase n).ferrersGrowthBoundary ((rowExactFillingEquivRowAddSeq n).symm V).1
        (t.cast (by rw [YoungDiagram.length_ferrersWord_staircase])) = V.1 t := by
  have h := congrArg (fun W : RowAddSeq n ↦ W.1 t)
    ((rowExactFillingEquivRowAddSeq n).apply_symm_apply V)
  rwa [rowExactFillingEquivRowAddSeq_apply_coe] at h

/-- Edge case `n = 0` for `IsRowAddSeq`: the unique sequence of length `1` is identically `⊥`. -/
theorem rowAddSeq_zero_unique (V : RowAddSeq 0) : V.1 = fun _ ↦ ⊥ := by
  funext t
  have ht : t = 0 := Fin.ext (by omega)
  rw [ht, V.2.zero_eq_bot]

/-- Edge case `n = 0` for `IsRowExactFilling`: a row-exact filling of `Δ_0 = ⊥` is identically
`0`. -/
theorem isRowExactFilling_staircase_zero_iff (M : ℕ → ℕ → ℕ) :
    IsRowExactFilling (YoungDiagram.staircase 0) M ↔ ∀ x y, M x y = 0 := by
  rw [isRowExactFilling_iff, YoungDiagram.isFerrersFilling_iff]
  constructor
  · rintro ⟨⟨_, _, hnot⟩, _⟩ x y
    exact hnot x y (by rw [YoungDiagram.mem_staircase]; omega)
  · intro h0
    refine ⟨⟨fun x y ↦ by rw [h0]; omega, fun x y h1 ↦ by have := h0 x y; omega,
      fun x y _ ↦ h0 x y⟩, fun y hy ↦ ?_⟩
    rw [YoungDiagram.colLen_staircase_eq, Nat.sub_zero] at hy
    omega

/-- Edge case `n = 0` for Theorem 2.4: the unique zero filling maps to the constant `[⊥]`
sequence. -/
theorem rowExactFillingEquivRowAddSeq_zero_apply
    (M : {M : ℕ → ℕ → ℕ // IsRowExactFilling (YoungDiagram.staircase 0) M}) :
    (rowExactFillingEquivRowAddSeq 0 M).1 = fun _ ↦ ⊥ :=
  rowAddSeq_zero_unique (rowExactFillingEquivRowAddSeq 0 M)

private lemma atMostOne_to_vacillating (n : ℕ)
    (M : {M : ℕ → ℕ → ℕ // IsAtMostOneRowColFilling (YoungDiagram.staircase n) M}) :
    YoungDiagram.IsVacillatingSeq n
      (fun t ↦ (YoungDiagram.staircase n).ferrersGrowthBoundary M.1 (staircaseCastIdx n t)) := by
  have hM := M.2.isFerrersFilling
  refine (YoungDiagram.isVacillatingSeq_iff n _).mpr ⟨?_, ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · have h0 : staircaseCastIdx n 0 = 0 := Fin.ext rfl
    rw [h0]
    exact YoungDiagram.ferrersGrowthBoundary_zero (YoungDiagram.staircase n) M.1
  · have hl : staircaseCastIdx n (Fin.last (2 * n)) =
        Fin.last (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length := by
      ext
      simp [staircaseCastIdx]
    rw [hl]
    exact YoungDiagram.ferrersGrowthBoundary_last (YoungDiagram.staircase n) M.1
  · let i : Fin (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length :=
      ⟨2 * k.1, by rw [YoungDiagram.length_ferrersWord_staircase]; omega⟩
    have hi : (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i] = .right :=
      YoungDiagram.ferrersWord_staircase_even n k.1 k.isLt
    have hcorner : ((YoungDiagram.ferrersBoundaryCorners (YoungDiagram.staircase n))[i.1]'(
        Nat.lt_succ_of_lt i.isLt |>.trans_eq
          (by rw [YoungDiagram.length_ferrersBoundaryCorners,
            YoungDiagram.length_ferrersWord]))).1 = k.1 := by
      dsimp only [i]
      rw [YoungDiagram.ferrersBoundaryCorners_staircase_even n k.1 k.isLt.le]
    have hcast0 : staircaseCastIdx n ⟨2 * k.1, by omega⟩ = i.castSucc := Fin.ext rfl
    have hcast1 : staircaseCastIdx n ⟨2 * k.1 + 1, by omega⟩ = i.succ := Fin.ext rfl
    rw [hcast0, hcast1]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (M.2.col_sum_le_one k.1) with h0 | h1
    · have heq := (ferrersGrowthBoundary_right_eq_iff hM hi).mpr (by rw [hcorner]; exact h0)
      rw [heq]
      exact YoungDiagram.isAddAtMostOne_refl _
    · have hsingle := (isSingleSquareAdd_ferrersGrowthBoundary_right_iff hM hi).mpr
        (by rw [hcorner]; exact h1)
      exact YoungDiagram.isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mpr (Or.inr hsingle)
  · let i : Fin (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length :=
      ⟨2 * k.1 + 1, by rw [YoungDiagram.length_ferrersWord_staircase]; omega⟩
    have hi : (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i] = .down :=
      YoungDiagram.ferrersWord_staircase_odd n k.1 k.isLt
    have hcorner : ((YoungDiagram.ferrersBoundaryCorners (YoungDiagram.staircase n))[i.1]'(
        Nat.lt_succ_of_lt i.isLt |>.trans_eq
          (by rw [YoungDiagram.length_ferrersBoundaryCorners,
            YoungDiagram.length_ferrersWord]))).2 - 1 = n - (k.1 + 1) := by
      dsimp only [i]
      rw [YoungDiagram.ferrersBoundaryCorners_staircase_odd n k.1 k.isLt]
      dsimp only
      omega
    have hcast1 : staircaseCastIdx n ⟨2 * k.1 + 1, by omega⟩ = i.castSucc := Fin.ext rfl
    have hcast2 : staircaseCastIdx n ⟨2 * k.1 + 2, by omega⟩ = i.succ := Fin.ext rfl
    rw [hcast1, hcast2]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (M.2.row_sum_le_one (n - (k.1 + 1))) with h0 | h1
    · have heq := (ferrersGrowthBoundary_down_eq_iff hM hi).mpr (by rw [hcorner]; exact h0)
      rw [heq]
      exact YoungDiagram.isAddAtMostOne_refl _
    · have hsingle := (isSingleSquareAdd_ferrersGrowthBoundary_down_iff hM hi).mpr
        (by rw [hcorner]; exact h1)
      exact YoungDiagram.isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mpr (Or.inr hsingle)

private lemma vacillating_to_ferrersGrowthSeq_local (n : ℕ) (V : YoungDiagram.VacillatingSeq n) :
    YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord (YoungDiagram.staircase n))
      (fun i ↦ V.1 (staircaseUncastIdx n i)) := by
  have hV := (YoungDiagram.isVacillatingSeq_iff n V.1).mp V.2
  refine YoungDiagram.isFerrersGrowthSeq_iff.mpr ⟨?_, ?_, fun i ↦ ?_⟩
  · have h0 : staircaseUncastIdx n 0 = 0 := Fin.ext rfl
    rw [h0]
    exact hV.1
  · have hl : staircaseUncastIdx n
        (Fin.last (YoungDiagram.ferrersWord (YoungDiagram.staircase n)).length) =
        Fin.last (2 * n) := by
      ext
      simp [staircaseUncastIdx]
    rw [hl]
    exact hV.2.1
  · have hi_lt : i.1 < 2 * n :=
      i.isLt.trans_eq (YoungDiagram.length_ferrersWord_staircase n)
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' i.1
    · have hkn : k < n := by omega
      have hstep : (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i] = .right := by
        change (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i.1] = .right
        convert YoungDiagram.ferrersWord_staircase_even n k hkn using 2
      have h0 : staircaseUncastIdx n i.castSucc = ⟨2 * k, by omega⟩ := Fin.ext hk
      have h1 : staircaseUncastIdx n i.succ = ⟨2 * k + 1, by omega⟩ := by
        ext; change i.1 + 1 = 2 * k + 1; omega
      rw [hstep, h0, h1]
      exact (hV.2.2 ⟨k, hkn⟩).1.interlacedBy
    · have hkn : k < n := by omega
      have hstep : (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i] = .down := by
        change (YoungDiagram.ferrersWord (YoungDiagram.staircase n))[i.1] = .down
        convert YoungDiagram.ferrersWord_staircase_odd n k hkn using 2
      have h0 : staircaseUncastIdx n i.castSucc = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
      have h1 : staircaseUncastIdx n i.succ = ⟨2 * k + 2, by omega⟩ := by
        ext; change i.1 + 1 = 2 * k + 2; omega
      rw [hstep, h0, h1]
      exact (hV.2.2 ⟨k, hkn⟩).2.isVerticalStrip

private lemma vacillating_inverse_isAtMostOneRowCol (n : ℕ)
    (V : YoungDiagram.VacillatingSeq n) :
    let F := YoungDiagram.staircase n
    let lam : {l : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram //
        YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) l} :=
      ⟨fun i ↦ V.1 (staircaseUncastIdx n i), vacillating_to_ferrersGrowthSeq_local n V⟩
    IsAtMostOneRowColFilling F ((YoungDiagram.ferrersGrowthEquiv F).symm lam).1 := by
  intro F lam
  have hV := (YoungDiagram.isVacillatingSeq_iff n V.1).mp V.2
  let M_sub := (YoungDiagram.ferrersGrowthEquiv F).symm lam
  have hM : F.IsFerrersFilling M_sub.1 := M_sub.2
  have hbound : F.ferrersGrowthBoundary M_sub.1 = lam.1 :=
    YoungDiagram.ferrersGrowthBoundary_symm_ferrersGrowthEquiv F lam
  refine isAtMostOneRowColFilling_iff.mpr ⟨hM, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [YoungDiagram.rowLen_staircase_eq, Nat.sub_zero] at hx
    let i : Fin (YoungDiagram.ferrersWord F).length :=
      ⟨2 * x, by rw [YoungDiagram.length_ferrersWord_staircase]; omega⟩
    have hstep : (YoungDiagram.ferrersWord F)[i] = .right :=
      YoungDiagram.ferrersWord_staircase_even n x hx
    have hvac : YoungDiagram.IsAddAtMostOne
        (F.ferrersGrowthBoundary M_sub.1 i.castSucc)
        (F.ferrersGrowthBoundary M_sub.1 i.succ) := by
      rw [hbound]
      have h0 : staircaseUncastIdx n i.castSucc = ⟨2 * x, by omega⟩ := Fin.ext rfl
      have h1 : staircaseUncastIdx n i.succ = ⟨2 * x + 1, by omega⟩ := Fin.ext rfl
      dsimp only [lam]
      rw [h0, h1]
      exact (hV.2.2 ⟨x, hx⟩).1
    rcases YoungDiagram.isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mp hvac with heq | hs
    · have hs0 := (ferrersGrowthBoundary_right_eq_iff hM hstep).mp heq
      dsimp only [i, F, M_sub] at hs0
      rw [YoungDiagram.ferrersBoundaryCorners_staircase_even n x hx.le] at hs0
      dsimp only [F, M_sub] at hs0 ⊢
      omega
    · have hs1 := (isSingleSquareAdd_ferrersGrowthBoundary_right_iff hM hstep).mp hs
      dsimp only [i, F, M_sub] at hs1
      rw [YoungDiagram.ferrersBoundaryCorners_staircase_even n x hx.le] at hs1
      dsimp only [F, M_sub] at hs1 ⊢
      omega
  · rw [YoungDiagram.colLen_staircase_eq, Nat.sub_zero] at hy
    let k := n - (y + 1)
    have hkn : k < n := by omega
    let i : Fin (YoungDiagram.ferrersWord F).length :=
      ⟨2 * k + 1, by rw [YoungDiagram.length_ferrersWord_staircase]; omega⟩
    have hstep : (YoungDiagram.ferrersWord F)[i] = .down :=
      YoungDiagram.ferrersWord_staircase_odd n k hkn
    have hvac : YoungDiagram.IsAddAtMostOne
        (F.ferrersGrowthBoundary M_sub.1 i.succ)
        (F.ferrersGrowthBoundary M_sub.1 i.castSucc) := by
      rw [hbound]
      have h0 : staircaseUncastIdx n i.castSucc = ⟨2 * k + 1, by omega⟩ := Fin.ext rfl
      have h1 : staircaseUncastIdx n i.succ = ⟨2 * k + 2, by omega⟩ := Fin.ext rfl
      dsimp only [lam]
      rw [h0, h1]
      exact (hV.2.2 ⟨k, hkn⟩).2
    have hsub : n - k - 1 = y := by omega
    rcases YoungDiagram.isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mp hvac with heq | hs
    · have hs0 := (ferrersGrowthBoundary_down_eq_iff hM hstep).mp heq.symm
      dsimp only [i, F, M_sub] at hs0
      rw [YoungDiagram.ferrersBoundaryCorners_staircase_odd n k hkn] at hs0
      dsimp only [F, M_sub] at hs0 ⊢
      rw [hsub] at hs0
      omega
    · have hs1 := (isSingleSquareAdd_ferrersGrowthBoundary_down_iff hM hstep).mp hs
      dsimp only [i, F, M_sub] at hs1
      rw [YoungDiagram.ferrersBoundaryCorners_staircase_odd n k hkn] at hs1
      dsimp only [F, M_sub] at hs1 ⊢
      rw [hsub] at hs1
      omega

/-- **Theorem 2.5**: `01`-fillings of `Δ_n` in which every row and every column
contains at most one `1` are in explicit bijection with `YoungDiagram.VacillatingSeq n`. -/
noncomputable def atMostOneRowColFillingEquivVacillating (n : ℕ) :
    {M : ℕ → ℕ → ℕ // IsAtMostOneRowColFilling (YoungDiagram.staircase n) M} ≃
      YoungDiagram.VacillatingSeq n where
  toFun M :=
    ⟨fun t ↦ (YoungDiagram.staircase n).ferrersGrowthBoundary M.1 (staircaseCastIdx n t),
      atMostOne_to_vacillating n M⟩
  invFun V :=
    let F := YoungDiagram.staircase n
    let lam : {l : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram //
        YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) l} :=
      ⟨fun i ↦ V.1 (staircaseUncastIdx n i), vacillating_to_ferrersGrowthSeq_local n V⟩
    ⟨((YoungDiagram.ferrersGrowthEquiv F).symm lam).1,
      vacillating_inverse_isAtMostOneRowCol n V⟩
  left_inv M := by
    apply Subtype.ext
    let F := YoungDiagram.staircase n
    let M_sub : {m : ℕ → ℕ → ℕ // F.IsFerrersFilling m} := ⟨M.1, M.2.isFerrersFilling⟩
    let lam : {l : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram //
        YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) l} :=
      ⟨fun i ↦ F.ferrersGrowthBoundary M.1 (staircaseCastIdx n (staircaseUncastIdx n i)),
        vacillating_to_ferrersGrowthSeq_local n
          ⟨fun t ↦ F.ferrersGrowthBoundary M.1 (staircaseCastIdx n t),
            atMostOne_to_vacillating n M⟩⟩
    have hlam_eq : YoungDiagram.ferrersGrowthEquiv F M_sub = lam := by
      apply Subtype.ext
      funext i
      dsimp only [lam]
      rw [YoungDiagram.ferrersGrowthEquiv_apply_coe]
      exact congrArg (F.ferrersGrowthBoundary M.1) (Fin.ext rfl)
    have hinv := (YoungDiagram.ferrersGrowthEquiv F).left_inv M_sub
    change ((YoungDiagram.ferrersGrowthEquiv F).symm lam).1 = M.1
    rw [← hlam_eq]
    exact congrArg Subtype.val hinv
  right_inv V := by
    apply Subtype.ext
    funext t
    let F := YoungDiagram.staircase n
    let lam : {l : Fin ((YoungDiagram.ferrersWord F).length + 1) → YoungDiagram //
        YoungDiagram.IsFerrersGrowthSeq (YoungDiagram.ferrersWord F) l} :=
      ⟨fun i ↦ V.1 (staircaseUncastIdx n i), vacillating_to_ferrersGrowthSeq_local n V⟩
    have hbound := YoungDiagram.ferrersGrowthBoundary_symm_ferrersGrowthEquiv F lam
    have hval := congrFun hbound (staircaseCastIdx n t)
    dsimp only [lam] at hval
    have hid : staircaseUncastIdx n (staircaseCastIdx n t) = t := Fin.ext rfl
    rwa [hid] at hval

/-- Evaluation of `atMostOneRowColFillingEquivVacillating` in terms of `ferrersGrowthBoundary`. -/
@[simp]
theorem atMostOneRowColFillingEquivVacillating_apply_coe (n : ℕ)
    (M : {M : ℕ → ℕ → ℕ // IsAtMostOneRowColFilling (YoungDiagram.staircase n) M})
    (t : Fin (2 * n + 1)) :
    (atMostOneRowColFillingEquivVacillating n M).1 t =
      (YoungDiagram.staircase n).ferrersGrowthBoundary M.1
        (t.cast (by rw [YoungDiagram.length_ferrersWord_staircase])) := by
  rfl

/-- Inverse evaluation of `atMostOneRowColFillingEquivVacillating`: the boundary growth
sequence of `(atMostOneRowColFillingEquivVacillating n).symm V` recovers `V.1`. -/
@[simp]
theorem ferrersGrowthBoundary_symm_atMostOneRowColFillingEquivVacillating (n : ℕ)
    (V : YoungDiagram.VacillatingSeq n) (t : Fin (2 * n + 1)) :
    (YoungDiagram.staircase n).ferrersGrowthBoundary
        ((atMostOneRowColFillingEquivVacillating n).symm V).1
        (t.cast (by rw [YoungDiagram.length_ferrersWord_staircase])) = V.1 t := by
  have h := congrArg (fun W : YoungDiagram.VacillatingSeq n ↦ W.1 t)
    ((atMostOneRowColFillingEquivVacillating n).apply_symm_apply V)
  rwa [atMostOneRowColFillingEquivVacillating_apply_coe] at h

private lemma noNEChain_succ_iff_forall_rowLen_le (n k : ℕ) {M : ℕ → ℕ → ℕ}
    (hM : (YoungDiagram.staircase n).IsFerrersFilling M) :
    NoNEChainFilling (YoungDiagram.staircase n) (k + 1) M ↔
      ∀ t : Fin (2 * n + 1),
        ((YoungDiagram.staircase n).ferrersGrowthBoundary
          M (staircaseCastIdx n t)).rowLen 0 ≤ k := by
  rw [noNEChainFilling_iff_forall_rowLen_lt hM]
  constructor
  · intro h t
    exact Nat.lt_succ_iff.mp (h (staircaseCastIdx n t))
  · intro h i
    have hi := h (staircaseUncastIdx n i)
    have hid : staircaseCastIdx n (staircaseUncastIdx n i) = i := Fin.ext rfl
    rw [hid] at hi
    exact Nat.lt_succ_iff.mpr hi

/-- **Theorem 2.6**: `01`-fillings of `Δ_n` with exactly one `1` per row and no
NE-chain of length `k + 1` are in bijection with `RowAddBoundedSeq n k` (row-add sequences whose
diagrams each have at most `k` columns). -/
noncomputable def rowExactNoNEChainEquivRowAddBoundedSeq (n k : ℕ) :
    {M : ℕ → ℕ → ℕ //
      IsRowExactFilling (YoungDiagram.staircase n) M ∧
        NoNEChainFilling (YoungDiagram.staircase n) (k + 1) M} ≃
      RowAddBoundedSeq n k where
  toFun M :=
    ⟨rowExactFillingEquivRowAddSeq n ⟨M.1, M.2.1⟩, fun t ↦
      (noNEChain_succ_iff_forall_rowLen_le n k M.2.1.isFerrersFilling).mp M.2.2 t⟩
  invFun V :=
    let M := (rowExactFillingEquivRowAddSeq n).symm V.1
    ⟨M.1, M.2, (noNEChain_succ_iff_forall_rowLen_le n k M.2.isFerrersFilling).mpr fun t ↦ by
      rw [ferrersGrowthBoundary_symm_rowExactFillingEquivRowAddSeq]
      exact V.2 t⟩
  left_inv M := by
    apply Subtype.ext
    exact congrArg
      (fun X : {m : ℕ → ℕ → ℕ // IsRowExactFilling (YoungDiagram.staircase n) m} ↦ X.1)
      ((rowExactFillingEquivRowAddSeq n).symm_apply_apply ⟨M.1, M.2.1⟩)
  right_inv V := by
    apply Subtype.ext
    exact (rowExactFillingEquivRowAddSeq n).apply_symm_apply V.1

/-- Evaluation of `rowExactNoNEChainEquivRowAddBoundedSeq` in terms of `ferrersGrowthBoundary`. -/
@[simp]
theorem rowExactNoNEChainEquivRowAddBoundedSeq_apply_coe (n k : ℕ)
    (M : {M : ℕ → ℕ → ℕ //
      IsRowExactFilling (YoungDiagram.staircase n) M ∧
        NoNEChainFilling (YoungDiagram.staircase n) (k + 1) M})
    (t : Fin (2 * n + 1)) :
    (rowExactNoNEChainEquivRowAddBoundedSeq n k M).1.1 t =
      (YoungDiagram.staircase n).ferrersGrowthBoundary M.1
        (t.cast (by rw [YoungDiagram.length_ferrersWord_staircase])) := by
  rfl

/-- Inverse evaluation of `rowExactNoNEChainEquivRowAddBoundedSeq`. -/
@[simp]
theorem ferrersGrowthBoundary_symm_rowExactNoNEChainEquivRowAddBoundedSeq (n k : ℕ)
    (V : RowAddBoundedSeq n k) (t : Fin (2 * n + 1)) :
    (YoungDiagram.staircase n).ferrersGrowthBoundary
        ((rowExactNoNEChainEquivRowAddBoundedSeq n k).symm V).1
        (t.cast (by rw [YoungDiagram.length_ferrersWord_staircase])) = V.1.1 t :=
  ferrersGrowthBoundary_symm_rowExactFillingEquivRowAddSeq n V.1 t

/-- Specialization `k = 2` of Theorem 2.6: `NSet n` (`\mathcal{N}(\Delta_n)`) is in explicit
bijection with two-column row-add sequences `RowAddBoundedSeq n 2`. -/
noncomputable def nSetEquivRowAddTwoColSeq (n : ℕ) : NSet n ≃ RowAddBoundedSeq n 2 :=
  rowExactNoNEChainEquivRowAddBoundedSeq n 2

/-- **Theorem 2.7**: `01`-fillings of `Δ_n` with at most one `1` per row and per
column and no NE-chain of length `k + 1` are in bijection with `VacillatingBoundedSeq n k`. -/
noncomputable def atMostOneRowColNoNEChainEquivVacillatingBounded (n k : ℕ) :
    {M : ℕ → ℕ → ℕ //
      IsAtMostOneRowColFilling (YoungDiagram.staircase n) M ∧
        NoNEChainFilling (YoungDiagram.staircase n) (k + 1) M} ≃
      VacillatingBoundedSeq n k where
  toFun M :=
    ⟨atMostOneRowColFillingEquivVacillating n ⟨M.1, M.2.1⟩, fun t ↦
      (noNEChain_succ_iff_forall_rowLen_le n k M.2.1.isFerrersFilling).mp M.2.2 t⟩
  invFun V :=
    let M := (atMostOneRowColFillingEquivVacillating n).symm V.1
    ⟨M.1, M.2, (noNEChain_succ_iff_forall_rowLen_le n k M.2.isFerrersFilling).mpr fun t ↦ by
      rw [ferrersGrowthBoundary_symm_atMostOneRowColFillingEquivVacillating]
      exact V.2 t⟩
  left_inv M := by
    apply Subtype.ext
    exact congrArg
      (fun X : {m : ℕ → ℕ → ℕ // IsAtMostOneRowColFilling (YoungDiagram.staircase n) m} ↦ X.1)
      ((atMostOneRowColFillingEquivVacillating n).symm_apply_apply ⟨M.1, M.2.1⟩)
  right_inv V := by
    apply Subtype.ext
    exact (atMostOneRowColFillingEquivVacillating n).apply_symm_apply V.1

/-- Evaluation of `atMostOneRowColNoNEChainEquivVacillatingBounded` in terms of
`ferrersGrowthBoundary`. -/
@[simp]
theorem atMostOneRowColNoNEChainEquivVacillatingBounded_apply_coe (n k : ℕ)
    (M : {M : ℕ → ℕ → ℕ //
      IsAtMostOneRowColFilling (YoungDiagram.staircase n) M ∧
        NoNEChainFilling (YoungDiagram.staircase n) (k + 1) M})
    (t : Fin (2 * n + 1)) :
    (atMostOneRowColNoNEChainEquivVacillatingBounded n k M).1.1 t =
      (YoungDiagram.staircase n).ferrersGrowthBoundary M.1
        (t.cast (by rw [YoungDiagram.length_ferrersWord_staircase])) := by
  rfl

/-- Inverse evaluation of `atMostOneRowColNoNEChainEquivVacillatingBounded`. -/
@[simp]
theorem ferrersGrowthBoundary_symm_atMostOneRowColNoNEChainEquivVacillatingBounded (n k : ℕ)
    (V : VacillatingBoundedSeq n k) (t : Fin (2 * n + 1)) :
    (YoungDiagram.staircase n).ferrersGrowthBoundary
        ((atMostOneRowColNoNEChainEquivVacillatingBounded n k).symm V).1
        (t.cast (by rw [YoungDiagram.length_ferrersWord_staircase])) = V.1.1 t :=
  ferrersGrowthBoundary_symm_atMostOneRowColFillingEquivVacillating n V.1 t

end StaircaseGrowthBijections

section SetPartitionFillings

/-- Canonical bijection between set partitions of `Finset.Icc 1 (n + 1)` (`[n + 1]`) and
`01`-fillings of `Δ_n` in which every row and every column contains at most one `1`. -/
noncomputable def finpartitionIccEquivAtMostOneRowColFilling (n : ℕ) :
    Finpartition (Finset.Icc 1 (n + 1)) ≃
      {M : ℕ → ℕ → ℕ // IsAtMostOneRowColFilling (YoungDiagram.staircase n) M} :=
  (finpartitionIccEquivFin (n + 1)).trans
    ((Finpartition.equivVacillating n).trans (atMostOneRowColFillingEquivVacillating n).symm)

/-- Under `finpartitionIccEquivAtMostOneRowColFilling n`, a partition `P` of `[n + 1]` is
`k`-nonnesting if and only if its corresponding staircase filling avoids NE-chains of length
`k`. -/
theorem isKNonnesting_iff_noNEChain_finpartitionIccEquivAtMostOneRowColFilling (n k : ℕ)
    (P : Finpartition (Finset.Icc 1 (n + 1))) :
    P.IsKNonnesting k ↔
      NoNEChainFilling (YoungDiagram.staircase n) k
        (finpartitionIccEquivAtMostOneRowColFilling n P).1 := by
  let M := finpartitionIccEquivAtMostOneRowColFilling n P
  have hM : (YoungDiagram.staircase n).IsFerrersFilling M.1 := M.2.isFerrersFilling
  rw [← isKNonnesting_finpartitionIccEquivFin_iff (n + 1) k P,
    Finpartition.isKNonnesting_iff_forall_rowLen_lt_equivVacillating,
    noNEChainFilling_iff_forall_rowLen_lt hM]
  have hvac : Finpartition.equivVacillating n (finpartitionIccEquivFin (n + 1) P) =
      atMostOneRowColFillingEquivVacillating n M := by
    change Finpartition.equivVacillating n (finpartitionIccEquivFin (n + 1) P) =
      atMostOneRowColFillingEquivVacillating n
        ((atMostOneRowColFillingEquivVacillating n).symm
          (Finpartition.equivVacillating n (finpartitionIccEquivFin (n + 1) P)))
    rw [(atMostOneRowColFillingEquivVacillating n).apply_symm_apply]
  rw [hvac]
  constructor
  · intro h i
    have hi := h (staircaseUncastIdx n i)
    rw [atMostOneRowColFillingEquivVacillating_apply_coe] at hi
    have hid : staircaseCastIdx n (staircaseUncastIdx n i) = i := Fin.ext rfl
    simpa only [hid] using hi
  · intro h t
    rw [atMostOneRowColFillingEquivVacillating_apply_coe]
    exact h (staircaseCastIdx n t)

/-- Under `finpartitionIccEquivAtMostOneRowColFilling n`, a partition `P` of `[n + 1]` is
`k`-noncrossing if and only if its corresponding staircase filling admits no boxed SE-chain of
length `k`. -/
theorem isKNoncrossing_iff_noBoxedSEChain_finpartitionIccEquivAtMostOneRowColFilling (n k : ℕ)
    (P : Finpartition (Finset.Icc 1 (n + 1))) :
    P.IsKNoncrossing k ↔
      ¬ ∃ c, YoungDiagram.IsFerrersSEChain (YoungDiagram.staircase n)
          (finpartitionIccEquivAtMostOneRowColFilling n P).1 c ∧
          (∀ p ∈ c, ∀ q ∈ c, (p.2, q.1) ∈ YoungDiagram.staircase n) ∧ c.length = k := by
  let M := finpartitionIccEquivAtMostOneRowColFilling n P
  have hM : (YoungDiagram.staircase n).IsFerrersFilling M.1 := M.2.isFerrersFilling
  rw [← isKNoncrossing_finpartitionIccEquivFin_iff (n + 1) k P,
    Finpartition.isKNoncrossing_iff_forall_colLen_lt_equivVacillating,
    YoungDiagram.exists_isFerrersSEChain_box_length_iff hM k]
  push Not
  have hvac : Finpartition.equivVacillating n (finpartitionIccEquivFin (n + 1) P) =
      atMostOneRowColFillingEquivVacillating n M := by
    change Finpartition.equivVacillating n (finpartitionIccEquivFin (n + 1) P) =
      atMostOneRowColFillingEquivVacillating n
        ((atMostOneRowColFillingEquivVacillating n).symm
          (Finpartition.equivVacillating n (finpartitionIccEquivFin (n + 1) P)))
    rw [(atMostOneRowColFillingEquivVacillating n).apply_symm_apply]
  rw [hvac]
  constructor
  · intro h i
    have hi := h (staircaseUncastIdx n i)
    rw [atMostOneRowColFillingEquivVacillating_apply_coe] at hi
    have hid : staircaseCastIdx n (staircaseUncastIdx n i) = i := Fin.ext rfl
    simpa only [hid] using hi
  · intro h t
    rw [atMostOneRowColFillingEquivVacillating_apply_coe]
    exact h (staircaseCastIdx n t)

/-- **Theorem 2.8**: `k`-nonnesting set partitions of `[n + 1]` are in explicit
bijection with `01`-fillings of `Δ_n` with at most one `1` per row and column and no NE-chain of
length `k`. -/
noncomputable def kNonnestingIccEquivAtMostOneNoNEChain (n k : ℕ) :
    {P : Finpartition (Finset.Icc 1 (n + 1)) // P.IsKNonnesting k} ≃
      {M : ℕ → ℕ → ℕ //
        IsAtMostOneRowColFilling (YoungDiagram.staircase n) M ∧
          NoNEChainFilling (YoungDiagram.staircase n) k M} where
  toFun P :=
    ⟨(finpartitionIccEquivAtMostOneRowColFilling n P.1).1,
      (finpartitionIccEquivAtMostOneRowColFilling n P.1).2,
      (isKNonnesting_iff_noNEChain_finpartitionIccEquivAtMostOneRowColFilling n k P.1).mp P.2⟩
  invFun M :=
    let P := (finpartitionIccEquivAtMostOneRowColFilling n).symm ⟨M.1, M.2.1⟩
    ⟨P, (isKNonnesting_iff_noNEChain_finpartitionIccEquivAtMostOneRowColFilling n k P).mpr <| by
      change NoNEChainFilling (YoungDiagram.staircase n) k
        ((finpartitionIccEquivAtMostOneRowColFilling n)
          ((finpartitionIccEquivAtMostOneRowColFilling n).symm ⟨M.1, M.2.1⟩)).1
      rw [(finpartitionIccEquivAtMostOneRowColFilling n).apply_symm_apply]
      exact M.2.2⟩
  left_inv P := by
    apply Subtype.ext
    exact (finpartitionIccEquivAtMostOneRowColFilling n).left_inv P.1
  right_inv M := by
    apply Subtype.ext
    exact congrArg
      (fun X : {m : ℕ → ℕ → ℕ // IsAtMostOneRowColFilling (YoungDiagram.staircase n) m} ↦ X.1)
      ((finpartitionIccEquivAtMostOneRowColFilling n).apply_symm_apply ⟨M.1, M.2.1⟩)

/-- Underlying filling coercion for `kNonnestingIccEquivAtMostOneNoNEChain`. -/
@[simp]
theorem kNonnestingIccEquivAtMostOneNoNEChain_apply_coe (n k : ℕ)
    (P : {P : Finpartition (Finset.Icc 1 (n + 1)) // P.IsKNonnesting k}) :
    (kNonnestingIccEquivAtMostOneNoNEChain n k P).1 =
      (finpartitionIccEquivAtMostOneRowColFilling n P.1).1 := by
  rfl

/-- Combined reduction from Theorems 2.7 and 2.8: `(k + 1)`-nonnesting set partitions of `[n + 1]`
are in explicit bijection with `VacillatingBoundedSeq n k`. -/
noncomputable def kNonnestingIccEquivVacillatingBounded (n k : ℕ) :
    {P : Finpartition (Finset.Icc 1 (n + 1)) // P.IsKNonnesting (k + 1)} ≃
      VacillatingBoundedSeq n k :=
  (kNonnestingIccEquivAtMostOneNoNEChain n (k + 1)).trans
    (atMostOneRowColNoNEChainEquivVacillatingBounded n k)

/-- Specialization `k = 2` (`main.tex:427`): `3`-nonnesting set partitions of `[n + 1]` are in
explicit bijection with `VacillatingTwoColSeq n` (`\mathcal{V}_n`). -/
noncomputable def threeNonnestingIccEquivVacillatingTwoColSeq (n : ℕ) :
    {P : Finpartition (Finset.Icc 1 (n + 1)) // P.IsKNonnesting 3} ≃
      VacillatingTwoColSeq n :=
  kNonnestingIccEquivVacillatingBounded n 2

end SetPartitionFillings

end Papers.arxiv_1208_1915
