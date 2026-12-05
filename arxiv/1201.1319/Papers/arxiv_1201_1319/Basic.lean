module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Kir, Mehmet Acikgoz, "A study
   involving the completion of quasi 2-normed space", arXiv:1201.1319 (v1),
   https://arxiv.org/abs/1201.1319v1, DOI: https://doi.org/10.1155/2013/512372. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.TwoNormedSpace.Examples
public import PaperLib.Analysis.Normed.TwoNormedSpace.Quasi

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 1 and Cauchy-Sequence Calculus for Quasi 2-Normed Spaces

Formalization of Section 1 and the Cauchy-sequence foundations of Section 2 of Mehmet Kir and
Mehmet Acikgoz, "A study involving the completion of quasi 2-normed space" (`arXiv:1201.1319v1`).

## Main declarations

* `Papers.arxiv_1201_1319.e3_crossProduct_twoNorm`,
  `Papers.arxiv_1201_1319.e3_isTwoBanachSpace`: Euclidean `3`-space cross-product `2`-norm and
  completeness (Example 1).
* `Papers.arxiv_1201_1319.twoMulQuasiTwoNormedSpace`,
  `Papers.arxiv_1201_1319.addMulQuasiTwoNormedSpace`: scaled `2`-norm constructions of quasi
  `2`-norms `2 ‖x, y‖` and `a ‖x, y‖ + b ‖x, y‖` for `a, b ≥ 1/2` (Example 2 and Theorem 1).
* `Papers.arxiv_1201_1319.IsQuasiTwoCauchySeq`, `Papers.arxiv_1201_1319.QuasiTwoTendsto`,
  `Papers.arxiv_1201_1319.IsCompleteQuasiTwoNormed`,
  `Papers.arxiv_1201_1319.IsQuasiTwoIsometry`,
  `Papers.arxiv_1201_1319.AreIsometricQuasiTwoNormed`: Cauchy sequences, convergence,
  completeness, and isometries (Definitions 2 and 3).
* `Papers.arxiv_1201_1319.tendsto_twoNorm_of_cauchySeq`: directional convergence of
  `twoNorm ℝ (x n) z` for Cauchy sequences in a linear `2`-normed space (Theorem 2).
* `Papers.arxiv_1201_1319.IsQuasiTwoBounded`,
  `Papers.arxiv_1201_1319.IsContinuousAtZeroQuasiTwoNorm`,
  `Papers.arxiv_1201_1319.IsUniformlyContinuousOnBoundedQuasiTwoNorm`,
  `Papers.arxiv_1201_1319.IsBoundedlyUniformlyContinuous`,
  `Papers.arxiv_1201_1319.exists_finset_sum_bound_of_isContinuousAtZero`,
  `Papers.arxiv_1201_1319.tendsto_quasiTwoNorm_pair_of_cauchySeq`: repaired continuity and
  bounded uniform continuity condition and existence of `lim ‖x_n, y_n‖` (Theorem 3).
* `Papers.arxiv_1201_1319.QuasiCauchyEquiv`,
  `Papers.arxiv_1201_1319.quasiCauchyEquiv_iff_forall_tendsto`,
  `Papers.arxiv_1201_1319.equivalence_quasiCauchyEquiv`,
  `Papers.arxiv_1201_1319.quasiCauchyEquiv_add`,
  `Papers.arxiv_1201_1319.quasiCauchyEquiv_smul`,
  `Papers.arxiv_1201_1319.isQuasiTwoCauchySeq_sub`: equivalence relation on Cauchy sequences and
  vector-space closure properties (Definition 4, Theorems 4, 5, 6, and 8).

## Source correspondence

- `main.tex` (`arXiv:1201.1319v1`):
  - Definition 1 (`main.tex:115-143`): `NormedSpace.TwoNormedSpace` (`2N_4` repaired to `≤`).
  - Example 1 (`main.tex:145-161`): `e3_crossProduct_twoNorm`, `e3_isTwoBanachSpace`.
  - Quasi `2`-normed / pseudo `2`-normed spaces (`main.tex:165-173, 210-213`):
    `NormedSpace.QuasiTwoNormedSpace`, `NormedSpace.PseudoQuasiTwoNormedSpace`.
  - Uniform continuity (`main.tex:175-208`): repaired as `IsBoundedlyUniformlyContinuous`.
  - Example 2 & Solution (`main.tex:215-254`): `twoMulQuasiTwoNormedSpace`.
  - Theorem 1 (`main.tex:256-287`): `addMulQuasiTwoNormedSpace`.
  - Definition 2 (`main.tex:289-306`): `IsQuasiTwoCauchySeq`, `QuasiTwoTendsto`,
    `IsCompleteQuasiTwoNormed`.
  - Definition 3 (`main.tex:308-331`): `IsQuasiTwoIsometry`, `AreIsometricQuasiTwoNormed`.
  - Theorem 2 (`main.tex:333-338`): `tendsto_twoNorm_of_cauchySeq`.
  - Theorem 3 (`main.tex:340-345`): `tendsto_quasiTwoNorm_pair_of_cauchySeq`.
  - Definition 4 (`main.tex:347-354`): `QuasiCauchyEquiv`.
  - Theorem 4 (`main.tex:363-390`): `equivalence_quasiCauchyEquiv`.
  - Theorem 5 (`main.tex:392-400`): `quasiCauchyEquiv_iff_forall_tendsto`.
  - Theorem 6 (`main.tex:402-409`): `quasiCauchyEquiv_add`, `quasiCauchyEquiv_smul`.
  - Theorem 8 (`main.tex:437-455`): `isQuasiTwoCauchySeq_sub`.

## Formalization Notes

See `README.md#formalization-notes` for details and counterexamples regarding `2N_4`,
Example 1's cross-product notation, global uniform continuity in both variables, and the
pseudo quasi `2`-norm / completeness arguments of Section 2.
-/

public section

namespace Papers.arxiv_1201_1319

open Filter Function Set PaperLib.NormedSpace
open scoped Topology InnerProductSpace

/-! ### Example 1, Example 2, and Theorem 1 -/

section ExamplesAndTheorem1

/-- Cross-product formula for the canonical `2`-norm on `EuclideanSpace ℝ (Fin 3)`:
`twoNorm ℝ x y` equals the Euclidean magnitude of `x × y`. -/
theorem e3_crossProduct_twoNorm (x y : EuclideanSpace ℝ (Fin 3)) :
    twoNorm ℝ x y =
      √((x 1 * y 2 - x 2 * y 1) ^ 2 + (x 2 * y 0 - x 0 * y 2) ^ 2 +
        (x 0 * y 1 - x 1 * y 0) ^ 2) := by
  rw [twoNorm_euclideanSpace_eq, innerTwoNorm_apply]
  have hx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hy : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hxy : ‖⟪x, y⟫_ℝ‖ ^ 2 = (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    ring_nf
  rw [hx, hy, hxy]
  congr 1
  ring

/-- Completeness (`2`-Banach property) of `EuclideanSpace ℝ (Fin 3)` with its canonical
`2`-norm. -/
theorem e3_isTwoBanachSpace : IsTwoBanachSpace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  inferInstance

/-- Given a real linear `2`-normed space `(X, ‖·,·‖)`, scaling by `2` defines a quasi `2`-norm
`‖x, y‖_q = 2 * ‖x, y‖` with constant `K = 2`. -/
@[instance_reducible]
noncomputable def twoMulQuasiTwoNormedSpace (X : Type*) [AddCommGroup X] [Module ℝ X]
    [TwoNormedSpace ℝ X] : QuasiTwoNormedSpace ℝ X where
  quasiTwoNorm' x y := 2 * twoNorm ℝ x y
  quasiConst' := 2
  one_le_quasiConst' := by norm_num
  quasiTwoNorm_eq_zero_of_not_linearIndependent' h := by
    rw [twoNorm_eq_zero_iff.mpr h, mul_zero]
  quasiTwoNorm_comm' x y := by rw [twoNorm_comm]
  quasiTwoNorm_smul_left' c x y := by
    rw [twoNorm_smul_left]
    ring
  quasiTwoNorm_add_le' x y z := by
    have htri := twoNorm_add_le (𝕜 := ℝ) x y z
    have hnn : 0 ≤ twoNorm ℝ x z + twoNorm ℝ y z :=
      add_nonneg (twoNorm_nonneg x z) (twoNorm_nonneg y z)
    nlinarith
  exists_linearIndependent_pair := TwoNormedSpace.exists_linearIndependent_pair (𝕜 := ℝ)
  quasiTwoNorm_eq_zero_iff' x y := by
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    exact twoNorm_eq_zero_iff

/-- Evaluation of `quasiTwoNorm ℝ` for `twoMulQuasiTwoNormedSpace`. -/
theorem twoMulQuasiTwoNormedSpace_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TwoNormedSpace ℝ X] (x y : X) :
    @quasiTwoNorm ℝ X _ _ _ (twoMulQuasiTwoNormedSpace X).toPseudoQuasiTwoNormedSpace x y =
      2 * twoNorm ℝ x y := by
  rw [quasiTwoNorm_def]
  rfl

/-- The quasi-triangle constant of `twoMulQuasiTwoNormedSpace` is `2`. -/
theorem twoMulQuasiTwoNormedSpace_quasiConst (X : Type*) [AddCommGroup X] [Module ℝ X]
    [TwoNormedSpace ℝ X] :
    @quasiConst ℝ X _ _ _ (twoMulQuasiTwoNormedSpace X).toPseudoQuasiTwoNormedSpace = 2 := by
  rw [quasiConst_def]
  rfl

/-- Given a real linear `2`-normed space `(X, ‖·,·‖)` and constants `a, b ∈ ℝ` with `1 / 2 ≤ a`
and `1 / 2 ≤ b`, the functional `‖x, y‖_q = a * ‖x, y‖ + b * ‖x, y‖` makes `X` a quasi
`2`-normed space with constant `K = a + b ≥ 1`. -/
@[instance_reducible]
noncomputable def addMulQuasiTwoNormedSpace {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TwoNormedSpace ℝ X] {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    QuasiTwoNormedSpace ℝ X where
  quasiTwoNorm' x y := a * twoNorm ℝ x y + b * twoNorm ℝ x y
  quasiConst' := a + b
  one_le_quasiConst' := by linarith
  quasiTwoNorm_eq_zero_of_not_linearIndependent' h := by
    rw [twoNorm_eq_zero_iff.mpr h]
    ring
  quasiTwoNorm_comm' x y := by rw [twoNorm_comm]
  quasiTwoNorm_smul_left' c x y := by
    rw [twoNorm_smul_left]
    ring
  quasiTwoNorm_add_le' x y z := by
    have hab : 1 ≤ a + b := by linarith
    have htri := twoNorm_add_le (𝕜 := ℝ) x y z
    have hnn : 0 ≤ twoNorm ℝ x z + twoNorm ℝ y z :=
      add_nonneg (twoNorm_nonneg x z) (twoNorm_nonneg y z)
    have h1 : (a + b) * twoNorm ℝ (x + y) z ≤ (a + b) * (twoNorm ℝ x z + twoNorm ℝ y z) :=
      mul_le_mul_of_nonneg_left htri (by linarith)
    have h2 : (a + b) * (twoNorm ℝ x z + twoNorm ℝ y z) ≤
        (a + b) * ((a + b) * (twoNorm ℝ x z + twoNorm ℝ y z)) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith) hnn) hab
    linarith
  exists_linearIndependent_pair := TwoNormedSpace.exists_linearIndependent_pair (𝕜 := ℝ)
  quasiTwoNorm_eq_zero_iff' x y := by
    have hab_pos : 0 < a + b := by linarith
    have heq : a * twoNorm ℝ x y + b * twoNorm ℝ x y = (a + b) * twoNorm ℝ x y := by ring
    rw [heq, mul_eq_zero, or_iff_right hab_pos.ne']
    exact twoNorm_eq_zero_iff

/-- Evaluation of `quasiTwoNorm ℝ` for `addMulQuasiTwoNormedSpace`. -/
theorem addMulQuasiTwoNormedSpace_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TwoNormedSpace ℝ X] {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) (x y : X) :
    @quasiTwoNorm ℝ X _ _ _
        (addMulQuasiTwoNormedSpace (X := X) ha hb).toPseudoQuasiTwoNormedSpace x y =
      a * twoNorm ℝ x y + b * twoNorm ℝ x y := by
  rw [quasiTwoNorm_def]
  rfl

/-- The quasi-triangle constant of `addMulQuasiTwoNormedSpace` is `a + b`. -/
theorem addMulQuasiTwoNormedSpace_quasiConst {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TwoNormedSpace ℝ X] {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    @quasiConst ℝ X _ _ _
        (addMulQuasiTwoNormedSpace (X := X) ha hb).toPseudoQuasiTwoNormedSpace = a + b := by
  rw [quasiConst_def]
  rfl

end ExamplesAndTheorem1

/-! ### Definitions 2, 3, and Theorem 2 -/

section ConvergenceAndIsometry

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [PseudoQuasiTwoNormedSpace ℝ X]

/-- A sequence `x : ℕ → X` is quasi `2`-Cauchy if `quasiTwoNorm ℝ (x m - x n) z → 0` for
every direction `z : X`. -/
def IsQuasiTwoCauchySeq (x : ℕ → X) : Prop :=
  ∀ z : X, Filter.Tendsto (fun p : ℕ × ℕ ↦ quasiTwoNorm ℝ (x p.1 - x p.2) z)
    (Filter.atTop ×ˢ Filter.atTop) (𝓝 0)

/-- Characterization of `IsQuasiTwoCauchySeq` via `ε`--`N` bounds. -/
theorem isQuasiTwoCauchySeq_iff_forall_pos {x : ℕ → X} :
    IsQuasiTwoCauchySeq x ↔
      ∀ z : X, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, quasiTwoNorm ℝ (x m - x n) z < ε := by
  unfold IsQuasiTwoCauchySeq
  rw [Filter.prod_atTop_atTop_eq]
  refine forall_congr' fun z ↦ ?_
  simp only [Metric.tendsto_atTop, Prod.exists, Prod.forall, Prod.mk_le_mk, Real.dist_eq,
    sub_zero]
  constructor
  · intro h ε hε
    obtain ⟨a, b, hab⟩ := h ε hε
    refine ⟨max a b, fun m hm n hn ↦ ?_⟩
    have hmn := hab m n ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hn⟩
    rwa [abs_of_nonneg (quasiTwoNorm_nonneg _ _)] at hmn
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, N, fun m n hmn ↦ ?_⟩
    rw [abs_of_nonneg (quasiTwoNorm_nonneg _ _)]
    exact hN m hmn.1 n hmn.2

/-- Equivalence between `IsQuasiTwoCauchySeq` and `CauchySeq` in
`quasiTwoNormUniformSpace ℝ X`. -/
theorem isQuasiTwoCauchySeq_iff_cauchySeq {x : ℕ → X} :
    IsQuasiTwoCauchySeq x ↔ @CauchySeq X ℕ (quasiTwoNormUniformSpace ℝ X) _ x := by
  rw [isQuasiTwoCauchySeq_iff_forall_pos, cauchySeq_quasiTwoNormTopology_iff]

/-- Every Cauchy sequence in `X` has bounded directional values `n ↦ quasiTwoNorm ℝ (x n) z`. -/
theorem bddAbove_quasiTwoNorm_of_isQuasiTwoCauchySeq {x : ℕ → X}
    (hx : IsQuasiTwoCauchySeq x) (z : X) :
    BddAbove (Set.range fun n ↦ quasiTwoNorm ℝ (x n) z) :=
  bddAbove_quasiTwoNorm_of_cauchySeq (isQuasiTwoCauchySeq_iff_cauchySeq.mp hx) z

/-- Convergence of a sequence `x : ℕ → X` to `a : X`: `quasiTwoNorm ℝ (x n - a) z → 0` for
every direction `z : X`. -/
def QuasiTwoTendsto (x : ℕ → X) (a : X) : Prop :=
  ∀ z : X, Filter.Tendsto (fun n ↦ quasiTwoNorm ℝ (x n - a) z) Filter.atTop (𝓝 0)

/-- Characterization of `QuasiTwoTendsto` via convergence in `quasiTwoNormTopology ℝ X`. -/
@[simp, grind =]
theorem quasiTwoTendsto_iff_tendsto {x : ℕ → X} {a : X} :
    QuasiTwoTendsto x a ↔ Filter.Tendsto x Filter.atTop (@nhds X (quasiTwoNormTopology ℝ X) a) := by
  unfold QuasiTwoTendsto
  exact (tendsto_quasiTwoNormTopology_iff (𝕜 := ℝ)).symm

/-- Constant sequences `QuasiTwoTendsto`-converge to their constant value. -/
theorem quasiTwoTendsto_const (a : X) : QuasiTwoTendsto (fun _ : ℕ ↦ a) a := by
  let _ : TopologicalSpace X := quasiTwoNormTopology ℝ X
  rw [quasiTwoTendsto_iff_tendsto]
  exact tendsto_const_nhds

end ConvergenceAndIsometry

section IsometryDefs

/-- Completeness of a pseudo quasi `2`-normed space: every Cauchy sequence converges to an
element of `X`. -/
def IsCompleteQuasiTwoNormed (X : Type*) [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] : Prop :=
  ∀ x : ℕ → X, IsQuasiTwoCauchySeq x → ∃ a : X, QuasiTwoTendsto x a

/-- Unfolding characterization of `IsCompleteQuasiTwoNormed`. -/
@[simp, grind =]
theorem isCompleteQuasiTwoNormed_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] :
    IsCompleteQuasiTwoNormed X ↔
      ∀ x : ℕ → X, IsQuasiTwoCauchySeq x → ∃ a : X, QuasiTwoTendsto x a := by
  unfold IsCompleteQuasiTwoNormed
  rfl

/-- A map `T : X → Y` is a quasi `2`-isometry if `quasiTwoNorm ℝ (T x) (T y) = quasiTwoNorm ℝ x y`
for all `x, y : X`. -/
def IsQuasiTwoIsometry {X Y : Type*} [AddCommGroup X] [Module ℝ X] [PseudoQuasiTwoNormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [PseudoQuasiTwoNormedSpace ℝ Y] (T : X → Y) : Prop :=
  ∀ x y : X, quasiTwoNorm ℝ (T x) (T y) = quasiTwoNorm ℝ x y

@[simp, grind =]
theorem isQuasiTwoIsometry_iff {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [PseudoQuasiTwoNormedSpace ℝ Y] {T : X → Y} :
    IsQuasiTwoIsometry T ↔ ∀ x y : X, quasiTwoNorm ℝ (T x) (T y) = quasiTwoNorm ℝ x y := by
  unfold IsQuasiTwoIsometry
  rfl

/-- Two pseudo quasi `2`-normed spaces `X` and `Y` are isometric if there exists a bijective
quasi `2`-isometry `T : X → Y`. -/
def AreIsometricQuasiTwoNormed (X Y : Type*) [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [PseudoQuasiTwoNormedSpace ℝ Y] : Prop :=
  ∃ T : X → Y, Function.Bijective T ∧ IsQuasiTwoIsometry T

@[simp, grind =]
theorem areIsometricQuasiTwoNormed_iff {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [PseudoQuasiTwoNormedSpace ℝ Y] :
    AreIsometricQuasiTwoNormed X Y ↔ ∃ T : X → Y, Function.Bijective T ∧ IsQuasiTwoIsometry T := by
  unfold AreIsometricQuasiTwoNormed
  rfl

end IsometryDefs

/-- If `x : ℕ → X` is a Cauchy sequence in a real linear `2`-normed space, then
`lim_{n → ∞} twoNorm ℝ (x n) z` exists in `ℝ` for every `z : X`. -/
theorem tendsto_twoNorm_of_cauchySeq {X : Type*} [AddCommGroup X] [Module ℝ X] [TwoNormedSpace ℝ X]
    {x : ℕ → X}
    (hx : @IsQuasiTwoCauchySeq X _ _
      (TwoNormedSpace.toQuasiTwoNormedSpace ℝ X).toPseudoQuasiTwoNormedSpace x)
    (z : X) :
    ∃ L : ℝ, Filter.Tendsto (fun n ↦ twoNorm ℝ (x n) z) Filter.atTop (𝓝 L) := by
  let _ := (TwoNormedSpace.toQuasiTwoNormedSpace ℝ X).toPseudoQuasiTwoNormedSpace
  rw [isQuasiTwoCauchySeq_iff_forall_pos] at hx
  have hcauchy : CauchySeq (fun n ↦ twoNorm ℝ (x n) z) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hx z ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hle := abs_twoNorm_sub_twoNorm_le (𝕜 := ℝ) (x m) (x n) z
    have hlt := hN m hm n hn
    simp only [toQuasiTwoNormedSpace_quasiTwoNorm] at hlt
    exact lt_of_le_of_lt hle hlt
  exact cauchySeq_tendsto_of_complete hcauchy

/-! ### Repaired Uniform Continuity, Theorem 3, Definition 4, and Theorems 4, 5, 6, 8 -/

section BoundednessDefs

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [PseudoQuasiTwoNormedSpace ℝ X]

/-- Directional boundedness in a (pseudo) quasi `2`-normed space: `A ⊆ X` is bounded iff
`x ↦ quasiTwoNorm ℝ x z` is bounded above on `A` for every `z : X`. -/
def IsQuasiTwoBounded (A : Set X) : Prop :=
  ∀ z : X, BddAbove ((fun x ↦ quasiTwoNorm ℝ x z) '' A)

@[simp, grind =]
theorem isQuasiTwoBounded_iff {A : Set X} :
    IsQuasiTwoBounded A ↔ ∀ z : X, BddAbove ((fun x ↦ quasiTwoNorm ℝ x z) '' A) := by
  unfold IsQuasiTwoBounded
  rfl

/-- The range of any Cauchy sequence is directionally bounded. -/
theorem isQuasiTwoBounded_range_of_cauchySeq {x : ℕ → X} (hx : IsQuasiTwoCauchySeq x) :
    IsQuasiTwoBounded (Set.range x) := by
  intro z
  rw [← Set.range_comp]
  exact bddAbove_quasiTwoNorm_of_isQuasiTwoCauchySeq hx z

/-- The union of two directionally bounded sets is directionally bounded. -/
theorem isQuasiTwoBounded_union {A B : Set X} (hA : IsQuasiTwoBounded A)
    (hB : IsQuasiTwoBounded B) : IsQuasiTwoBounded (A ∪ B) := by
  intro z
  rw [Set.image_union]
  exact (hA z).union (hB z)

end BoundednessDefs

section RegularityDefs

/-- Joint continuity at `(0, 0)` of `quasiTwoNorm ℝ` in `quasiTwoNormTopology ℝ X`. -/
def IsContinuousAtZeroQuasiTwoNorm (X : Type*) [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] : Prop :=
  ∃ (F : Finset X) (δ : ℝ), 0 < δ ∧
    ∀ x y : X, x ∈ quasiTwoNormBall ℝ F δ → y ∈ quasiTwoNormBall ℝ F δ →
      quasiTwoNorm ℝ x y < 1

@[simp, grind =]
theorem isContinuousAtZeroQuasiTwoNorm_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] :
    IsContinuousAtZeroQuasiTwoNorm X ↔
      ∃ (F : Finset X) (δ : ℝ), 0 < δ ∧
        ∀ x y : X, x ∈ quasiTwoNormBall ℝ F δ → y ∈ quasiTwoNormBall ℝ F δ →
          quasiTwoNorm ℝ x y < 1 := by
  unfold IsContinuousAtZeroQuasiTwoNorm
  rfl

/-- Uniform continuity on bounded sets: on every pair of directionally bounded sets `A, B ⊆ X`,
`quasiTwoNorm ℝ` is uniformly continuous with respect to `quasiTwoNormTopology ℝ X`. -/
def IsUniformlyContinuousOnBoundedQuasiTwoNorm (X : Type*) [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] : Prop :=
  ∀ A B : Set X, IsQuasiTwoBounded A → IsQuasiTwoBounded B →
    ∀ ε > 0, ∃ U ∈ @nhds X (quasiTwoNormTopology ℝ X) 0,
      ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a - a' ∈ U → b - b' ∈ U →
        |quasiTwoNorm ℝ a b - quasiTwoNorm ℝ a' b'| < ε

@[simp, grind =]
theorem isUniformlyContinuousOnBoundedQuasiTwoNorm_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] :
    IsUniformlyContinuousOnBoundedQuasiTwoNorm X ↔
      ∀ A B : Set X, IsQuasiTwoBounded A → IsQuasiTwoBounded B →
        ∀ ε > 0, ∃ U ∈ @nhds X (quasiTwoNormTopology ℝ X) 0,
          ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a - a' ∈ U → b - b' ∈ U →
            |quasiTwoNorm ℝ a b - quasiTwoNorm ℝ a' b'| < ε := by
  unfold IsUniformlyContinuousOnBoundedQuasiTwoNorm
  rfl

/-- Combined regularity condition on `quasiTwoNorm ℝ`: joint continuity at `(0, 0)` and uniform
continuity on bounded sets. -/
def IsBoundedlyUniformlyContinuous (X : Type*) [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] : Prop :=
  IsContinuousAtZeroQuasiTwoNorm X ∧ IsUniformlyContinuousOnBoundedQuasiTwoNorm X

@[simp, grind =]
theorem isBoundedlyUniformlyContinuous_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] :
    IsBoundedlyUniformlyContinuous X ↔
      IsContinuousAtZeroQuasiTwoNorm X ∧ IsUniformlyContinuousOnBoundedQuasiTwoNorm X := by
  unfold IsBoundedlyUniformlyContinuous
  rfl

end RegularityDefs

section UniformityAndEquivalence

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [PseudoQuasiTwoNormedSpace ℝ X]

/-- Characterization of joint continuity at `(0, 0)`: `IsContinuousAtZeroQuasiTwoNorm X` yields a
finite set `F : Finset X` and a constant `C > 0` such that
`quasiTwoNorm ℝ x y ≤ C * (∑ z ∈ F, quasiTwoNorm ℝ x z) * (∑ z ∈ F, quasiTwoNorm ℝ y z)` for
all `x, y : X`. -/
theorem exists_finset_sum_bound_of_isContinuousAtZero
    (h0 : IsContinuousAtZeroQuasiTwoNorm X) :
    ∃ (F : Finset X) (C : ℝ), 0 < C ∧
      ∀ x y : X,
        quasiTwoNorm ℝ x y ≤
          C * (∑ z ∈ F, quasiTwoNorm ℝ x z) * (∑ z ∈ F, quasiTwoNorm ℝ y z) := by
  obtain ⟨F, δ, hδ, hball⟩ := h0
  refine ⟨F, 4 / δ ^ 2, by positivity, fun x y ↦ ?_⟩
  let px : ℝ := ∑ z ∈ F, quasiTwoNorm ℝ x z
  let py : ℝ := ∑ z ∈ F, quasiTwoNorm ℝ y z
  have hpx_nn : 0 ≤ px := Finset.sum_nonneg fun z _ ↦ quasiTwoNorm_nonneg x z
  have hpy_nn : 0 ≤ py := Finset.sum_nonneg fun z _ ↦ quasiTwoNorm_nonneg y z
  have hmem_of_lt : ∀ (w : X), (∑ z ∈ F, quasiTwoNorm ℝ w z) < δ →
      w ∈ quasiTwoNormBall ℝ F δ := by
    intro w hw z hz
    have hle : quasiTwoNorm ℝ w z ≤ ∑ u ∈ F, quasiTwoNorm ℝ w u :=
      Finset.single_le_sum (fun u _ ↦ quasiTwoNorm_nonneg w u) hz
    exact hle.trans_lt hw
  by_cases hx0 : px = 0
  · have hzero : quasiTwoNorm ℝ x y = 0 := by
      by_contra hne
      have hpos : 0 < quasiTwoNorm ℝ x y :=
        lt_of_le_of_ne (quasiTwoNorm_nonneg x y) (Ne.symm hne)
      let t : ℝ := 1 / quasiTwoNorm ℝ x y
      let sy : ℝ := if py = 0 then 1 else δ / (2 * py)
      have hsy_pos : 0 < sy := by
        dsimp [sy]
        split_ifs
        · exact one_pos
        · positivity
      have hsum_y : ∑ z ∈ F, quasiTwoNorm ℝ (sy • y) z < δ := by
        have hsmul : ∑ z ∈ F, quasiTwoNorm ℝ (sy • y) z = |sy| * py := by
          simp only [quasiTwoNorm_smul_left, Real.norm_eq_abs, ← Finset.mul_sum, py]
        rw [hsmul, abs_of_pos hsy_pos]
        dsimp [sy]
        split_ifs with hpy0
        · rw [hpy0, mul_zero]
          exact hδ
        · have hne : py ≠ 0 := hpy0
          calc
            δ / (2 * py) * py = δ / 2 := by field_simp [hne]
            _ < δ := half_lt_self hδ
      have hx_mem : ((t / sy) • x) ∈ quasiTwoNormBall ℝ F δ := by
        refine hmem_of_lt ((t / sy) • x) ?_
        have hsmul : ∑ z ∈ F, quasiTwoNorm ℝ ((t / sy) • x) z = |t / sy| * px := by
          simp only [quasiTwoNorm_smul_left, Real.norm_eq_abs, ← Finset.mul_sum, px]
        rw [hsmul, hx0, mul_zero]
        exact hδ
      have hy_mem : (sy • y) ∈ quasiTwoNormBall ℝ F δ := hmem_of_lt (sy • y) hsum_y
      have hlt1 := hball ((t / sy) • x) (sy • y) hx_mem hy_mem
      rw [quasiTwoNorm_smul_left, quasiTwoNorm_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (div_pos (one_div_pos.mpr hpos) hsy_pos), abs_of_pos hsy_pos] at hlt1
      have hid : t / sy * (sy * quasiTwoNorm ℝ x y) = 1 := by
        dsimp [t]
        field_simp [hpos.ne', hsy_pos.ne']
      linarith
    rw [hzero]
    positivity
  · have hpx_pos : 0 < px := lt_of_le_of_ne hpx_nn (Ne.symm hx0)
    by_cases hy0 : py = 0
    · have hzero : quasiTwoNorm ℝ x y = 0 := by
        by_contra hne
        have hpos : 0 < quasiTwoNorm ℝ x y :=
          lt_of_le_of_ne (quasiTwoNorm_nonneg x y) (Ne.symm hne)
        let sx : ℝ := δ / (2 * px)
        let t : ℝ := 1 / quasiTwoNorm ℝ x y
        have hsx_pos : 0 < sx := by positivity
        have hsum_x : ∑ z ∈ F, quasiTwoNorm ℝ (sx • x) z < δ := by
          have hsmul : ∑ z ∈ F, quasiTwoNorm ℝ (sx • x) z = |sx| * px := by
            simp only [quasiTwoNorm_smul_left, Real.norm_eq_abs, ← Finset.mul_sum, px]
          rw [hsmul, abs_of_pos hsx_pos]
          dsimp [sx]
          calc
            δ / (2 * px) * px = δ / 2 := by field_simp [hx0]
            _ < δ := half_lt_self hδ
        have hy_mem : ((t / sx) • y) ∈ quasiTwoNormBall ℝ F δ := by
          refine hmem_of_lt ((t / sx) • y) ?_
          have hsmul : ∑ z ∈ F, quasiTwoNorm ℝ ((t / sx) • y) z = |t / sx| * py := by
            simp only [quasiTwoNorm_smul_left, Real.norm_eq_abs, ← Finset.mul_sum, py]
          rw [hsmul, hy0, mul_zero]
          exact hδ
        have hlt1 := hball (sx • x) ((t / sx) • y) (hmem_of_lt (sx • x) hsum_x) hy_mem
        rw [quasiTwoNorm_smul_left, quasiTwoNorm_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hsx_pos, abs_of_pos (div_pos (one_div_pos.mpr hpos) hsx_pos)] at hlt1
        have hid : sx * (t / sx * quasiTwoNorm ℝ x y) = 1 := by
          dsimp [t]
          field_simp [hpos.ne', hsx_pos.ne']
        linarith
      rw [hzero]
      positivity
    · have hpy_pos : 0 < py := lt_of_le_of_ne hpy_nn (Ne.symm hy0)
      let sx : ℝ := δ / (2 * px)
      let sy : ℝ := δ / (2 * py)
      have hsx_pos : 0 < sx := by positivity
      have hsy_pos : 0 < sy := by positivity
      have hx_mem : (sx • x) ∈ quasiTwoNormBall ℝ F δ := by
        refine hmem_of_lt (sx • x) ?_
        have hsmul : ∑ z ∈ F, quasiTwoNorm ℝ (sx • x) z = |sx| * px := by
          simp only [quasiTwoNorm_smul_left, Real.norm_eq_abs, ← Finset.mul_sum, px]
        rw [hsmul, abs_of_pos hsx_pos]
        dsimp [sx]
        calc
          δ / (2 * px) * px = δ / 2 := by field_simp [hx0]
          _ < δ := half_lt_self hδ
      have hy_mem : (sy • y) ∈ quasiTwoNormBall ℝ F δ := by
        refine hmem_of_lt (sy • y) ?_
        have hsmul : ∑ z ∈ F, quasiTwoNorm ℝ (sy • y) z = |sy| * py := by
          simp only [quasiTwoNorm_smul_left, Real.norm_eq_abs, ← Finset.mul_sum, py]
        rw [hsmul, abs_of_pos hsy_pos]
        dsimp [sy]
        calc
          δ / (2 * py) * py = δ / 2 := by field_simp [hy0]
          _ < δ := half_lt_self hδ
      have hlt1 := hball (sx • x) (sy • y) hx_mem hy_mem
      rw [quasiTwoNorm_smul_left, quasiTwoNorm_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hsx_pos, abs_of_pos hsy_pos] at hlt1
      have hle' : sx * (sy * quasiTwoNorm ℝ x y) ≤ 1 := hlt1.le
      have hmul : sx * sy * quasiTwoNorm ℝ x y ≤ 1 := by linarith
      have hsxy_pos : 0 < sx * sy := mul_pos hsx_pos hsy_pos
      have hdiv : quasiTwoNorm ℝ x y ≤ 1 / (sx * sy) := (le_div_iff₀ hsxy_pos).mpr (by linarith)
      have heq : 1 / (sx * sy) = 4 / δ ^ 2 * px * py := by
        dsimp [sx, sy]
        field_simp [hδ.ne', hx0, hy0]
        norm_num
      linarith [hdiv, heq]

/-- For any linear `2`-normed space, joint continuity at `(0, 0)` automatically implies
uniform continuity on bounded sets. -/
theorem isUniformlyContinuousOnBounded_of_twoNorm_continuousAtZero
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TwoNormedSpace ℝ E]
    (h0 : @IsContinuousAtZeroQuasiTwoNorm E _ _
      (TwoNormedSpace.toQuasiTwoNormedSpace ℝ E).toPseudoQuasiTwoNormedSpace) :
    @IsUniformlyContinuousOnBoundedQuasiTwoNorm E _ _
      (TwoNormedSpace.toQuasiTwoNormedSpace ℝ E).toPseudoQuasiTwoNormedSpace := by
  let instQ := (TwoNormedSpace.toQuasiTwoNormedSpace ℝ E).toPseudoQuasiTwoNormedSpace
  let _ : PseudoQuasiTwoNormedSpace ℝ E := instQ
  obtain ⟨F, C, hC, hbound⟩ := exists_finset_sum_bound_of_isContinuousAtZero h0
  intro A B hA hB ε hε
  let p : E → ℝ := fun w ↦ ∑ z ∈ F, quasiTwoNorm ℝ w z
  have hp_bdd : ∀ S : Set E, IsQuasiTwoBounded S → ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ S, p s ≤ M := by
    intro S hS
    have hsum : ∀ z : E, ∃ Mz : ℝ, 0 ≤ Mz ∧ ∀ s ∈ S, quasiTwoNorm ℝ s z ≤ Mz := by
      intro z
      obtain ⟨Mz, hMz⟩ := hS z
      refine ⟨max Mz 0, le_max_right _ _, fun s hs ↦ le_trans (hMz ⟨s, hs, rfl⟩) (le_max_left _ _)⟩
    choose Mz hMz_nn hMz_le using hsum
    refine ⟨∑ z ∈ F, Mz z, Finset.sum_nonneg fun z _ ↦ hMz_nn z, fun s hs ↦ ?_⟩
    exact Finset.sum_le_sum fun z _ ↦ hMz_le z s hs
  obtain ⟨MA, hMA_nn, hMA⟩ := hp_bdd A hA
  obtain ⟨MB, hMB_nn, hMB⟩ := hp_bdd B hB
  let M : ℝ := max MA MB + 1
  have hM_pos : 0 < M := by
    have := le_max_left MA MB
    linarith
  let η : ℝ := ε / (2 * C * M * (F.card + 1))
  have hη_pos : 0 < η := by positivity
  refine ⟨quasiTwoNormBall ℝ F η,
    mem_nhds_zero_quasiTwoNormTopology_iff.mpr ⟨F, η, hη_pos, Set.Subset.rfl⟩, ?_⟩
  intro a ha a' ha' b hb b' hb' ha_ball hb_ball
  have hp_lt : ∀ w ∈ quasiTwoNormBall ℝ F η, p w ≤ F.card * η := by
    intro w hw
    calc
      p w = ∑ z ∈ F, quasiTwoNorm ℝ w z := rfl
      _ ≤ ∑ _z ∈ F, η := Finset.sum_le_sum fun z hz ↦ (mem_quasiTwoNormBall_iff.mp hw z hz).le
      _ = F.card * η := by simp
  have ha_p : p (a - a') ≤ F.card * η := hp_lt (a - a') ha_ball
  have hb_p : p (b - b') ≤ F.card * η := hp_lt (b - b') hb_ball
  have hdiff : |quasiTwoNorm ℝ a b - quasiTwoNorm ℝ a' b'| ≤
      quasiTwoNorm ℝ (a - a') b + quasiTwoNorm ℝ a' (b - b') := by
    simp only [instQ, toQuasiTwoNormedSpace_quasiTwoNorm]
    have h1 := abs_twoNorm_sub_twoNorm_le (𝕜 := ℝ) a a' b
    have h2 : |twoNorm ℝ a' b - twoNorm ℝ a' b'| ≤ twoNorm ℝ a' (b - b') := by
      rw [twoNorm_comm a' b, twoNorm_comm a' b', twoNorm_comm a' (b - b')]
      exact abs_twoNorm_sub_twoNorm_le (𝕜 := ℝ) b b' a'
    calc
      |twoNorm ℝ a b - twoNorm ℝ a' b'|
        ≤ |twoNorm ℝ a b - twoNorm ℝ a' b| + |twoNorm ℝ a' b - twoNorm ℝ a' b'| :=
            abs_sub_le _ _ _
      _ ≤ twoNorm ℝ (a - a') b + twoNorm ℝ a' (b - b') := add_le_add h1 h2
  have hterm1 : quasiTwoNorm ℝ (a - a') b ≤ C * (F.card * η) * M := by
    have hbM : p b ≤ M := by
      have := hMB b hb
      have := le_max_right MA MB
      dsimp [M]
      linarith
    have hnn_b : 0 ≤ p b := Finset.sum_nonneg fun _ _ ↦ quasiTwoNorm_nonneg _ _
    have hnn1 : 0 ≤ C * p (a - a') :=
      mul_nonneg hC.le (Finset.sum_nonneg fun _ _ ↦ quasiTwoNorm_nonneg _ _)
    calc
      quasiTwoNorm ℝ (a - a') b ≤ C * p (a - a') * p b := hbound (a - a') b
      _ ≤ C * (F.card * η) * p b := by gcongr
      _ ≤ C * (F.card * η) * M := by gcongr
  have hterm2 : quasiTwoNorm ℝ a' (b - b') ≤ C * M * (F.card * η) := by
    have haM : p a' ≤ M := by
      have := hMA a' ha'
      have := le_max_left MA MB
      dsimp [M]
      linarith
    have hnn_p : 0 ≤ p (b - b') := Finset.sum_nonneg fun _ _ ↦ quasiTwoNorm_nonneg _ _
    calc
      quasiTwoNorm ℝ a' (b - b') ≤ C * p a' * p (b - b') := hbound a' (b - b')
      _ ≤ C * M * p (b - b') := by gcongr
      _ ≤ C * M * (F.card * η) := by gcongr
  have hsum_lt : 2 * C * M * (F.card * η) < ε := by
    have hcard : (F.card : ℝ) < F.card + 1 := lt_add_one (F.card : ℝ)
    have hCM_pos : 0 < 2 * C * M := by positivity
    calc
      2 * C * M * (F.card * η)
        < 2 * C * M * ((F.card + 1) * η) := by gcongr
      _ = ε := by
          dsimp [η]
          field_simp [hCM_pos.ne', show (F.card : ℝ) + 1 ≠ 0 by positivity]
  linarith

/-- For any two Cauchy sequences `x, y : ℕ → X` in a pseudo quasi `2`-normed space satisfying
`IsUniformlyContinuousOnBoundedQuasiTwoNorm X`, the limit `lim_{n → ∞} quasiTwoNorm ℝ (x n) (y n)`
exists in `ℝ`. -/
theorem tendsto_quasiTwoNorm_pair_of_cauchySeq
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X)
    {x y : ℕ → X} (hx : IsQuasiTwoCauchySeq x) (hy : IsQuasiTwoCauchySeq y) :
    ∃ L : ℝ, Filter.Tendsto (fun n ↦ quasiTwoNorm ℝ (x n) (y n)) Filter.atTop (𝓝 L) := by
  have hcauchy : CauchySeq (fun n ↦ quasiTwoNorm ℝ (x n) (y n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨U, hU, hU_spec⟩ :=
      huc (Set.range x) (Set.range y) (isQuasiTwoBounded_range_of_cauchySeq hx)
        (isQuasiTwoBounded_range_of_cauchySeq hy) ε hε
    obtain ⟨F, r, hr, hFU⟩ := mem_nhds_zero_quasiTwoNormTopology_iff.mp hU
    rw [isQuasiTwoCauchySeq_iff_forall_pos] at hx hy
    have hx_ev : ∃ N₁ : ℕ, ∀ m ≥ N₁, ∀ n ≥ N₁, x m - x n ∈ quasiTwoNormBall ℝ F r := by
      choose N hN using fun z ↦ hx z r hr
      refine ⟨F.sup N, fun m hm n hn z hz ↦ ?_⟩
      exact hN z m (le_trans (Finset.le_sup hz) hm) n (le_trans (Finset.le_sup hz) hn)
    have hy_ev : ∃ N₂ : ℕ, ∀ m ≥ N₂, ∀ n ≥ N₂, y m - y n ∈ quasiTwoNormBall ℝ F r := by
      choose N hN using fun z ↦ hy z r hr
      refine ⟨F.sup N, fun m hm n hn z hz ↦ ?_⟩
      exact hN z m (le_trans (Finset.le_sup hz) hm) n (le_trans (Finset.le_sup hz) hn)
    obtain ⟨N₁, hN₁⟩ := hx_ev
    obtain ⟨N₂, hN₂⟩ := hy_ev
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact hU_spec (x m) ⟨m, rfl⟩ (x n) ⟨n, rfl⟩ (y m) ⟨m, rfl⟩ (y n) ⟨n, rfl⟩
      (hFU (hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)))
      (hFU (hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)))
  exact cauchySeq_tendsto_of_complete hcauchy

/-- Two sequences `x, y : ℕ → X` are equivalent (`QuasiCauchyEquiv x y`) if for every
neighborhood `U` of `0` in `quasiTwoNormTopology ℝ X`, eventually `x n - y n ∈ U`. -/
def QuasiCauchyEquiv (x y : ℕ → X) : Prop :=
  ∀ U ∈ @nhds X (quasiTwoNormTopology ℝ X) 0, ∃ N : ℕ, ∀ n ≥ N, x n - y n ∈ U

@[simp, grind =]
theorem quasiCauchyEquiv_iff {x y : ℕ → X} :
    QuasiCauchyEquiv x y ↔
      ∀ U ∈ @nhds X (quasiTwoNormTopology ℝ X) 0, ∃ N : ℕ, ∀ n ≥ N, x n - y n ∈ U := by
  unfold QuasiCauchyEquiv
  rfl

/-- `QuasiCauchyEquiv x y` holds if and only if `quasiTwoNorm ℝ (x n - y n) z → 0` as
`n → ∞` for every direction `z : X`. -/
theorem quasiCauchyEquiv_iff_forall_tendsto {x y : ℕ → X} :
    QuasiCauchyEquiv x y ↔
      ∀ z : X, Filter.Tendsto (fun n ↦ quasiTwoNorm ℝ (x n - y n) z) Filter.atTop (𝓝 0) := by
  rw [quasiCauchyEquiv_iff]
  have htop : (∀ U ∈ @nhds X (quasiTwoNormTopology ℝ X) 0, ∃ N : ℕ, ∀ n ≥ N, x n - y n ∈ U) ↔
      Filter.Tendsto (fun n ↦ x n - y n) Filter.atTop (@nhds X (quasiTwoNormTopology ℝ X) 0) := by
    simp only [Filter.tendsto_atTop']
  rw [htop]
  simpa only [sub_zero] using
    (tendsto_quasiTwoNormTopology_iff (𝕜 := ℝ) (l := Filter.atTop)
      (u := fun n ↦ x n - y n) (x := 0))

/-- `QuasiCauchyEquiv` is an equivalence relation on sequences in `X`. -/
theorem equivalence_quasiCauchyEquiv : Equivalence (QuasiCauchyEquiv (X := X)) where
  refl x := by
    rw [quasiCauchyEquiv_iff_forall_tendsto]
    intro z
    simp
  symm {x y} hxy := by
    rw [quasiCauchyEquiv_iff_forall_tendsto] at hxy ⊢
    intro z
    simpa only [quasiTwoNorm_sub_rev] using hxy z
  trans {x y z} hxy hyz := by
    rw [quasiCauchyEquiv_iff_forall_tendsto] at hxy hyz ⊢
    intro w
    have hrhs : Filter.Tendsto
        (fun n ↦ quasiConst ℝ X * (quasiTwoNorm ℝ (x n - y n) w + quasiTwoNorm ℝ (y n - z n) w))
        Filter.atTop (𝓝 0) := by
      simpa using ((hxy w).add (hyz w)).const_mul (quasiConst ℝ X)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ quasiTwoNorm_nonneg _ _) (fun n ↦ quasiTwoNorm_sub_le (x n) (y n) (z n) w)

/-- Equivalence of sequences respects pointwise addition. -/
theorem quasiCauchyEquiv_add {a b x y : ℕ → X}
    (ha : QuasiCauchyEquiv a x) (hb : QuasiCauchyEquiv b y) :
    QuasiCauchyEquiv (fun n ↦ a n + b n) (fun n ↦ x n + y n) := by
  rw [quasiCauchyEquiv_iff_forall_tendsto] at ha hb ⊢
  intro z
  have hrhs : Filter.Tendsto
      (fun n ↦ quasiConst ℝ X * (quasiTwoNorm ℝ (a n - x n) z + quasiTwoNorm ℝ (b n - y n) z))
      Filter.atTop (𝓝 0) := by
    simpa using ((ha z).add (hb z)).const_mul (quasiConst ℝ X)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ quasiTwoNorm_nonneg _ _) (fun n ↦ ?_)
  have heq : (a n + b n) - (x n + y n) = (a n - x n) + (b n - y n) := by abel
  rw [heq]
  exact quasiTwoNorm_add_le (a n - x n) (b n - y n) z

/-- Equivalence of sequences respects scalar multiplication. -/
theorem quasiCauchyEquiv_smul (α : ℝ) {a x : ℕ → X} (ha : QuasiCauchyEquiv a x) :
    QuasiCauchyEquiv (fun n ↦ α • a n) (fun n ↦ α • x n) := by
  rw [quasiCauchyEquiv_iff_forall_tendsto] at ha ⊢
  intro z
  have hrhs : Filter.Tendsto (fun n ↦ |α| * quasiTwoNorm ℝ (a n - x n) z) Filter.atTop (𝓝 0) := by
    simpa using (ha z).const_mul |α|
  refine hrhs.congr (fun n ↦ ?_)
  rw [← smul_sub, quasiTwoNorm_smul_left, Real.norm_eq_abs]

/-- Pointwise subtraction preserves Cauchy sequences in `X`. -/
theorem isQuasiTwoCauchySeq_sub {x y : ℕ → X}
    (hx : IsQuasiTwoCauchySeq x) (hy : IsQuasiTwoCauchySeq y) :
    IsQuasiTwoCauchySeq (fun n ↦ x n - y n) := by
  rw [isQuasiTwoCauchySeq_iff_forall_pos] at hx hy ⊢
  intro z ε hε
  have hK : 0 < quasiConst ℝ X := quasiConst_pos (𝕜 := ℝ) (E := X)
  let δ : ℝ := ε / (2 * quasiConst ℝ X)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N₁, hN₁⟩ := hx z δ hδ
  obtain ⟨N₂, hN₂⟩ := hy z δ hδ
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have hx_lt := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
  have hy_lt := hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
  have hsplit : (x m - y m) - (x n - y n) = (x m - x n) + (-(y m - y n)) := by abel
  calc
    quasiTwoNorm ℝ ((x m - y m) - (x n - y n)) z
      = quasiTwoNorm ℝ ((x m - x n) + (-(y m - y n))) z := by rw [hsplit]
    _ ≤ quasiConst ℝ X * (quasiTwoNorm ℝ (x m - x n) z + quasiTwoNorm ℝ (-(y m - y n)) z) :=
        quasiTwoNorm_add_le _ _ z
    _ = quasiConst ℝ X * (quasiTwoNorm ℝ (x m - x n) z + quasiTwoNorm ℝ (y m - y n) z) := by
        rw [quasiTwoNorm_neg_left]
    _ < quasiConst ℝ X * (δ + δ) := by gcongr
    _ = ε := by
        dsimp [δ]
        rw [← two_mul]
        field_simp [hK.ne']

/-- Pointwise addition preserves Cauchy sequences in `X`. -/
theorem isQuasiTwoCauchySeq_add {x y : ℕ → X}
    (hx : IsQuasiTwoCauchySeq x) (hy : IsQuasiTwoCauchySeq y) :
    IsQuasiTwoCauchySeq (fun n ↦ x n + y n) := by
  rw [isQuasiTwoCauchySeq_iff_forall_pos] at hx hy ⊢
  intro z ε hε
  have hK : 0 < quasiConst ℝ X := quasiConst_pos (𝕜 := ℝ) (E := X)
  let δ : ℝ := ε / (2 * quasiConst ℝ X)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N₁, hN₁⟩ := hx z δ hδ
  obtain ⟨N₂, hN₂⟩ := hy z δ hδ
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have hx_lt := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
  have hy_lt := hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
  have hsplit : (x m + y m) - (x n + y n) = (x m - x n) + (y m - y n) := by abel
  calc
    quasiTwoNorm ℝ ((x m + y m) - (x n + y n)) z
      = quasiTwoNorm ℝ ((x m - x n) + (y m - y n)) z := by rw [hsplit]
    _ ≤ quasiConst ℝ X * (quasiTwoNorm ℝ (x m - x n) z + quasiTwoNorm ℝ (y m - y n) z) :=
        quasiTwoNorm_add_le _ _ z
    _ < quasiConst ℝ X * (δ + δ) := by gcongr
    _ = ε := by
        dsimp [δ]
        rw [← two_mul]
        field_simp [hK.ne']

/-- Scalar multiplication preserves Cauchy sequences in `X`. -/
theorem isQuasiTwoCauchySeq_smul (α : ℝ) {x : ℕ → X} (hx : IsQuasiTwoCauchySeq x) :
    IsQuasiTwoCauchySeq (fun n ↦ α • x n) := by
  rw [isQuasiTwoCauchySeq_iff_forall_pos] at hx ⊢
  intro z ε hε
  by_cases hα : α = 0
  · refine ⟨0, fun m _ n _ ↦ ?_⟩
    simpa [hα] using hε
  · have hpos : 0 < |α| := abs_pos.mpr hα
    obtain ⟨N, hN⟩ := hx z (ε / |α|) (div_pos hε hpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [← smul_sub, quasiTwoNorm_smul_left, Real.norm_eq_abs]
    calc
      |α| * quasiTwoNorm ℝ (x m - x n) z < |α| * (ε / |α|) := by gcongr; exact hN m hm n hn
      _ = ε := mul_div_cancel₀ ε hpos.ne'

/-- Constant sequences are Cauchy sequences in `X`. -/
theorem isQuasiTwoCauchySeq_const (x : X) : IsQuasiTwoCauchySeq (fun _ : ℕ ↦ x) := by
  rw [isQuasiTwoCauchySeq_iff_forall_pos]
  intro z ε hε
  exact ⟨0, fun _ _ _ _ ↦ by simpa using hε⟩

end UniformityAndEquivalence

end Papers.arxiv_1201_1319
