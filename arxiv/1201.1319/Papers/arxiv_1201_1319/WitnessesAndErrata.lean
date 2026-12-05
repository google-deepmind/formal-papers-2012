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

public import Papers.arxiv_1201_1319.Completion

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Source Discrepancy Disproofs and Non-Vacuity Witnesses

This module proves counterexamples for the compiled source discrepancies in Mehmet Kir and Mehmet
Acikgoz, "A study involving the completion of quasi 2-normed space" (`arXiv:1201.1319v1`), and
verifies joint satisfiability of the repaired completion hypotheses on concrete finite-dimensional
and incomplete infinite-dimensional `K = 2` quasi `2`-normed spaces.

## Main declarations

* `Papers.arxiv_1201_1319.not_forall_twoNorm_add_eq`,
  `Papers.arxiv_1201_1319.not_forall_quasiTwoNorm_add_eq`: disproofs of the equality typo in
  axiom `2N_4` (`main.tex:134`).
* `Papers.arxiv_1201_1319.exists_e3_literalCrossFormula_ne_twoNorm`: counterexample to the
  squared-component vector norm formula in Example 1 (`main.tex:156-157`).
* `Papers.arxiv_1201_1319.not_globallyUniformlyContinuous_quasiTwoNorm`,
  `Papers.arxiv_1201_1319.not_globallyUniformlyContinuous_twoNorm`: proof that global uniform
  continuity in both variables (`main.tex:175-208`) is vacuous on every quasi `2`-normed space
  and every linear `2`-normed space.
* `Papers.arxiv_1201_1319.not_forall_dir_quasiTwoNorm_lt_of_ne`: obstruction showing that
  approximating elements in a dense subspace cannot satisfy a uniform directional bound over all
  directions simultaneously (`main.tex:576`).
* `Papers.arxiv_1201_1319.isBoundedlyUniformlyContinuous_e3_twoMul`,
  `Papers.arxiv_1201_1319.isCompleteQuasiTwoNormed_e3_twoMul`: completeness and bounded uniform
  continuity of `EuclideanSpace ℝ (Fin 3)` with `K = 2`.
* `Papers.arxiv_1201_1319.isBoundedlyUniformlyContinuous_finsupp_twoMul`,
  `Papers.arxiv_1201_1319.not_isCompleteQuasiTwoNormed_finsupp_twoMul`,
  `Papers.arxiv_1201_1319.not_surjective_embedCompletion_finsupp_twoMul`,
  `Papers.arxiv_1201_1319.complete_quasiTwoCompletion_finsupp_twoMul`: joint non-vacuity of the
  repaired completion theorems on the incomplete infinite-dimensional `K = 2` quasi `2`-normed
  space `(ℕ →₀ ℝ, 2 * innerTwoNorm)`.

## Source correspondence

- `main.tex` (`arXiv:1201.1319v1`):
  - Definition 1 (`main.tex:134`): `not_forall_twoNorm_add_eq`,
    `not_forall_quasiTwoNorm_add_eq`.
  - Example 1 (`main.tex:156-157`): `exists_e3_literalCrossFormula_ne_twoNorm`.
  - Global uniform continuity (`main.tex:175-208`):
    `not_globallyUniformlyContinuous_quasiTwoNorm`, `not_globallyUniformlyContinuous_twoNorm`.
  - Theorem 11 proof step (`main.tex:576`): `not_forall_dir_quasiTwoNorm_lt_of_ne`.
  - Non-vacuity of Theorems 1--11: `isBoundedlyUniformlyContinuous_e3_twoMul`,
    `isBoundedlyUniformlyContinuous_finsupp_twoMul`,
    `not_isCompleteQuasiTwoNormed_finsupp_twoMul`,
    `not_surjective_embedCompletion_finsupp_twoMul`,
    `complete_quasiTwoCompletion_finsupp_twoMul`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1201_1319

open Filter Function Set PaperLib.NormedSpace
open scoped Topology

/-! ### Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- No linear `2`-normed space `TwoNormedSpace ℝ X` satisfies the additive equality
`twoNorm ℝ (x + y) z = twoNorm ℝ x z + twoNorm ℝ y z` for all `x, y, z : X`. -/
theorem not_forall_twoNorm_add_eq (X : Type*) [AddCommGroup X] [Module ℝ X] [TwoNormedSpace ℝ X] :
    ¬ ∀ x y z : X, twoNorm ℝ (x + y) z = twoNorm ℝ x z + twoNorm ℝ y z := by
  intro h
  obtain ⟨u, v, huv⟩ := TwoNormedSpace.exists_linearIndependent_pair (𝕜 := ℝ) (E := X)
  have hpos : 0 < twoNorm ℝ u v := twoNorm_pos_iff.mpr huv
  have heq := h u (-u) v
  rw [add_neg_cancel, twoNorm_zero_left, twoNorm_neg_left] at heq
  linarith

/-- No quasi `2`-normed space `QuasiTwoNormedSpace ℝ X` satisfies the additive equality
`quasiTwoNorm ℝ (x + y) z = quasiTwoNorm ℝ x z + quasiTwoNorm ℝ y z` for all `x, y, z : X`. -/
theorem not_forall_quasiTwoNorm_add_eq (X : Type*) [AddCommGroup X] [Module ℝ X]
    [QuasiTwoNormedSpace ℝ X] :
    ¬ ∀ x y z : X, quasiTwoNorm ℝ (x + y) z = quasiTwoNorm ℝ x z + quasiTwoNorm ℝ y z := by
  intro h
  obtain ⟨u, v, huv⟩ := QuasiTwoNormedSpace.exists_linearIndependent_pair (𝕜 := ℝ) (E := X)
  have hpos : 0 < quasiTwoNorm ℝ u v := quasiTwoNorm_pos_iff.mpr huv
  have heq := h u (-u) v
  rw [add_neg_cancel, quasiTwoNorm_zero_left, quasiTwoNorm_neg_left] at heq
  linarith

/-- The literal squared-component cross-product expression
`‖(x 1 * y 2 - x 2 * y 1)^2 e₀ + (x 2 * y 0 - x 0 * y 2)^2 e₁ + (x 0 * y 1 - x 1 * y 0)^2 e₂‖`
raised to `1 / 2` disagrees with `twoNorm ℝ x y` on `EuclideanSpace ℝ (Fin 3)`, witnessed by `e₀`
and `e₁ + e₂`. -/
theorem exists_e3_literalCrossFormula_ne_twoNorm :
    ∃ x y : EuclideanSpace ℝ (Fin 3),
      ‖(x 1 * y 2 - x 2 * y 1) ^ 2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (x 2 * y 0 - x 0 * y 2) ^ 2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (x 0 * y 1 - x 1 * y 0) ^ 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ ^
          (1 / 2 : ℝ) ≠
        twoNorm ℝ x y := by
  let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let y : EuclideanSpace ℝ (Fin 3) :=
    EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  refine ⟨x, y, ?_⟩
  have hx0 : x 0 = 1 := by simp [x]
  have hx1 : x 1 = 0 := by simp [x]
  have hx2 : x 2 = 0 := by simp [x]
  have hy0 : y 0 = 0 := by simp [y]
  have hy1 : y 1 = 1 := by simp [y]
  have hy2 : y 2 = 1 := by simp [y]
  have htwo : twoNorm ℝ x y = √2 := by
    rw [e3_crossProduct_twoNorm, hx0, hx1, hx2, hy0, hy1, hy2]
    norm_num
  let v : EuclideanSpace ℝ (Fin 3) :=
    (x 1 * y 2 - x 2 * y 1) ^ 2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (x 2 * y 0 - x 0 * y 2) ^ 2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (x 0 * y 1 - x 1 * y 0) ^ 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hv0 : v 0 = 0 := by simp [v, hx1, hx2, hy1, hy2]
  have hv1 : v 1 = 1 := by simp [v, hx0, hx2, hy0, hy2]
  have hv2 : v 2 = 1 := by simp [v, hx0, hx1, hy0, hy1]
  have hv_norm : ‖v‖ = √2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, hv0, hv1, hv2]
    norm_num
  change ‖v‖ ^ (1 / 2 : ℝ) ≠ twoNorm ℝ x y
  rw [hv_norm, htwo]
  intro heq
  have hsq : (√2 ^ (1 / 2 : ℝ)) ^ 2 = (√2) ^ 2 := congrArg (· ^ 2) heq
  have h1 : (√2 ^ (1 / 2 : ℝ)) ^ 2 = √2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg 2)]
    norm_num
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [h1, h2] at hsq
  have hsq2 : (√2) ^ 2 = (2 : ℝ) ^ 2 := congrArg (· ^ 2) hsq
  rw [h2] at hsq2
  norm_num at hsq2

/-- No `QuasiTwoNormedSpace ℝ X` satisfies global uniform continuity of `quasiTwoNorm ℝ` in
both variables simultaneously with respect to `quasiTwoNormTopology ℝ X`. -/
theorem not_globallyUniformlyContinuous_quasiTwoNorm (X : Type*) [AddCommGroup X] [Module ℝ X]
    [QuasiTwoNormedSpace ℝ X] :
    ¬ (∀ ε > 0, ∃ U ∈ @nhds X (quasiTwoNormTopology ℝ X) 0,
      ∀ a a' b b' : X, a - a' ∈ U → b - b' ∈ U →
        |quasiTwoNorm ℝ a b - quasiTwoNorm ℝ a' b'| < ε) := by
  intro h
  obtain ⟨U, hU, hspec⟩ := h 1 one_pos
  obtain ⟨F, r, hr, hFU⟩ := mem_nhds_zero_quasiTwoNormTopology_iff.mp hU
  obtain ⟨u, v, huv⟩ := QuasiTwoNormedSpace.exists_linearIndependent_pair (𝕜 := ℝ) (E := X)
  have huv_pos : 0 < quasiTwoNorm ℝ u v := quasiTwoNorm_pos_iff.mpr huv
  let M : ℝ := ∑ z ∈ F, quasiTwoNorm ℝ u z + 1
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ z ∈ F, quasiTwoNorm ℝ u z :=
      Finset.sum_nonneg fun z _ ↦ quasiTwoNorm_nonneg u z
    linarith
  let δ : ℝ := r / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  have hδu_ball : (δ • u) ∈ quasiTwoNormBall ℝ F r := by
    rw [mem_quasiTwoNormBall_iff]
    intro z hz
    rw [quasiTwoNorm_smul_left, Real.norm_eq_abs, abs_of_pos hδ_pos]
    have hle : quasiTwoNorm ℝ u z ≤ ∑ w ∈ F, quasiTwoNorm ℝ u w :=
      Finset.single_le_sum (fun w _ ↦ quasiTwoNorm_nonneg u w) hz
    have hltM : quasiTwoNorm ℝ u z < M := by dsimp [M]; linarith
    have h1 : δ * quasiTwoNorm ℝ u z ≤ δ * M :=
      mul_le_mul_of_nonneg_left hltM.le hδ_pos.le
    have h2 : δ * M = r / 2 := by
      dsimp [δ]
      field_simp [hM_pos.ne']
    linarith [half_lt_self hr]
  have hδu_U : δ • u - (0 : X) ∈ U := by
    rw [sub_zero]
    exact hFU hδu_ball
  let t : ℝ := 2 / (δ * quasiTwoNorm ℝ u v)
  have ht_pos : 0 < t := by positivity
  have hb_U : t • v - t • v ∈ U := by
    rw [sub_self]
    exact hFU (zero_mem_quasiTwoNormBall F hr)
  have hlt := hspec (δ • u) 0 (t • v) (t • v) hδu_U hb_U
  rw [quasiTwoNorm_zero_left, sub_zero, quasiTwoNorm_smul_left, quasiTwoNorm_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ_pos, abs_of_pos ht_pos] at hlt
  have heq : |δ * (t * quasiTwoNorm ℝ u v)| = 2 := by
    have hid : δ * (t * quasiTwoNorm ℝ u v) = 2 := by
      dsimp [t]
      field_simp [hδ_pos.ne', huv_pos.ne']
    rw [hid]
    norm_num
  linarith

/-- No linear `2`-normed space `TwoNormedSpace ℝ X` satisfies global uniform continuity of
`twoNorm ℝ` in both variables simultaneously in `twoNormTopology ℝ X`. -/
theorem not_globallyUniformlyContinuous_twoNorm (X : Type*) [AddCommGroup X] [Module ℝ X]
    [TwoNormedSpace ℝ X] :
    ¬ (∀ ε > 0, ∃ U ∈ @nhds X (twoNormTopology ℝ X) 0,
      ∀ a a' b b' : X, a - a' ∈ U → b - b' ∈ U →
        |twoNorm ℝ a b - twoNorm ℝ a' b'| < ε) := by
  let instQ := TwoNormedSpace.toQuasiTwoNormedSpace ℝ X
  have h := not_globallyUniformlyContinuous_quasiTwoNorm X
  rwa [quasiTwoNormTopology_toQuasiTwoNormedSpace_eq] at h

/-- Distinct elements `x ≠ y` in a `QuasiTwoNormedSpace ℝ E` cannot satisfy
`quasiTwoNorm ℝ (x - y) b < r` simultaneously for all directions `b : E`. -/
theorem not_forall_dir_quasiTwoNorm_lt_of_ne {E : Type*} [AddCommGroup E] [Module ℝ E]
    [QuasiTwoNormedSpace ℝ E] {x y : E} (hxy : x ≠ y) {r : ℝ} (hr : 0 < r) :
    ¬ ∀ b : E, quasiTwoNorm ℝ (x - y) b < r := by
  intro h
  obtain ⟨b, hb⟩ := exists_quasiTwoNorm_pos_of_ne_zero (𝕜 := ℝ) (sub_ne_zero.mpr hxy)
  have hscaled := h ((r / quasiTwoNorm ℝ (x - y) b) • b)
  rw [quasiTwoNorm_smul_right, Real.norm_eq_abs,
    abs_of_pos (div_pos hr hb), div_mul_cancel₀ _ hb.ne'] at hscaled
  exact lt_irrefl r hscaled

end ErrataCounterexamples

/-! ### Non-Vacuity Lifting for `2 * twoNorm` and Concrete Witnesses -/

section NonVacuityWitnesses

private lemma isContinuousAtZero_twoMul_of_twoNorm {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TwoNormedSpace ℝ X]
    (h0 : @IsContinuousAtZeroQuasiTwoNorm X _ _
      (TwoNormedSpace.toQuasiTwoNormedSpace ℝ X).toPseudoQuasiTwoNormedSpace) :
    @IsContinuousAtZeroQuasiTwoNorm X _ _
      (twoMulQuasiTwoNormedSpace X).toPseudoQuasiTwoNormedSpace := by
  let instT := (TwoNormedSpace.toQuasiTwoNormedSpace ℝ X).toPseudoQuasiTwoNormedSpace
  let instM := (twoMulQuasiTwoNormedSpace X).toPseudoQuasiTwoNormedSpace
  obtain ⟨F, δ, hδ, hball⟩ := (@isContinuousAtZeroQuasiTwoNorm_iff X _ _ instT).mp h0
  rw [@isContinuousAtZeroQuasiTwoNorm_iff X _ _ instM]
  refine ⟨F, δ, hδ, fun x y hx hy ↦ ?_⟩
  have hx' : x ∈ @quasiTwoNormBall ℝ X _ _ _ instT F (δ / 2) := fun z hz ↦ by
    have hxz := (@mem_quasiTwoNormBall_iff ℝ X _ _ _ instM F δ x).mp hx z hz
    rw [twoMulQuasiTwoNormedSpace_apply] at hxz
    rw [toQuasiTwoNormedSpace_quasiTwoNorm]
    linarith
  have hy' : y ∈ @quasiTwoNormBall ℝ X _ _ _ instT F (δ / 2) := fun z hz ↦ by
    have hyz := (@mem_quasiTwoNormBall_iff ℝ X _ _ _ instM F δ y).mp hy z hz
    rw [twoMulQuasiTwoNormedSpace_apply] at hyz
    rw [toQuasiTwoNormedSpace_quasiTwoNorm]
    linarith
  have hsqrt2_lt : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hscaled_lt : @quasiTwoNorm ℝ X _ _ _ instT (√2 • x) (√2 • y) < 1 := by
    refine hball (√2 • x) (√2 • y) ?_ ?_
    · intro z hz
      rw [toQuasiTwoNormedSpace_quasiTwoNorm, twoNorm_smul_left, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have hxz := hx' z hz
      rw [toQuasiTwoNormedSpace_quasiTwoNorm] at hxz
      have hnn := twoNorm_nonneg (𝕜 := ℝ) x z
      nlinarith
    · intro z hz
      rw [toQuasiTwoNormedSpace_quasiTwoNorm, twoNorm_smul_left, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have hyz := hy' z hz
      rw [toQuasiTwoNormedSpace_quasiTwoNorm] at hyz
      have hnn := twoNorm_nonneg (𝕜 := ℝ) y z
      nlinarith
  rw [toQuasiTwoNormedSpace_quasiTwoNorm, twoNorm_smul_left, twoNorm_smul_right,
    Real.norm_eq_abs, abs_of_pos (by positivity)] at hscaled_lt
  have hsq : √2 * (√2 * twoNorm ℝ x y) = 2 * twoNorm ℝ x y := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rw [twoMulQuasiTwoNormedSpace_apply]
  linarith

private lemma isUniformlyContinuousOnBounded_twoMul_of_twoNorm {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TwoNormedSpace ℝ X]
    (h0 : @IsContinuousAtZeroQuasiTwoNorm X _ _
      (TwoNormedSpace.toQuasiTwoNormedSpace ℝ X).toPseudoQuasiTwoNormedSpace) :
    @IsUniformlyContinuousOnBoundedQuasiTwoNorm X _ _
      (twoMulQuasiTwoNormedSpace X).toPseudoQuasiTwoNormedSpace := by
  let instT := (TwoNormedSpace.toQuasiTwoNormedSpace ℝ X).toPseudoQuasiTwoNormedSpace
  let instM := (twoMulQuasiTwoNormedSpace X).toPseudoQuasiTwoNormedSpace
  have hucT := isUniformlyContinuousOnBounded_of_twoNorm_continuousAtZero h0
  rw [@isUniformlyContinuousOnBoundedQuasiTwoNorm_iff X _ _ instM]
  intro A B hA hB ε hε
  rw [@isQuasiTwoBounded_iff X _ _ instM] at hA hB
  have hAT : @IsQuasiTwoBounded X _ _ instT A := by
    rw [@isQuasiTwoBounded_iff X _ _ instT]
    intro z
    obtain ⟨M, hM⟩ := hA z
    refine ⟨M / 2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hle := hM ⟨x, hx, rfl⟩
    dsimp only at hle ⊢
    rw [twoMulQuasiTwoNormedSpace_apply] at hle
    rw [toQuasiTwoNormedSpace_quasiTwoNorm]
    linarith
  have hBT : @IsQuasiTwoBounded X _ _ instT B := by
    rw [@isQuasiTwoBounded_iff X _ _ instT]
    intro z
    obtain ⟨M, hM⟩ := hB z
    refine ⟨M / 2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hle := hM ⟨y, hy, rfl⟩
    dsimp only at hle ⊢
    rw [twoMulQuasiTwoNormedSpace_apply] at hle
    rw [toQuasiTwoNormedSpace_quasiTwoNorm]
    linarith
  obtain ⟨U, hU, hspec⟩ :=
    (@isUniformlyContinuousOnBoundedQuasiTwoNorm_iff X _ _ instT).mp hucT
      A B hAT hBT (ε / 2) (half_pos hε)
  obtain ⟨F, r, hr, hFU⟩ :=
    (@mem_nhds_zero_quasiTwoNormTopology_iff ℝ X _ _ _ instT U).mp hU
  refine ⟨@quasiTwoNormBall ℝ X _ _ _ instM F (2 * r),
    (@mem_nhds_zero_quasiTwoNormTopology_iff ℝ X _ _ _ instM _).mpr
      ⟨F, 2 * r, by positivity, Set.Subset.rfl⟩, ?_⟩
  intro a ha a' ha' b hb b' hb' ha_ball hb_ball
  have haU : a - a' ∈ U := hFU fun z hz ↦ by
    have h := (@mem_quasiTwoNormBall_iff ℝ X _ _ _ instM F (2 * r) (a - a')).mp ha_ball z hz
    rw [twoMulQuasiTwoNormedSpace_apply] at h
    rw [toQuasiTwoNormedSpace_quasiTwoNorm]
    linarith
  have hbU : b - b' ∈ U := hFU fun z hz ↦ by
    have h := (@mem_quasiTwoNormBall_iff ℝ X _ _ _ instM F (2 * r) (b - b')).mp hb_ball z hz
    rw [twoMulQuasiTwoNormedSpace_apply] at h
    rw [toQuasiTwoNormedSpace_quasiTwoNorm]
    linarith
  have hlt := hspec a ha a' ha' b hb b' hb' haU hbU
  simp only [instT, instM, toQuasiTwoNormedSpace_quasiTwoNorm, twoMulQuasiTwoNormedSpace_apply]
    at hlt ⊢
  rw [← mul_sub, abs_mul, abs_of_pos two_pos]
  linarith

private lemma isContinuousAtZero_e3 :
    @IsContinuousAtZeroQuasiTwoNorm (EuclideanSpace ℝ (Fin 3)) _ _
      (TwoNormedSpace.toQuasiTwoNormedSpace ℝ
        (EuclideanSpace ℝ (Fin 3))).toPseudoQuasiTwoNormedSpace := by
  let instT := (TwoNormedSpace.toQuasiTwoNormedSpace ℝ
    (EuclideanSpace ℝ (Fin 3))).toPseudoQuasiTwoNormedSpace
  rw [@isContinuousAtZeroQuasiTwoNorm_iff (EuclideanSpace ℝ (Fin 3)) _ _ instT]
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [e₁]
  have horth : Orthonormal ℝ ![e₀, e₁] := by
    rw [orthonormal_vecCons_iff]
    refine ⟨he₀_norm, ?_, ?_⟩
    · intro i
      fin_cases i
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [e₀, e₁]
    · rw [orthonormal_subsingleton_iff]
      intro i
      fin_cases i
      exact he₁_norm
  refine ⟨{e₀, e₁}, 1 / 4, by norm_num, fun x y hx hy ↦ ?_⟩
  have hnorm_bound : ∀ w : EuclideanSpace ℝ (Fin 3),
      w ∈ @quasiTwoNormBall ℝ (EuclideanSpace ℝ (Fin 3)) _ _ _ instT {e₀, e₁} (1 / 4) →
      ‖w‖ < 1 / 2 := by
    intro w hw
    have h0 := hw e₀ (by simp)
    have h1 := hw e₁ (by simp)
    simp only [instT, toQuasiTwoNormedSpace_quasiTwoNorm, twoNorm_euclideanSpace_eq] at h0 h1
    have hle := norm_le_innerTwoNorm_add horth w
    linarith
  have hnx := hnorm_bound x hx
  have hny := hnorm_bound y hy
  rw [toQuasiTwoNormedSpace_quasiTwoNorm, twoNorm_euclideanSpace_eq]
  calc
    innerTwoNorm ℝ x y ≤ ‖x‖ * ‖y‖ := innerTwoNorm_le_norm_mul x y
    _ < (1 / 2) * (1 / 2) := mul_lt_mul'' hnx hny (norm_nonneg x) (norm_nonneg y)
    _ < 1 := by norm_num

/-- **Finite-dimensional witness**: `EuclideanSpace ℝ (Fin 3)` equipped with the `K = 2`
quasi `2`-norm `twoMulQuasiTwoNormedSpace` satisfies `IsBoundedlyUniformlyContinuous`. -/
theorem isBoundedlyUniformlyContinuous_e3_twoMul :
    @IsBoundedlyUniformlyContinuous (EuclideanSpace ℝ (Fin 3)) _ _
      (twoMulQuasiTwoNormedSpace (EuclideanSpace ℝ (Fin 3))).toPseudoQuasiTwoNormedSpace := by
  let instM := (twoMulQuasiTwoNormedSpace (EuclideanSpace ℝ (Fin 3))).toPseudoQuasiTwoNormedSpace
  rw [@isBoundedlyUniformlyContinuous_iff (EuclideanSpace ℝ (Fin 3)) _ _ instM]
  exact ⟨isContinuousAtZero_twoMul_of_twoNorm isContinuousAtZero_e3,
    isUniformlyContinuousOnBounded_twoMul_of_twoNorm isContinuousAtZero_e3⟩

/-- **Finite-dimensional completeness witness**: `EuclideanSpace ℝ (Fin 3)` with `K = 2` is
complete. -/
theorem isCompleteQuasiTwoNormed_e3_twoMul :
    @IsCompleteQuasiTwoNormed (EuclideanSpace ℝ (Fin 3)) _ _
      (twoMulQuasiTwoNormedSpace (EuclideanSpace ℝ (Fin 3))).toPseudoQuasiTwoNormedSpace := by
  let instM := (twoMulQuasiTwoNormedSpace (EuclideanSpace ℝ (Fin 3))).toPseudoQuasiTwoNormedSpace
  rw [@isCompleteQuasiTwoNormed_iff (EuclideanSpace ℝ (Fin 3)) _ _ instM]
  intro x hx
  rw [@isQuasiTwoCauchySeq_iff_forall_pos (EuclideanSpace ℝ (Fin 3)) _ _ instM] at hx
  have hx2 : IsTwoCauchySeq ℝ x := by
    rw [isTwoCauchySeq_iff_forall_pos]
    obtain ⟨u, v, huv⟩ := TwoNormedSpace.exists_linearIndependent_pair
      (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
    refine ⟨u, v, huv, fun ε hε ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := hx u (2 * ε) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hx v (2 * ε) (by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ⟨?_, ?_⟩⟩
    · have h1 := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
      rw [twoMulQuasiTwoNormedSpace_apply] at h1
      linarith
    · have h2 := hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
      rw [twoMulQuasiTwoNormedSpace_apply] at h2
      linarith
  obtain ⟨a, ha⟩ := IsTwoBanachSpace.exists_twoTendsto_of_isTwoCauchySeq hx2
  refine ⟨a, ?_⟩
  rw [@quasiTwoTendsto_iff_tendsto (EuclideanSpace ℝ (Fin 3)) _ _ instM,
    @tendsto_atTop_quasiTwoNormTopology_iff ℝ (EuclideanSpace ℝ (Fin 3)) _ _ _ instM]
  intro z ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (ha z) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnz := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (twoNorm_nonneg _ _)] at hnz
  rw [twoMulQuasiTwoNormedSpace_apply]
  linarith

private lemma orthonormal_lp_single_two (𝕜 : Type*) [RCLike 𝕜] :
    Orthonormal 𝕜 ![lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 1,
      lp.single (E := fun _ : ℕ ↦ 𝕜) 2 1 1] := by
  rw [orthonormal_vecCons_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [lp.norm_single]
  · intro i
    fin_cases i
    simp [lp.inner_single_left]
  · rw [orthonormal_subsingleton_iff]
    intro i
    fin_cases i
    simp [lp.norm_single]

private lemma isContinuousAtZero_finsupp :
    @IsContinuousAtZeroQuasiTwoNorm (ℕ →₀ ℝ) _ _
      (TwoNormedSpace.toQuasiTwoNormedSpace ℝ (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace := by
  let instT := (TwoNormedSpace.toQuasiTwoNormedSpace ℝ (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace
  rw [@isContinuousAtZeroQuasiTwoNorm_iff (ℕ →₀ ℝ) _ _ instT]
  let e₀ : ℕ →₀ ℝ := Finsupp.single 0 (1 : ℝ)
  let e₁ : ℕ →₀ ℝ := Finsupp.single 1 (1 : ℝ)
  refine ⟨{e₀, e₁}, 1 / 4, by norm_num, fun x y hx hy ↦ ?_⟩
  have hnorm_bound : ∀ w : ℕ →₀ ℝ,
      w ∈ @quasiTwoNormBall ℝ (ℕ →₀ ℝ) _ _ _ instT {e₀, e₁} (1 / 4) →
      ‖finsuppToLpTwo ℝ w‖ < 1 / 2 := by
    intro w hw
    have h0 := hw e₀ (by simp)
    have h1 := hw e₁ (by simp)
    simp only [instT, toQuasiTwoNormedSpace_quasiTwoNorm, twoNorm_finsupp_eq, twoNorm_lp_two_eq,
      e₀, e₁, finsuppToLpTwo_single] at h0 h1
    have hle := norm_le_innerTwoNorm_add (orthonormal_lp_single_two ℝ) (finsuppToLpTwo ℝ w)
    linarith
  have hnx := hnorm_bound x hx
  have hny := hnorm_bound y hy
  rw [toQuasiTwoNormedSpace_quasiTwoNorm, twoNorm_finsupp_eq, twoNorm_lp_two_eq]
  calc
    innerTwoNorm ℝ (finsuppToLpTwo ℝ x) (finsuppToLpTwo ℝ y)
      ≤ ‖finsuppToLpTwo ℝ x‖ * ‖finsuppToLpTwo ℝ y‖ := innerTwoNorm_le_norm_mul _ _
    _ < (1 / 2) * (1 / 2) := mul_lt_mul'' hnx hny (norm_nonneg _) (norm_nonneg _)
    _ < 1 := by norm_num

/-- **Infinite-dimensional `K = 2` regularity witness**: `(ℕ →₀ ℝ)` equipped with
`twoMulQuasiTwoNormedSpace` (`quasiConst = 2 > 1`) satisfies `IsBoundedlyUniformlyContinuous`. -/
theorem isBoundedlyUniformlyContinuous_finsupp_twoMul :
    @IsBoundedlyUniformlyContinuous (ℕ →₀ ℝ) _ _
      (twoMulQuasiTwoNormedSpace (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace := by
  let instM := (twoMulQuasiTwoNormedSpace (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace
  rw [@isBoundedlyUniformlyContinuous_iff (ℕ →₀ ℝ) _ _ instM]
  exact ⟨isContinuousAtZero_twoMul_of_twoNorm isContinuousAtZero_finsupp,
    isUniformlyContinuousOnBounded_twoMul_of_twoNorm isContinuousAtZero_finsupp⟩

private noncomputable def finsuppGeomPartialSum (n : ℕ) : ℕ →₀ ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((2 : ℝ)⁻¹) ^ k • Finsupp.single k (1 : ℝ)

private lemma isQuasiTwoCauchySeq_finsuppGeomPartialSum_twoMul :
    @IsQuasiTwoCauchySeq (ℕ →₀ ℝ) _ _
      (twoMulQuasiTwoNormedSpace (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace finsuppGeomPartialSum := by
  let instM := (twoMulQuasiTwoNormedSpace (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace
  let termLp : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦
    ((2 : ℝ)⁻¹) ^ k • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1
  have hmap : ∀ n : ℕ,
      finsuppToLpTwo ℝ (finsuppGeomPartialSum n) = ∑ k ∈ Finset.range (n + 1), termLp k := by
    intro n
    simp only [finsuppGeomPartialSum, termLp, map_sum, map_smul, finsuppToLpTwo_single]
  have hsummable : Summable (fun k : ℕ ↦ ‖termLp k‖) := by
    have hcongr : (fun k : ℕ ↦ ‖termLp k‖) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
      ext k
      rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (by positivity),
        lp.norm_single zero_lt_two, norm_one, mul_one, one_div]
    rw [hcongr]
    exact summable_geometric_two
  have hcauchy_lp : CauchySeq (fun n : ℕ ↦ finsuppToLpTwo ℝ (finsuppGeomPartialSum n)) := by
    have hsum_term : Summable termLp := .of_norm hsummable
    have htend : Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), termLp k)
        Filter.atTop (𝓝 (∑' k, termLp k)) :=
      (hsum_term.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [hmap] using htend.cauchySeq
  have hnorm_lim : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖finsuppToLpTwo ℝ (finsuppGeomPartialSum m) -
        finsuppToLpTwo ℝ (finsuppGeomPartialSum n)‖ < ε := by
    rw [Metric.cauchySeq_iff] at hcauchy_lp
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_lp ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [← dist_eq_norm]
    exact hN m hm n hn
  rw [@isQuasiTwoCauchySeq_iff_cauchySeq (ℕ →₀ ℝ) _ _ instM,
    @cauchySeq_quasiTwoNormTopology_iff ℝ (ℕ →₀ ℝ) _ _ _ instM]
  intro z ε hε
  obtain ⟨N, hN⟩ := hnorm_lim (ε / (2 * (‖finsuppToLpTwo ℝ z‖ + 1))) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hnorm := hN m hm n hn
  rw [twoMulQuasiTwoNormedSpace_apply, twoNorm_finsupp_eq, map_sub, twoNorm_lp_two_eq]
  have hle := innerTwoNorm_le_norm_mul (𝕜 := ℝ)
    (finsuppToLpTwo ℝ (finsuppGeomPartialSum m) - finsuppToLpTwo ℝ (finsuppGeomPartialSum n))
    (finsuppToLpTwo ℝ z)
  have hlt1 : ‖finsuppToLpTwo ℝ (finsuppGeomPartialSum m) -
      finsuppToLpTwo ℝ (finsuppGeomPartialSum n)‖ * ‖finsuppToLpTwo ℝ z‖ ≤
      ‖finsuppToLpTwo ℝ (finsuppGeomPartialSum m) -
        finsuppToLpTwo ℝ (finsuppGeomPartialSum n)‖ * (‖finsuppToLpTwo ℝ z‖ + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  have hpos : 0 < ‖finsuppToLpTwo ℝ z‖ + 1 := by positivity
  have hlt2 : 2 * (‖finsuppToLpTwo ℝ (finsuppGeomPartialSum m) -
      finsuppToLpTwo ℝ (finsuppGeomPartialSum n)‖ * (‖finsuppToLpTwo ℝ z‖ + 1)) <
      2 * ((ε / (2 * (‖finsuppToLpTwo ℝ z‖ + 1))) * (‖finsuppToLpTwo ℝ z‖ + 1)) := by
    gcongr
  have heq : 2 * ((ε / (2 * (‖finsuppToLpTwo ℝ z‖ + 1))) * (‖finsuppToLpTwo ℝ z‖ + 1)) = ε := by
    field_simp [hpos.ne']
  linarith

private lemma not_quasiTwoTendsto_finsuppGeomPartialSum_twoMul (x : ℕ →₀ ℝ) :
    ¬ @QuasiTwoTendsto (ℕ →₀ ℝ) _ _
      (twoMulQuasiTwoNormedSpace (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace
      finsuppGeomPartialSum x := by
  let instM := (twoMulQuasiTwoNormedSpace (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace
  intro hx
  rw [@quasiTwoTendsto_iff_tendsto (ℕ →₀ ℝ) _ _ instM,
    @tendsto_quasiTwoNormTopology_iff ℝ (ℕ →₀ ℝ) _ _ _ instM] at hx
  have hx_sum : Filter.Tendsto
      (fun n : ℕ ↦
        twoNorm ℝ (finsuppGeomPartialSum n - x) (Finsupp.single 0 1) +
          twoNorm ℝ (finsuppGeomPartialSum n - x) (Finsupp.single 1 1))
      Filter.atTop (𝓝 0) := by
    have h0 := (hx (Finsupp.single 0 1)).const_mul (1 / 2 : ℝ)
    have h1 := (hx (Finsupp.single 1 1)).const_mul (1 / 2 : ℝ)
    have h0' : Filter.Tendsto
        (fun n ↦ twoNorm ℝ (finsuppGeomPartialSum n - x) (Finsupp.single 0 1))
        Filter.atTop (𝓝 0) := by
      rw [mul_zero] at h0
      refine h0.congr fun n ↦ ?_
      rw [twoMulQuasiTwoNormedSpace_apply]
      ring
    have h1' : Filter.Tendsto
        (fun n ↦ twoNorm ℝ (finsuppGeomPartialSum n - x) (Finsupp.single 1 1))
        Filter.atTop (𝓝 0) := by
      rw [mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      rw [twoMulQuasiTwoNormedSpace_apply]
      ring
    simpa using h0'.add h1'
  have hnorm_to_zero : Filter.Tendsto
      (fun n : ℕ ↦ ‖finsuppToLpTwo ℝ (finsuppGeomPartialSum n - x)‖) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hx_sum
    have hb := norm_le_innerTwoNorm_add (orthonormal_lp_single_two ℝ)
      (finsuppToLpTwo ℝ (finsuppGeomPartialSum n - x))
    rw [twoNorm_finsupp_eq, twoNorm_finsupp_eq, twoNorm_lp_two_eq, twoNorm_lp_two_eq,
      finsuppToLpTwo_single, finsuppToLpTwo_single]
    exact hb
  let k : ℕ := x.support.sup id + 1
  have hxk : x k = 0 := by
    rw [← Finsupp.notMem_support_iff]
    intro hmem
    have hle : k ≤ x.support.sup id := Finset.le_sup (f := id) hmem
    omega
  have hcoord_to_zero : Filter.Tendsto
      (fun n : ℕ ↦ ‖(finsuppGeomPartialSum n - x) k‖) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm_to_zero
    have hle := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
      (finsuppToLpTwo ℝ (finsuppGeomPartialSum n - x)) k
    simpa using hle
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ‖(finsuppGeomPartialSum n - x) k‖ = ((2 : ℝ)⁻¹) ^ k := by
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    have huk : finsuppGeomPartialSum n k = ((2 : ℝ)⁻¹) ^ k := by
      change Finsupp.lapply (R := ℝ) k (finsuppGeomPartialSum n) = _
      simp only [finsuppGeomPartialSum, map_sum, Finsupp.lapply_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
      simp [Finset.sum_ite_eq', show k < n + 1 by omega]
    rw [Finsupp.coe_sub, Pi.sub_apply, huk, hxk, sub_zero, norm_pow, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hconst_lim : Filter.Tendsto (fun _ : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) Filter.atTop (𝓝 0) :=
    hcoord_to_zero.congr' hev
  have hzero : ((2 : ℝ)⁻¹) ^ k = 0 := tendsto_nhds_unique tendsto_const_nhds hconst_lim
  have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ k := by positivity
  linarith

/-- **Incompleteness of the `K = 2` witness**: `(ℕ →₀ ℝ, twoMulQuasiTwoNormedSpace)` is a
quasi `2`-normed space (`quasiConst = 2`) that is not complete. -/
theorem not_isCompleteQuasiTwoNormed_finsupp_twoMul :
    ¬ @IsCompleteQuasiTwoNormed (ℕ →₀ ℝ) _ _
      (twoMulQuasiTwoNormedSpace (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace := by
  let instM := (twoMulQuasiTwoNormedSpace (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace
  rw [@isCompleteQuasiTwoNormed_iff (ℕ →₀ ℝ) _ _ instM]
  push Not
  exact ⟨finsuppGeomPartialSum, isQuasiTwoCauchySeq_finsuppGeomPartialSum_twoMul,
    not_quasiTwoTendsto_finsuppGeomPartialSum_twoMul⟩

/-- **Strict enlargement of the completion**: For the incomplete `K = 2` space
`(ℕ →₀ ℝ, twoMulQuasiTwoNormedSpace)`, the canonical embedding `embedCompletion` is not
surjective onto `QuasiTwoCompletion (ℕ →₀ ℝ)`. -/
theorem not_surjective_embedCompletion_finsupp_twoMul :
    ¬ Function.Surjective (@embedCompletion (ℕ →₀ ℝ) _ _
      (twoMulQuasiTwoNormedSpace (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace) := by
  let instM := (twoMulQuasiTwoNormedSpace (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace
  let _ : PseudoQuasiTwoNormedSpace ℝ (ℕ →₀ ℝ) := instM
  intro hsurj
  let uSeq : QuasiCauchySeq (ℕ →₀ ℝ) :=
    ⟨finsuppGeomPartialSum, isQuasiTwoCauchySeq_finsuppGeomPartialSum_twoMul⟩
  obtain ⟨x, hx⟩ := hsurj (QuasiTwoCompletion.mk uSeq)
  rw [embedCompletion_eq_mk] at hx
  have heq : QuasiCauchyEquiv (fun _ : ℕ ↦ x) finsuppGeomPartialSum :=
    QuasiTwoCompletion.mk_eq_iff.mp hx
  rw [quasiCauchyEquiv_iff_forall_tendsto] at heq
  have htend : QuasiTwoTendsto finsuppGeomPartialSum x := by
    rw [quasiTwoTendsto_iff_tendsto, tendsto_quasiTwoNormTopology_iff]
    intro z
    refine (heq z).congr fun n ↦ ?_
    exact quasiTwoNorm_sub_rev x (finsuppGeomPartialSum n) z
  exact not_quasiTwoTendsto_finsuppGeomPartialSum_twoMul x htend

/-- Completeness of `QuasiTwoCompletion (ℕ →₀ ℝ)` with respect to the induced pseudo quasi
`2`-norm derived from `(ℕ →₀ ℝ, twoMulQuasiTwoNormedSpace)`. -/
theorem complete_quasiTwoCompletion_finsupp_twoMul :
    let instM := (twoMulQuasiTwoNormedSpace (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace
    let hbuc := (@isBoundedlyUniformlyContinuous_iff (ℕ →₀ ℝ) _ _ instM).mp
      isBoundedlyUniformlyContinuous_finsupp_twoMul
    @IsCompleteQuasiTwoNormed
      (@QuasiTwoCompletion (ℕ →₀ ℝ) _ _ instM) _ _
      (@quasiTwoCompletionPseudoQuasi (ℕ →₀ ℝ) _ _ instM hbuc.2) :=
  let instM := (twoMulQuasiTwoNormedSpace (ℕ →₀ ℝ)).toPseudoQuasiTwoNormedSpace
  let hbuc := (@isBoundedlyUniformlyContinuous_iff (ℕ →₀ ℝ) _ _ instM).mp
    isBoundedlyUniformlyContinuous_finsupp_twoMul
  @complete_quasiTwoCompletion (ℕ →₀ ℝ) _ _ instM hbuc.1 hbuc.2

end NonVacuityWitnesses

end Papers.arxiv_1201_1319
