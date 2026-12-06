module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gray, Andrew Vogt, "The Mean:
   Axiomatics, Generalizations, Applications", arXiv:1210.3908 (v2),
   https://arxiv.org/abs/1210.3908. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1210_3908.TruncatedMeanExamples

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Pentachotomy Boundary Examples 4–5 and Reflection Symmetry

Formalization of Examples 4 and 5 and the reflection symmetry $X \mapsto -X$ in Section 3
(`main.tex`, lines 790–852) of John E. Gray and Andrew Vogt,
*The Mean: Axiomatics, Generalizations, Applications* (`arXiv:1210.3908v2`), realizing Cases (iv)
and (v) of Theorem 3.3 (informally referred to as Theorem 3.1 in the paper's prose) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `exampleFourUnnormMeasure`, `exampleFourUnnormMeasure_univ`,
  `not_isProbabilityMeasure_exampleFourUnnormMeasure`: the unnormalized series from lines 792–795
  of total mass $1/2$.
- `exampleFourRepairedMeasure`, `isProbabilityMeasure_exampleFourRepairedMeasure`,
  `hasExtSymTruncMean_exampleFourRepairedMeasure_top`,
  `not_hasExtSymTruncMean_exampleFourRepairedMeasure_of_lt_zero`,
  `symTruncMeanRightPosInfty_exampleFourRepairedMeasure`: normalized probability measure repair
  realizing Theorem 3.3(iv) with threshold $c_0 = 0$ and $L(0) = \infty$. (See
  `README.md ## Formalization Notes` for details of the Example 4 normalization.)
- `exampleFiveNormConst`, `exampleFiveNormConst_pos`, `one_third_lt_exampleFiveNormConst`,
  `exampleFiveMeasure`, `isProbabilityMeasure_exampleFiveMeasure`,
  `hasExtSymTruncMean_exampleFiveMeasure_top`, `not_hasExtSymTruncMean_exampleFiveMeasure_zero`,
  `not_hasExtSymTruncMean_exampleFiveMeasure_of_lt_zero`,
  `symTruncMeanRightPosInfty_exampleFiveMeasure`: normalized atomic probability measure supported
  on $\{3^n + 1/n, -3^n : n \ge 1\}$ realizing Theorem 3.3(iv) with threshold $c_0 = 0$ and
  $L(0)$ not existing.
- `symTruncIntegral_map_neg`, `hasExtSymTruncMean_map_neg_top_iff`,
  `hasExtSymTruncMean_map_neg_bot_iff`, `hasExtSymTruncMean_exampleThreeMeasure_map_neg_bot`,
  `symTruncMeanAllConst_exampleThreeMeasure_map_neg`, `symTruncMeanLeftNegInfty_map_neg`,
  `symTruncMeanLeftNegInfty_exampleFourRepairedMeasure_map_neg`,
  `symTruncMeanLeftNegInfty_exampleFiveMeasure_map_neg`: reflection $X \mapsto -X$ carrying
  Example 3 to $L(c) \equiv -\infty$ and Theorem 3.3(iv) examples to Theorem 3.3(v) examples.

## Source correspondence

From `main.tex` (`arXiv:1210.3908v2`, Section 3, lines 790–852):

- Example 4 (lines 790–821): `exampleFourUnnormMeasure`, `exampleFourUnnormMeasure_univ`,
  `not_isProbabilityMeasure_exampleFourUnnormMeasure`, `exampleFourRepairedMeasure`,
  `isProbabilityMeasure_exampleFourRepairedMeasure`,
  `hasExtSymTruncMean_exampleFourRepairedMeasure_top`,
  `not_hasExtSymTruncMean_exampleFourRepairedMeasure_of_lt_zero`,
  `symTruncMeanRightPosInfty_exampleFourRepairedMeasure`.
- Example 5 (lines 823–849): `exampleFiveNormConst`, `exampleFiveNormConst_pos`,
  `one_third_lt_exampleFiveNormConst`, `exampleFiveMeasure`,
  `isProbabilityMeasure_exampleFiveMeasure`, `hasExtSymTruncMean_exampleFiveMeasure_top`,
  `not_hasExtSymTruncMean_exampleFiveMeasure_zero`,
  `not_hasExtSymTruncMean_exampleFiveMeasure_of_lt_zero`,
  `symTruncMeanRightPosInfty_exampleFiveMeasure`.
- Reflection to Theorem 3.3(v) (lines 851–852): `symTruncIntegral_map_neg`,
  `hasExtSymTruncMean_map_neg_top_iff`, `hasExtSymTruncMean_map_neg_bot_iff`,
  `hasExtSymTruncMean_exampleThreeMeasure_map_neg_bot`,
  `symTruncMeanAllConst_exampleThreeMeasure_map_neg`, `symTruncMeanLeftNegInfty_map_neg`,
  `symTruncMeanLeftNegInfty_exampleFourRepairedMeasure_map_neg`,
  `symTruncMeanLeftNegInfty_exampleFiveMeasure_map_neg`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1210_3908

section ExampleFour

/-- Unnormalized measure displayed in Example 4:
`∑_{n=0}^∞ ((2^n / 3^{n+2}) δ_{3^{n+1}} + (2^{n-1} / 3^{n+2}) δ_{-3^{n+1}})`. -/
noncomputable def exampleFourUnnormMeasure : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    ENNReal.ofReal ((2 : ℝ) ^ n / (3 : ℝ) ^ (n + 2)) • Measure.dirac ((3 : ℝ) ^ (n + 1)) +
    ENNReal.ofReal ((2 : ℝ) ^ ((n : ℤ) - 1) / (3 : ℝ) ^ (n + 2)) •
      Measure.dirac (-((3 : ℝ) ^ (n + 1)))

/-- Unfolding lemma for `exampleFourUnnormMeasure`. -/
theorem exampleFourUnnormMeasure_def :
    exampleFourUnnormMeasure =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ n / (3 : ℝ) ^ (n + 2)) • Measure.dirac ((3 : ℝ) ^ (n + 1)) +
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℤ) - 1) / (3 : ℝ) ^ (n + 2)) •
          Measure.dirac (-((3 : ℝ) ^ (n + 1))) := by rfl

/-- **Unnormalized series total mass witness**: the unnormalized series
`exampleFourUnnormMeasure` has total mass `1 / 2` rather than `1`. -/
theorem exampleFourUnnormMeasure_univ :
    exampleFourUnnormMeasure univ = ENNReal.ofReal (1 / 2) := by
  rw [exampleFourUnnormMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ n : ℕ,
      (ENNReal.ofReal ((2 : ℝ) ^ n / (3 : ℝ) ^ (n + 2)) • Measure.dirac ((3 : ℝ) ^ (n + 1)) +
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℤ) - 1) / (3 : ℝ) ^ (n + 2)) •
          Measure.dirac (-((3 : ℝ) ^ (n + 1)))) univ =
      ENNReal.ofReal ((1 / 6 : ℝ) * (2 / 3 : ℝ) ^ n) := by
    intro n
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      mem_univ, indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hpow : (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ n / 2 := by
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
    rw [hpow, pow_add, div_pow]
    ring
  simp_rw [hterm]
  have hgeom : Summable fun n : ℕ ↦ (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 6 : ℝ)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  congr 1
  norm_num

/-- **Non-probability witness**: `exampleFourUnnormMeasure` is not a probability measure. -/
theorem not_isProbabilityMeasure_exampleFourUnnormMeasure :
    ¬ IsProbabilityMeasure exampleFourUnnormMeasure := by
  intro hprob
  have h1 : exampleFourUnnormMeasure univ = 1 := hprob.measure_univ
  rw [exampleFourUnnormMeasure_univ, ← ENNReal.ofReal_one] at h1
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) zero_le_one).mp h1
  norm_num at h2

/-- Repaired probability measure of Example 4 (multiplying the weights of
`exampleFourUnnormMeasure` by `2`):
`P = ∑_{n=0}^∞ ((2^{n+1} / 3^{n+2}) δ_{3^{n+1}} + (2^n / 3^{n+2}) δ_{-3^{n+1}})`. -/
noncomputable def exampleFourRepairedMeasure : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    ((2 : ℝ≥0) ^ (n + 1) / (3 : ℝ≥0) ^ (n + 2) : ℝ≥0∞) •
      Measure.dirac ((3 : ℝ) ^ (n + 1)) +
    ((2 : ℝ≥0) ^ n / (3 : ℝ≥0) ^ (n + 2) : ℝ≥0∞) •
      Measure.dirac (-((3 : ℝ) ^ (n + 1)))

/-- Unfolding lemma for `exampleFourRepairedMeasure`. -/
theorem exampleFourRepairedMeasure_def :
    exampleFourRepairedMeasure =
      Measure.sum fun n : ℕ ↦
        ((2 : ℝ≥0) ^ (n + 1) / (3 : ℝ≥0) ^ (n + 2) : ℝ≥0∞) •
          Measure.dirac ((3 : ℝ) ^ (n + 1)) +
        ((2 : ℝ≥0) ^ n / (3 : ℝ≥0) ^ (n + 2) : ℝ≥0∞) •
          Measure.dirac (-((3 : ℝ) ^ (n + 1))) := by rfl

private lemma exampleFourRepairedMeasure_eq_twoSidedDirac :
    exampleFourRepairedMeasure =
      twoSidedDirac (fun n ↦ (2 : ℝ≥0) ^ (n + 1) / (3 : ℝ≥0) ^ (n + 2))
        (fun n ↦ (2 : ℝ≥0) ^ n / (3 : ℝ≥0) ^ (n + 2))
        (fun n ↦ (3 : ℝ) ^ (n + 1)) (fun n ↦ -((3 : ℝ) ^ (n + 1))) := by
  simp [exampleFourRepairedMeasure, twoSidedDirac_def]

/-- `exampleFourRepairedMeasure` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_exampleFourRepairedMeasure :
    IsProbabilityMeasure exampleFourRepairedMeasure := by
  rw [exampleFourRepairedMeasure_eq_twoSidedDirac]
  let a : ℕ → ℝ≥0 := fun n ↦ (2 : ℝ≥0) ^ (n + 1) / (3 : ℝ≥0) ^ (n + 2)
  let b : ℕ → ℝ≥0 := fun n ↦ (2 : ℝ≥0) ^ n / (3 : ℝ≥0) ^ (n + 2)
  have hterm : ∀ n : ℕ, (a n : ℝ) + (b n : ℝ) = (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ n := by
    intro n
    have ha : (a n : ℝ) = (2 : ℝ) ^ (n + 1) / (3 : ℝ) ^ (n + 2) := by simp [a]
    have hb : (b n : ℝ) = (2 : ℝ) ^ n / (3 : ℝ) ^ (n + 2) := by simp [b]
    rw [ha, hb, pow_succ, pow_add, div_pow]
    ring
  have hgeom : Summable fun n : ℕ ↦ (2 / 3 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable fun n : ℕ ↦ (a n : ℝ) + (b n : ℝ) := by
    simp_rw [hterm]
    exact hgeom.mul_left (1 / 3 : ℝ)
  have hone : (∑' n : ℕ, ((a n : ℝ) + (b n : ℝ))) = 1 := by
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact isProbabilityMeasure_twoSidedDirac a b
    (fun n ↦ (3 : ℝ) ^ (n + 1)) (fun n ↦ -((3 : ℝ) ^ (n + 1))) hsum hone

private lemma sum_range_two_pow (k : ℕ) :
    ∑ n ∈ Finset.range k, (2 : ℝ) ^ n = (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma symTruncIntegral_exampleFourRepairedMeasure_eq {c M : ℝ} (hMc : max (-c) c ≤ M)
    {k₁ k₂ : ℕ}
    (hk₁ : (∀ n < k₁, (3 : ℝ) ^ (n + 1) ≤ c + M) ∧ (∀ n ≥ k₁, c + M < (3 : ℝ) ^ (n + 1)))
    (hk₂ : (∀ n < k₂, c - M ≤ -((3 : ℝ) ^ (n + 1))) ∧ (∀ n ≥ k₂, -((3 : ℝ) ^ (n + 1)) < c - M)) :
    symTruncIntegral exampleFourRepairedMeasure c M =
      (2 / 3 : ℝ) * ((2 : ℝ) ^ k₁ - 1) - (1 / 3 : ℝ) * ((2 : ℝ) ^ k₂ - 1) := by
  rw [exampleFourRepairedMeasure_eq_twoSidedDirac]
  let a : ℕ → ℝ≥0 := fun n ↦ (2 : ℝ≥0) ^ (n + 1) / (3 : ℝ≥0) ^ (n + 2)
  let b : ℕ → ℝ≥0 := fun n ↦ (2 : ℝ≥0) ^ n / (3 : ℝ≥0) ^ (n + 2)
  have h := symTruncIntegral_twoSidedDirac_eq_sum (a := a) (b := b)
    (x := fun n ↦ (3 : ℝ) ^ (n + 1)) (y := fun n ↦ -((3 : ℝ) ^ (n + 1)))
    hMc (fun _ ↦ by positivity) (fun _ ↦ neg_lt_zero.mpr (by positivity)) hk₁ hk₂
  have ha_mul : ∀ n : ℕ, (a n : ℝ) * (3 : ℝ) ^ (n + 1) = (2 / 3 : ℝ) * (2 : ℝ) ^ n := by
    intro n
    have ha : (a n : ℝ) = (2 : ℝ) ^ (n + 1) / (3 : ℝ) ^ (n + 2) := by simp [a]
    rw [ha, pow_succ (2 : ℝ), pow_succ (3 : ℝ)]
    have hpos : ((3 : ℝ) ^ (n + 1)) ≠ 0 := by positivity
    field_simp [hpos]
  have hb_mul : ∀ n : ℕ, (b n : ℝ) * (-((3 : ℝ) ^ (n + 1))) = -((1 / 3 : ℝ) * (2 : ℝ) ^ n) := by
    intro n
    have hb : (b n : ℝ) = (2 : ℝ) ^ n / (3 : ℝ) ^ (n + 2) := by simp [b]
    rw [hb, pow_succ (3 : ℝ)]
    have hpos : ((3 : ℝ) ^ (n + 1)) ≠ 0 := by positivity
    field_simp [hpos]
  rw [h]
  simp_rw [ha_mul, hb_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, sum_range_two_pow]
  ring

/-- For every `c ≥ 0`, `exampleFourRepairedMeasure` has extended-real symmetric truncated mean
`L(c) = ∞`. -/
theorem hasExtSymTruncMean_exampleFourRepairedMeasure_top {c : ℝ} (hc : 0 ≤ c) :
    HasExtSymTruncMean exampleFourRepairedMeasure c ⊤ := by
  have hmono3 : StrictMono fun n : ℕ ↦ (3 : ℝ) ^ (n + 1) := fun _ _ h ↦
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have htop3 : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ (n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hsym_top : Tendsto (symTruncIntegral exampleFourRepairedMeasure c) atTop atTop := by
    refine tendsto_of_eventually_ge_two_pow (by norm_num : (0 : ℝ) < 1 / 3) fun N ↦ ?_
    filter_upwards [eventually_ge_atTop (c + (3 : ℝ) ^ (N + 1) + 1)] with M hM
    have h3N_pos : (0 : ℝ) < (3 : ℝ) ^ (N + 1) := by positivity
    have hMc : max (-c) c ≤ M := max_le (by linarith) (by linarith)
    obtain ⟨k₁, hk₁_le, hk₁_gt⟩ := strictMono_threshold_bounds hmono3 htop3 (c + M)
    obtain ⟨k₂, hk₂_le, hk₂_gt⟩ := strictMono_threshold_bounds hmono3 htop3 (M - c)
    have hk₂_spec : (∀ n < k₂, c - M ≤ -((3 : ℝ) ^ (n + 1))) ∧
        (∀ n ≥ k₂, -((3 : ℝ) ^ (n + 1)) < c - M) :=
      ⟨fun n hn ↦ by have := hk₂_le n hn; linarith, fun n hn ↦ by have := hk₂_gt n hn; linarith⟩
    have hk₂_le_k₁ : k₂ ≤ k₁ := by
      by_contra hlt
      have h1 : c + M < (3 : ℝ) ^ (k₁ + 1) := hk₁_gt k₁ (le_rfl)
      have h2 : (3 : ℝ) ^ (k₁ + 1) ≤ M - c := hk₂_le k₁ (by omega)
      linarith
    have hN_le_k₂ : N ≤ k₂ := by
      by_contra hlt
      have h1 : M - c < (3 : ℝ) ^ (N + 1) := hk₂_gt N (by omega)
      linarith
    have hpow2_1 : (2 : ℝ) ^ k₂ ≤ (2 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) hk₂_le_k₁
    have hpow2_N : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hN_le_k₂
    rw [symTruncIntegral_exampleFourRepairedMeasure_eq hMc ⟨hk₁_le, hk₁_gt⟩ hk₂_spec]
    linarith
  rw [hasExtSymTruncMean_iff]
  exact tendsto_coe_ereal_atTop hsym_top

/-- For every `c < 0`, `L(c)` fails to exist for `exampleFourRepairedMeasure`. -/
theorem not_hasExtSymTruncMean_exampleFourRepairedMeasure_of_lt_zero {c : ℝ} (hc : c < 0) :
    ¬ ∃ L : EReal, HasExtSymTruncMean exampleFourRepairedMeasure c L := by
  let d : ℝ := -c
  have hd : 0 < d := neg_pos.mpr hc
  obtain ⟨K, hK⟩ := exists_nat_pow_gt 3 (by norm_num) (2 * d + 1)
  let M₁ : ℕ → ℝ := fun k ↦ (3 : ℝ) ^ (k + 1)
  let M₂ : ℕ → ℝ := fun k ↦ 2 * (3 : ℝ) ^ (k + 1)
  have hM₁ : Tendsto M₁ atTop atTop :=
    tendsto_atTop_mono (fun k ↦ pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hM₂ : Tendsto M₂ atTop atTop := hM₁.const_mul_atTop (by norm_num)
  have hA : ∀ᶠ k : ℕ in atTop,
      symTruncIntegral exampleFourRepairedMeasure c (M₁ k) ≤ -(1 / 3) := by
    filter_upwards [eventually_ge_atTop (K + 1)] with k hk
    have hpow_big : 2 * d + 1 < (3 : ℝ) ^ k :=
      lt_of_lt_of_le hK (pow_le_pow_right₀ (by norm_num) (by omega))
    have h3le : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
    have h3k : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := pow_succ' 3 k
    have hMc : max (-c) c ≤ M₁ k := max_le (by dsimp [M₁, d] at *; linarith)
      (by dsimp [M₁, d] at *; linarith)
    have h1 : (3 : ℝ) ^ k ≤ c + M₁ k := by dsimp [M₁, d] at *; linarith
    have h2 : c + M₁ k < (3 : ℝ) ^ (k + 1) := by dsimp [M₁, d] at *; linarith
    have h3 : c - M₁ k ≤ -((3 : ℝ) ^ (k + 1)) := by dsimp [M₁, d] at *; linarith
    have h4 : -(3 * (3 : ℝ) ^ (k + 1)) < c - M₁ k := by dsimp [M₁, d] at *; linarith
    rw [symTruncIntegral_exampleFourRepairedMeasure_eq (k₁ := k) (k₂ := k + 1) hMc
      (pow_threshold (by norm_num) h1 h2) (neg_pow_succ_threshold (by norm_num) h3 h4)]
    have hpow2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' 2 k
    linarith
  have hB : ∀ᶠ k : ℕ in atTop,
      (1 / 3 : ℝ) ≤ symTruncIntegral exampleFourRepairedMeasure c (M₂ k) := by
    filter_upwards [eventually_ge_atTop (K + 1)] with k hk
    have hpow_big : 2 * d + 1 < (3 : ℝ) ^ k :=
      lt_of_lt_of_le hK (pow_le_pow_right₀ (by norm_num) (by omega))
    have h3le : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
    have h3k : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := pow_succ' 3 k
    have hMc : max (-c) c ≤ M₂ k := max_le (by dsimp [M₂, d] at *; linarith)
      (by dsimp [M₂, d] at *; linarith)
    have h1 : (3 : ℝ) ^ (k + 1) ≤ c + M₂ k := by dsimp [M₂, d] at *; linarith
    have h2 : c + M₂ k < 3 * (3 : ℝ) ^ (k + 1) := by dsimp [M₂, d] at *; linarith
    have h3 : c - M₂ k ≤ -((3 : ℝ) ^ (k + 1)) := by dsimp [M₂, d] at *; linarith
    have h4 : -(3 * (3 : ℝ) ^ (k + 1)) < c - M₂ k := by dsimp [M₂, d] at *; linarith
    rw [symTruncIntegral_exampleFourRepairedMeasure_eq (k₁ := k + 1) (k₂ := k + 1) hMc
      (pow_succ_threshold (by norm_num) h1 h2) (neg_pow_succ_threshold (by norm_num) h3 h4)]
    have hpow2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' 2 k
    have h2pos : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  exact not_hasExtSymTruncMean_of_two_seqs hM₁ hM₂ hA hB (by norm_num)

/-- **Example 4 (Theorem 3.3(iv) with `c₀ = 0` and `L(0) = ∞`)**:
`exampleFourRepairedMeasure` belongs to Case (iv) of the pentachotomy. -/
theorem symTruncMeanRightPosInfty_exampleFourRepairedMeasure :
    SymTruncMeanRightPosInfty exampleFourRepairedMeasure :=
  ⟨0, fun _ hc ↦ hasExtSymTruncMean_exampleFourRepairedMeasure_top hc.le,
    fun _ hc ↦ not_hasExtSymTruncMean_exampleFourRepairedMeasure_of_lt_zero hc⟩

end ExampleFour

section ExampleFive

/-- Positive atom locations `3 ^ (n + 1) + 1 / (n + 1)` for Example 5. -/
noncomputable def exampleFivePosLoc (n : ℕ) : ℝ :=
  (3 : ℝ) ^ (n + 1) + 1 / ((n : ℝ) + 1)

/-- Unfolding lemma for `exampleFivePosLoc`. -/
theorem exampleFivePosLoc_def (n : ℕ) :
    exampleFivePosLoc n = (3 : ℝ) ^ (n + 1) + 1 / ((n : ℝ) + 1) := by rfl

/-- Unnormalized total atom weight at index `n` for Example 5. -/
noncomputable def exampleFiveUnnormWeight (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (n + 1) / exampleFivePosLoc n + (2 : ℝ) ^ n / (3 : ℝ) ^ (n + 1)

/-- Unfolding lemma for `exampleFiveUnnormWeight`. -/
theorem exampleFiveUnnormWeight_def (n : ℕ) :
    exampleFiveUnnormWeight n =
      (2 : ℝ) ^ (n + 1) / exampleFivePosLoc n + (2 : ℝ) ^ n / (3 : ℝ) ^ (n + 1) := by rfl

private lemma exampleFivePosLoc_pos (n : ℕ) : 0 < exampleFivePosLoc n := by
  dsimp [exampleFivePosLoc]
  positivity

private lemma exampleFivePosLoc_strictMono : StrictMono exampleFivePosLoc := by
  intro m n hmn
  dsimp [exampleFivePosLoc]
  have hpow : 3 * (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ (n + 1) :=
    base_mul_pow_le_of_lt (by norm_num) (by omega)
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
  have hpos_n : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hle_m : 1 / ((m : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ m by positivity]) (by positivity)
  linarith

private lemma exampleFivePosLoc_tendsto_atTop : Tendsto exampleFivePosLoc atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))
  dsimp [exampleFivePosLoc]
  have hpow : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

private lemma summable_exampleFiveUnnormWeight : Summable exampleFiveUnnormWeight := by
  have hgeom : Summable fun n : ℕ ↦ (2 / 3 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (hgeom.mul_left (1 : ℝ)).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · dsimp [exampleFiveUnnormWeight]
    have := exampleFivePosLoc_pos n
    positivity
  · dsimp [exampleFiveUnnormWeight]
    have hloc_ge : (3 : ℝ) ^ (n + 1) ≤ exampleFivePosLoc n := by
      dsimp [exampleFivePosLoc]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have h1 : (2 : ℝ) ^ (n + 1) / exampleFivePosLoc n ≤ (2 : ℝ) ^ (n + 1) / (3 : ℝ) ^ (n + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hloc_ge
    have h2 : (2 : ℝ) ^ (n + 1) / (3 : ℝ) ^ (n + 1) + (2 : ℝ) ^ n / (3 : ℝ) ^ (n + 1) =
        (2 / 3 : ℝ) ^ n := by
      rw [pow_succ (2 : ℝ), pow_succ (3 : ℝ), div_pow]
      ring
    linarith

/-- Normalization constant `K > 0` for Example 5. -/
noncomputable def exampleFiveNormConst : ℝ :=
  (∑' n : ℕ, exampleFiveUnnormWeight n)⁻¹

/-- Unfolding lemma for `exampleFiveNormConst`. -/
theorem exampleFiveNormConst_def :
    exampleFiveNormConst = (∑' n : ℕ, exampleFiveUnnormWeight n)⁻¹ := by rfl

/-- The normalization constant `exampleFiveNormConst` is positive. -/
theorem exampleFiveNormConst_pos : 0 < exampleFiveNormConst := by
  have hpos : 0 < ∑' n : ℕ, exampleFiveUnnormWeight n :=
    summable_exampleFiveUnnormWeight.tsum_pos (fun n ↦ by
      dsimp [exampleFiveUnnormWeight]
      have := exampleFivePosLoc_pos n
      positivity) 0 (by
      dsimp [exampleFiveUnnormWeight]
      have := exampleFivePosLoc_pos 0
      positivity)
  exact inv_pos.mpr hpos

/-- The normalization constant `K = exampleFiveNormConst` satisfies `1 / 3 < K` (in contrast to
the informal prose remark at `main.tex` lines 831–832 stating `K < 1 / 3`, since
`∑_{n=1}^∞ (2^n / (3^n + 1/n) + 2^{n-1} / 3^n) < ∑_{n=1}^∞ (2^n / 3^n + 2^{n-1} / 3^n) = 3`). -/
theorem one_third_lt_exampleFiveNormConst : 1 / 3 < exampleFiveNormConst := by
  have hgeom : Summable fun n : ℕ ↦ (2 / 3 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hle : ∀ n : ℕ, exampleFiveUnnormWeight n ≤ (2 / 3 : ℝ) ^ n := fun n ↦ by
    dsimp [exampleFiveUnnormWeight]
    have hloc_ge : (3 : ℝ) ^ (n + 1) ≤ exampleFivePosLoc n := by
      dsimp [exampleFivePosLoc]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have h1 : (2 : ℝ) ^ (n + 1) / exampleFivePosLoc n ≤ (2 : ℝ) ^ (n + 1) / (3 : ℝ) ^ (n + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hloc_ge
    have h2 : (2 : ℝ) ^ (n + 1) / (3 : ℝ) ^ (n + 1) + (2 : ℝ) ^ n / (3 : ℝ) ^ (n + 1) =
        (2 / 3 : ℝ) ^ n := by
      rw [pow_succ (2 : ℝ), pow_succ (3 : ℝ), div_pow]
      ring
    linarith
  have h0 : exampleFiveUnnormWeight 0 < (2 / 3 : ℝ) ^ 0 := by
    dsimp [exampleFiveUnnormWeight, exampleFivePosLoc]
    norm_num
  have hsum_lt : ∑' n : ℕ, exampleFiveUnnormWeight n < 3 := by
    have hlt := summable_exampleFiveUnnormWeight.tsum_lt_tsum hle h0 hgeom
    have hgeom_sum : ∑' n : ℕ, (2 / 3 : ℝ) ^ n = 3 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hsum_pos : 0 < ∑' n : ℕ, exampleFiveUnnormWeight n := inv_pos.mp exampleFiveNormConst_pos
  rw [exampleFiveNormConst, one_div, inv_lt_inv₀ (by norm_num) hsum_pos]
  exact hsum_lt

/-- Probability measure of Example 5:
`P = K ∑_{n=0}^∞ ((2^{n+1} / (3^{n+1} + 1/(n+1))) δ_{3^{n+1} + 1/(n+1)} +`
`(2^n / 3^{n+1}) δ_{-3^{n+1}})`. -/
noncomputable def exampleFiveMeasure : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    ENNReal.ofReal (exampleFiveNormConst * (2 : ℝ) ^ (n + 1) / exampleFivePosLoc n) •
      Measure.dirac (exampleFivePosLoc n) +
    ENNReal.ofReal (exampleFiveNormConst * (2 : ℝ) ^ n / (3 : ℝ) ^ (n + 1)) •
      Measure.dirac (-((3 : ℝ) ^ (n + 1)))

/-- Unfolding lemma for `exampleFiveMeasure`. -/
theorem exampleFiveMeasure_def :
    exampleFiveMeasure =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (exampleFiveNormConst * (2 : ℝ) ^ (n + 1) / exampleFivePosLoc n) •
          Measure.dirac (exampleFivePosLoc n) +
        ENNReal.ofReal (exampleFiveNormConst * (2 : ℝ) ^ n / (3 : ℝ) ^ (n + 1)) •
          Measure.dirac (-((3 : ℝ) ^ (n + 1))) := by rfl

private noncomputable def exampleFivePosWeightNN (n : ℕ) : ℝ≥0 :=
  ⟨exampleFiveNormConst * (2 : ℝ) ^ (n + 1) / exampleFivePosLoc n, by
    have := exampleFiveNormConst_pos
    have := exampleFivePosLoc_pos n
    positivity⟩

private noncomputable def exampleFiveNegWeightNN (n : ℕ) : ℝ≥0 :=
  ⟨exampleFiveNormConst * (2 : ℝ) ^ n / (3 : ℝ) ^ (n + 1), by
    have := exampleFiveNormConst_pos
    positivity⟩

private lemma exampleFiveMeasure_eq_twoSidedDirac :
    exampleFiveMeasure =
      twoSidedDirac exampleFivePosWeightNN exampleFiveNegWeightNN
        exampleFivePosLoc (fun n ↦ -((3 : ℝ) ^ (n + 1))) := by
  rw [exampleFiveMeasure, twoSidedDirac_def]
  congr 1 with n
  have h1 : ENNReal.ofReal (exampleFiveNormConst * (2 : ℝ) ^ (n + 1) / exampleFivePosLoc n) =
      (exampleFivePosWeightNN n : ℝ≥0∞) :=
    ENNReal.ofReal_coe_nnreal (p := exampleFivePosWeightNN n)
  have h2 : ENNReal.ofReal (exampleFiveNormConst * (2 : ℝ) ^ n / (3 : ℝ) ^ (n + 1)) =
      (exampleFiveNegWeightNN n : ℝ≥0∞) :=
    ENNReal.ofReal_coe_nnreal (p := exampleFiveNegWeightNN n)
  rw [h1, h2]

/-- `exampleFiveMeasure` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_exampleFiveMeasure : IsProbabilityMeasure exampleFiveMeasure := by
  rw [exampleFiveMeasure_eq_twoSidedDirac]
  have hterm : ∀ n : ℕ,
      (exampleFivePosWeightNN n : ℝ) + (exampleFiveNegWeightNN n : ℝ) =
        exampleFiveNormConst * exampleFiveUnnormWeight n := by
    intro n
    change (exampleFiveNormConst * (2 : ℝ) ^ (n + 1) / exampleFivePosLoc n) +
        (exampleFiveNormConst * (2 : ℝ) ^ n / (3 : ℝ) ^ (n + 1)) =
      exampleFiveNormConst * exampleFiveUnnormWeight n
    dsimp [exampleFiveUnnormWeight]
    ring
  have hsum : Summable fun n : ℕ ↦
      (exampleFivePosWeightNN n : ℝ) + (exampleFiveNegWeightNN n : ℝ) := by
    simp_rw [hterm]
    exact summable_exampleFiveUnnormWeight.mul_left exampleFiveNormConst
  have hone :
      (∑' n : ℕ, ((exampleFivePosWeightNN n : ℝ) + (exampleFiveNegWeightNN n : ℝ))) = 1 := by
    simp_rw [hterm]
    rw [tsum_mul_left, exampleFiveNormConst]
    have hne : (∑' n : ℕ, exampleFiveUnnormWeight n) ≠ 0 :=
      (inv_pos.mp exampleFiveNormConst_pos).ne'
    exact inv_mul_cancel₀ hne
  exact isProbabilityMeasure_twoSidedDirac exampleFivePosWeightNN exampleFiveNegWeightNN
    exampleFivePosLoc (fun n ↦ -((3 : ℝ) ^ (n + 1))) hsum hone

private lemma symTruncIntegral_exampleFiveMeasure_eq {c M : ℝ} (hMc : max (-c) c ≤ M)
    {k₁ k₂ : ℕ}
    (hk₁ : (∀ n < k₁, exampleFivePosLoc n ≤ c + M) ∧ (∀ n ≥ k₁, c + M < exampleFivePosLoc n))
    (hk₂ : (∀ n < k₂, c - M ≤ -((3 : ℝ) ^ (n + 1))) ∧ (∀ n ≥ k₂, -((3 : ℝ) ^ (n + 1)) < c - M)) :
    symTruncIntegral exampleFiveMeasure c M =
      exampleFiveNormConst * ((2 : ℝ) ^ (k₁ + 1) - (2 : ℝ) ^ k₂ - 1) := by
  rw [exampleFiveMeasure_eq_twoSidedDirac]
  have h := symTruncIntegral_twoSidedDirac_eq_sum
    (a := exampleFivePosWeightNN) (b := exampleFiveNegWeightNN)
    (x := exampleFivePosLoc) (y := fun n ↦ -((3 : ℝ) ^ (n + 1)))
    hMc exampleFivePosLoc_pos (fun _ ↦ neg_lt_zero.mpr (by positivity)) hk₁ hk₂
  have ha_mul : ∀ n : ℕ, (exampleFivePosWeightNN n : ℝ) * exampleFivePosLoc n =
      exampleFiveNormConst * (2 : ℝ) ^ (n + 1) := by
    intro n
    change (exampleFiveNormConst * (2 : ℝ) ^ (n + 1) / exampleFivePosLoc n) *
      exampleFivePosLoc n = exampleFiveNormConst * (2 : ℝ) ^ (n + 1)
    rw [div_mul_cancel₀ _ (exampleFivePosLoc_pos n).ne']
  have hb_mul : ∀ n : ℕ, (exampleFiveNegWeightNN n : ℝ) * (-((3 : ℝ) ^ (n + 1))) =
      -(exampleFiveNormConst * (2 : ℝ) ^ n) := by
    intro n
    change (exampleFiveNormConst * (2 : ℝ) ^ n / (3 : ℝ) ^ (n + 1)) * (-((3 : ℝ) ^ (n + 1))) =
      -(exampleFiveNormConst * (2 : ℝ) ^ n)
    have hpos : ((3 : ℝ) ^ (n + 1)) ≠ 0 := by positivity
    field_simp [hpos]
  rw [h]
  simp_rw [ha_mul, hb_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, pow_succ', ← Finset.mul_sum,
    sum_range_two_pow]
  ring

/-- For every `c > 0`, `exampleFiveMeasure` has extended-real symmetric truncated mean
`L(c) = ∞`. -/
theorem hasExtSymTruncMean_exampleFiveMeasure_top {c : ℝ} (hc : 0 < c) :
    HasExtSymTruncMean exampleFiveMeasure c ⊤ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (2 * c))
  have hmono3 : StrictMono fun n : ℕ ↦ (3 : ℝ) ^ (n + 1) := fun _ _ h ↦
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have htop3 : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ (n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hsym_top : Tendsto (symTruncIntegral exampleFiveMeasure c) atTop atTop := by
    refine tendsto_of_eventually_ge_two_pow exampleFiveNormConst_pos fun N ↦ ?_
    let M₀ : ℝ := c + (3 : ℝ) ^ (max N N₀ + 2) + 1
    filter_upwards [eventually_ge_atTop M₀] with M hM
    have hMc : max (-c) c ≤ M := by
      have : 0 < (3 : ℝ) ^ (max N N₀ + 2) := by positivity
      exact max_le (by dsimp [M₀] at hM; linarith) (by dsimp [M₀] at hM; linarith)
    obtain ⟨k₁, hk₁_le, hk₁_gt⟩ := strictMono_threshold_bounds exampleFivePosLoc_strictMono
      exampleFivePosLoc_tendsto_atTop (c + M)
    obtain ⟨k₂, hk₂_le, hk₂_gt⟩ := strictMono_threshold_bounds hmono3 htop3 (M - c)
    have hk₂_spec : (∀ n < k₂, c - M ≤ -((3 : ℝ) ^ (n + 1))) ∧
        (∀ n ≥ k₂, -((3 : ℝ) ^ (n + 1)) < c - M) :=
      ⟨fun n hn ↦ by have := hk₂_le n hn; linarith, fun n hn ↦ by have := hk₂_gt n hn; linarith⟩
    have hmax_lt_k₂ : max N N₀ + 1 < k₂ := by
      by_contra hlt
      have h1 := hk₂_gt (max N N₀ + 1) (by omega)
      dsimp [M₀] at hM
      linarith
    have hk₂_pos : 1 ≤ k₂ := by omega
    have hk₂_le_k₁ : k₂ ≤ k₁ := by
      have h3le : (3 : ℝ) ^ ((k₂ - 1) + 1) ≤ M - c := hk₂_le (k₂ - 1) (by omega)
      have hN₀_lt : (N₀ : ℝ) < ((k₂ - 1 : ℕ) : ℝ) + 1 := by
        have : max N N₀ + 1 ≤ k₂ - 1 := by omega
        exact_mod_cast (by omega : N₀ < (k₂ - 1) + 1)
      have h1div : 1 / (((k₂ - 1 : ℕ) : ℝ) + 1) < 2 * c := by
        rw [div_lt_iff₀ (by positivity)]
        have hN₀' : 1 < (N₀ : ℝ) * (2 * c) := (div_lt_iff₀ (by positivity)).mp hN₀
        nlinarith
      have hloc_le : exampleFivePosLoc (k₂ - 1) ≤ c + M := by
        dsimp [exampleFivePosLoc]
        linarith
      by_contra hlt
      have h1 := hk₁_gt (k₂ - 1) (by omega)
      linarith
    have hN_le_k₂ : N ≤ k₂ := by omega
    have hpow2_1 : (2 : ℝ) ^ k₂ ≤ (2 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) hk₂_le_k₁
    have hpow2_N : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hN_le_k₂
    have hpow2_succ : (2 : ℝ) ^ (k₁ + 1) = 2 * (2 : ℝ) ^ k₁ := pow_succ' 2 k₁
    rw [symTruncIntegral_exampleFiveMeasure_eq hMc ⟨hk₁_le, hk₁_gt⟩ hk₂_spec]
    exact mul_le_mul_of_nonneg_left (by linarith) exampleFiveNormConst_pos.le
  rw [hasExtSymTruncMean_iff]
  exact tendsto_coe_ereal_atTop hsym_top

/-- At center `c = 0`, `L(0)` fails to exist for `exampleFiveMeasure`. -/
theorem not_hasExtSymTruncMean_exampleFiveMeasure_zero :
    ¬ ∃ L : EReal, HasExtSymTruncMean exampleFiveMeasure 0 L := by
  let M₁ : ℕ → ℝ := fun k ↦ (3 : ℝ) ^ (k + 2)
  let M₂ : ℕ → ℝ := fun k ↦ exampleFivePosLoc (k + 1)
  have hM₁ : Tendsto M₁ atTop atTop :=
    tendsto_atTop_mono (fun k ↦ pow_le_pow_right₀ (by norm_num) (by omega))
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hM₂ : Tendsto M₂ atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) hM₁
    dsimp [M₁, M₂, exampleFivePosLoc]
    linarith [show (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1) by positivity]
  have hA : ∀ᶠ k : ℕ in atTop,
      symTruncIntegral exampleFiveMeasure 0 (M₁ k) ≤ -exampleFiveNormConst := by
    filter_upwards [eventually_ge_atTop 0] with k _
    have hMc : max (-(0 : ℝ)) 0 ≤ M₁ k := by
      simp only [neg_zero, max_self]
      dsimp [M₁]; positivity
    have hk₁ : (∀ n < k + 1, exampleFivePosLoc n ≤ 0 + M₁ k) ∧
        (∀ n ≥ k + 1, 0 + M₁ k < exampleFivePosLoc n) := by
      refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
      · have hle : 3 * (3 : ℝ) ^ (n + 1) ≤ (3 : ℝ) ^ (k + 2) :=
          base_mul_pow_le_of_lt (by norm_num) (by omega)
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n by positivity]) (by positivity)
        have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
        dsimp [M₁, exampleFivePosLoc]; linarith
      · have hge : (3 : ℝ) ^ (k + 2) ≤ (3 : ℝ) ^ (n + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp [M₁, exampleFivePosLoc]
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (k + 2) := by positivity
    have hlo1 : 0 - M₁ k ≤ -((3 : ℝ) ^ (k + 1 + 1)) := by dsimp [M₁]; linarith
    have hhi1 : -(3 * (3 : ℝ) ^ (k + 1 + 1)) < 0 - M₁ k := by dsimp [M₁]; linarith
    rw [symTruncIntegral_exampleFiveMeasure_eq (k₁ := k + 1) (k₂ := k + 2) hMc hk₁
      (neg_pow_succ_threshold (k := k + 1) (by norm_num) hlo1 hhi1)]
    ring_nf
    exact le_rfl
  have hB : ∀ᶠ k : ℕ in atTop,
      exampleFiveNormConst ≤ symTruncIntegral exampleFiveMeasure 0 (M₂ k) := by
    filter_upwards [eventually_ge_atTop 0] with k _
    have hMc : max (-(0 : ℝ)) 0 ≤ M₂ k := by
      simp only [neg_zero, max_self]
      exact (exampleFivePosLoc_pos (k + 1)).le
    have hk₁ : (∀ n < k + 2, exampleFivePosLoc n ≤ 0 + M₂ k) ∧
        (∀ n ≥ k + 2, 0 + M₂ k < exampleFivePosLoc n) :=
      ⟨fun _ hn ↦ by rw [zero_add]; exact exampleFivePosLoc_strictMono.monotone (by omega),
       fun _ hn ↦ by rw [zero_add]; exact exampleFivePosLoc_strictMono (by omega)⟩
    have h1 : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity])
        (by positivity)
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
    have h1pos : (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1) := by positivity
    have hlo2 : 0 - M₂ k ≤ -((3 : ℝ) ^ (k + 1 + 1)) := by
      dsimp [M₂, exampleFivePosLoc]; linarith
    have hhi2 : -(3 * (3 : ℝ) ^ (k + 1 + 1)) < 0 - M₂ k := by
      dsimp [M₂, exampleFivePosLoc]; linarith
    rw [symTruncIntegral_exampleFiveMeasure_eq (k₁ := k + 2) (k₂ := k + 2) hMc hk₁
      (neg_pow_succ_threshold (k := k + 1) (by norm_num) hlo2 hhi2)]
    have hpow2_succ : (2 : ℝ) ^ (k + 2 + 1) = 2 * (2 : ℝ) ^ (k + 2) := pow_succ' 2 (k + 2)
    have hpow2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have hge_one : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2 + 1) - (2 : ℝ) ^ (k + 2) - 1 := by linarith
    simpa using mul_le_mul_of_nonneg_left hge_one exampleFiveNormConst_pos.le
  exact not_hasExtSymTruncMean_of_two_seqs hM₁ hM₂ hA hB
    (by linarith [exampleFiveNormConst_pos])

/-- For every `c < 0`, `L(c)` fails to exist for `exampleFiveMeasure`. -/
theorem not_hasExtSymTruncMean_exampleFiveMeasure_of_lt_zero {c : ℝ} (hc : c < 0) :
    ¬ ∃ L : EReal, HasExtSymTruncMean exampleFiveMeasure c L := by
  rintro ⟨L, hL⟩
  have h1 : HasExtSymTruncMean exampleFiveMeasure 1 ⊤ :=
    hasExtSymTruncMean_exampleFiveMeasure_top zero_lt_one
  have hL_top : L = ⊤ := eq_of_hasExtSymTruncMean_of_lt (by linarith : c < 1) hL h1
  subst hL_top
  have hlim : (⊤ : EReal) ≤
      Filter.liminf (fun M : ℝ ↦ ((symTruncIntegral exampleFiveMeasure 0 M : ℝ) : EReal)) atTop :=
    liminf_symTruncIntegral_ge_of_hasExtSymTruncMean hc hL
  have heq : Filter.liminf (fun M : ℝ ↦ ((symTruncIntegral exampleFiveMeasure 0 M : ℝ) : EReal))
      atTop = ⊤ := top_le_iff.mp hlim
  have h0_top : HasExtSymTruncMean exampleFiveMeasure 0 ⊤ := by
    rw [hasExtSymTruncMean_iff, tendsto_order]
    exact ⟨fun a ha ↦ eventually_lt_of_lt_liminf (heq ▸ ha),
      fun a ha ↦ (not_lt_of_ge le_top ha).elim⟩
  exact not_hasExtSymTruncMean_exampleFiveMeasure_zero ⟨⊤, h0_top⟩

/-- **Example 5 (Theorem 3.3(iv) with `c₀ = 0` and `L(0)` not existing)**:
`exampleFiveMeasure` belongs to Case (iv) of the pentachotomy. -/
theorem symTruncMeanRightPosInfty_exampleFiveMeasure :
    SymTruncMeanRightPosInfty exampleFiveMeasure :=
  ⟨0, fun _ hc ↦ hasExtSymTruncMean_exampleFiveMeasure_top hc,
    fun _ hc ↦ not_hasExtSymTruncMean_exampleFiveMeasure_of_lt_zero hc⟩

end ExampleFive

section ReflectionNeg

/-- Reflection symmetry of the symmetric truncated integral under `x ↦ -x`:
`symTruncIntegral (P.map Neg.neg) c M = - symTruncIntegral P (-c) M`. -/
theorem symTruncIntegral_map_neg (P : Measure ℝ) (c M : ℝ) :
    symTruncIntegral (P.map Neg.neg) c M = - symTruncIntegral P (-c) M := by
  rw [symTruncIntegral_def, symTruncIntegral_def]
  change ∫ x in Icc (c - M) (c + M), id x ∂(P.map Neg.neg) =
    -∫ x in Icc (-c - M) (-c + M), id x ∂P
  rw [setIntegral_map measurableSet_Icc aestronglyMeasurable_id measurable_neg.aemeasurable]
  have hpre : Neg.neg ⁻¹' Icc (c - M) (c + M) = Icc (-c - M) (-c + M) := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hpre]
  exact integral_neg _

private lemma tendsto_coe_ereal_atTop_iff {α : Type*} {l : Filter α} {f : α → ℝ} :
    Tendsto (fun x ↦ ((f x : ℝ) : EReal)) l (𝓝 ⊤) ↔ Tendsto f l atTop := by
  refine ⟨fun h ↦ tendsto_atTop.mpr fun B ↦ ?_, tendsto_coe_ereal_atTop⟩
  filter_upwards [(tendsto_order.mp h).1 (B : EReal) (EReal.coe_lt_top B)] with x hx
  exact (EReal.coe_lt_coe_iff.mp hx).le

private lemma tendsto_coe_ereal_atBot_iff {α : Type*} {l : Filter α} {f : α → ℝ} :
    Tendsto (fun x ↦ ((f x : ℝ) : EReal)) l (𝓝 ⊥) ↔ Tendsto f l atBot := by
  refine ⟨fun h ↦ tendsto_atBot.mpr fun B ↦ ?_, tendsto_coe_ereal_atBot⟩
  filter_upwards [(tendsto_order.mp h).2 (B : EReal) (EReal.bot_lt_coe B)] with x hx
  exact (EReal.coe_lt_coe_iff.mp hx).le

/-- Under reflection `x ↦ -x`, `HasExtSymTruncMean (P.map Neg.neg) c ⊤` is equivalent to
`HasExtSymTruncMean P (-c) ⊥`. -/
theorem hasExtSymTruncMean_map_neg_top_iff (P : Measure ℝ) (c : ℝ) :
    HasExtSymTruncMean (P.map Neg.neg) c ⊤ ↔ HasExtSymTruncMean P (-c) ⊥ := by
  simp_rw [hasExtSymTruncMean_iff, symTruncIntegral_map_neg, tendsto_coe_ereal_atTop_iff,
    tendsto_coe_ereal_atBot_iff, tendsto_neg_atTop_iff]

/-- Under reflection `x ↦ -x`, `HasExtSymTruncMean (P.map Neg.neg) c ⊥` is equivalent to
`HasExtSymTruncMean P (-c) ⊤`. -/
theorem hasExtSymTruncMean_map_neg_bot_iff (P : Measure ℝ) (c : ℝ) :
    HasExtSymTruncMean (P.map Neg.neg) c ⊥ ↔ HasExtSymTruncMean P (-c) ⊤ := by
  simp_rw [hasExtSymTruncMean_iff, symTruncIntegral_map_neg, tendsto_coe_ereal_atBot_iff,
    tendsto_coe_ereal_atTop_iff, tendsto_neg_atBot_iff]

private lemma exists_hasExtSymTruncMean_map_neg_iff (P : Measure ℝ) (c : ℝ) :
    (∃ L : EReal, HasExtSymTruncMean (P.map Neg.neg) c L) ↔
      (∃ L : EReal, HasExtSymTruncMean P (-c) L) := by
  have hneg : ∀ (Q : Measure ℝ) (d : ℝ),
      (∃ L : EReal, HasExtSymTruncMean Q d L) →
      (∃ L : EReal, HasExtSymTruncMean (Q.map Neg.neg) (-d) L) := by
    rintro Q d ⟨L, hL⟩
    refine ⟨-L, ?_⟩
    rw [hasExtSymTruncMean_iff] at hL ⊢
    have hcont : Continuous fun z : EReal ↦ -z := (Homeomorph.neg EReal).continuous
    have hcomp := (hcont.tendsto L).comp hL
    refine hcomp.congr fun M ↦ ?_
    dsimp [Function.comp_def]
    rw [symTruncIntegral_map_neg, neg_neg, EReal.coe_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := hneg (P.map Neg.neg) c h
    rw [Measure.map_map measurable_neg measurable_neg, Function.comp_def] at h1
    simpa using h1
  · simpa using hneg P (-c) h

/-- Reflecting `exampleThreeMeasure a b` (`1 < a < b < 2`) via `x ↦ -x` yields `L(c) = -∞` for
every center `c : ℝ` (Theorem 3.3(iii)). -/
theorem hasExtSymTruncMean_exampleThreeMeasure_map_neg_bot {a b : ℝ} (ha : 1 < a) (hab : a < b)
    (hb : b < 2) (c : ℝ) :
    HasExtSymTruncMean ((exampleThreeMeasure a b).map Neg.neg) c ⊥ :=
  (hasExtSymTruncMean_map_neg_bot_iff (exampleThreeMeasure a b) c).mpr
    (hasExtSymTruncMean_exampleThreeMeasure_top ha hab hb (-c))

/-- Reflecting `exampleThreeMeasure a b` (`1 < a < b < 2`) via `x ↦ -x` realizes Case (iii)
of Theorem 3.3 with constant value `L(c) ≡ -∞`. -/
theorem symTruncMeanAllConst_exampleThreeMeasure_map_neg {a b : ℝ} (ha : 1 < a) (hab : a < b)
    (hb : b < 2) :
    SymTruncMeanAllConst ((exampleThreeMeasure a b).map Neg.neg) :=
  ⟨⊥, hasExtSymTruncMean_exampleThreeMeasure_map_neg_bot ha hab hb⟩

/-- **Reflection to Theorem 3.3(v)**: if `P` satisfies `SymTruncMeanRightPosInfty P`
with threshold `c₀`, then `P.map Neg.neg` satisfies `SymTruncMeanLeftNegInfty (P.map Neg.neg)`
with threshold `-c₀`. -/
theorem symTruncMeanLeftNegInfty_map_neg {P : Measure ℝ} (hP : SymTruncMeanRightPosInfty P) :
    SymTruncMeanLeftNegInfty (P.map Neg.neg) := by
  obtain ⟨c₀, hpos, hnone⟩ := hP
  refine ⟨-c₀, fun c hc ↦ ?_, fun c hc hL ↦ ?_⟩
  · exact (hasExtSymTruncMean_map_neg_bot_iff P c).mpr (hpos (-c) (by linarith))
  · exact hnone (-c) (by linarith) ((exists_hasExtSymTruncMean_map_neg_iff P c).mp hL)

/-- Reflected Example 4 realizes Case (v) of Theorem 3.3 with threshold `c₀ = 0` and `L(0) = -∞`. -/
theorem symTruncMeanLeftNegInfty_exampleFourRepairedMeasure_map_neg :
    SymTruncMeanLeftNegInfty (exampleFourRepairedMeasure.map Neg.neg) :=
  symTruncMeanLeftNegInfty_map_neg symTruncMeanRightPosInfty_exampleFourRepairedMeasure

/-- Reflected Example 5 realizes Case (v) of Theorem 3.3 with threshold `c₀ = 0` and `L(0)` not
existing. -/
theorem symTruncMeanLeftNegInfty_exampleFiveMeasure_map_neg :
    SymTruncMeanLeftNegInfty (exampleFiveMeasure.map Neg.neg) :=
  symTruncMeanLeftNegInfty_map_neg symTruncMeanRightPosInfty_exampleFiveMeasure

end ReflectionNeg

end Papers.arxiv_1210_3908
