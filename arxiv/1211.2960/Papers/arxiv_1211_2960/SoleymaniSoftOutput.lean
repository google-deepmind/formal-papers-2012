module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Allouch, Idriss Chana, Mostafa
   Belkasmi, "Iterative decoding of Generalized Parallel Concatenated Block codes using cyclic
   permutations", arXiv:1211.2960, https://arxiv.org/abs/1211.2960. Original paper copyright (c)
   2012 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Confidence Value, Destructive Euclidean Distance, and Soleymani Soft Output

Formalization of Section 3 (Equations (2)–(12)) of Allouch, Chana, and Belkasmi, *Iterative
decoding of Generalized Parallel Concatenated Block codes using cyclic permutations*
(`arXiv:1211.2960`, `paper.md` lines 100–182):

1. Destructive Euclidean distance `destructiveDist` (`paper.md` lines 106–111, Equation (2)),
   decomposition of squared Euclidean distance into destructive and constructive parts, bipolar
   characterization `(r_j - d_j) d_j < 0 ↔ r_j d_j < 1`, permutation invariance, and bipolar
   sign-flip invariance.
2. Uncoded AWGN BPSK posterior `awgnBitPosteriorPlus` / `awgnBitPosteriorMinus` (Equation (7),
   `paper.md` lines 144–147) and Bayes-rule derivation from the AWGN Gaussian density
   `awgnGaussianDensity`.
3. Measure-theoretic derivation of Equations (4)–(10) via total probability and
   `ProbabilityTheory.cond`.
4. Exact algebraic derivation of Soleymani's extrinsic information formula Equation (12) from
   Equations (9)–(11) (`pyndiahExtrinsic_soleymaniApp_eq`), together with its manifestly signed
   reformulation, zero-confidence vanishing, strict sign reinforcement, bipolar equivariance,
   strict monotonicity in confidence `Φ`, and strict anti-monotonicity in received agreement `r d`.

## Main definitions

- `Papers.arxiv_1211_2960.destructiveSet`, `destructiveDist`, `constructiveDist`,
  `sqEuclideanDist`
- `Papers.arxiv_1211_2960.awgnGaussianDensity`, `awgnBitPosteriorPlus`,
  `awgnBitPosteriorMinus`
- `Papers.arxiv_1211_2960.soleymaniAppPlus`, `soleymaniAppMinus`
- `Papers.arxiv_1211_2960.pyndiahExtrinsic`, `soleymaniExtrinsic`

## Main results

- `Papers.arxiv_1211_2960.destructiveDist_add_constructiveDist`,
  `destructiveDist_comp_equiv`, `destructiveDist_mul_bipolar`: properties of Equation (2).
- `Papers.arxiv_1211_2960.awgnGaussianDensity_bayes_plus`,
  `awgnGaussianDensity_bayes_minus`: Bayes derivation of Equation (7) from Gaussian densities.
- `Papers.arxiv_1211_2960.total_prob_decision_decomp`, `bayes_correct_decision`,
  `correct_decision_bit_prob_eq`, `correct_decision_bit_prob_ne`, `bayes_wrong_decision`,
  `soleymani_app_from_measure`: measure-theoretic derivation of Equations (4)–(10).
- `Papers.arxiv_1211_2960.pyndiahExtrinsic_soleymaniApp_eq`: derivation of Equation (12) from
  Equations (9)–(11).
- `Papers.arxiv_1211_2960.mul_soleymaniExtrinsic_pos`, `mul_add_soleymaniExtrinsic_pos_of_half_le`,
  `soleymaniExtrinsic_mul_bipolar`, `mul_soleymaniExtrinsic_strictMono_conf`,
  `mul_soleymaniExtrinsic_strictAnti_agreement`.
- `Papers.arxiv_1211_2960.soleymaniSoftOutput_nonvacuity_witness`,
  `Papers.arxiv_1211_2960.soleymani_app_from_measure_witness`.
-/

public section

namespace Papers.arxiv_1211_2960

open Finset MeasureTheory ProbabilityTheory

/-! ### Destructive Euclidean Distance — Equation (2) (`paper.md` lines 106–111) -/

section DestructiveDistance

/-- The destructive index set `DES = {j | (r_j - d_j) * d_j < 0}` of coordinates where the noise
`r_j - d_j` opposes the decision `d_j` (Equation (2), `paper.md` line 111). -/
noncomputable def destructiveSet {ι : Type*} [Fintype ι] (r d : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦ (r j - d j) * d j < 0

/-- The destructive Euclidean distance `Dist_dest = ∑_{j ∈ DES} (r_j - d_j)^2` (Equation (2),
`paper.md` line 108). -/
noncomputable def destructiveDist {ι : Type*} [Fintype ι] (r d : ι → ℝ) : ℝ :=
  ∑ j ∈ destructiveSet r d, (r j - d j) ^ 2

/-- The complementary constructive Euclidean distance `∑_{j ∉ DES} (r_j - d_j)^2`. -/
noncomputable def constructiveDist {ι : Type*} [Fintype ι] (r d : ι → ℝ) : ℝ := by
  classical
  exact ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ (r j - d j) * d j < 0), (r j - d j) ^ 2

/-- Total squared Euclidean distance `∑_j (r_j - d_j)^2`. -/
def sqEuclideanDist {ι : Type*} [Fintype ι] (r d : ι → ℝ) : ℝ :=
  ∑ j : ι, (r j - d j) ^ 2

/-- Membership characterization for `destructiveSet`. -/
theorem mem_destructiveSet_iff {ι : Type*} [Fintype ι] (r d : ι → ℝ) (j : ι) :
    j ∈ destructiveSet r d ↔ (r j - d j) * d j < 0 := by
  classical
  unfold destructiveSet
  simp

/-- For a bipolar decision coordinate `d j ∈ {-1, +1}`, coordinate `j` is destructive if and only
if `r j * d j < 1`. -/
theorem mem_destructiveSet_iff_of_bipolar {ι : Type*} [Fintype ι] (r d : ι → ℝ) {j : ι}
    (hd : d j = 1 ∨ d j = -1) :
    j ∈ destructiveSet r d ↔ r j * d j < 1 := by
  rw [mem_destructiveSet_iff]
  have hsq : d j * d j = 1 := by rcases hd with h | h <;> rw [h] <;> norm_num
  have heq : (r j - d j) * d j = r j * d j - 1 := by linarith [sub_mul (r j) (d j) (d j)]
  rw [heq, sub_lt_zero]

/-- `destructiveDist` is always nonnegative. -/
theorem destructiveDist_nonneg {ι : Type*} [Fintype ι] (r d : ι → ℝ) :
    0 ≤ destructiveDist r d :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `constructiveDist` is always nonnegative. -/
theorem constructiveDist_nonneg {ι : Type*} [Fintype ι] (r d : ι → ℝ) :
    0 ≤ constructiveDist r d :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Euclidean distance decomposes as `destructiveDist + constructiveDist`. -/
theorem destructiveDist_add_constructiveDist {ι : Type*} [Fintype ι] (r d : ι → ℝ) :
    destructiveDist r d + constructiveDist r d = sqEuclideanDist r d := by
  classical
  unfold destructiveDist destructiveSet constructiveDist sqEuclideanDist
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ (r j - d j) * d j < 0)
    (fun j ↦ (r j - d j) ^ 2)

/-- Destructive Euclidean distance never exceeds total squared Euclidean distance. -/
theorem destructiveDist_le_sqEuclideanDist {ι : Type*} [Fintype ι] (r d : ι → ℝ) :
    destructiveDist r d ≤ sqEuclideanDist r d := by
  linarith [destructiveDist_add_constructiveDist r d, constructiveDist_nonneg r d]

/-- For a bipolar decision vector `d`, `destructiveDist r d = 0` if and only if every coordinate
satisfies `1 ≤ r j * d j` (all noise is constructive or zero). -/
theorem destructiveDist_eq_zero_iff_of_bipolar {ι : Type*} [Fintype ι] (r d : ι → ℝ)
    (hd : ∀ j, d j = 1 ∨ d j = -1) :
    destructiveDist r d = 0 ↔ ∀ j, 1 ≤ r j * d j := by
  unfold destructiveDist
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h j
    by_contra hlt
    push Not at hlt
    have hj : j ∈ destructiveSet r d := (mem_destructiveSet_iff_of_bipolar r d (hd j)).mpr hlt
    have hzero : r j - d j = 0 := sq_eq_zero_iff.mp (h j hj)
    have hr : r j = d j := sub_eq_zero.mp hzero
    have hsq : d j * d j = 1 := by rcases hd j with h' | h' <;> rw [h'] <;> norm_num
    linarith [hr ▸ hlt]
  · intro h j hj
    exact absurd ((mem_destructiveSet_iff_of_bipolar r d (hd j)).mp hj) (not_lt.mpr (h j))

/-- Destructive Euclidean distance is invariant under any coordinate permutation `π` (in
particular, under every cyclic shift `TauCeti.cyclicShiftPerm n`). -/
theorem destructiveDist_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (π : κ ≃ ι) (r d : ι → ℝ) :
    destructiveDist (r ∘ π) (d ∘ π) = destructiveDist r d := by
  classical
  unfold destructiveDist destructiveSet
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Equiv.sum_comp π (fun j ↦ if (r j - d j) * d j < 0 then (r j - d j) ^ 2 else 0)

/-- Destructive Euclidean distance is invariant under coordinatewise bipolar sign modulation
`s j ∈ {-1, +1}`. -/
theorem destructiveDist_mul_bipolar {ι : Type*} [Fintype ι] (s r d : ι → ℝ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) :
    destructiveDist (fun j ↦ s j * r j) (fun j ↦ s j * d j) = destructiveDist r d := by
  classical
  have hsq : ∀ j, s j ^ 2 = 1 := fun j ↦ by rcases hs j with h | h <;> rw [h] <;> norm_num
  have hset : destructiveSet (fun j ↦ s j * r j) (fun j ↦ s j * d j) = destructiveSet r d := by
    ext j
    rw [mem_destructiveSet_iff, mem_destructiveSet_iff]
    have heq : (s j * r j - s j * d j) * (s j * d j) = (r j - d j) * d j := by
      calc (s j * r j - s j * d j) * (s j * d j)
          = s j ^ 2 * ((r j - d j) * d j) := by ring
        _ = (r j - d j) * d j := by rw [hsq j, one_mul]
    rw [heq]
  unfold destructiveDist
  rw [hset]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (s j * r j - s j * d j) ^ 2
      = s j ^ 2 * (r j - d j) ^ 2 := by ring
    _ = (r j - d j) ^ 2 := by rw [hsq j, one_mul]

/-- If `destructiveSet r d ⊆ S`, then `destructiveDist r d ≤ ∑ j ∈ S, (r j - d j) ^ 2`. -/
theorem destructiveDist_le_sum_of_subset {ι : Type*} [Fintype ι] (r d : ι → ℝ) {S : Finset ι}
    (hS : destructiveSet r d ⊆ S) :
    destructiveDist r d ≤ ∑ j ∈ S, (r j - d j) ^ 2 :=
  Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ sq_nonneg _

/-- If `S ⊆ destructiveSet r d`, then `∑ j ∈ S, (r j - d j) ^ 2 ≤ destructiveDist r d`. -/
theorem sum_le_destructiveDist_of_subset {ι : Type*} [Fintype ι] (r d : ι → ℝ) {S : Finset ι}
    (hS : S ⊆ destructiveSet r d) :
    ∑ j ∈ S, (r j - d j) ^ 2 ≤ destructiveDist r d :=
  Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ sq_nonneg _

/-- If `destructiveSet r d = ∅`, then `destructiveDist r d = 0`. -/
theorem destructiveDist_eq_zero_of_empty {ι : Type*} [Fintype ι] {r d : ι → ℝ}
    (h : destructiveSet r d = ∅) :
    destructiveDist r d = 0 := by
  unfold destructiveDist
  rw [h, Finset.sum_empty]

end DestructiveDistance

/-! ### Uncoded AWGN BPSK Channel Posterior — Equation (7) (`paper.md` lines 144–147) -/

section AWGNPosterior

/-- Uncoded AWGN BPSK posterior `P(x_j = +1 | r_j) = exp(2 r_j / σ^2) / (1 + exp(2 r_j / σ^2))`
(Equation (7) `+` branch, `paper.md` line 146). -/
noncomputable def awgnBitPosteriorPlus (r σ : ℝ) : ℝ :=
  Real.exp (2 * r / σ ^ 2) / (1 + Real.exp (2 * r / σ ^ 2))

/-- Uncoded AWGN BPSK posterior `P(x_j = -1 | r_j) = exp(-2 r_j / σ^2) / (1 + exp(-2 r_j / σ^2))`
(Equation (7) `-` branch, `paper.md` line 146). -/
noncomputable def awgnBitPosteriorMinus (r σ : ℝ) : ℝ :=
  Real.exp (-(2 * r / σ ^ 2)) / (1 + Real.exp (-(2 * r / σ ^ 2)))

/-- `awgnBitPosteriorMinus r σ` equals `1 / (1 + exp(2 r / σ^2))`. -/
theorem awgnBitPosteriorMinus_eq_one_div (r σ : ℝ) :
    awgnBitPosteriorMinus r σ = 1 / (1 + Real.exp (2 * r / σ ^ 2)) := by
  unfold awgnBitPosteriorMinus
  rw [Real.exp_neg]
  have hexp : 0 < Real.exp (2 * r / σ ^ 2) := Real.exp_pos _
  field_simp [hexp.ne']
  ring

/-- `awgnBitPosteriorPlus` is strictly positive. -/
theorem awgnBitPosteriorPlus_pos (r σ : ℝ) : 0 < awgnBitPosteriorPlus r σ := by
  unfold awgnBitPosteriorPlus
  positivity

/-- `awgnBitPosteriorMinus` is strictly positive. -/
theorem awgnBitPosteriorMinus_pos (r σ : ℝ) : 0 < awgnBitPosteriorMinus r σ := by
  unfold awgnBitPosteriorMinus
  positivity

/-- The `+1` and `-1` AWGN BPSK bit posteriors sum to `1`. -/
theorem awgnBitPosteriorPlus_add_minus (r σ : ℝ) :
    awgnBitPosteriorPlus r σ + awgnBitPosteriorMinus r σ = 1 := by
  rw [awgnBitPosteriorMinus_eq_one_div]
  unfold awgnBitPosteriorPlus
  rw [← add_div, add_comm]
  exact div_self (by positivity)

/-- One-dimensional Gaussian channel transition density
`p(r | μ) = (1 / √(2 π σ^2)) * exp(-(r - μ)^2 / (2 σ^2))` for mean `μ` and noise variance `σ^2`. -/
noncomputable def awgnGaussianDensity (μ σ r : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(r - μ) ^ 2 / (2 * σ ^ 2))

/-- **Gaussian Bayes derivation of Equation (7) (`+1` branch)**: under equal priors on
`x_j ∈ {-1, +1}` and additive white Gaussian noise of variance `σ^2 > 0`, the Bayes posterior
computed from `awgnGaussianDensity` equals `awgnBitPosteriorPlus r σ`. -/
theorem awgnGaussianDensity_bayes_plus (r : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    awgnGaussianDensity 1 σ r / (awgnGaussianDensity 1 σ r + awgnGaussianDensity (-1) σ r) =
      awgnBitPosteriorPlus r σ := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hpi : 0 < Real.sqrt (2 * Real.pi * σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := inv_pos.mpr hpi
  have hexp_rel :
      -(r - 1) ^ 2 / (2 * σ ^ 2) = -(r - (-1)) ^ 2 / (2 * σ ^ 2) + 2 * r / σ ^ 2 := by
    field_simp [hσ]
    ring
  unfold awgnGaussianDensity awgnBitPosteriorPlus
  rw [hexp_rel, Real.exp_add]
  have he1 : 0 < Real.exp (-(r - -1) ^ 2 / (2 * σ ^ 2)) := Real.exp_pos _
  have he2 : 0 < Real.exp (2 * r / σ ^ 2) := Real.exp_pos _
  field_simp [hc_pos.ne', he1.ne', he2.ne']
  ring

/-- **Gaussian Bayes derivation of Equation (7) (`-1` branch)**: under equal priors on
`x_j ∈ {-1, +1}` and additive white Gaussian noise of variance `σ^2 > 0`, the Bayes posterior
for `x_j = -1` equals `awgnBitPosteriorMinus r σ`. -/
theorem awgnGaussianDensity_bayes_minus (r : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    awgnGaussianDensity (-1) σ r / (awgnGaussianDensity 1 σ r + awgnGaussianDensity (-1) σ r) =
      awgnBitPosteriorMinus r σ := by
  have hplus := awgnGaussianDensity_bayes_plus r hσ
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hpi : 0 < Real.sqrt (2 * Real.pi * σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpos1 : 0 < awgnGaussianDensity 1 σ r := by
    unfold awgnGaussianDensity
    positivity
  have hpos2 : 0 < awgnGaussianDensity (-1) σ r := by
    unfold awgnGaussianDensity
    positivity
  have hsum :
      awgnGaussianDensity 1 σ r / (awgnGaussianDensity 1 σ r + awgnGaussianDensity (-1) σ r) +
        awgnGaussianDensity (-1) σ r /
          (awgnGaussianDensity 1 σ r + awgnGaussianDensity (-1) σ r) = 1 := by
    rw [← add_div, div_self (by linarith)]
  linarith [awgnBitPosteriorPlus_add_minus r σ, hplus, hsum]

end AWGNPosterior

/-! ### Measure-Theoretic Derivation of Equations (4)–(10) (`paper.md` lines 125–169) -/

section MeasureDerivation

/-- **Equation (4)** (`paper.md` line 126): law of total probability splitting the conditional
event `A` (`x_j = ±1`) across the correct-decision event `E` (`D = X`) and its complement
`Eᶜ` (`D ≠ X`). -/
theorem total_prob_decision_decomp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A E : Set Ω) (hE : MeasurableSet E) :
    P A = P (A ∩ E) + P (A ∩ Eᶜ) := by
  simpa only [Set.sdiff_eq] using (measure_inter_add_sdiff A hE).symm

/-- **Equation (5)** (`paper.md` lines 131–134): Bayes' rule for the correct-decision branch,
`P(A ∩ E) = P[A | E] * P(E)`. -/
theorem bayes_correct_decision {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A E : Set Ω) (hE : MeasurableSet E) :
    P (A ∩ E) = (P[|E] A) * P E := by
  rw [ProbabilityTheory.cond_apply hE, Set.inter_comm E A]
  by_cases h0 : P E = 0
  · have hsub : P (A ∩ E) = 0 := measure_mono_null Set.inter_subset_right h0
    simp [h0, hsub]
  · have htop : P E ≠ ⊤ := measure_ne_top P E
    rw [mul_assoc, mul_comm (P (A ∩ E)) (P E), ← mul_assoc, ENNReal.inv_mul_cancel h0 htop,
      one_mul]

/-- **Equation (6), matching branch** (`paper.md` line 139): when `X_j = d` on the correct-decision
event `E`, `P({X_j = d} ∩ E) = P E`. -/
theorem correct_decision_bit_prob_eq {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X_j : Ω → α} {E : Set Ω} {d : α} (hEq : ∀ ω ∈ E, X_j ω = d) :
    P ({ω | X_j ω = d} ∩ E) = P E := by
  have hset : {ω | X_j ω = d} ∩ E = E :=
    Set.inter_eq_right.mpr fun ω hω ↦ hEq ω hω
  rw [hset]

/-- **Equation (6), opposing branch** (`paper.md` line 140): when `X_j = d` on the correct-decision
event `E` and `d ≠ s`, `P({X_j = s} ∩ E) = 0`. -/
theorem correct_decision_bit_prob_ne {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X_j : Ω → α} {E : Set Ω} {d s : α} (hEq : ∀ ω ∈ E, X_j ω = d) (hne : d ≠ s) :
    P ({ω | X_j ω = s} ∩ E) = 0 := by
  have hset : {ω | X_j ω = s} ∩ E = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxs hω
    exact hne ((hEq ω hω).symm.trans hxs)
  rw [hset, measure_empty]

/-- **Equation (8)** (`paper.md` lines 151–154): Bayes' rule for the wrong-decision branch,
`P(A ∩ Eᶜ) = P[A | Eᶜ] * (1 - P(E))`. -/
theorem bayes_wrong_decision {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A E : Set Ω) (hE : MeasurableSet E) :
    P (A ∩ Eᶜ) = (P[|Eᶜ] A) * (1 - P E) := by
  rw [← prob_compl_eq_one_sub hE]
  exact bayes_correct_decision P A Eᶜ hE.compl

end MeasureDerivation

/-! ### Soleymani A Posteriori Probabilities & Extrinsic Information — Equations (9)–(12) -/

section SoleymaniFormula

/-- Soleymani a posteriori probability `P(x_j = +1 | R)` from Equation (9)
(`paper.md` lines 158–161). -/
noncomputable def soleymaniAppPlus (r σ Φ d : ℝ) : ℝ :=
  (if d = 1 then Φ else 0) + awgnBitPosteriorPlus r σ * (1 - Φ)

/-- Soleymani a posteriori probability `P(x_j = -1 | R)` from Equation (10)
(`paper.md` lines 165–168). -/
noncomputable def soleymaniAppMinus (r σ Φ d : ℝ) : ℝ :=
  (if d = -1 then Φ else 0) + awgnBitPosteriorMinus r σ * (1 - Φ)

/-- Pyndiah extrinsic information formula `ω_j = (σ^2 / 2) ln(P_+ / P_-) - r_j` from Equation (11)
(`paper.md` line 173). -/
noncomputable def pyndiahExtrinsic (r σ pPlus pMinus : ℝ) : ℝ :=
  (σ ^ 2 / 2) * Real.log (pPlus / pMinus) - r

/-- Closed-form Soleymani extrinsic information
`ω_j = d_j ((σ^2 / 2) ln((Φ + exp(2 r_j d_j / σ^2)) / (1 - Φ)) - r_j d_j)` from Equation (12)
(`paper.md` line 179). -/
noncomputable def soleymaniExtrinsic (r σ Φ d : ℝ) : ℝ :=
  d * ((σ ^ 2 / 2) * Real.log ((Φ + Real.exp (2 * r * d / σ ^ 2)) / (1 - Φ)) - r * d)

/-- Measure-theoretic bridge to **Equations (9) and (10)**: given a conditional probability measure
`P` with confidence `P E = ENNReal.ofReal Φ`, `X_j = d` on `E`, and uncoded AWGN conditional law
on `Eᶜ`, the real-valued posteriors `(P {X_j = ±1}).toReal` match `soleymaniAppPlus` and
`soleymaniAppMinus`. -/
theorem soleymani_app_from_measure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X_j : Ω → ℝ} {E : Set Ω} (hE : MeasurableSet E)
    {r σ Φ d : ℝ} (hΦ₀ : 0 ≤ Φ) (hΦ₁ : Φ < 1)
    (hConf : P E = ENNReal.ofReal Φ)
    (hEq : ∀ ω ∈ E, X_j ω = d)
    (hPlus : P[|Eᶜ] {ω | X_j ω = 1} = ENNReal.ofReal (awgnBitPosteriorPlus r σ))
    (hMinus : P[|Eᶜ] {ω | X_j ω = -1} = ENNReal.ofReal (awgnBitPosteriorMinus r σ)) :
    (P {ω | X_j ω = 1}).toReal = soleymaniAppPlus r σ Φ d ∧
      (P {ω | X_j ω = -1}).toReal = soleymaniAppMinus r σ Φ d := by
  have h1sub : (1 : ENNReal) - ENNReal.ofReal Φ = ENNReal.ofReal (1 - Φ) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hΦ₀]
  have h1sub_nonneg : 0 ≤ 1 - Φ := sub_nonneg.mpr hΦ₁.le
  constructor
  · rw [total_prob_decision_decomp P _ E hE, bayes_wrong_decision P _ E hE]
    by_cases hd : d = 1
    · subst hd
      rw [correct_decision_bit_prob_eq P hEq, hConf, hPlus, h1sub,
        ← ENNReal.ofReal_mul (awgnBitPosteriorPlus_pos r σ).le,
        ← ENNReal.ofReal_add hΦ₀ (mul_nonneg (awgnBitPosteriorPlus_pos r σ).le h1sub_nonneg),
        ENNReal.toReal_ofReal
          (add_nonneg hΦ₀ (mul_nonneg (awgnBitPosteriorPlus_pos r σ).le h1sub_nonneg))]
      simp [soleymaniAppPlus]
    · rw [correct_decision_bit_prob_ne P hEq hd, hConf, hPlus, h1sub,
        ← ENNReal.ofReal_mul (awgnBitPosteriorPlus_pos r σ).le, zero_add,
        ENNReal.toReal_ofReal (mul_nonneg (awgnBitPosteriorPlus_pos r σ).le h1sub_nonneg)]
      simp [soleymaniAppPlus, hd]
  · rw [total_prob_decision_decomp P _ E hE, bayes_wrong_decision P _ E hE]
    by_cases hd : d = -1
    · subst hd
      rw [correct_decision_bit_prob_eq P hEq, hConf, hMinus, h1sub,
        ← ENNReal.ofReal_mul (awgnBitPosteriorMinus_pos r σ).le,
        ← ENNReal.ofReal_add hΦ₀ (mul_nonneg (awgnBitPosteriorMinus_pos r σ).le h1sub_nonneg),
        ENNReal.toReal_ofReal
          (add_nonneg hΦ₀ (mul_nonneg (awgnBitPosteriorMinus_pos r σ).le h1sub_nonneg))]
      simp [soleymaniAppMinus]
    · rw [correct_decision_bit_prob_ne P hEq hd, hConf, hMinus, h1sub,
        ← ENNReal.ofReal_mul (awgnBitPosteriorMinus_pos r σ).le, zero_add,
        ENNReal.toReal_ofReal (mul_nonneg (awgnBitPosteriorMinus_pos r σ).le h1sub_nonneg)]
      simp [soleymaniAppMinus, hd]

/-- For any bipolar decision `d ∈ {-1, +1}`, the Soleymani posteriors of Equations (9) and (10)
sum to `1`. -/
theorem soleymaniAppPlus_add_minus {r σ Φ d : ℝ} (hd : d = 1 ∨ d = -1) :
    soleymaniAppPlus r σ Φ d + soleymaniAppMinus r σ Φ d = 1 := by
  have hsum := awgnBitPosteriorPlus_add_minus r σ
  rcases hd with rfl | rfl
  · unfold soleymaniAppPlus soleymaniAppMinus
    norm_num
    linear_combination (1 - Φ) * hsum
  · unfold soleymaniAppPlus soleymaniAppMinus
    norm_num
    linear_combination (1 - Φ) * hsum

/-- For `0 ≤ Φ < 1` and `d ∈ {-1, +1}`, `soleymaniAppPlus r σ Φ d` is strictly positive. -/
theorem soleymaniAppPlus_pos {r σ Φ d : ℝ} (hΦ₀ : 0 ≤ Φ) (hΦ₁ : Φ < 1) (hd : d = 1 ∨ d = -1) :
    0 < soleymaniAppPlus r σ Φ d := by
  have hpos := awgnBitPosteriorPlus_pos r σ
  have h1 : 0 < 1 - Φ := sub_pos.mpr hΦ₁
  rcases hd with rfl | rfl <;> unfold soleymaniAppPlus <;> norm_num <;> nlinarith

/-- For `0 ≤ Φ < 1` and `d ∈ {-1, +1}`, `soleymaniAppMinus r σ Φ d` is strictly positive. -/
theorem soleymaniAppMinus_pos {r σ Φ d : ℝ} (hΦ₀ : 0 ≤ Φ) (hΦ₁ : Φ < 1) (hd : d = 1 ∨ d = -1) :
    0 < soleymaniAppMinus r σ Φ d := by
  have hpos := awgnBitPosteriorMinus_pos r σ
  have h1 : 0 < 1 - Φ := sub_pos.mpr hΦ₁
  rcases hd with rfl | rfl <;> unfold soleymaniAppMinus <;> norm_num <;> nlinarith

/-- For `0 ≤ Φ < 1` and `d ∈ {-1, +1}`, `soleymaniAppPlus r σ Φ d < 1`. -/
theorem soleymaniAppPlus_lt_one {r σ Φ d : ℝ} (hΦ₀ : 0 ≤ Φ) (hΦ₁ : Φ < 1) (hd : d = 1 ∨ d = -1) :
    soleymaniAppPlus r σ Φ d < 1 := by
  linarith [soleymaniAppPlus_add_minus (r := r) (σ := σ) (Φ := Φ) hd,
    soleymaniAppMinus_pos (r := r) (σ := σ) hΦ₀ hΦ₁ hd]

/-- For `0 ≤ Φ < 1` and `d ∈ {-1, +1}`, `soleymaniAppMinus r σ Φ d < 1`. -/
theorem soleymaniAppMinus_lt_one {r σ Φ d : ℝ} (hΦ₀ : 0 ≤ Φ) (hΦ₁ : Φ < 1) (hd : d = 1 ∨ d = -1) :
    soleymaniAppMinus r σ Φ d < 1 := by
  linarith [soleymaniAppPlus_add_minus (r := r) (σ := σ) (Φ := Φ) hd,
    soleymaniAppPlus_pos (r := r) (σ := σ) hΦ₀ hΦ₁ hd]

/-- **Main Algebraic Derivation — Equation (12) from Equations (9)–(11)** (`paper.md` lines
158–180): substituting the Soleymani posteriors (9)–(10) into Pyndiah's extrinsic formula (11)
produces Equation (12) identically for all `r, σ : ℝ`, `0 ≤ Φ < 1`, and `d ∈ {-1, +1}`. -/
theorem pyndiahExtrinsic_soleymaniApp_eq {r σ Φ d : ℝ}
    (hΦ₀ : 0 ≤ Φ) (hΦ₁ : Φ < 1) (hd : d = 1 ∨ d = -1) :
    pyndiahExtrinsic r σ (soleymaniAppPlus r σ Φ d) (soleymaniAppMinus r σ Φ d) =
      soleymaniExtrinsic r σ Φ d := by
  have h1Φ : 0 < 1 - Φ := sub_pos.mpr hΦ₁
  have hexp : 0 < Real.exp (2 * r / σ ^ 2) := Real.exp_pos _
  have hplus_def : awgnBitPosteriorPlus r σ =
      Real.exp (2 * r / σ ^ 2) / (1 + Real.exp (2 * r / σ ^ 2)) := rfl
  have hminus_def : awgnBitPosteriorMinus r σ = 1 / (1 + Real.exp (2 * r / σ ^ 2)) :=
    awgnBitPosteriorMinus_eq_one_div r σ
  rcases hd with rfl | rfl
  · -- Case d = +1
    have hratio :
        soleymaniAppPlus r σ Φ 1 / soleymaniAppMinus r σ Φ 1 =
          (Φ + Real.exp (2 * r / σ ^ 2)) / (1 - Φ) := by
      unfold soleymaniAppPlus soleymaniAppMinus
      rw [hplus_def, hminus_def]
      norm_num
      field_simp [h1Φ.ne', (show 0 < 1 + Real.exp (2 * r / σ ^ 2) by positivity).ne']
      ring
    unfold pyndiahExtrinsic soleymaniExtrinsic
    rw [hratio]
    ring_nf
  · -- Case d = -1
    have hneg_exp : Real.exp (2 * r * -1 / σ ^ 2) = (Real.exp (2 * r / σ ^ 2))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    have hnum_pos : 0 < Φ + (Real.exp (2 * r / σ ^ 2))⁻¹ := by positivity
    have hratio :
        soleymaniAppPlus r σ Φ (-1) / soleymaniAppMinus r σ Φ (-1) =
          ((Φ + Real.exp (2 * r * -1 / σ ^ 2)) / (1 - Φ))⁻¹ := by
      unfold soleymaniAppPlus soleymaniAppMinus
      rw [hplus_def, hminus_def, hneg_exp]
      norm_num
      field_simp [h1Φ.ne', hexp.ne', hnum_pos.ne',
        (show 0 < 1 + Real.exp (2 * r / σ ^ 2) by positivity).ne']
      ring
    unfold pyndiahExtrinsic soleymaniExtrinsic
    rw [hratio, Real.log_inv]
    ring

/-- Manifestly signed reformulation of Equation (12): for `σ ≠ 0`, `0 ≤ Φ < 1`, and `d ∈ {-1, +1}`,
`d * ω_j = (σ^2 / 2) * ln((1 + Φ * exp(-2 r_j d_j / σ^2)) / (1 - Φ))`. -/
theorem mul_soleymaniExtrinsic_eq {r σ Φ d : ℝ} (hσ : σ ≠ 0)
    (hΦ₀ : 0 ≤ Φ) (hΦ₁ : Φ < 1) (hd : d = 1 ∨ d = -1) :
    d * soleymaniExtrinsic r σ Φ d =
      (σ ^ 2 / 2) * Real.log ((1 + Φ * Real.exp (-(2 * r * d / σ ^ 2))) / (1 - Φ)) := by
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have h1Φ : 0 < 1 - Φ := sub_pos.mpr hΦ₁
  have hexp : 0 < Real.exp (2 * r * d / σ ^ 2) := Real.exp_pos _
  have hfactor :
      (Φ + Real.exp (2 * r * d / σ ^ 2)) / (1 - Φ) =
        Real.exp (2 * r * d / σ ^ 2) *
          ((1 + Φ * Real.exp (-(2 * r * d / σ ^ 2))) / (1 - Φ)) := by
    rw [Real.exp_neg]
    field_simp [h1Φ.ne', hexp.ne']
    ring
  have hpos_inner : 0 < (1 + Φ * Real.exp (-(2 * r * d / σ ^ 2))) / (1 - Φ) := by positivity
  unfold soleymaniExtrinsic
  rw [← mul_assoc, hd2, one_mul, hfactor, Real.log_mul hexp.ne' hpos_inner.ne', Real.log_exp]
  have hcancel : (σ ^ 2 / 2) * (2 * r * d / σ ^ 2) = r * d := by
    field_simp [hσ]
  linear_combination hcancel

/-- At zero confidence `Φ = 0`, Soleymani extrinsic information vanishes identically (`ω_j = 0`). -/
theorem soleymaniExtrinsic_zero {r σ d : ℝ} (hσ : σ ≠ 0) :
    soleymaniExtrinsic r σ 0 d = 0 := by
  unfold soleymaniExtrinsic
  rw [zero_add, sub_zero, div_one, Real.log_exp]
  have hcancel : (σ ^ 2 / 2) * (2 * r * d / σ ^ 2) = r * d := by
    field_simp [hσ]
  rw [hcancel, sub_self, mul_zero]

/-- For `σ ≠ 0`, `0 ≤ Φ < 1`, and `d ∈ {-1, +1}`, Soleymani extrinsic information never opposes
the component decision `d`: `0 ≤ d * soleymaniExtrinsic r σ Φ d`. -/
theorem mul_soleymaniExtrinsic_nonneg {r σ Φ d : ℝ} (hσ : σ ≠ 0)
    (hΦ₀ : 0 ≤ Φ) (hΦ₁ : Φ < 1) (hd : d = 1 ∨ d = -1) :
    0 ≤ d * soleymaniExtrinsic r σ Φ d := by
  rw [mul_soleymaniExtrinsic_eq hσ hΦ₀ hΦ₁ hd]
  have h1Φ : 0 < 1 - Φ := sub_pos.mpr hΦ₁
  have hge1 : 1 ≤ (1 + Φ * Real.exp (-(2 * r * d / σ ^ 2))) / (1 - Φ) := by
    rw [one_le_div h1Φ]
    have hprod : 0 ≤ Φ * Real.exp (-(2 * r * d / σ ^ 2)) := by positivity
    linarith
  exact mul_nonneg (by positivity) (Real.log_nonneg hge1)

/-- For `σ ≠ 0`, positive confidence `0 < Φ < 1`, and `d ∈ {-1, +1}`, Soleymani extrinsic
information strictly reinforces the decision `d`: `0 < d * soleymaniExtrinsic r σ Φ d`. -/
theorem mul_soleymaniExtrinsic_pos {r σ Φ d : ℝ} (hσ : σ ≠ 0)
    (hΦ₀ : 0 < Φ) (hΦ₁ : Φ < 1) (hd : d = 1 ∨ d = -1) :
    0 < d * soleymaniExtrinsic r σ Φ d := by
  rw [mul_soleymaniExtrinsic_eq hσ hΦ₀.le hΦ₁ hd]
  have h1Φ : 0 < 1 - Φ := sub_pos.mpr hΦ₁
  have hgt1 : 1 < (1 + Φ * Real.exp (-(2 * r * d / σ ^ 2))) / (1 - Φ) := by
    rw [one_lt_div h1Φ]
    have hprod : 0 < Φ * Real.exp (-(2 * r * d / σ ^ 2)) := by positivity
    linarith
  exact mul_pos (by positivity) (Real.log_pos hgt1)

/-- Adding input `r` to `soleymaniExtrinsic r σ Φ d` cancels `- r * d` in Equation (12):
`d * (r + soleymaniExtrinsic r σ Φ d) = (σ^2 / 2) * ln((Φ + exp(2 r d / σ^2)) / (1 - Φ))`. -/
theorem mul_add_soleymaniExtrinsic_eq {r σ Φ d : ℝ} (hd : d = 1 ∨ d = -1) :
    d * (r + soleymaniExtrinsic r σ Φ d) =
      (σ ^ 2 / 2) * Real.log ((Φ + Real.exp (2 * r * d / σ ^ 2)) / (1 - Φ)) := by
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  unfold soleymaniExtrinsic
  rw [mul_add, ← mul_assoc, hd2, one_mul]
  ring

/-- For `σ ≠ 0` and confidence `1 / 2 ≤ Φ < 1`, the updated soft reliability
`r + soleymaniExtrinsic r σ Φ d` strictly agrees in sign with `d` regardless of the sign or
magnitude of `r`. -/
theorem mul_add_soleymaniExtrinsic_pos_of_half_le {r σ Φ d : ℝ} (hσ : σ ≠ 0)
    (hΦhalf : 1 / 2 ≤ Φ) (hΦ₁ : Φ < 1) (hd : d = 1 ∨ d = -1) :
    0 < d * (r + soleymaniExtrinsic r σ Φ d) := by
  rw [mul_add_soleymaniExtrinsic_eq hd]
  have h1Φ : 0 < 1 - Φ := sub_pos.mpr hΦ₁
  have hexp : 0 < Real.exp (2 * r * d / σ ^ 2) := Real.exp_pos _
  have hgt1 : 1 < (Φ + Real.exp (2 * r * d / σ ^ 2)) / (1 - Φ) := by
    rw [one_lt_div h1Φ]
    linarith
  exact mul_pos (by positivity) (Real.log_pos hgt1)

/-- Strict positive floor on the extrinsic magnitude: for `σ ≠ 0`, `0 < Φ < 1`, and `d ∈ {-1, +1}`,
`d * ω_j > (σ^2 / 2) * ln(1 / (1 - Φ))`. -/
theorem mul_soleymaniExtrinsic_gt_log_inv_one_sub {r σ Φ d : ℝ} (hσ : σ ≠ 0)
    (hΦ₀ : 0 < Φ) (hΦ₁ : Φ < 1) (hd : d = 1 ∨ d = -1) :
    (σ ^ 2 / 2) * Real.log (1 / (1 - Φ)) < d * soleymaniExtrinsic r σ Φ d := by
  rw [mul_soleymaniExtrinsic_eq hσ hΦ₀.le hΦ₁ hd]
  have h1Φ : 0 < 1 - Φ := sub_pos.mpr hΦ₁
  have hlt : 1 / (1 - Φ) < (1 + Φ * Real.exp (-(2 * r * d / σ ^ 2))) / (1 - Φ) := by
    rw [div_lt_div_iff_of_pos_right h1Φ]
    have hprod : 0 < Φ * Real.exp (-(2 * r * d / σ ^ 2)) := by positivity
    linarith
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) hlt) (by positivity)

/-- **Bipolar sign-flip equivariance of Equation (12)**: multiplying both the channel observation
`r` and the decision `d` by `s ∈ {-1, +1}` multiplies `soleymaniExtrinsic` by `s`. -/
theorem soleymaniExtrinsic_mul_bipolar {s r σ Φ d : ℝ} (hs : s = 1 ∨ s = -1) :
    soleymaniExtrinsic (s * r) σ Φ (s * d) = s * soleymaniExtrinsic r σ Φ d := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hrd : s * r * (s * d) = r * d := by
    calc s * r * (s * d) = (s * s) * (r * d) := by ring
      _ = r * d := by rw [hs2, one_mul]
  unfold soleymaniExtrinsic
  have h2 : 2 * (s * r) * (s * d) = 2 * r * d := by
    calc 2 * (s * r) * (s * d) = 2 * (s * r * (s * d)) := by ring
      _ = 2 * r * d := by rw [hrd]; ring
  rw [h2, hrd]
  ring

/-- Odd symmetry of Equation (12): negating both `r` and `d` negates the extrinsic output. -/
theorem soleymaniExtrinsic_neg (r σ Φ d : ℝ) :
    soleymaniExtrinsic (-r) σ Φ (-d) = -soleymaniExtrinsic r σ Φ d := by
  simpa using soleymaniExtrinsic_mul_bipolar (s := -1) (r := r) (σ := σ) (Φ := Φ) (d := d)
    (Or.inr rfl)

/-- **Strict monotonicity in confidence `Φ`**: for fixed `r`, `σ ≠ 0`, and `d ∈ {-1, +1}`,
increasing confidence `0 ≤ Φ₁ < Φ₂ < 1` strictly increases the signed extrinsic magnitude
`d * soleymaniExtrinsic r σ Φ d`. -/
theorem mul_soleymaniExtrinsic_strictMono_conf {r σ d Φ₁ Φ₂ : ℝ} (hσ : σ ≠ 0)
    (hΦ₁₀ : 0 ≤ Φ₁) (hlt : Φ₁ < Φ₂) (hΦ₂₁ : Φ₂ < 1) (hd : d = 1 ∨ d = -1) :
    d * soleymaniExtrinsic r σ Φ₁ d < d * soleymaniExtrinsic r σ Φ₂ d := by
  have hΦ₁₁ : Φ₁ < 1 := hlt.trans hΦ₂₁
  have hΦ₂₀ : 0 ≤ Φ₂ := hΦ₁₀.trans hlt.le
  rw [mul_soleymaniExtrinsic_eq hσ hΦ₁₀ hΦ₁₁ hd, mul_soleymaniExtrinsic_eq hσ hΦ₂₀ hΦ₂₁ hd]
  have h1 : 0 < 1 - Φ₁ := sub_pos.mpr hΦ₁₁
  have h2 : 0 < 1 - Φ₂ := sub_pos.mpr hΦ₂₁
  have he : 0 < Real.exp (-(2 * r * d / σ ^ 2)) := Real.exp_pos _
  have hfrac :
      (1 + Φ₁ * Real.exp (-(2 * r * d / σ ^ 2))) / (1 - Φ₁) <
        (1 + Φ₂ * Real.exp (-(2 * r * d / σ ^ 2))) / (1 - Φ₂) := by
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) hfrac) (by positivity)

/-- **Strict anti-monotonicity in channel agreement `r * d`**: for `σ ≠ 0` and `0 < Φ < 1`, if
`r₁ * d₁ < r₂ * d₂` then `d₂ * ω₂ < d₁ * ω₁` (stronger extrinsic correction is supplied where the
channel observation disagreed more with the component decision). -/
theorem mul_soleymaniExtrinsic_strictAnti_agreement {r₁ r₂ σ Φ d₁ d₂ : ℝ} (hσ : σ ≠ 0)
    (hΦ₀ : 0 < Φ) (hΦ₁ : Φ < 1) (hd₁ : d₁ = 1 ∨ d₁ = -1) (hd₂ : d₂ = 1 ∨ d₂ = -1)
    (hagree : r₁ * d₁ < r₂ * d₂) :
    d₂ * soleymaniExtrinsic r₂ σ Φ d₂ < d₁ * soleymaniExtrinsic r₁ σ Φ d₁ := by
  rw [mul_soleymaniExtrinsic_eq hσ hΦ₀.le hΦ₁ hd₁, mul_soleymaniExtrinsic_eq hσ hΦ₀.le hΦ₁ hd₂]
  have h1Φ : 0 < 1 - Φ := sub_pos.mpr hΦ₁
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hexp_lt : Real.exp (-(2 * r₂ * d₂ / σ ^ 2)) < Real.exp (-(2 * r₁ * d₁ / σ ^ 2)) := by
    apply Real.exp_strictMono
    have hdiv : 2 * r₁ * d₁ / σ ^ 2 < 2 * r₂ * d₂ / σ ^ 2 := by
      rw [div_lt_div_iff_of_pos_right hσ2]
      linarith
    linarith
  have hfrac :
      (1 + Φ * Real.exp (-(2 * r₂ * d₂ / σ ^ 2))) / (1 - Φ) <
        (1 + Φ * Real.exp (-(2 * r₁ * d₁ / σ ^ 2))) / (1 - Φ) := by
    rw [div_lt_div_iff_of_pos_right h1Φ]
    nlinarith
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) hfrac) (by positivity)

end SoleymaniFormula

/-! ### Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Concrete non-degenerate witness for Section 3: verifies destructive distance decomposition on
a 4-bit vector with mixed constructive/destructive noise, Gaussian Bayes derivation of Equation (7),
Equation (12) equality for both `d = +1` and `d = -1`, and strict positive extrinsic reinforcement
at `r = 1/2`, `σ = 1`, `Φ = 1/2`. -/
theorem soleymaniSoftOutput_nonvacuity_witness :
    let r : Fin 4 → ℝ := ![1.5, 0.5, -0.5, -1.5]
    let d : Fin 4 → ℝ := ![1, 1, 1, -1]
    destructiveDist r d = 2.5 ∧
      destructiveDist r d + constructiveDist r d = sqEuclideanDist r d ∧
      pyndiahExtrinsic (1 / 2) 1 (soleymaniAppPlus (1 / 2) 1 (1 / 2) 1)
        (soleymaniAppMinus (1 / 2) 1 (1 / 2) 1) = soleymaniExtrinsic (1 / 2) 1 (1 / 2) 1 ∧
      pyndiahExtrinsic (1 / 2) 1 (soleymaniAppPlus (1 / 2) 1 (1 / 2) (-1))
        (soleymaniAppMinus (1 / 2) 1 (1 / 2) (-1)) = soleymaniExtrinsic (1 / 2) 1 (1 / 2) (-1) ∧
      0 < soleymaniExtrinsic (1 / 2) 1 (1 / 2) 1 ∧
      soleymaniExtrinsic (1 / 2) 1 (1 / 2) (-1) < 0 := by
  refine ⟨?_, destructiveDist_add_constructiveDist _ _,
    pyndiahExtrinsic_soleymaniApp_eq (by norm_num) (by norm_num) (Or.inl rfl),
    pyndiahExtrinsic_soleymaniApp_eq (by norm_num) (by norm_num) (Or.inr rfl), ?_, ?_⟩
  · classical
    unfold destructiveDist destructiveSet
    rw [Finset.sum_filter, Fin.sum_univ_four]
    norm_num
  · simpa using mul_soleymaniExtrinsic_pos (r := 1 / 2) (σ := 1) (Φ := 1 / 2) (d := 1)
      one_ne_zero (by norm_num) (by norm_num) (Or.inl rfl)
  · have hpos := mul_soleymaniExtrinsic_pos (r := 1 / 2) (σ := 1) (Φ := 1 / 2) (d := -1)
      one_ne_zero (by norm_num) (by norm_num) (Or.inr rfl)
    linarith

/-- Non-vacuity witness for `soleymani_app_from_measure`: a concrete 3-outcome probability
measure at `r = 1/2`, `σ = 1`, `Φ = 1/2`, `d = 1` jointly satisfies every hypothesis and conclusion
of `soleymani_app_from_measure`. -/
theorem soleymani_app_from_measure_witness :
    ∃ (P : Measure (Fin 3)) (_ : IsProbabilityMeasure P) (X_j : Fin 3 → ℝ) (E : Set (Fin 3)),
      MeasurableSet E ∧
      P E = ENNReal.ofReal (1 / 2) ∧
      (∀ ω ∈ E, X_j ω = 1) ∧
      P[|Eᶜ] {ω | X_j ω = 1} = ENNReal.ofReal (awgnBitPosteriorPlus (1 / 2) 1) ∧
      P[|Eᶜ] {ω | X_j ω = -1} = ENNReal.ofReal (awgnBitPosteriorMinus (1 / 2) 1) ∧
      (P {ω | X_j ω = 1}).toReal = soleymaniAppPlus (1 / 2) 1 (1 / 2) 1 ∧
      (P {ω | X_j ω = -1}).toReal = soleymaniAppMinus (1 / 2) 1 (1 / 2) 1 := by
  let p₀ : ENNReal := ENNReal.ofReal (1 / 2)
  let p₁ : ENNReal := ENNReal.ofReal ((1 / 2) * awgnBitPosteriorPlus (1 / 2) 1)
  let p₂ : ENNReal := ENNReal.ofReal ((1 / 2) * awgnBitPosteriorMinus (1 / 2) 1)
  let P : Measure (Fin 3) :=
    p₀ • Measure.dirac 0 + p₁ • Measure.dirac 1 + p₂ • Measure.dirac 2
  have hsum : p₀ + p₁ + p₂ = 1 := by
    have hp1 : 0 ≤ (1 / 2 : ℝ) * awgnBitPosteriorPlus (1 / 2) 1 :=
      mul_nonneg (by norm_num) (awgnBitPosteriorPlus_pos _ _).le
    have hp2 : 0 ≤ (1 / 2 : ℝ) * awgnBitPosteriorMinus (1 / 2) 1 :=
      mul_nonneg (by norm_num) (awgnBitPosteriorMinus_pos _ _).le
    have hadd := awgnBitPosteriorPlus_add_minus (1 / 2) 1
    dsimp [p₀, p₁, p₂]
    rw [← ENNReal.ofReal_add (by norm_num) hp1, ← ENNReal.ofReal_add (by positivity) hp2,
      ← ENNReal.ofReal_one]
    congr 1
    linarith
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one]
    exact hsum⟩
  let X_j : Fin 3 → ℝ := ![1, 1, -1]
  let E : Set (Fin 3) := {0}
  have hE : MeasurableSet E := measurableSet_singleton 0
  have hPE : P E = ENNReal.ofReal (1 / 2) := by
    simp [P, E, p₀]
  have hEq : ∀ ω ∈ E, X_j ω = 1 := by
    intro ω hω
    rw [Set.mem_singleton_iff.mp hω]
    rfl
  have hEc : P Eᶜ = ENNReal.ofReal (1 / 2) := by
    have := hP
    rw [prob_compl_eq_one_sub hE, hPE, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
    norm_num
  have hPlus : P[|Eᶜ] {ω | X_j ω = 1} = ENNReal.ofReal (awgnBitPosteriorPlus (1 / 2) 1) := by
    have hset : {ω : Fin 3 | X_j ω = 1} ∩ Eᶜ = {1} := by
      ext i
      fin_cases i <;> simp [X_j, E]; norm_num
    rw [ProbabilityTheory.cond_apply hE.compl, Set.inter_comm, hset, hEc]
    have hP1 : P {1} = ENNReal.ofReal ((1 / 2) * awgnBitPosteriorPlus (1 / 2) 1) := by
      simp [P, p₁]
    rw [hP1, ENNReal.ofReal_mul (by norm_num), ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) ENNReal.ofReal_ne_top, one_mul]
  have hMinus : P[|Eᶜ] {ω | X_j ω = -1} = ENNReal.ofReal (awgnBitPosteriorMinus (1 / 2) 1) := by
    have hset : {ω : Fin 3 | X_j ω = -1} ∩ Eᶜ = {2} := by
      ext i
      fin_cases i <;> simp [X_j, E]; norm_num
    rw [ProbabilityTheory.cond_apply hE.compl, Set.inter_comm, hset, hEc]
    have hP2 : P {2} = ENNReal.ofReal ((1 / 2) * awgnBitPosteriorMinus (1 / 2) 1) := by
      simp [P, p₂]
    rw [hP2, ENNReal.ofReal_mul (by norm_num), ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) ENNReal.ofReal_ne_top, one_mul]
  have hApp := soleymani_app_from_measure P hE (by norm_num) (by norm_num) hPE hEq hPlus hMinus
  exact ⟨P, hP, X_j, E, hE, hPE, hEq, hPlus, hMinus, hApp.1, hApp.2⟩

end Witness

end Papers.arxiv_1211_2960
