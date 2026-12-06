module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gray, Andrew Vogt, "The Mean:
   Axiomatics, Generalizations, Applications", arXiv:1210.3908 (v2),
   https://arxiv.org/abs/1210.3908. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Entropy, Jaynes' Maximum Entropy Principle, and Quantum Mean–Variance Domains

Formalization of Sections 6 and 7 ("Entropy" and "Quantum Issues",
`main.tex` lines 1157–1442) of John E. Gray and Andrew Vogt,
*The Mean: Axiomatics, Generalizations, Applications* (`arXiv:1210.3908v2`).

## Main declarations

- **Section 6 — Finite-state classical observables and Shannon entropy**:
  - `IsProbVec`, `uniformProbVec`, `finiteExpectation`, `shannonEntropyVec`,
    `shannonEntropyVecBase`, and `probVecMeasure`.
  - `shannonEntropyReal_probVecMeasure_eq`: bridge to `InformationTheory.shannonEntropyReal` from
    `PaperLib.InformationTheory.Entropy.Shannon`.
  - `shannonEntropyVec_nonneg`, `shannonEntropyVec_le_log_card`, `shannonEntropyVec_eq_zero_iff`,
    `shannonEntropyVec_uniformProbVec`, `shannonEntropyVec_eq_log_card_iff`.
  - `not_exists_classicalObservable_eq_shannonEntropy`: on any finite state space with at least two
    states, Shannon entropy is not the expected value of any fixed classical observable.
- **Section 6 — Jaynes' Maximum Entropy Principle**:
  - `gibbsPartition`, `gibbsProbVec`, `isProbVec_gibbsProbVec`.
  - `jaynes_max_entropy_le` and `jaynes_max_entropy_eq_iff`: Gibbs distributions uniquely maximize
    Shannon entropy subject to linear moment constraints on classical observables.
  - `hasDerivAt_neg_log_gibbsPartition`: partial derivative of `-Real.log (gibbsPartition g β)`
    with respect to `β j` equals the Gibbs expectation `finiteExpectation (gibbsProbVec g β) (g j)`.
- **Section 7 — Quantum spectral distributions, mean, variance, and domain separation**:
  - `quantumSpectralMeasure`, `quantumSpectralMeasure_apply`,
    `isProbabilityMeasure_quantumSpectralMeasure`,
    `mem_domain_iff_integrable_sq_quantumSpectralMeasure`.
  - `quantumMean`, `quantumVariance`, `quantumMean_eq_re_inner`, `quantumVariance_eq_norm_sq`.
  - `memPosSqrtDomain`, `memNegSqrtDomain`, `mem_pos_and_neg_sqrt_domain_iff_integrable`,
    `quantumMean_eq_sub_pos_neg_sqrt`, `domain_subset_pos_and_neg_sqrt_domain`.
  - `exists_quantum_finite_mean_infinite_variance`: explicit unbounded self-adjoint operator on
    `lp (fun _ : ℕ ↦ ℂ) 2` and unit state vector having finite quantum mean (lying in both positive
    and negative square-root domains) yet outside the operator domain (infinite variance).

## Source correspondence

From `main.tex` (`arXiv:1210.3908v2`, Sections 6 and 7):
- Event probability as indicator expectation (lines 1163–1165):
  `finiteExpectation_indicator_eq_sum`.
- Probability vectors, expected values, natural-log and base-`b` Shannon entropy, bounds, and
  extremizers (lines 1180–1197): `IsProbVec`, `uniformProbVec`, `finiteExpectation`,
  `shannonEntropyVec`, `shannonEntropyVecBase`, `shannonEntropyVec_nonneg`,
  `shannonEntropyVec_le_log_card`, `shannonEntropyVec_eq_zero_iff`,
  `shannonEntropyVec_uniformProbVec`, `shannonEntropyVec_eq_log_card_iff`.
- Non-representability of entropy as a classical observable (lines 1198–1205):
  `not_exists_classicalObservable_eq_shannonEntropy`.
- Jaynes' Maximum Entropy Principle and Gibbs partition derivative (lines 1207–1238):
  `gibbsPartition`, `gibbsProbVec`, `isProbVec_gibbsProbVec`, `jaynes_max_entropy_le`,
  `jaynes_max_entropy_eq_iff`, `hasDerivAt_neg_log_gibbsPartition`.
- Quantum spectral measure, mean, variance, and domain characterization (lines 1288–1385):
  `quantumSpectralMeasure`, `quantumSpectralMeasure_apply`,
  `isProbabilityMeasure_quantumSpectralMeasure`,
  `mem_domain_iff_integrable_sq_quantumSpectralMeasure`, `quantumMean`, `quantumVariance`,
  `quantumMean_eq_re_inner`, `quantumVariance_eq_norm_sq`.
- Positive and negative square-root domains and finite-mean / infinite-variance separation on
  `ℓ²(ℕ)` (lines 1387–1428): `memPosSqrtDomain`, `memNegSqrtDomain`,
  `mem_pos_and_neg_sqrt_domain_iff_integrable`, `quantumMean_eq_sub_pos_neg_sqrt`,
  `domain_subset_pos_and_neg_sqrt_domain`, `exists_quantum_finite_mean_infinite_variance`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1210_3908

/-! ### Section 6: Finite-state classical observables and Shannon entropy -/

section FiniteEntropy

/-- A real-valued weight vector `p : S → ℝ` on a finite state space `S` is a probability vector
when its entries are nonnegative and sum to `1`. -/
def IsProbVec {S : Type*} [Fintype S] (p : S → ℝ) : Prop :=
  (∀ i : S, 0 ≤ p i) ∧ ∑ i : S, p i = 1

/-- Definitional unfolding of `IsProbVec`. -/
theorem isProbVec_def {S : Type*} [Fintype S] (p : S → ℝ) :
    IsProbVec p ↔ (∀ i : S, 0 ≤ p i) ∧ ∑ i : S, p i = 1 := Iff.rfl

theorem IsProbVec.nonneg {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsProbVec p) (i : S) :
    0 ≤ p i := hp.1 i

theorem IsProbVec.sum_eq_one {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsProbVec p) :
    ∑ i : S, p i = 1 := hp.2

theorem IsProbVec.le_one {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsProbVec p) (i : S) :
    p i ≤ 1 := by
  calc
    p i ≤ ∑ j : S, p j :=
      Finset.single_le_sum (fun j _ ↦ hp.nonneg j) (Finset.mem_univ i)
    _ = 1 := hp.sum_eq_one

/-- Dirac probability vector concentrated at `i₀ : S`. -/
theorem isProbVec_single {S : Type*} [Fintype S] [DecidableEq S] (i₀ : S) :
    IsProbVec (Pi.single i₀ (1 : ℝ)) := by
  refine ⟨fun i ↦ ?_, by simp⟩
  by_cases hi : i = i₀ <;> simp [hi]

/-- Uniform probability vector `i ↦ |S|⁻¹` on a finite state space `S`. -/
def uniformProbVec (S : Type*) [Fintype S] : S → ℝ :=
  fun _ ↦ (Fintype.card S : ℝ)⁻¹

/-- Definitional unfolding of `uniformProbVec`. -/
theorem uniformProbVec_def (S : Type*) [Fintype S] :
    uniformProbVec S = fun _ ↦ (Fintype.card S : ℝ)⁻¹ := by rfl

/-- Pointwise evaluation of `uniformProbVec S`. -/
@[simp, grind =] theorem uniformProbVec_apply (S : Type*) [Fintype S] (i : S) :
    uniformProbVec S i = (Fintype.card S : ℝ)⁻¹ := by rfl

/-- `uniformProbVec S` is a probability vector on any finite nonempty type `S`. -/
theorem isProbVec_uniformProbVec (S : Type*) [Fintype S] [Nonempty S] :
    IsProbVec (uniformProbVec S) := by
  refine ⟨fun _ ↦ inv_nonneg.2 (Nat.cast_nonneg _), ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Classical expected value `∑ i, p i * f i` of a classical observable `f : S → ℝ` with respect to
a weight vector `p : S → ℝ`. -/
def finiteExpectation {S : Type*} [Fintype S] (p f : S → ℝ) : ℝ :=
  ∑ i : S, p i * f i

/-- Definitional unfolding of `finiteExpectation`. -/
theorem finiteExpectation_def {S : Type*} [Fintype S] (p f : S → ℝ) :
    finiteExpectation p f = ∑ i : S, p i * f i := by rfl

/-- Expectation of a constant observable `c` under a probability vector equals `c`. -/
theorem finiteExpectation_const_right {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsProbVec p)
    (c : ℝ) : finiteExpectation p (fun _ ↦ c) = c := by
  rw [finiteExpectation_def, ← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- Additivity of `finiteExpectation` in the observable. -/
theorem finiteExpectation_add_right {S : Type*} [Fintype S] (p f g : S → ℝ) :
    finiteExpectation p (f + g) = finiteExpectation p f + finiteExpectation p g := by
  simp [finiteExpectation_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `finiteExpectation` in the observable. -/
theorem finiteExpectation_smul_right {S : Type*} [Fintype S] (p : S → ℝ) (c : ℝ) (f : S → ℝ) :
    finiteExpectation p (c • f) = c * finiteExpectation p f := by
  simp only [finiteExpectation_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Expectation of a Dirac probability vector evaluates the observable at the point mass. -/
@[simp] theorem finiteExpectation_single_left {S : Type*} [Fintype S] [DecidableEq S]
    (i₀ : S) (f : S → ℝ) :
    finiteExpectation (Pi.single i₀ (1 : ℝ)) f = f i₀ := by
  rw [finiteExpectation_def, Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact False.elim (h (Finset.mem_univ i₀))

/-- The probability of a subset `B : Finset S` equals the expected value of its indicator
observable (`P(B) = E_P(χ_B)`). -/
theorem finiteExpectation_indicator_eq_sum {S : Type*} [Fintype S] (p : S → ℝ) (B : Finset S) :
    finiteExpectation p ((B : Set S).indicator 1) = ∑ i ∈ B, p i := by
  classical
  rw [finiteExpectation_def, ← Finset.sum_subset (Finset.subset_univ B)]
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_coe.2 hi]
  · intro i _ hi; simp [Finset.mem_coe.not.2 hi]

/-- Natural-logarithm Shannon entropy `H(p) = -∑ i, p i * log (p i)` of a probability vector `p`. -/
def shannonEntropyVec {S : Type*} [Fintype S] (p : S → ℝ) : ℝ :=
  -∑ i : S, p i * Real.log (p i)

/-- Definitional unfolding of `shannonEntropyVec`. -/
theorem shannonEntropyVec_def {S : Type*} [Fintype S] (p : S → ℝ) :
    shannonEntropyVec p = -∑ i : S, p i * Real.log (p i) := by rfl

/-- `shannonEntropyVec p` rewritten in terms of `Real.negMulLog`. -/
theorem shannonEntropyVec_eq_sum_negMulLog {S : Type*} [Fintype S] (p : S → ℝ) :
    shannonEntropyVec p = ∑ i : S, Real.negMulLog (p i) := by
  simp [shannonEntropyVec_def, Real.negMulLog, Finset.sum_neg_distrib]

/-- Base-`b` Shannon entropy `H_b(p) = H(p) / log b` (with `b = 2` measuring bits). -/
def shannonEntropyVecBase {S : Type*} [Fintype S] (b : ℝ) (p : S → ℝ) : ℝ :=
  shannonEntropyVec p / Real.log b

/-- Definitional unfolding of `shannonEntropyVecBase`. -/
theorem shannonEntropyVecBase_def {S : Type*} [Fintype S] (b : ℝ) (p : S → ℝ) :
    shannonEntropyVecBase b p = shannonEntropyVec p / Real.log b := by rfl

/-- Base-`e` Shannon entropy agrees with natural-logarithm Shannon entropy. -/
@[simp] theorem shannonEntropyVecBase_exp_one {S : Type*} [Fintype S] (p : S → ℝ) :
    shannonEntropyVecBase (Real.exp 1) p = shannonEntropyVec p := by
  simp [shannonEntropyVecBase_def]

/-- Atomic discrete measure associated with a real weight vector `p : S → ℝ`. -/
def probVecMeasure {S : Type*} [MeasurableSpace S] (p : S → ℝ) : Measure S :=
  Measure.sum (fun i : S ↦ ENNReal.ofReal (p i) • Measure.dirac i)

/-- Definitional unfolding of `probVecMeasure`. -/
theorem probVecMeasure_def {S : Type*} [MeasurableSpace S] (p : S → ℝ) :
    probVecMeasure p = Measure.sum (fun i : S ↦ ENNReal.ofReal (p i) • Measure.dirac i) := by rfl

private lemma probVecMeasure_singleton {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (p : S → ℝ) (i : S) :
    probVecMeasure p {i} = ENNReal.ofReal (p i) := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [probVecMeasure_def, Measure.sum_apply _ (measurableSet_singleton i), tsum_fintype,
    Finset.sum_eq_single i]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton i)]
  · intro j _ hji
    have hji' : j ∉ ({i} : Set S) := by simp [hji]
    rw [smul_apply, Measure.dirac_apply' j (measurableSet_singleton i),
      Set.indicator_of_notMem hji']
    simp
  · intro h; exact False.elim (h (Finset.mem_univ i))

private lemma probVecMeasure_real_singleton {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {p : S → ℝ} (hp : ∀ i : S, 0 ≤ p i) (i : S) :
    (probVecMeasure p).real {i} = p i := by
  rw [Measure.real, probVecMeasure_singleton, ENNReal.toReal_ofReal (hp i)]

/-- `probVecMeasure p` is a probability measure whenever `IsProbVec p`. -/
theorem isProbabilityMeasure_probVecMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    {p : S → ℝ} (hp : IsProbVec p) :
    IsProbabilityMeasure (probVecMeasure p) := by
  refine ⟨?_⟩
  rw [probVecMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hp.nonneg i, hp.sum_eq_one, ENNReal.ofReal_one]

/-- Bridge between `shannonEntropyVec` and `InformationTheory.shannonEntropyReal` from
`PaperLib.InformationTheory.Entropy.Shannon`. -/
theorem shannonEntropyReal_probVecMeasure_eq {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {p : S → ℝ} (hp : ∀ i : S, 0 ≤ p i) :
    InformationTheory.shannonEntropyReal (probVecMeasure p) = shannonEntropyVec p := by
  rw [InformationTheory.shannonEntropyReal_def, shannonEntropyVec_eq_sum_negMulLog]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [probVecMeasure_real_singleton hp i]

/-- Shannon entropy of any finite probability vector is nonnegative. -/
theorem shannonEntropyVec_nonneg {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsProbVec p) :
    0 ≤ shannonEntropyVec p := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (probVecMeasure p) := isProbabilityMeasure_probVecMeasure hp
  rw [← shannonEntropyReal_probVecMeasure_eq hp.1]
  exact InformationTheory.shannonEntropyReal_nonneg (probVecMeasure p)

/-- Shannon entropy of any probability vector on `S` is bounded above by
`Real.log (Fintype.card S)`. -/
theorem shannonEntropyVec_le_log_card {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsProbVec p) :
    shannonEntropyVec p ≤ Real.log (Fintype.card S) := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (probVecMeasure p) := isProbabilityMeasure_probVecMeasure hp
  rw [← shannonEntropyReal_probVecMeasure_eq hp.1]
  exact InformationTheory.shannonEntropyReal_le_log_card (probVecMeasure p)

/-- Shannon entropy of a probability vector vanishes if and only if it is concentrated at a single
state. -/
theorem shannonEntropyVec_eq_zero_iff {S : Type*} [Fintype S] [DecidableEq S]
    {p : S → ℝ} (hp : IsProbVec p) :
    shannonEntropyVec p = 0 ↔ ∃ i₀ : S, p = Pi.single i₀ 1 := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (probVecMeasure p) := isProbabilityMeasure_probVecMeasure hp
  rw [← shannonEntropyReal_probVecMeasure_eq hp.1,
    InformationTheory.shannonEntropyReal_eq_zero_iff]
  refine exists_congr fun i₀ ↦ ⟨fun hμ ↦ funext fun i ↦ ?_, fun hp_eq ↦ ?_⟩
  · have hi := congrArg (fun μ : Measure S ↦ μ.real {i}) hμ
    rw [probVecMeasure_real_singleton hp.1 i] at hi
    by_cases h : i = i₀
    · subst h
      simp only [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton i),
        Set.mem_singleton_iff, Set.indicator_of_mem, Pi.single_eq_same, Pi.one_apply,
        ENNReal.toReal_one] at hi ⊢
      exact hi
    · have hnot : i₀ ∉ ({i} : Set S) := by simp [Ne.symm h]
      simp only [Measure.real, Measure.dirac_apply' i₀ (measurableSet_singleton i),
        Set.indicator_of_notMem hnot, ENNReal.toReal_zero, Pi.single_eq_of_ne h] at hi ⊢
      exact hi
  · ext s _
    rw [probVecMeasure_def, Measure.sum_apply _ (show MeasurableSet s from trivial),
      tsum_fintype, Finset.sum_eq_single i₀]
    · simp [hp_eq]
    · intro j _ hji; simp [hp_eq, hji]
    · intro h; exact False.elim (h (Finset.mem_univ i₀))

/-- Shannon entropy of the uniform distribution `uniformProbVec S` equals
`Real.log (Fintype.card S)`. -/
theorem shannonEntropyVec_uniformProbVec (S : Type*) [Fintype S] [Nonempty S] :
    shannonEntropyVec (uniformProbVec S) = Real.log (Fintype.card S) := by
  simp [shannonEntropyVec_def, uniformProbVec_apply, Finset.sum_const, nsmul_eq_mul, Real.log_inv]

/-- Shannon entropy of a probability vector attains `Real.log (Fintype.card S)` if and only if
`p = uniformProbVec S`. -/
theorem shannonEntropyVec_eq_log_card_iff {S : Type*} [Fintype S] [Nonempty S]
    {p : S → ℝ} (hp : IsProbVec p) :
    shannonEntropyVec p = Real.log (Fintype.card S) ↔ p = uniformProbVec S := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (probVecMeasure p) := isProbabilityMeasure_probVecMeasure hp
  rw [← shannonEntropyReal_probVecMeasure_eq hp.1,
    InformationTheory.shannonEntropyReal_eq_log_card_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := congrArg ENNReal.toReal (h i)
    rwa [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Measure.real,
      probVecMeasure_real_singleton hp.1 i] at hi
  · rw [h, probVecMeasure_singleton, uniformProbVec_apply,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]

/-- **Entropy is not a classical observable** (Section 6, lines 1198–1205): on any finite state
space `S` with at least two states, there is no state-independent function `f : S → ℝ` whose
classical expectation `finiteExpectation p f` equals `shannonEntropyVec p` for all probability
vectors `p`. -/
theorem not_exists_classicalObservable_eq_shannonEntropy {S : Type*} [Fintype S]
    (hcard : 2 ≤ Fintype.card S) :
    ¬ ∃ f : S → ℝ, ∀ p : S → ℝ, IsProbVec p →
      shannonEntropyVec p = finiteExpectation p f := by
  classical
  rintro ⟨f, hf⟩
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.1 (lt_of_lt_of_le Nat.one_lt_two hcard)
  have h0 : f i₀ = 0 := by
    have h := hf (Pi.single i₀ 1) (isProbVec_single i₀)
    rw [finiteExpectation_single_left,
      (shannonEntropyVec_eq_zero_iff (isProbVec_single i₀)).2 ⟨i₀, rfl⟩] at h
    exact h.symm
  have h1 : f i₁ = 0 := by
    have h := hf (Pi.single i₁ 1) (isProbVec_single i₁)
    rw [finiteExpectation_single_left,
      (shannonEntropyVec_eq_zero_iff (isProbVec_single i₁)).2 ⟨i₁, rfl⟩] at h
    exact h.symm
  let pMid : S → ℝ := fun i ↦ if i = i₀ ∨ i = i₁ then (1 / 2 : ℝ) else 0
  have hpMid : IsProbVec pMid := by
    refine ⟨fun i ↦ by dsimp only [pMid]; split_ifs <;> norm_num, ?_⟩
    have hsum : ∑ i : S, pMid i = pMid i₀ + pMid i₁ := by
      rw [← Finset.sum_subset (s₁ := ({i₀, i₁} : Finset S)) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [pMid, hi.1, hi.2]
    rw [hsum]
    simp only [pMid, true_or, or_true, ↓reduceIte]
    norm_num
  have hExpZero : finiteExpectation pMid f = 0 := by
    rw [finiteExpectation_def,
      ← Finset.sum_subset (s₁ := ({i₀, i₁} : Finset S)) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne, h0, h1]; ring
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [pMid, hi.1, hi.2]
  have hEntPos : shannonEntropyVec pMid = Real.log 2 := by
    rw [shannonEntropyVec_def,
      ← Finset.sum_subset (s₁ := ({i₀, i₁} : Finset S)) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
      have hp0 : pMid i₀ = 1 / 2 := by simp [pMid]
      have hp1 : pMid i₁ = 1 / 2 := by simp [pMid]
      rw [hp0, hp1, one_div, Real.log_inv]; ring
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [pMid, hi.1, hi.2]
  have heq := hf pMid hpMid
  rw [hEntPos, hExpZero] at heq
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' heq

/-! ### Section 6: Jaynes' Maximum Entropy Principle -/

/-- Partition function `Z(β) = ∑ i, exp (-∑ j, β j * g j i)` for observables `g` and Lagrange
multipliers `β`. -/
def gibbsPartition {S : Type*} [Fintype S] {k : ℕ}
    (g : Fin k → S → ℝ) (β : Fin k → ℝ) : ℝ :=
  ∑ i : S, Real.exp (-∑ j : Fin k, β j * g j i)

/-- Definitional unfolding of `gibbsPartition`. -/
theorem gibbsPartition_def {S : Type*} [Fintype S] {k : ℕ}
    (g : Fin k → S → ℝ) (β : Fin k → ℝ) :
    gibbsPartition g β = ∑ i : S, Real.exp (-∑ j : Fin k, β j * g j i) := by rfl

/-- On a nonempty finite state space `S`, `gibbsPartition g β` is strictly positive. -/
theorem gibbsPartition_pos {S : Type*} [Fintype S] [Nonempty S] {k : ℕ}
    (g : Fin k → S → ℝ) (β : Fin k → ℝ) :
    0 < gibbsPartition g β := by
  rw [gibbsPartition_def]
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Gibbs / maximum-entropy probability vector
`p_i = exp (-∑ j, β j * g j i) / gibbsPartition g β`. -/
def gibbsProbVec {S : Type*} [Fintype S] {k : ℕ}
    (g : Fin k → S → ℝ) (β : Fin k → ℝ) (i : S) : ℝ :=
  Real.exp (-∑ j : Fin k, β j * g j i) / gibbsPartition g β

/-- Definitional unfolding of `gibbsProbVec`. -/
theorem gibbsProbVec_def {S : Type*} [Fintype S] {k : ℕ}
    (g : Fin k → S → ℝ) (β : Fin k → ℝ) :
    gibbsProbVec g β =
      fun i ↦ Real.exp (-∑ j : Fin k, β j * g j i) / gibbsPartition g β := by rfl

/-- Pointwise evaluation of `gibbsProbVec g β`. -/
@[simp, grind =] theorem gibbsProbVec_apply {S : Type*} [Fintype S] {k : ℕ}
    (g : Fin k → S → ℝ) (β : Fin k → ℝ) (i : S) :
    gibbsProbVec g β i = Real.exp (-∑ j : Fin k, β j * g j i) / gibbsPartition g β := by rfl

/-- Every entry of `gibbsProbVec g β` is strictly positive. -/
theorem gibbsProbVec_pos {S : Type*} [Fintype S] [Nonempty S] {k : ℕ}
    (g : Fin k → S → ℝ) (β : Fin k → ℝ) (i : S) :
    0 < gibbsProbVec g β i :=
  div_pos (Real.exp_pos _) (gibbsPartition_pos g β)

/-- `gibbsProbVec g β` is a probability vector on `S`. -/
theorem isProbVec_gibbsProbVec {S : Type*} [Fintype S] [Nonempty S] {k : ℕ}
    (g : Fin k → S → ℝ) (β : Fin k → ℝ) :
    IsProbVec (gibbsProbVec g β) := by
  refine ⟨fun i ↦ (gibbsProbVec_pos g β i).le, ?_⟩
  simp only [gibbsProbVec_apply, ← Finset.sum_div, ← gibbsPartition_def]
  exact div_self (gibbsPartition_pos g β).ne'

private lemma gibbs_term_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * Real.log (x / y) - (x - y) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [hy.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hy hx_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
    have hdiv : x * (y / x - 1) = y - x := by field_simp [hx_pos.ne']
    have hinv : Real.log (y / x) = -Real.log (x / y) := by
      rw [← inv_div x y, Real.log_inv]
    rw [hinv, hdiv] at hmul
    linarith

private lemma gibbs_term_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (x / y) - (x - y) = 0 ↔ x = y := by
  refine ⟨fun heq ↦ ?_, fun hxy ↦ ?_⟩
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [zero_mul, zero_sub, zero_sub, neg_neg] at heq; linarith
    · by_contra hne
      have hyx_ne : y / x ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hx_pos.ne').1 h).symm
      have hlog := Real.log_lt_sub_one_of_pos (div_pos hy hx_pos) hyx_ne
      have hmul := mul_lt_mul_of_pos_left hlog hx_pos
      have hdiv : x * (y / x - 1) = y - x := by field_simp [hx_pos.ne']
      have hinv : Real.log (y / x) = -Real.log (x / y) := by
        rw [← inv_div x y, Real.log_inv]
      rw [hinv, hdiv] at hmul
      linarith
  · subst hxy
    rw [div_self hy.ne', Real.log_one, mul_zero, sub_self, sub_self]

private lemma neg_sum_mul_log_gibbsProbVec {S : Type*} [Fintype S] [Nonempty S] {k : ℕ}
    (g : Fin k → S → ℝ) (β : Fin k → ℝ) {r : S → ℝ} (hr : IsProbVec r) :
    -∑ i : S, r i * Real.log (gibbsProbVec g β i) =
      (∑ j : Fin k, β j * finiteExpectation r (g j)) + Real.log (gibbsPartition g β) := by
  have hlog (i : S) : Real.log (gibbsProbVec g β i) =
      (-∑ j : Fin k, β j * g j i) - Real.log (gibbsPartition g β) := by
    rw [gibbsProbVec_apply, Real.log_div (Real.exp_ne_zero _) (gibbsPartition_pos g β).ne',
      Real.log_exp]
  simp_rw [hlog, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, hr.sum_eq_one, one_mul, neg_sub]
  rw [sub_eq_add_neg, add_comm]
  congr 1
  simp_rw [finiteExpectation_def, Finset.mul_sum]
  rw [Finset.sum_comm, neg_neg]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma shannonEntropyVec_gibbs_sub_eq {S : Type*} [Fintype S] [Nonempty S] {k : ℕ}
    (g : Fin k → S → ℝ) (β : Fin k → ℝ) {q : S → ℝ} (hq : IsProbVec q)
    (hmom : ∀ j : Fin k, finiteExpectation q (g j) =
      finiteExpectation (gibbsProbVec g β) (g j)) :
    shannonEntropyVec (gibbsProbVec g β) - shannonEntropyVec q =
      ∑ i : S, (q i * Real.log (q i / gibbsProbVec g β i) - (q i - gibbsProbVec g β i)) := by
  have hcross : -∑ i : S, q i * Real.log (gibbsProbVec g β i) =
      shannonEntropyVec (gibbsProbVec g β) := by
    rw [neg_sum_mul_log_gibbsProbVec g β hq, shannonEntropyVec_def,
      neg_sum_mul_log_gibbsProbVec g β (isProbVec_gibbsProbVec g β)]
    simp_rw [hmom]
  rw [← hcross, shannonEntropyVec_def, sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  have hsum_zero : ∑ i : S, (q i - gibbsProbVec g β i) = 0 := by
    rw [Finset.sum_sub_distrib, hq.sum_eq_one, (isProbVec_gibbsProbVec g β).sum_eq_one, sub_self]
  rw [← sub_zero (∑ i : S, (q i * Real.log (q i) - q i * Real.log (gibbsProbVec g β i))),
    ← hsum_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hq.nonneg i) with hq0 | hq_pos
  · simp [← hq0]
  · rw [Real.log_div hq_pos.ne' (gibbsProbVec_pos g β i).ne']
    ring

/-- **Jaynes' Maximum Entropy Principle (inequality, Section 6, lines 1207–1238)**: among all
probability vectors `q` matching the Gibbs expectations of `g 0, ..., g (k - 1)`, the Gibbs
distribution `gibbsProbVec g β` maximizes Shannon entropy. -/
theorem jaynes_max_entropy_le {S : Type*} [Fintype S] [Nonempty S] {k : ℕ}
    (g : Fin k → S → ℝ) (β : Fin k → ℝ) {q : S → ℝ} (hq : IsProbVec q)
    (hmom : ∀ j : Fin k, finiteExpectation q (g j) =
      finiteExpectation (gibbsProbVec g β) (g j)) :
    shannonEntropyVec q ≤ shannonEntropyVec (gibbsProbVec g β) := by
  have hdiff := shannonEntropyVec_gibbs_sub_eq g β hq hmom
  have hnonneg : 0 ≤ shannonEntropyVec (gibbsProbVec g β) - shannonEntropyVec q := by
    rw [hdiff]
    exact Finset.sum_nonneg fun i _ ↦
      gibbs_term_nonneg (hq.nonneg i) (gibbsProbVec_pos g β i)
  linarith

/-- **Jaynes' Maximum Entropy Principle (uniqueness, Section 6, lines 1221–1238)**: a probability
vector `q` satisfying the Gibbs moment constraints achieves the maximum Shannon entropy if and
only if `q = gibbsProbVec g β`. -/
theorem jaynes_max_entropy_eq_iff {S : Type*} [Fintype S] [Nonempty S] {k : ℕ}
    (g : Fin k → S → ℝ) (β : Fin k → ℝ) {q : S → ℝ} (hq : IsProbVec q)
    (hmom : ∀ j : Fin k, finiteExpectation q (g j) =
      finiteExpectation (gibbsProbVec g β) (g j)) :
    shannonEntropyVec q = shannonEntropyVec (gibbsProbVec g β) ↔ q = gibbsProbVec g β := by
  refine ⟨fun heq ↦ funext fun i ↦ ?_, fun hq_eq ↦ by rw [hq_eq]⟩
  have hsum : ∑ i : S,
      (q i * Real.log (q i / gibbsProbVec g β i) - (q i - gibbsProbVec g β i)) = 0 := by
    rw [← shannonEntropyVec_gibbs_sub_eq g β hq hmom, heq, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    gibbs_term_nonneg (hq.nonneg i) (gibbsProbVec_pos g β i)).1 hsum i (Finset.mem_univ i)
  exact (gibbs_term_eq_zero_iff (hq.nonneg i) (gibbsProbVec_pos g β i)).1 hterm

/-- **Log-partition derivative identity**: the partial derivative of
`-Real.log (gibbsPartition g β)` with respect to the `j`-th Lagrange multiplier `β j` equals the
Gibbs expected value `finiteExpectation (gibbsProbVec g β) (g j)`. -/
theorem hasDerivAt_neg_log_gibbsPartition {S : Type*} [Fintype S] [Nonempty S] {k : ℕ}
    (g : Fin k → S → ℝ) (β : Fin k → ℝ) (j : Fin k) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (gibbsPartition g (Function.update β j t)))
      (finiteExpectation (gibbsProbVec g β) (g j)) (β j) := by
  have hlin (i : S) : HasDerivAt
      (fun t : ℝ ↦ -∑ m : Fin k, Function.update β j t m * g m i) (-g j i) (β j) := by
    have hsplit : (fun t : ℝ ↦ -∑ m : Fin k, Function.update β j t m * g m i) =
        fun t : ℝ ↦ -(∑ m ∈ Finset.univ.erase j, β m * g m i) + (-g j i) * t := by
      funext t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [Function.update_self]
      have herase : ∑ m ∈ Finset.univ.erase j, Function.update β j t m * g m i =
          ∑ m ∈ Finset.univ.erase j, β m * g m i :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      rw [herase]; ring
    rw [hsplit]
    simpa using ((hasDerivAt_id (β j)).const_mul (-g j i)).const_add
      (-(∑ m ∈ Finset.univ.erase j, β m * g m i))
  have hexp (i : S) : HasDerivAt
      (fun t : ℝ ↦ Real.exp (-∑ m : Fin k, Function.update β j t m * g m i))
      (Real.exp (-∑ m : Fin k, β m * g m i) * (-g j i)) (β j) := by
    have h := (hlin i).exp
    simpa [Function.update_eq_self] using h
  have hpart : HasDerivAt (fun t : ℝ ↦ gibbsPartition g (Function.update β j t))
      (∑ i : S, Real.exp (-∑ m : Fin k, β m * g m i) * (-g j i)) (β j) :=
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hexp i
  have hne0 : gibbsPartition g (Function.update β j (β j)) ≠ 0 := by
    rw [Function.update_eq_self]
    exact (gibbsPartition_pos g β).ne'
  have hlog : HasDerivAt (fun t : ℝ ↦ -Real.log (gibbsPartition g (Function.update β j t)))
      (-((∑ i : S, Real.exp (-∑ m : Fin k, β m * g m i) * (-g j i)) /
        gibbsPartition g β)) (β j) := by
    simpa [Function.update_eq_self] using (hpart.log hne0).fun_neg
  have hval : -((∑ i : S, Real.exp (-∑ m : Fin k, β m * g m i) * (-g j i)) /
      gibbsPartition g β) = finiteExpectation (gibbsProbVec g β) (g j) := by
    rw [← neg_div, ← Finset.sum_neg_distrib, Finset.sum_div, finiteExpectation_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gibbsProbVec_apply]
    ring
  rwa [hval] at hlog

end FiniteEntropy

/-! ### Section 7: Quantum spectral distributions, mean, variance, and domain separation -/

section QuantumIssues

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Borel spectral probability/energy distribution measure `S ↦ ‖P_A(S) ψ‖²` on `ℝ` associated
with a self-adjoint operator `A` and state vector `ψ : H`. -/
def quantumSpectralMeasure (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) : Measure ℝ :=
  (A.realSpectralPVM hA).diag ψ

/-- Definitional unfolding of `quantumSpectralMeasure`. -/
theorem quantumSpectralMeasure_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    quantumSpectralMeasure A hA ψ = (A.realSpectralPVM hA).diag ψ := by rfl

/-- `quantumSpectralMeasure A hA ψ` is a finite measure for every `ψ : H`. -/
instance instIsFiniteMeasureQuantumSpectralMeasure (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (ψ : H) : IsFiniteMeasure (quantumSpectralMeasure A hA ψ) :=
  (A.realSpectralPVM hA).diag_finite ψ

/-- Born-rule measure formula (Section 7, lines 1310–1327): for any measurable `S : Set ℝ`,
`quantumSpectralMeasure A hA ψ S = ENNReal.ofReal (‖(A.realSpectralPVM hA).proj S hS ψ‖ ^ 2)`. -/
theorem quantumSpectralMeasure_apply (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H)
    (S : Set ℝ) (hS : MeasurableSet S) :
    quantumSpectralMeasure A hA ψ S =
      ENNReal.ofReal (‖(A.realSpectralPVM hA).proj S hS ψ‖ ^ 2) := by
  rw [quantumSpectralMeasure_def, (A.realSpectralPVM hA).norm_sq_proj_apply S hS ψ,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- When `ψ` is a unit state vector (`‖ψ‖ = 1`), `quantumSpectralMeasure A hA ψ` is a Borel
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_quantumSpectralMeasure (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (quantumSpectralMeasure A hA ψ) := by
  refine ⟨?_⟩
  rw [quantumSpectralMeasure_def, (A.realSpectralPVM hA).diag_univ, ← ofReal_norm, hψ]
  simp

/-- Projection expectation equals the real spectral probability (Section 7, lines 1340–1347). -/
theorem re_inner_proj_eq_quantumSpectralMeasure_real (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (ψ : H) (S : Set ℝ) (hS : MeasurableSet S) :
    (⟪(A.realSpectralPVM hA).proj S hS ψ, ψ⟫_ℂ).re =
      (quantumSpectralMeasure A hA ψ).real S := by
  rw [quantumSpectralMeasure_def, measureReal_def,
    (A.realSpectralPVM hA).inner_proj_apply_left S hS ψ, Complex.ofReal_re]

/-- Domain characterization (Section 7, lines 1380–1382): `ψ ∈ A.domain` if and only if
`t ↦ t ^ 2` is integrable with respect to `quantumSpectralMeasure A hA ψ`. -/
theorem mem_domain_iff_integrable_sq_quantumSpectralMeasure (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (ψ : H) :
    ψ ∈ A.domain ↔ Integrable (fun t : ℝ ↦ t ^ 2) (quantumSpectralMeasure A hA ψ) :=
  LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hA ψ

/-- Spectral quantum mean `∫ t, t ∂μ_{A,ψ}` of a self-adjoint observable `A` in state `ψ`. -/
def quantumMean (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) : ℝ :=
  ∫ t : ℝ, t ∂quantumSpectralMeasure A hA ψ

/-- Definitional unfolding of `quantumMean`. -/
theorem quantumMean_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    quantumMean A hA ψ = ∫ t : ℝ, t ∂quantumSpectralMeasure A hA ψ := by rfl

/-- Spectral quantum variance `∫ t, (t - quantumMean A hA ψ) ^ 2 ∂μ_{A,ψ}` of `A` in state `ψ`. -/
def quantumVariance (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) : ℝ :=
  ∫ t : ℝ, (t - quantumMean A hA ψ) ^ 2 ∂quantumSpectralMeasure A hA ψ

/-- Definitional unfolding of `quantumVariance`. -/
theorem quantumVariance_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    quantumVariance A hA ψ =
      ∫ t : ℝ, (t - quantumMean A hA ψ) ^ 2 ∂quantumSpectralMeasure A hA ψ := by rfl

/-- **Quantum mean identity** (Section 7, lines 1334–1338): for `ψ ∈ A.domain`, the spectral
integral `quantumMean A hA ψ` agrees with `(⟪ψ, A ψ⟫_ℂ).re`. -/
theorem quantumMean_eq_re_inner (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : A.domain) :
    quantumMean A hA (ψ : H) = (⟪(ψ : H), A ψ⟫_ℂ).re := by
  rw [quantumMean_def, quantumSpectralMeasure_def,
    LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hA ψ]
  have hint : Integrable (fun t : ℝ ↦ t) ((A.realSpectralPVM hA).diag (ψ : H)) := by
    have hint2 := (mem_domain_iff_integrable_sq_quantumSpectralMeasure A hA (ψ : H)).1 ψ.2
    refine ((integrable_const (1 : ℝ)).add hint2).mono' (by fun_prop)
      (Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [abs_nonneg t, sq_abs t]
  have hcomm :=
    (RCLike.reCLM (K := ℂ)).integral_comp_comm (Complex.ofRealCLM.integrable_comp hint)
  simpa using hcomm

/-- **Quantum variance identity** (Section 7, lines 1374–1378): for `ψ ∈ A.domain`,
`quantumVariance A hA ψ = ‖A ψ - (quantumMean A hA ψ : ℂ) • ψ‖ ^ 2`. -/
theorem quantumVariance_eq_norm_sq (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : A.domain) :
    quantumVariance A hA (ψ : H) =
      ‖A ψ - (quantumMean A hA (ψ : H) : ℂ) • (ψ : H)‖ ^ 2 := by
  set μ := quantumMean A hA (ψ : H)
  set ν := quantumSpectralMeasure A hA (ψ : H)
  have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) ν :=
    (mem_domain_iff_integrable_sq_quantumSpectralMeasure A hA (ψ : H)).1 ψ.2
  have hint1 : Integrable (fun t : ℝ ↦ t) ν := by
    refine ((integrable_const (1 : ℝ)).add hint2).mono' (by fun_prop)
      (Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [abs_nonneg t, sq_abs t]
  have hintc : Integrable (fun _ : ℝ ↦ μ ^ 2) ν := integrable_const _
  have hsub_int : Integrable (fun t : ℝ ↦ t ^ 2 - 2 * μ * t) ν :=
    hint2.sub (hint1.const_mul (2 * μ))
  have huniv : ν.real Set.univ = ‖(ψ : H)‖ ^ 2 :=
    (A.realSpectralPVM hA).diag_real_univ (ψ : H)
  have hvar : quantumVariance A hA (ψ : H) =
      (∫ t : ℝ, t ^ 2 ∂ν) - 2 * μ * (∫ t : ℝ, t ∂ν) + μ ^ 2 * ‖(ψ : H)‖ ^ 2 := by
    rw [quantumVariance_def]
    have hfun : (fun t : ℝ ↦ (t - μ) ^ 2) = fun t : ℝ ↦ (t ^ 2 - 2 * μ * t) + μ ^ 2 := by
      funext t; ring
    rw [hfun, MeasureTheory.integral_add hsub_int hintc,
      MeasureTheory.integral_sub hint2 (hint1.const_mul (2 * μ)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const, smul_eq_mul, mul_comm,
      huniv]
    ring
  have hnorm_sq : ∫ t : ℝ, t ^ 2 ∂ν = ‖A ψ‖ ^ 2 :=
    (LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hA ψ).symm
  have hmean_eq : ∫ t : ℝ, t ∂ν = μ := rfl
  have hre : (⟪A ψ, (μ : ℂ) • (ψ : H)⟫_ℂ).re = μ ^ 2 := by
    rw [inner_smul_right, ← inner_conj_symm (A ψ) (ψ : H)]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im, zero_mul, sub_zero]
    rw [← quantumMean_eq_re_inner A hA ψ]
    ring
  rw [hvar, hnorm_sq, hmean_eq, @norm_sub_sq ℂ H _ _ _ (A ψ) ((μ : ℂ) • (ψ : H)),
    RCLike.re_eq_complex_re, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, hre]
  ring

/-- Positive square-root domain `ψ ∈ dom(E)` where `E = ∫_{(0,∞)} √x dP_A(x)` (Section 7,
lines 1413–1420), expressed equivalently as integrability of `t ↦ t` on `Set.Ioi 0` with respect to
`quantumSpectralMeasure A hA ψ`. -/
def memPosSqrtDomain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) : Prop :=
  IntegrableOn (fun t : ℝ ↦ t) (Set.Ioi 0) (quantumSpectralMeasure A hA ψ)

/-- Definitional unfolding of `memPosSqrtDomain`. -/
theorem memPosSqrtDomain_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    memPosSqrtDomain A hA ψ ↔
      IntegrableOn (fun t : ℝ ↦ t) (Set.Ioi 0) (quantumSpectralMeasure A hA ψ) := Iff.rfl

/-- Negative square-root domain `ψ ∈ dom(F)` where `F = ∫_{(-∞,0)} √(-x) dP_A(x)` (Section 7,
lines 1413–1420), expressed equivalently as integrability of `t ↦ t` on `Set.Iio 0` with respect to
`quantumSpectralMeasure A hA ψ`. -/
def memNegSqrtDomain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) : Prop :=
  IntegrableOn (fun t : ℝ ↦ t) (Set.Iio 0) (quantumSpectralMeasure A hA ψ)

/-- Definitional unfolding of `memNegSqrtDomain`. -/
theorem memNegSqrtDomain_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    memNegSqrtDomain A hA ψ ↔
      IntegrableOn (fun t : ℝ ↦ t) (Set.Iio 0) (quantumSpectralMeasure A hA ψ) := Iff.rfl

private lemma ici_zero_eq_singleton_union_ioi :
    Set.Ici (0 : ℝ) = ({0} : Set ℝ) ∪ Set.Ioi 0 := by
  ext x; simp [le_iff_eq_or_lt]

/-- **Characterization of `dom(E) ∩ dom(F)`** (Section 7, lines 1406–1420): `ψ` lies in both the
positive and negative square-root domains if and only if `t ↦ t` is integrable on `ℝ` with respect
to `quantumSpectralMeasure A hA ψ`. -/
theorem mem_pos_and_neg_sqrt_domain_iff_integrable (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (ψ : H) :
    memPosSqrtDomain A hA ψ ∧ memNegSqrtDomain A hA ψ ↔
      Integrable (fun t : ℝ ↦ t) (quantumSpectralMeasure A hA ψ) := by
  refine ⟨fun ⟨hpos, hneg⟩ ↦ ?_, fun hint ↦ ⟨hint.integrableOn, hint.integrableOn⟩⟩
  have hzero : IntegrableOn (fun t : ℝ ↦ t) ({0} : Set ℝ) (quantumSpectralMeasure A hA ψ) :=
    integrableOn_singleton (by simp)
  have huniv : (Set.Iio (0 : ℝ) ∪ ({0} ∪ Set.Ioi 0)) = Set.univ := by
    rw [← ici_zero_eq_singleton_union_ioi, Set.Iio_union_Ici]
  rw [← integrableOn_univ, ← huniv]
  exact hneg.union (hzero.union hpos)

/-- **Positive/negative square-root decomposition of the quantum mean** (Section 7, lines
1399–1416): when `ψ ∈ dom(E) ∩ dom(F)`,
`quantumMean A hA ψ = ‖E ψ‖² - ‖F ψ‖² = ∫_{(0,∞)} t dμ - ∫_{(-∞,0)} (-t) dμ`. -/
theorem quantumMean_eq_sub_pos_neg_sqrt (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {ψ : H}
    (hpos : memPosSqrtDomain A hA ψ) (hneg : memNegSqrtDomain A hA ψ) :
    quantumMean A hA ψ =
      (∫ t in Set.Ioi 0, t ∂quantumSpectralMeasure A hA ψ) -
        (∫ t in Set.Iio 0, (-t) ∂quantumSpectralMeasure A hA ψ) := by
  have hzero : IntegrableOn (fun t : ℝ ↦ t) ({0} : Set ℝ) (quantumSpectralMeasure A hA ψ) :=
    integrableOn_singleton (by simp)
  have hici : IntegrableOn (fun t : ℝ ↦ t) (Set.Ici 0) (quantumSpectralMeasure A hA ψ) := by
    rw [ici_zero_eq_singleton_union_ioi]
    exact hzero.union hpos
  have huniv : (Set.Iio (0 : ℝ) ∪ Set.Ici 0) = Set.univ := Set.Iio_union_Ici
  rw [quantumMean_def, ← setIntegral_univ, ← huniv,
    setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici hneg hici,
    ici_zero_eq_singleton_union_ioi,
    setIntegral_union (Set.disjoint_singleton_left.2 (lt_irrefl 0)) measurableSet_Ioi hzero hpos,
    MeasureTheory.integral_singleton, smul_eq_mul, mul_zero, zero_add,
    MeasureTheory.integral_neg]
  linarith

/-- Every state in `A.domain` lies in `dom(E) ∩ dom(F)` (finite variance implies finite mean). -/
theorem domain_subset_pos_and_neg_sqrt_domain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {ψ : H}
    (hψ : ψ ∈ A.domain) :
    memPosSqrtDomain A hA ψ ∧ memNegSqrtDomain A hA ψ := by
  rw [mem_pos_and_neg_sqrt_domain_iff_integrable]
  have hint2 := (mem_domain_iff_integrable_sq_quantumSpectralMeasure A hA ψ).1 hψ
  refine ((integrable_const (1 : ℝ)).add hint2).mono' (by fun_prop)
    (Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg t, sq_abs t]

end QuantumIssues

/-! ### Section 7: Concrete domain separation on `ℓ²(ℕ)` (finite mean, infinite variance) -/

section DomainSeparationWitness

private abbrev SeqL2 : Type := lp (fun _ : ℕ ↦ ℂ) 2

private noncomputable def stdBasisSeqL2 : HilbertBasis ℕ ℂ SeqL2 :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ SeqL2)

private lemma stdBasisSeqL2_apply (n : ℕ) :
    stdBasisSeqL2 n = lp.single 2 n (1 : ℂ) :=
  (stdBasisSeqL2.repr_symm_single n).symm

private lemma inner_stdBasisSeqL2 (n : ℕ) (f : SeqL2) :
    ⟪stdBasisSeqL2 n, f⟫_ℂ = f n := by
  rw [stdBasisSeqL2_apply, lp.inner_single_left]
  simp

private def diagNatSubmodule : Submodule ℂ SeqL2 where
  carrier := {f : SeqL2 | Summable fun n : ℕ ↦ ((n + 1 : ℝ) * ‖f n‖) ^ 2}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((hf.mul_left 2).add (hg.mul_left 2))
    have htri : ‖(f + g) n‖ ≤ ‖f n‖ + ‖g n‖ := by
      simpa using norm_add_le (f n) (g n)
    have hpos : 0 ≤ (n + 1 : ℝ) := by positivity
    have h1 : (n + 1 : ℝ) * ‖(f + g) n‖ ≤ (n + 1 : ℝ) * ‖f n‖ + (n + 1 : ℝ) * ‖g n‖ := by
      nlinarith
    have h2 : ((n + 1 : ℝ) * ‖(f + g) n‖) ^ 2 ≤
        ((n + 1 : ℝ) * ‖f n‖ + (n + 1 : ℝ) * ‖g n‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [sq_nonneg ((n + 1 : ℝ) * ‖f n‖ - (n + 1 : ℝ) * ‖g n‖)]
  smul_mem' c {f} hf := by
    refine (hf.mul_left (‖c‖ ^ 2)).congr fun n ↦ ?_
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul]
    ring

private noncomputable def diagNatOp : SeqL2 →ₗ.[ℂ] SeqL2 where
  domain := diagNatSubmodule
  toFun :=
    { toFun := fun f ↦ ⟨fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * f.1 n, by
        refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2 ?_
        refine f.2.congr fun n ↦ ?_
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (show (0 : ℝ) ≤ n + 1 by positivity), ENNReal.toReal_ofNat,
          Real.rpow_two]⟩
      map_add' := fun f g ↦ by
        ext n
        change ((n + 1 : ℝ) : ℂ) * (f.1 n + g.1 n) =
          ((n + 1 : ℝ) : ℂ) * f.1 n + ((n + 1 : ℝ) : ℂ) * g.1 n
        ring
      map_smul' := fun c f ↦ by
        ext n
        change ((n + 1 : ℝ) : ℂ) * (c * f.1 n) = c * (((n + 1 : ℝ) : ℂ) * f.1 n)
        ring }

private lemma diagNatOp_domain_iff (f : SeqL2) :
    f ∈ diagNatOp.domain ↔ Summable fun n : ℕ ↦ ((n + 1 : ℝ) * ‖f n‖) ^ 2 := Iff.rfl

private lemma diagNatOp_apply_coord (f : diagNatOp.domain) (n : ℕ) :
    (diagNatOp f) n = ((n + 1 : ℝ) : ℂ) * f.1 n := rfl

private lemma single_mem_diagNatOp_domain (n : ℕ) :
    lp.single 2 n (1 : ℂ) ∈ diagNatOp.domain := by
  rw [diagNatOp_domain_iff]
  refine summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ?_
  have hne : k ≠ n := Finset.mem_singleton.not.1 hk
  simp [lp.single_apply, hne]

private lemma diagNatOp_apply_single (n : ℕ) :
    diagNatOp ⟨lp.single 2 n (1 : ℂ), single_mem_diagNatOp_domain n⟩ =
      ((n + 1 : ℝ) : ℂ) • lp.single 2 n (1 : ℂ) := by
  ext k
  rw [diagNatOp_apply_coord, lp.coeFn_smul, Pi.smul_apply, lp.single_apply]
  by_cases h : k = n
  · subst h; simp
  · simp [h]

private lemma isSelfAdjoint_diagNatOp : IsSelfAdjoint diagNatOp := by
  have hdense : Dense (diagNatOp.domain : Set SeqL2) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff, ← stdBasisSeqL2.dense_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨n, rfl⟩
    rw [stdBasisSeqL2_apply]
    exact single_mem_diagNatOp_domain n
  have hsym : diagNatOp.IsFormalAdjoint diagNatOp := fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [diagNatOp_apply_coord, diagNatOp_apply_coord, ← smul_eq_mul, ← smul_eq_mul,
      inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal]
  have hle : diagNatOp ≤ LinearPMap.adjoint diagNatOp :=
    LinearPMap.IsFormalAdjoint.le_adjoint hdense hsym
  have hsub : ∀ y : SeqL2, y ∈ (LinearPMap.adjoint diagNatOp).domain → y ∈ diagNatOp.domain := by
    intro y hy
    have hadj := LinearPMap.adjoint_isFormalAdjoint hdense ⟨y, hy⟩
    rw [diagNatOp_domain_iff]
    have hy_adj := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1
      (lp.memℓp (LinearPMap.adjoint diagNatOp ⟨y, hy⟩))
    refine hy_adj.congr fun n ↦ ?_
    have h1 := hadj ⟨lp.single 2 n (1 : ℂ), single_mem_diagNatOp_domain n⟩
    rw [diagNatOp_apply_single, inner_smul_right, lp.inner_single_right,
      lp.inner_single_right] at h1
    simp only [RCLike.inner_apply] at h1
    have hnorm := congrArg norm h1
    simp only [Complex.norm_conj, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1), one_mul] at hnorm
    rw [hnorm, ENNReal.toReal_ofNat]
    norm_cast
  have hdomeq : diagNatOp.domain = (LinearPMap.adjoint diagNatOp).domain :=
    le_antisymm hle.1 hsub
  rw [LinearPMap.isSelfAdjoint_def]
  exact (LinearPMap.eq_of_le_of_domain_eq hle hdomeq).symm

private noncomputable def sepWeightRaw (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) ^ (5 / 2 : ℝ))⁻¹

private lemma sepWeightRaw_pos (n : ℕ) : 0 < sepWeightRaw n :=
  inv_pos.2 (Real.rpow_pos_of_pos (by positivity) _)

private lemma summable_mul_sepWeightRaw :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) * sepWeightRaw n := by
  have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.2 (by norm_num)
  refine (hbase.comp_injective (fun a b h ↦ Nat.succ.inj h)).congr fun n ↦ ?_
  dsimp only [Function.comp_apply, sepWeightRaw]
  have hpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos n)
  push_cast
  have hpow : (n + 1 : ℝ) ^ (5 / 2 : ℝ) = (n + 1 : ℝ) * (n + 1 : ℝ) ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one]
  rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private lemma summable_sepWeightRaw : Summable sepWeightRaw := by
  refine Summable.of_nonneg_of_le (fun n ↦ (sepWeightRaw_pos n).le) (fun n ↦ ?_)
    summable_mul_sepWeightRaw
  have hle : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith [sepWeightRaw_pos n]

private noncomputable def sepWeightSum : ℝ := ∑' n : ℕ, sepWeightRaw n

private lemma sepWeightSum_pos : 0 < sepWeightSum :=
  summable_sepWeightRaw.tsum_pos (fun n ↦ (sepWeightRaw_pos n).le) 0 (sepWeightRaw_pos 0)

private noncomputable def sepStateVec : SeqL2 :=
  ⟨fun n : ℕ ↦ (Real.sqrt (sepWeightRaw n / sepWeightSum) : ℂ), by
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2 ?_
    refine (summable_sepWeightRaw.mul_right sepWeightSum⁻¹).congr fun n ↦ ?_
    have hnn : 0 ≤ sepWeightRaw n / sepWeightSum :=
      div_nonneg (sepWeightRaw_pos n).le sepWeightSum_pos.le
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ENNReal.toReal_ofNat,
      Real.rpow_two, Real.sq_sqrt hnn, div_eq_mul_inv]⟩

private lemma sepStateVec_norm_sq_coord (n : ℕ) :
    ‖sepStateVec n‖ ^ 2 = sepWeightRaw n / sepWeightSum := by
  have hnn : 0 ≤ sepWeightRaw n / sepWeightSum :=
    div_nonneg (sepWeightRaw_pos n).le sepWeightSum_pos.le
  change ‖(Real.sqrt (sepWeightRaw n / sepWeightSum) : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnn]

private lemma norm_sepStateVec : ‖sepStateVec‖ = 1 := by
  have hsq : ‖sepStateVec‖ ^ 2 = 1 := by
    have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) sepStateVec
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, sepStateVec_norm_sq_coord,
      div_eq_mul_inv] at hnorm
    rw [hnorm, tsum_mul_right]
    exact mul_inv_cancel₀ sepWeightSum_pos.ne'
  nlinarith [norm_nonneg sepStateVec]

/-- **Concrete domain separation theorem on `ℓ²(ℕ)`** (Section 7, lines 1384–1428): there exists
an unbounded self-adjoint operator `A` on `lp (fun _ : ℕ ↦ ℂ) 2` and a unit state vector `ψ`
(`‖ψ‖ = 1`) such that `ψ` lies in `dom(E) ∩ dom(F)` (hence has a well-defined finite quantum
mean) while `ψ ∉ A.domain` (so its quantum variance is infinite). -/
theorem exists_quantum_finite_mean_infinite_variance :
    ∃ (A : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (hA : IsSelfAdjoint A) (ψ : lp (fun _ : ℕ ↦ ℂ) 2),
      ‖ψ‖ = 1 ∧
        (memPosSqrtDomain A hA ψ ∧ memNegSqrtDomain A hA ψ) ∧
        ψ ∉ A.domain := by
  refine ⟨diagNatOp, isSelfAdjoint_diagNatOp, sepStateVec, norm_sepStateVec, ?_, ?_⟩
  · rw [mem_pos_and_neg_sqrt_domain_iff_integrable]
    have heig : ∀ n : ℕ, ∃ h : stdBasisSeqL2 n ∈ diagNatOp.domain,
        diagNatOp ⟨stdBasisSeqL2 n, h⟩ = ((n + 1 : ℝ) : ℂ) • stdBasisSeqL2 n := fun n ↦ by
      rw [stdBasisSeqL2_apply]
      exact ⟨single_mem_diagNatOp_domain n, diagNatOp_apply_single n⟩
    have hdiag : quantumSpectralMeasure diagNatOp isSelfAdjoint_diagNatOp sepStateVec =
        Measure.sum fun n : ℕ ↦
          (‖⟪stdBasisSeqL2 n, sepStateVec⟫_ℂ‖ₑ ^ 2) • Measure.dirac (n + 1 : ℝ) := by
      rw [quantumSpectralMeasure_def,
        LinearPMap.realSpectralPVM_eq_eigenbasisPVM isSelfAdjoint_diagNatOp stdBasisSeqL2 heig,
        TauCeti.ProjValMeasure.eigenbasisPVM_diag]
    rw [hdiag]
    have hsumm : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ‖sepStateVec n‖ ^ 2 := by
      refine (summable_mul_sepWeightRaw.mul_right sepWeightSum⁻¹).congr fun n ↦ ?_
      rw [sepStateVec_norm_sq_coord, div_eq_mul_inv, mul_assoc]
    refine ⟨(by fun_prop : Continuous fun t : ℝ ↦ t).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_sum_measure]
    have hterm : ∀ n : ℕ, ∫⁻ t : ℝ, ‖t‖ₑ ∂((‖⟪stdBasisSeqL2 n, sepStateVec⟫_ℂ‖ₑ ^ 2) •
        Measure.dirac (n + 1 : ℝ)) =
        ENNReal.ofReal ((n + 1 : ℝ) * ‖sepStateVec n‖ ^ 2) := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop), smul_eq_mul,
        inner_stdBasisSeqL2, mul_comm, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      congr 1
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
    exact ENNReal.ofReal_lt_top
  · intro hmem
    rw [diagNatOp_domain_iff] at hmem
    have hnot : ¬ Summable fun n : ℕ ↦ ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [Real.summable_nat_rpow_inv]; norm_num
    apply hnot
    have hshift : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      refine ((hmem.mul_right sepWeightSum).congr fun n ↦ ?_)
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have hsq : ((n + 1 : ℝ) * ‖sepStateVec n‖) ^ 2 * sepWeightSum =
          (n + 1 : ℝ) ^ 2 * sepWeightRaw n := by
        rw [mul_pow, sepStateVec_norm_sq_coord, mul_div_assoc',
          div_mul_cancel₀ _ sepWeightSum_pos.ne']
      rw [hsq]
      dsimp only [sepWeightRaw]
      have hpow : (n + 1 : ℝ) ^ (5 / 2 : ℝ) = (n + 1 : ℝ) ^ 2 * (n + 1 : ℝ) ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num,
          Real.rpow_add hpos, Real.rpow_natCast]
      rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [← summable_nat_add_iff 1]
    exact hshift.congr fun n ↦ by push_cast; rfl

end DomainSeparationWitness

end Papers.arxiv_1210_3908
