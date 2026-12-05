module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojing Shen, Pramod K. Varshney, Yunmin
   Zhu, "Robust Distributed Maximum Likelihood Estimation with Dependent Quantized Data",
   arXiv:1208.4161 (v1), https://arxiv.org/abs/1208.4161v1. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Distributed Quantized Observation Model, Log-Likelihood, and Fisher Information

This module formalizes the $L$-sensor distributed quantized estimation model, the induced
categorical probability mass function on $\{0, 1\}^L$, the single-quantizer and multi-quantizer
log-likelihood functions (including cell-count aggregation), and the parametric score vector and
Fisher information matrix together with the first and second Bartlett score identities.

## Main declarations

- `Papers.arxiv_1208_4161.SensorSpace`, `Papers.arxiv_1208_4161.sensorVolume`: joint
  observation space $\prod_{i=1}^L \mathbb{R}^{k_i}$ equipped with product Lebesgue measure.
- `Papers.arxiv_1208_4161.QuantizerProfile`, `Papers.arxiv_1208_4161.jointQuantizer`,
  `Papers.arxiv_1208_4161.quantizationCell`, `Papers.arxiv_1208_4161.quantizedPmf`:
  local binary sensor quantizers, quantization cells $\Xi_u$, and the induced categorical PMF
  $f_U(u \mid \theta) = \int_{\Xi_u} p(y \mid \theta)\,dy$.
- `Papers.arxiv_1208_4161.singleLogLikelihood`, `Papers.arxiv_1208_4161.multiLogLikelihood`:
  sample and cell-count representations of the single-quantizer and $J$-group log-likelihoods.
- `Papers.arxiv_1208_4161.scoreVec`, `Papers.arxiv_1208_4161.discreteFisherMatrix`,
  `Papers.arxiv_1208_4161.weightedFisherMatrix`: parametric score vector, Fisher information
  matrix, Bartlett score and information identities, symmetry, and positive (semi)definiteness.

## Source correspondence

- `Auto_single_MLE.tex` (`arXiv:1208.4161v1`):
  - `\label{sec_2}` (Eqs. 2.1–2.6, 3.1–3.9): `SensorSpace`, `sensorVolume`, `QuantizerProfile`,
    `jointQuantizer`, `quantizationCell`, `quantizedPmf`, `sum_quantizedPmf_eq_one`, `cellCount`,
    `singleLogLikelihood`, `singleLogLikelihood_eq_sum_cellCount`.
  - `\label{sec_3}` (Eqs. 3.37–3.40, 3.43, 3.51): `multiLogLikelihood`,
    `multiLogLikelihood_eq_sum_cellCount`, `scoreVec`, `discreteFisherMatrix`,
    `weightedFisherMatrix`, `sum_mul_scoreVec_eq_zero`,
    `sum_mul_secondPartialDeriv_log_eq_neg_fisherMatrix`, `discreteFisherMatrix_posSemidef`,
    `weightedFisherMatrix_posDef`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Topology Function
open scoped BigOperators Matrix

namespace Papers.arxiv_1208_4161

/-! ### 1. Distributed Sensor Observation Space, Binary Quantizers, and Induced PMF -/

/-- Joint observation space $\prod_{i=1}^L \mathbb{R}^{k_i}$ for an $L$-sensor system where sensor
`i` observes a `k i`-dimensional Euclidean vector. -/
abbrev SensorSpace (L : ℕ) (k : Fin L → ℕ) : Type :=
  ∀ i : Fin L, EuclideanSpace ℝ (Fin (k i))

/-- Product Lebesgue measure on the joint observation space `SensorSpace L k`. -/
noncomputable def sensorVolume {L : ℕ} (k : Fin L → ℕ) : Measure (SensorSpace L k) :=
  Measure.pi fun i ↦ (volume : Measure (EuclideanSpace ℝ (Fin (k i))))

/-- Definitional unfolding of `sensorVolume`. -/
theorem sensorVolume_def {L : ℕ} (k : Fin L → ℕ) :
    sensorVolume k = Measure.pi fun i ↦ (volume : Measure (EuclideanSpace ℝ (Fin (k i)))) := by
  unfold sensorVolume; rfl

/-- A profile of binary 1-bit sensor quantizers $I_i : \mathbb{R}^{k_i} \to \{0, 1\}$ for
$i = 1, \dots, L$. -/
abbrev QuantizerProfile (L : ℕ) (k : Fin L → ℕ) : Type :=
  ∀ i : Fin L, EuclideanSpace ℝ (Fin (k i)) → Fin 2

/-- Joint binary quantizer $I(y) = (I_1(y_1), \dots, I_L(y_L)) \in \{0, 1\}^L$. -/
def jointQuantizer {L : ℕ} {k : Fin L → ℕ} (I : QuantizerProfile L k)
    (y : SensorSpace L k) : Fin L → Fin 2 :=
  fun i ↦ I i (y i)

/-- Definitional unfolding of `jointQuantizer`. -/
theorem jointQuantizer_def {L : ℕ} {k : Fin L → ℕ} (I : QuantizerProfile L k) :
    jointQuantizer I = fun y i ↦ I i (y i) := by
  unfold jointQuantizer; rfl

/-- Coordinate evaluation of `jointQuantizer`. -/
@[simp, grind =]
theorem jointQuantizer_apply {L : ℕ} {k : Fin L → ℕ} (I : QuantizerProfile L k)
    (y : SensorSpace L k) (i : Fin L) :
    jointQuantizer I y i = I i (y i) := by
  unfold jointQuantizer; rfl

/-- Quantization cell $\Xi_u = \{y : I_1(y_1) = u_1, \dots, I_L(y_L) = u_L\}$ indexed by
$u \in \{0, 1\}^L$. -/
def quantizationCell {L : ℕ} {k : Fin L → ℕ} (I : QuantizerProfile L k)
    (u : Fin L → Fin 2) : Set (SensorSpace L k) :=
  {y | jointQuantizer I y = u}

/-- Definitional unfolding of `quantizationCell`. -/
theorem quantizationCell_def {L : ℕ} {k : Fin L → ℕ} (I : QuantizerProfile L k)
    (u : Fin L → Fin 2) :
    quantizationCell I u = {y | jointQuantizer I y = u} := by
  unfold quantizationCell; rfl

/-- Membership characterization for `quantizationCell`. -/
@[simp, grind =]
theorem mem_quantizationCell_iff {L : ℕ} {k : Fin L → ℕ} (I : QuantizerProfile L k)
    (u : Fin L → Fin 2) (y : SensorSpace L k) :
    y ∈ quantizationCell I u ↔ jointQuantizer I y = u := by
  unfold quantizationCell; rfl

/-- Distinct quantized codewords $u \neq v$ define disjoint quantization cells. -/
theorem pairwiseDisjoint_quantizationCell {L : ℕ} {k : Fin L → ℕ} (I : QuantizerProfile L k) :
    PairwiseDisjoint (Set.univ : Set (Fin L → Fin 2)) (quantizationCell I) := by
  intro u _ v _ huv
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro y hyu hyv
  exact huv (hyu.symm.trans hyv)

/-- The quantization cells partition the entire joint observation space. -/
theorem iUnion_quantizationCell_eq_univ {L : ℕ} {k : Fin L → ℕ} (I : QuantizerProfile L k) :
    (⋃ u : Fin L → Fin 2, quantizationCell I u) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, mem_quantizationCell_iff, Set.mem_univ, iff_true]
  exact ⟨jointQuantizer I y, rfl⟩

/-- If every sensor quantizer $I_i$ is measurable, then each quantization cell $\Xi_u$ is a
measurable set. -/
theorem measurableSet_quantizationCell {L : ℕ} {k : Fin L → ℕ} {I : QuantizerProfile L k}
    (hI : ∀ i : Fin L, Measurable (I i)) (u : Fin L → Fin 2) :
    MeasurableSet (quantizationCell I u) := by
  have hmeas : Measurable (jointQuantizer I) :=
    Measurable.of_eval fun i ↦ (hI i).comp (measurable_pi_apply i)
  exact hmeas (measurableSet_singleton u)

/-- Induced probability mass function $f_U(u \mid \theta) = \int_{\Xi_u} p(y \mid \theta)\,dy$
of the quantized observation vector $U = I(Y)$. -/
noncomputable def quantizedPmf {d L : ℕ} {k : Fin L → ℕ}
    (p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ)
    (I : QuantizerProfile L k) (θ : EuclideanSpace ℝ (Fin d)) (u : Fin L → Fin 2) : ℝ :=
  ∫ y in quantizationCell I u, p θ y ∂(sensorVolume k)

/-- Definitional unfolding of `quantizedPmf`. -/
theorem quantizedPmf_def {d L : ℕ} {k : Fin L → ℕ}
    (p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ)
    (I : QuantizerProfile L k) (θ : EuclideanSpace ℝ (Fin d)) (u : Fin L → Fin 2) :
    quantizedPmf p I θ u = ∫ y in quantizationCell I u, p θ y ∂(sensorVolume k) := by
  unfold quantizedPmf; rfl

/-- Nonnegativity of `quantizedPmf` when the joint density `p θ` is nonnegative. -/
theorem quantizedPmf_nonneg {d L : ℕ} {k : Fin L → ℕ}
    {p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ}
    (I : QuantizerProfile L k) {θ : EuclideanSpace ℝ (Fin d)}
    (hp : ∀ y : SensorSpace L k, 0 ≤ p θ y) (u : Fin L → Fin 2) :
    0 ≤ quantizedPmf p I θ u := by
  rw [quantizedPmf_def]
  exact setIntegral_nonneg_of_ae (.of_forall hp)

/-- For measurable quantizers and an integrable joint probability density `p θ` with total
integral `1`, the induced quantized PMF sums to `1` over $\{0, 1\}^L$. -/
theorem sum_quantizedPmf_eq_one {d L : ℕ} {k : Fin L → ℕ}
    {p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ}
    {I : QuantizerProfile L k} (hI : ∀ i : Fin L, Measurable (I i))
    {θ : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (p θ) (sensorVolume k))
    (htot : ∫ y, p θ y ∂(sensorVolume k) = 1) :
    ∑ u : Fin L → Fin 2, quantizedPmf p I θ u = 1 := by
  have hdisj : Pairwise (Disjoint on quantizationCell I) := fun u v huv ↦
    pairwiseDisjoint_quantizationCell I (Set.mem_univ u) (Set.mem_univ v) huv
  have hunion :
      (∫ y in ⋃ u : Fin L → Fin 2, quantizationCell I u, p θ y ∂(sensorVolume k)) =
        ∑' u : Fin L → Fin 2, ∫ y in quantizationCell I u, p θ y ∂(sensorVolume k) :=
    integral_iUnion (measurableSet_quantizationCell hI) hdisj hint.integrableOn
  rw [iUnion_quantizationCell_eq_univ, setIntegral_univ, htot, tsum_fintype] at hunion
  simp_rw [quantizedPmf_def]
  exact hunion.symm

/-! ### 2. Single-Quantizer and Multi-Quantizer Log-Likelihood Functions -/

/-- Number of quantized samples $n \in \{1, \dots, N\}$ falling into outcome cell $u$. -/
def cellCount {𝒮 : Type*} [DecidableEq 𝒮] {N : ℕ} (U : Fin N → 𝒮) (u : 𝒮) : ℕ :=
  (Finset.univ.filter fun n : Fin N ↦ U n = u).card

/-- Definitional unfolding of `cellCount`. -/
theorem cellCount_def {𝒮 : Type*} [DecidableEq 𝒮] {N : ℕ} (U : Fin N → 𝒮) (u : 𝒮) :
    cellCount U u = (Finset.univ.filter fun n : Fin N ↦ U n = u).card := by
  unfold cellCount; rfl

/-- The cell counts across a finite outcome space sum to the sample size $N$. -/
theorem sum_cellCount_eq {𝒮 : Type*} [Fintype 𝒮] [DecidableEq 𝒮] {N : ℕ} (U : Fin N → 𝒮) :
    ∑ u : 𝒮, cellCount U u = N := by
  have hcard := Finset.card_eq_sum_card_fiberwise
    (f := U) (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset 𝒮))
    (fun n _ ↦ Finset.mem_univ _)
  simpa only [Finset.card_univ, Fintype.card_fin, cellCount_def] using hcard.symm

/-- Log-likelihood function $l(\theta \mid \vec{U}) = \sum_{n=1}^N \log f_U(U_n \mid \theta)$
for a single group of $N$ quantized observations. -/
noncomputable def singleLogLikelihood {d : ℕ} {𝒮 : Type*} {N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (U : Fin N → 𝒮)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ n : Fin N, Real.log (f θ (U n))

/-- Definitional unfolding of `singleLogLikelihood`. -/
theorem singleLogLikelihood_def {d : ℕ} {𝒮 : Type*} {N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (U : Fin N → 𝒮)
    (θ : EuclideanSpace ℝ (Fin d)) :
    singleLogLikelihood f U θ = ∑ n : Fin N, Real.log (f θ (U n)) := by
  unfold singleLogLikelihood; rfl

/-- Grouping samples by quantized codeword expresses `singleLogLikelihood` as the cell-count
weighted sum $\sum_{u \in \mathcal{S}} n_u \log f_U(u \mid \theta)$. -/
theorem singleLogLikelihood_eq_sum_cellCount {d : ℕ} {𝒮 : Type*} [Fintype 𝒮] [DecidableEq 𝒮]
    {N : ℕ} (f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (U : Fin N → 𝒮)
    (θ : EuclideanSpace ℝ (Fin d)) :
    singleLogLikelihood f U θ = ∑ u : 𝒮, (cellCount U u : ℝ) * Real.log (f θ u) := by
  rw [singleLogLikelihood_def]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (g := U) (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset 𝒮))
    (fun n _ ↦ Finset.mem_univ _) (fun n ↦ Real.log (f θ (U n)))
  rw [← hfib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hcongr :
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ U n = u), Real.log (f θ (U n)) =
        ∑ _n ∈ Finset.univ.filter (fun n : Fin N ↦ U n = u), Real.log (f θ u) :=
    Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, cellCount_def]

/-- Combined log-likelihood function
$l(\theta \mid \vec{U}^{(1)}, \dots, \vec{U}^{(J)}) = \sum_{j=1}^J l(\theta \mid \vec{U}^{(j)})$
across $J$ groups of quantizers with sample sizes $N_1, \dots, N_J$. -/
noncomputable def multiLogLikelihood {d J : ℕ} {𝒮 : Type*}
    (f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (N : Fin J → ℕ)
    (U : ∀ j : Fin J, Fin (N j) → 𝒮) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin J, singleLogLikelihood (f j) (U j) θ

/-- Definitional unfolding of `multiLogLikelihood`. -/
theorem multiLogLikelihood_def {d J : ℕ} {𝒮 : Type*}
    (f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (N : Fin J → ℕ)
    (U : ∀ j : Fin J, Fin (N j) → 𝒮) (θ : EuclideanSpace ℝ (Fin d)) :
    multiLogLikelihood f N U θ = ∑ j : Fin J, singleLogLikelihood (f j) (U j) θ := by
  unfold multiLogLikelihood; rfl

/-- Cell-count decomposition of the multi-quantizer log-likelihood across all $J$ groups. -/
theorem multiLogLikelihood_eq_sum_cellCount {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮] [DecidableEq 𝒮]
    (f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (N : Fin J → ℕ)
    (U : ∀ j : Fin J, Fin (N j) → 𝒮) (θ : EuclideanSpace ℝ (Fin d)) :
    multiLogLikelihood f N U θ =
      ∑ j : Fin J, ∑ u : 𝒮, (cellCount (U j) u : ℝ) * Real.log (f j θ u) := by
  rw [multiLogLikelihood_def]
  exact Finset.sum_congr rfl fun j _ ↦ singleLogLikelihood_eq_sum_cellCount (f j) (U j) θ

/-! ### 3. Parametric Score Vector, Fisher Information Matrix, and Bartlett Identities -/

/-- Directional partial derivative $\frac{\partial g}{\partial \theta_a}(\theta)$ along the
`a`-th standard basis vector `EuclideanSpace.single a 1`. -/
noncomputable def partialDeriv {d : ℕ} (a : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ g θ (EuclideanSpace.single a 1)

/-- Definitional unfolding of `partialDeriv`. -/
theorem partialDeriv_def {d : ℕ} (a : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    partialDeriv a g θ = fderiv ℝ g θ (EuclideanSpace.single a 1) := by
  unfold partialDeriv; rfl

/-- Second mixed partial derivative
$\frac{\partial^2 g}{\partial \theta_a \partial \theta_b}(\theta)$. -/
noncomputable def secondPartialDeriv {d : ℕ} (a b : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  partialDeriv a (fun θ' ↦ partialDeriv b g θ') θ

/-- Definitional unfolding of `secondPartialDeriv`. -/
theorem secondPartialDeriv_def {d : ℕ} (a b : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    secondPartialDeriv a b g θ = partialDeriv a (fun θ' ↦ partialDeriv b g θ') θ := by
  unfold secondPartialDeriv; rfl

/-- Parametric score vector $s_\theta(u) = \nabla_\theta \log f(u \mid \theta) \in \mathbb{R}^d$. -/
noncomputable def scoreVec {d : ℕ} {𝒮 : Type*} (f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (u : 𝒮) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a : Fin d ↦ partialDeriv a (fun θ' ↦ Real.log (f θ' u)) θ

/-- Definitional unfolding of `scoreVec`. -/
theorem scoreVec_def {d : ℕ} {𝒮 : Type*} (f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (u : 𝒮) :
    scoreVec f θ u =
      WithLp.toLp 2 fun a : Fin d ↦ partialDeriv a (fun θ' ↦ Real.log (f θ' u)) θ := by
  unfold scoreVec; rfl

/-- Coordinate evaluation of `scoreVec`. -/
@[simp, grind =]
theorem scoreVec_apply {d : ℕ} {𝒮 : Type*} (f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (u : 𝒮) (a : Fin d) :
    scoreVec f θ u a = partialDeriv a (fun θ' ↦ Real.log (f θ' u)) θ := by
  unfold scoreVec; rfl

/-- Fisher information matrix
$\mathcal{I}(\theta) = \mathbb{E}_\theta[s_\theta(U) s_\theta(U)^T]$ for a discrete
parametric family $f(\cdot \mid \theta)$ on a finite outcome space `𝒮`. -/
noncomputable def discreteFisherMatrix {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    (f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ ∑ u : 𝒮, f θ u * (scoreVec f θ u a * scoreVec f θ u b)

/-- Definitional unfolding of `discreteFisherMatrix`. -/
theorem discreteFisherMatrix_def {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    (f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    discreteFisherMatrix f θ =
      Matrix.of fun a b ↦ ∑ u : 𝒮, f θ u * (scoreVec f θ u a * scoreVec f θ u b) := by
  unfold discreteFisherMatrix; rfl

/-- Entrywise evaluation of `discreteFisherMatrix`. -/
@[simp, grind =]
theorem discreteFisherMatrix_apply {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    (f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    discreteFisherMatrix f θ a b = ∑ u : 𝒮, f θ u * (scoreVec f θ u a * scoreVec f θ u b) := by
  unfold discreteFisherMatrix; rfl

/-- Weighted linear combination $\sum_{j=1}^J \omega_j \mathcal{I}_j$ of Fisher information
matrices across $J$ quantizer groups. -/
def weightedFisherMatrix {d J : ℕ} (ω : Fin J → ℝ)
    (I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j : Fin J, ω j • I_mat j

/-- Definitional unfolding of `weightedFisherMatrix`. -/
theorem weightedFisherMatrix_def {d J : ℕ} (ω : Fin J → ℝ)
    (I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ) :
    weightedFisherMatrix ω I_mat = ∑ j : Fin J, ω j • I_mat j := by
  unfold weightedFisherMatrix; rfl

/-- Entrywise evaluation of `weightedFisherMatrix`. -/
@[simp, grind =]
theorem weightedFisherMatrix_apply {d J : ℕ} (ω : Fin J → ℝ)
    (I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    weightedFisherMatrix ω I_mat a b = ∑ j : Fin J, ω j * I_mat j a b := by
  simp [weightedFisherMatrix_def, Matrix.sum_apply]

/-- **First Bartlett identity**: if $\sum_u f(\theta, u) = 1$ in a neighborhood of $\theta^*$,
$f(\theta^*, u) > 0$, and each $f(\cdot, u)$ is differentiable at $\theta^*$, then the score has
zero expectation: $\sum_{u \in \mathcal{S}} f(\theta^*, u)\, s_{\theta^*}(u)_a = 0$. -/
theorem sum_mul_scoreVec_eq_zero {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hsum : ∀ᶠ θ in 𝓝 θ₀, ∑ u : 𝒮, f θ u = 1)
    (hpos : ∀ u : 𝒮, 0 < f θ₀ u)
    (hdiff : ∀ u : 𝒮, DifferentiableAt ℝ (fun θ ↦ f θ u) θ₀) (a : Fin d) :
    ∑ u : 𝒮, f θ₀ u * scoreVec f θ₀ u a = 0 := by
  have hsum_fderiv : fderiv ℝ (fun θ ↦ ∑ u : 𝒮, f θ u) θ₀ = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hsum, fderiv_const_apply]
  have hlin : fderiv ℝ (fun θ ↦ ∑ u : 𝒮, f θ u) θ₀ = ∑ u : 𝒮, fderiv ℝ (fun θ ↦ f θ u) θ₀ :=
    fderiv_fun_sum fun u _ ↦ hdiff u
  have heval : ∑ u : 𝒮, partialDeriv a (fun θ ↦ f θ u) θ₀ = 0 := by
    have h0 := congr_arg (fun L ↦ L (EuclideanSpace.single a 1)) (hlin.symm.trans hsum_fderiv)
    simpa only [sum_apply, zero_apply, partialDeriv_def] using h0
  have hterm : ∀ u : 𝒮, f θ₀ u * scoreVec f θ₀ u a = partialDeriv a (fun θ ↦ f θ u) θ₀ := by
    intro u
    rw [scoreVec_apply, partialDeriv_def, partialDeriv_def]
    have hlog : fderiv ℝ (fun θ ↦ Real.log (f θ u)) θ₀ =
        (f θ₀ u)⁻¹ • fderiv ℝ (fun θ ↦ f θ u) θ₀ :=
      ((hdiff u).hasFDerivAt.log (hpos u).ne').fderiv
    rw [hlog, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hpos u).ne']
  simp_rw [hterm]
  exact heval

/-- **Second Bartlett identity**: under $C^2$ smoothness and normalization $\sum_u f(\theta, u) = 1$
near $\theta^*$, the expected negative Hessian of $\log f(\theta^*, U)$ equals the Fisher
information matrix:
$\sum_{u \in \mathcal{S}} f(\theta^*, u)\, \partial_a \partial_b \log f(\theta^*, u) =
-\mathcal{I}(\theta^*)_{a, b}$. -/
theorem sum_mul_secondPartialDeriv_log_eq_neg_fisherMatrix {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hsum : ∀ᶠ θ in 𝓝 θ₀, ∑ u : 𝒮, f θ u = 1)
    (hpos : ∀ᶠ θ in 𝓝 θ₀, ∀ u : 𝒮, 0 < f θ u)
    (hc2 : ∀ u : 𝒮, ContDiffAt ℝ 2 (fun θ ↦ f θ u) θ₀) (a b : Fin d) :
    ∑ u : 𝒮, f θ₀ u * secondPartialDeriv a b (fun θ ↦ Real.log (f θ u)) θ₀ =
      -discreteFisherMatrix f θ₀ a b := by
  have hdiff_nhds : ∀ u : 𝒮, ∀ᶠ θ in 𝓝 θ₀, DifferentiableAt ℝ (fun θ' ↦ f θ' u) θ := fun u ↦
    ((hc2 u).eventually (by decide)).mono fun θ hθ ↦ hθ.differentiableAt (by decide)
  have hdiff1 : ∀ u : 𝒮, DifferentiableAt ℝ (fun θ ↦ partialDeriv b (fun θ' ↦ f θ' u) θ) θ₀ := by
    intro u
    have hc1 : ContDiffAt ℝ 1 (fderiv ℝ (fun θ' ↦ f θ' u)) θ₀ :=
      (hc2 u).fderiv_right (by decide)
    have hev : DifferentiableAt ℝ (fderiv ℝ (fun θ' ↦ f θ' u)) θ₀ :=
      hc1.differentiableAt (by decide)
    exact hev.clm_apply (differentiableAt_const _)
  have hsum_deriv1 : ∀ᶠ θ in 𝓝 θ₀, ∑ u : 𝒮, partialDeriv b (fun θ' ↦ f θ' u) θ = 0 := by
    filter_upwards [hsum.eventually_nhds,
      eventually_all.mpr hdiff_nhds] with θ hsumθ hdiffθ
    have hsf : fderiv ℝ (fun θ' ↦ ∑ u : 𝒮, f θ' u) θ = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hsumθ, fderiv_const_apply]
    have hlin := fderiv_fun_sum (u := (Finset.univ : Finset 𝒮)) fun u _ ↦ hdiffθ u
    have h0 := congr_arg (fun L ↦ L (EuclideanSpace.single b 1)) (hlin.symm.trans hsf)
    simpa only [sum_apply, zero_apply, partialDeriv_def] using h0
  have heval2 : ∑ u : 𝒮, secondPartialDeriv a b (fun θ ↦ f θ u) θ₀ = 0 := by
    have hsf2 : fderiv ℝ (fun θ ↦ ∑ u : 𝒮, partialDeriv b (fun θ' ↦ f θ' u) θ) θ₀ = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hsum_deriv1, fderiv_const_apply]
    have hlin2 := fderiv_fun_sum (u := (Finset.univ : Finset 𝒮)) fun u _ ↦ hdiff1 u
    have h0 := congr_arg (fun L ↦ L (EuclideanSpace.single a 1)) (hlin2.symm.trans hsf2)
    simpa only [sum_apply, zero_apply, secondPartialDeriv_def, partialDeriv_def] using h0
  have hpos₀ : ∀ u : 𝒮, 0 < f θ₀ u := hpos.self_of_nhds
  have hterm : ∀ u : 𝒮,
      f θ₀ u * secondPartialDeriv a b (fun θ ↦ Real.log (f θ u)) θ₀ =
        secondPartialDeriv a b (fun θ ↦ f θ u) θ₀ -
          f θ₀ u * (scoreVec f θ₀ u a * scoreVec f θ₀ u b) := by
    intro u
    have hlog_eq : ∀ᶠ θ in 𝓝 θ₀,
        partialDeriv b (fun θ' ↦ Real.log (f θ' u)) θ =
          (f θ u)⁻¹ * partialDeriv b (fun θ' ↦ f θ' u) θ := by
      filter_upwards [hpos, hdiff_nhds u] with θ hposθ hdiffθ
      rw [partialDeriv_def, partialDeriv_def, (hdiffθ.hasFDerivAt.log (hposθ u).ne').fderiv,
        smul_apply, smul_eq_mul]
    have hf_diff₀ : DifferentiableAt ℝ (fun θ ↦ f θ u) θ₀ :=
      (hc2 u).differentiableAt (by decide)
    have hdiff_inv : DifferentiableAt ℝ (fun θ ↦ (f θ u)⁻¹) θ₀ :=
      hf_diff₀.inv (hpos₀ u).ne'
    have hderiv_prod :
        partialDeriv a (fun θ ↦ partialDeriv b (fun θ' ↦ Real.log (f θ' u)) θ) θ₀ =
          partialDeriv a (fun θ ↦ (f θ u)⁻¹ * partialDeriv b (fun θ' ↦ f θ' u) θ) θ₀ := by
      rw [partialDeriv_def, partialDeriv_def, Filter.EventuallyEq.fderiv_eq hlog_eq]
    rw [secondPartialDeriv_def, hderiv_prod, partialDeriv_def,
      fderiv_fun_mul hdiff_inv (hdiff1 u), add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hinv_fderiv :
        fderiv ℝ (fun θ ↦ (f θ u)⁻¹) θ₀ (EuclideanSpace.single a 1) =
          -(f θ₀ u)⁻¹ ^ 2 * partialDeriv a (fun θ ↦ f θ u) θ₀ := by
      have hcomp : HasFDerivAt (fun θ ↦ (f θ u)⁻¹)
          (ContinuousLinearMap.toSpanSingleton ℝ (-(f θ₀ u ^ 2)⁻¹) ∘L
            fderiv ℝ (fun θ ↦ f θ u) θ₀) θ₀ :=
        (hasFDerivAt_inv (hpos₀ u).ne').comp θ₀ hf_diff₀.hasFDerivAt
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, inv_pow, partialDeriv_def]
      ring
    rw [hinv_fderiv]
    have hsa : partialDeriv a (fun θ ↦ f θ u) θ₀ = f θ₀ u * scoreVec f θ₀ u a := by
      rw [scoreVec_apply, partialDeriv_def, partialDeriv_def,
        (hf_diff₀.hasFDerivAt.log (hpos₀ u).ne').fderiv,
        smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hpos₀ u).ne']
    have hsb : partialDeriv b (fun θ ↦ f θ u) θ₀ = f θ₀ u * scoreVec f θ₀ u b := by
      rw [scoreVec_apply, partialDeriv_def, partialDeriv_def,
        (hf_diff₀.hasFDerivAt.log (hpos₀ u).ne').fderiv,
        smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hpos₀ u).ne']
    rw [hsa, hsb]
    have h2 : (fderiv ℝ (fun θ ↦ partialDeriv b (fun θ' ↦ f θ' u) θ) θ₀)
        (EuclideanSpace.single a 1) = secondPartialDeriv a b (fun θ ↦ f θ u) θ₀ := by
      rw [secondPartialDeriv_def, partialDeriv_def]
    rw [h2]
    have hne : f θ₀ u ≠ 0 := (hpos₀ u).ne'
    field_simp [hne]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, heval2, zero_sub, discreteFisherMatrix_apply]

/-- Symmetry of the discrete Fisher information matrix. -/
theorem discreteFisherMatrix_isSymm {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    (f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (discreteFisherMatrix f θ).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, discreteFisherMatrix_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- Positive semidefiniteness of the discrete Fisher information matrix whenever
$f(\theta, u) \ge 0$ for all $u$. -/
theorem discreteFisherMatrix_posSemidef {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ u : 𝒮, 0 ≤ f θ u) :
    (discreteFisherMatrix f θ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨discreteFisherMatrix_isSymm f θ, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, discreteFisherMatrix_apply, Matrix.mulVec]
  have hquad :
      ∑ a : Fin d, x a * ∑ b : Fin d,
          (∑ u : 𝒮, f θ u * (scoreVec f θ u a * scoreVec f θ u b)) * x b =
        ∑ u : 𝒮, f θ u * (∑ a : Fin d, x a * scoreVec f θ u a) ^ 2 := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      enter [2, a]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hquad]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hf u) (sq_nonneg _)

/-- A nonnegative weighted sum $\sum_{j=1}^J \omega_j \mathcal{I}_j$ of positive semidefinite
matrices is positive definite whenever at least one term has $\omega_{j_0} > 0$ and
$\mathcal{I}_{j_0} \succ 0$. -/
theorem weightedFisherMatrix_posDef {d J : ℕ} {ω : Fin J → ℝ}
    {I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ}
    (hω_nonneg : ∀ j : Fin J, 0 ≤ ω j)
    (hI_psd : ∀ j : Fin J, (I_mat j).PosSemidef)
    {j₀ : Fin J} (hω_pos : 0 < ω j₀) (hI_pd : (I_mat j₀).PosDef) :
    (weightedFisherMatrix ω I_mat).PosDef := by
  have hsum_psd : (∑ j ∈ Finset.univ.erase j₀, ω j • I_mat j).PosSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun j _ ↦ ?_
    exact (hI_psd j).smul (hω_nonneg j)
  have hsplit : weightedFisherMatrix ω I_mat =
      ω j₀ • I_mat j₀ + ∑ j ∈ Finset.univ.erase j₀, ω j • I_mat j := by
    rw [weightedFisherMatrix_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  rw [hsplit]
  exact Matrix.PosDef.add_posSemidef (hI_pd.smul hω_pos) hsum_psd

end Papers.arxiv_1208_4161
