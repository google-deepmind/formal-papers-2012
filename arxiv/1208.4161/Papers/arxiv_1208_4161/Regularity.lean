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

public import Papers.arxiv_1208_4161.QuantizedModel

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Casella–Berger Regularity Conditions and Bartlett Identities

This module formalizes the Casella–Berger regularity conditions (A1)–(A6) (Casella & Berger 2001,
p. 516) for single- and multi-quantizer categorical PMF families induced by quantized sensor
observations, together with bridges from `quantizedPmf` and the first and second Bartlett score
identities.

## Main declarations

- `Papers.arxiv_1208_4161.CasellaBergerRegularity`,
  `Papers.arxiv_1208_4161.MultiQuantizerRegularity`: Casella–Berger conditions (A1)–(A6) for a
  single categorical PMF family and for a $J$-group multi-quantizer system.
- `Papers.arxiv_1208_4161.casellaBergerRegularity_quantizedPmf`,
  `Papers.arxiv_1208_4161.multiQuantizerRegularity_quantizedPmf`,
  `Papers.arxiv_1208_4161.CasellaBergerRegularity.toMultiQuantizerRegularity`: bridges from
  continuous joint densities `p` via `quantizedPmf` and from single- to multi-quantizer regularity.
- `Papers.arxiv_1208_4161.MultiQuantizerRegularity.contDiffAt_log`,
  `Papers.arxiv_1208_4161.MultiQuantizerRegularity.sum_mul_scoreVec_eq_zero`,
  `Papers.arxiv_1208_4161.MultiQuantizerRegularity.sum_mul_secondPartialDeriv_log_eq_neg`:
  $C^3$ log-PMF smoothness and Bartlett score and Hessian identities on regular families.

## Source correspondence

- `Auto_single_MLE.tex` (`arXiv:1208.4161v1`):
  - `\label{lem_2,Eq3_14}` (lines 562–607): `CasellaBergerRegularity`,
    `casellaBergerRegularity_quantizedPmf`.
  - `\label{thm_2,Eq3_42,Eq3_43}` (lines 983–1030): `MultiQuantizerRegularity`,
    `multiQuantizerRegularity_quantizedPmf`, `MultiQuantizerRegularity.sum_mul_scoreVec_eq_zero`,
    `MultiQuantizerRegularity.sum_mul_secondPartialDeriv_log_eq_neg`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_1208_4161

/-! ### 1. Casella–Berger Regularity Conditions (A1)–(A6) -/

/-- Casella–Berger regularity conditions (A1)–(A6) (Casella–Berger 2001, p. 516) for a
categorical PMF family `f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ` on a finite outcome space `𝒮`,
relative to a parameter set `Θ` containing `θ₀` in its interior:
1. For every `θ ∈ Θ`, `f θ` is a strictly positive PMF summing to `1` (`(A1)`/`(A3)` support &
   normalization on `Θ`).
2. Parameter identifiability on `Θ`: distinct `θ ≠ θ'` yield distinct PMFs (`(A2)`).
3. `f · u` is `C^3` on an open neighborhood of `Θ` (`(A3)`/`(A5)`), and `f` satisfies `ContDiffOn`
   so higher derivatives exist and interchange with the finite sum over `𝒮` (`(A5)`).
4. `θ₀ ∈ interior Θ` (`(A4)`).
5. Locally near `θ₀`, all third partial derivatives of `log f θ u` are uniformly bounded by a
   constant `M u` (`(A6)`). -/
structure CasellaBergerRegularity {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Parameter domain `Θ` is compact (for uniform convergence in consistency). -/
  isCompact : IsCompact Θ
  /-- True parameter `θ₀` belongs to `interior Θ` (`(A4)`). -/
  mem_interior : θ₀ ∈ interior Θ
  /-- Positivity of every cell probability on `Θ`. -/
  pos : ∀ θ ∈ Θ, ∀ u : 𝒮, 0 < f θ u
  /-- Categorical PMF normalization $\sum_u f(\theta, u) = 1$ on `Θ`. -/
  sum_eq_one : ∀ θ ∈ Θ, ∑ u : 𝒮, f θ u = 1
  /-- Global identifiability on `Θ`: `θ ≠ θ' → f θ ≠ f θ'` (`(A2)`). -/
  identifiable : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ ≠ θ' → ∃ u : 𝒮, f θ u ≠ f θ' u
  /-- Three-times continuous differentiability of `θ ↦ f θ u` near `Θ` (`(A3)`/`(A5)`). -/
  contDiff : ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ Θ ⊆ U ∧
    ∀ u : 𝒮, ContDiffOn ℝ 3 (fun θ ↦ f θ u) U
  /-- Local uniform bound on third partial derivatives of `log (f · u)` near `θ₀` (`(A6)`). -/
  thirdDeriv_bound : ∃ r > (0 : ℝ), ∃ M : 𝒮 → ℝ, Metric.ball θ₀ r ⊆ interior Θ ∧
    ∀ θ ∈ Metric.ball θ₀ r, ∀ u : 𝒮, ∀ a b c : Fin d,
      |partialDeriv a (fun θ' ↦ secondPartialDeriv b c (fun θ'' ↦ Real.log (f θ'' u)) θ') θ| ≤
        M u

/-- Bridge lemma: if a continuous joint density `p` satisfies normalization, positivity,
identifiability of the induced `quantizedPmf`, and `C^3` smoothness under the integral sign with
respect to `sensorVolume k` on a neighborhood of compact `Θ` with `θ₀ ∈ interior Θ`, then the
induced categorical PMF `quantizedPmf p I` satisfies `CasellaBergerRegularity`. -/
theorem casellaBergerRegularity_quantizedPmf {d L : ℕ} {k : Fin L → ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ}
    {I : QuantizerProfile L k} {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ interior Θ)
    (hI : ∀ i : Fin L, Measurable (I i))
    (hp_pos : ∀ θ ∈ Θ, ∀ u : Fin L → Fin 2, 0 < quantizedPmf p I θ u)
    (hp_int : ∀ θ ∈ Θ, Integrable (p θ) (sensorVolume k))
    (hp_tot : ∀ θ ∈ Θ, ∫ y, p θ y ∂(sensorVolume k) = 1)
    (hident : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ ≠ θ' →
      ∃ u : Fin L → Fin 2, quantizedPmf p I θ u ≠ quantizedPmf p I θ' u)
    (hU : ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ Θ ⊆ U ∧
      ∀ u : Fin L → Fin 2, ContDiffOn ℝ 3 (fun θ ↦ quantizedPmf p I θ u) U)
    (hbound : ∃ r > (0 : ℝ), ∃ M : (Fin L → Fin 2) → ℝ, Metric.ball θ₀ r ⊆ interior Θ ∧
      ∀ θ ∈ Metric.ball θ₀ r, ∀ u : Fin L → Fin 2, ∀ a b c : Fin d,
        |partialDeriv a (fun θ' ↦
          secondPartialDeriv b c (fun θ'' ↦ Real.log (quantizedPmf p I θ'' u)) θ') θ| ≤ M u) :
    CasellaBergerRegularity Θ (quantizedPmf p I) θ₀ :=
  ⟨hΘ, hθ₀, hp_pos, fun θ hθ ↦ sum_quantizedPmf_eq_one hI (hp_int θ hθ) (hp_tot θ hθ), hident,
    hU, hbound⟩

/-- Multi-quantizer regularity across $J$ quantizer groups: each group $j$ satisfies cell
positivity, normalization, and $C^3$ regularity on compact `Θ`, with `θ₀ ∈ interior Θ`, third
derivative bounds (`(A6)`), and combined Kullback–Leibler identifiability across the positive
limiting weight groups. -/
structure MultiQuantizerRegularity {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ)
    (ω : Fin J → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Parameter space `Θ` is compact. -/
  isCompact : IsCompact Θ
  /-- `θ₀` lies in `interior Θ` (`(A4)`). -/
  mem_interior : θ₀ ∈ interior Θ
  /-- Limiting sampling proportions are nonnegative and sum to `1`. -/
  ω_nonneg : ∀ j : Fin J, 0 ≤ ω j
  /-- Total limiting weight equals `1`. -/
  ω_sum : ∑ j : Fin J, ω j = 1
  /-- Cell probabilities are strictly positive on `Θ` for every group `j`. -/
  pos : ∀ j : Fin J, ∀ θ ∈ Θ, ∀ u : 𝒮, 0 < f j θ u
  /-- Categorical PMF sums to `1` on `Θ` for every group `j`. -/
  sum_eq_one : ∀ j : Fin J, ∀ θ ∈ Θ, ∑ u : 𝒮, f j θ u = 1
  /-- Joint parameter identifiability: distinct `θ ≠ θ'` are separated in some group `j` with
  positive limiting weight `ω j > 0`. -/
  identifiable : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ ≠ θ' →
    ∃ j : Fin J, 0 < ω j ∧ ∃ u : 𝒮, f j θ u ≠ f j θ' u
  /-- Three-times continuous differentiability on an open neighborhood `U` of `Θ`
  (`(A3)`/`(A5)`). -/
  contDiff : ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ Θ ⊆ U ∧
    ∀ j : Fin J, ∀ u : 𝒮, ContDiffOn ℝ 3 (fun θ ↦ f j θ u) U
  /-- Local uniform bound on third partial derivatives of `log (f j · u)` near `θ₀` (`(A6)`). -/
  thirdDeriv_bound : ∃ r > (0 : ℝ), ∃ M : Fin J → 𝒮 → ℝ, Metric.ball θ₀ r ⊆ interior Θ ∧
    ∀ θ ∈ Metric.ball θ₀ r, ∀ j : Fin J, ∀ u : 𝒮, ∀ a b c : Fin d,
      |partialDeriv a (fun θ' ↦
        secondPartialDeriv b c (fun θ'' ↦ Real.log (f j θ'' u)) θ') θ| ≤ M j u

/-- Bridge lemma: if a joint density `p` satisfies normalization, positivity of the induced
quantized PMFs across `J` measurable quantizer profiles `I j`, joint identifiability with positive
limiting weights `ω j`, and `C^3` smoothness of the cell probabilities on a neighborhood of
compact `Θ` with `θ₀ ∈ interior Θ`, then `fun j ↦ quantizedPmf p (I j)` satisfies
`MultiQuantizerRegularity`. -/
theorem multiQuantizerRegularity_quantizedPmf {d J L : ℕ} {k : Fin L → ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ}
    {I : Fin J → QuantizerProfile L k} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ interior Θ)
    (hω_nonneg : ∀ j : Fin J, 0 ≤ ω j) (hω_sum : ∑ j : Fin J, ω j = 1)
    (hI : ∀ j : Fin J, ∀ i : Fin L, Measurable (I j i))
    (hp_pos : ∀ j : Fin J, ∀ θ ∈ Θ, ∀ u : Fin L → Fin 2, 0 < quantizedPmf p (I j) θ u)
    (hp_int : ∀ θ ∈ Θ, Integrable (p θ) (sensorVolume k))
    (hp_tot : ∀ θ ∈ Θ, ∫ y, p θ y ∂(sensorVolume k) = 1)
    (hident : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ ≠ θ' →
      ∃ j : Fin J, 0 < ω j ∧ ∃ u : Fin L → Fin 2,
        quantizedPmf p (I j) θ u ≠ quantizedPmf p (I j) θ' u)
    (hU : ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ Θ ⊆ U ∧
      ∀ j : Fin J, ∀ u : Fin L → Fin 2,
        ContDiffOn ℝ 3 (fun θ ↦ quantizedPmf p (I j) θ u) U)
    (hbound : ∃ r > (0 : ℝ), ∃ M : Fin J → (Fin L → Fin 2) → ℝ,
      Metric.ball θ₀ r ⊆ interior Θ ∧
      ∀ θ ∈ Metric.ball θ₀ r, ∀ j : Fin J, ∀ u : Fin L → Fin 2, ∀ a b c : Fin d,
        |partialDeriv a (fun θ' ↦
          secondPartialDeriv b c (fun θ'' ↦ Real.log (quantizedPmf p (I j) θ'' u)) θ') θ| ≤
          M j u) :
    MultiQuantizerRegularity Θ (fun j ↦ quantizedPmf p (I j)) ω θ₀ :=
  ⟨hΘ, hθ₀, hω_nonneg, hω_sum, hp_pos,
    fun j θ hθ ↦ sum_quantizedPmf_eq_one (hI j) (hp_int θ hθ) (hp_tot θ hθ),
    hident, hU, hbound⟩

/-- Every single-quantizer regular family induces a 1-group `MultiQuantizerRegularity` with
weight `ω 0 = 1`. -/
theorem CasellaBergerRegularity.toMultiQuantizerRegularity {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (h : CasellaBergerRegularity Θ f θ₀) :
    MultiQuantizerRegularity Θ (fun _ : Fin 1 ↦ f) (fun _ ↦ 1) θ₀ := by
  refine ⟨h.isCompact, h.mem_interior, fun _ ↦ zero_le_one, by simp, fun _ ↦ h.pos,
    fun _ ↦ h.sum_eq_one, fun θ hθ θ' hθ' hne ↦ ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := h.identifiable θ hθ θ' hθ' hne
    exact ⟨0, zero_lt_one, u, hu⟩
  · obtain ⟨U, hU_open, hU_sub, hU_cd⟩ := h.contDiff
    exact ⟨U, hU_open, hU_sub, fun _ ↦ hU_cd⟩
  · obtain ⟨r, hr, M, hball, hM⟩ := h.thirdDeriv_bound
    exact ⟨r, hr, fun _ ↦ M, hball, fun θ hθ _ ↦ hM θ hθ⟩

section SmoothnessHelpers

private lemma log_pmf_contDiffAt_on_ball {d : ℕ} {𝒮 : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hpos : ∀ u : 𝒮, 0 < f θ u)
    (hc3 : ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ Θ ⊆ U ∧
      ∀ u : 𝒮, ContDiffOn ℝ 3 (fun θ' ↦ f θ' u) U)
    (hθ : θ ∈ Θ) (u : 𝒮) :
    ContDiffAt ℝ 3 (fun θ' ↦ Real.log (f θ' u)) θ := by
  obtain ⟨U, hU_open, hU_sub, hU_cd⟩ := hc3
  have hf_cd : ContDiffAt ℝ 3 (fun θ' ↦ f θ' u) θ :=
    (hU_cd u).contDiffAt (hU_open.mem_nhds (hU_sub hθ))
  exact hf_cd.log (hpos u).ne'

/-- On a neighborhood of `θ₀`, `θ ↦ f j θ u` is `C^3` and positive when `θ₀ ∈ interior Θ`. -/
theorem MultiQuantizerRegularity.contDiffAt_log {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (j : Fin J) (u : 𝒮) :
    ContDiffAt ℝ 3 (fun θ' ↦ Real.log (f j θ' u)) θ :=
  log_pmf_contDiffAt_on_ball (hreg.pos j θ hθ) (by
    obtain ⟨U, hU_open, hU_sub, hU_cd⟩ := hreg.contDiff
    exact ⟨U, hU_open, hU_sub, hU_cd j⟩) hθ u

/-- The first Bartlett identity holds at `θ₀` for every group `j` of a
`MultiQuantizerRegularity` family. -/
theorem MultiQuantizerRegularity.sum_mul_scoreVec_eq_zero {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    (j : Fin J) (a : Fin d) :
    ∑ u : 𝒮, f j θ₀ u * scoreVec (f j) θ₀ u a = 0 := by
  have hmem_nhds : Θ ∈ 𝓝 θ₀ := mem_interior_iff_mem_nhds.mp hreg.mem_interior
  refine Papers.arxiv_1208_4161.sum_mul_scoreVec_eq_zero ?_
    (hreg.pos j θ₀ (interior_subset hreg.mem_interior)) ?_ a
  · filter_upwards [hmem_nhds] with θ hθ
    exact hreg.sum_eq_one j θ hθ
  · intro u
    obtain ⟨U, hU_open, hU_sub, hU_cd⟩ := hreg.contDiff
    have hcd := (hU_cd j u).contDiffAt
      (hU_open.mem_nhds (hU_sub (interior_subset hreg.mem_interior)))
    exact hcd.differentiableAt (by decide)

/-- The second Bartlett identity holds at `θ₀` for every group `j` of a
`MultiQuantizerRegularity` family. -/
theorem MultiQuantizerRegularity.sum_mul_secondPartialDeriv_log_eq_neg {d J : ℕ} {𝒮 : Type*}
    [Fintype 𝒮] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    (j : Fin J) (a b : Fin d) :
    ∑ u : 𝒮, f j θ₀ u * secondPartialDeriv a b (fun θ ↦ Real.log (f j θ u)) θ₀ =
      -discreteFisherMatrix (f j) θ₀ a b := by
  have hmem_nhds : Θ ∈ 𝓝 θ₀ := mem_interior_iff_mem_nhds.mp hreg.mem_interior
  refine Papers.arxiv_1208_4161.sum_mul_secondPartialDeriv_log_eq_neg_fisherMatrix ?_ ?_ ?_ a b
  · filter_upwards [hmem_nhds] with θ hθ
    exact hreg.sum_eq_one j θ hθ
  · filter_upwards [hmem_nhds] with θ hθ
    exact hreg.pos j θ hθ
  · intro u
    obtain ⟨U, hU_open, hU_sub, hU_cd⟩ := hreg.contDiff
    exact ((hU_cd j u).contDiffAt
      (hU_open.mem_nhds (hU_sub (interior_subset hreg.mem_interior)))).of_le (by decide)

end SmoothnessHelpers

end Papers.arxiv_1208_4161
