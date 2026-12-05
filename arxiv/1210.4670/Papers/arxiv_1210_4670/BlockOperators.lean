module

/- Source paper attribution (adapted work):
   Creators/Authors: Shanwen Hu and Yifeng Xue.
   Title: Completeness of $n$--tuple of projections in $C^*$--algebras.
   Source: https://arxiv.org/abs/1210.4670 (arXiv:1210.4670v1, 2012-10-17).
   Copyright: Copyright (c) 2012 Shanwen Hu and Yifeng Xue, retained under CC BY 3.0.
   License: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
   https://creativecommons.org/licenses/by/3.0/ and
   https://creativecommons.org/licenses/by/3.0/legalcode.
   Disclaimer of warranties: Distributed without warranties (Sections 5--6 of CC BY 3.0).
   Modifications: This Lean 4 module is an AI-generated formalization adapted from the source.
   Non-endorsement: Provided without endorsement by the original authors or arXiv. -/

public import PaperLib.Analysis.CStarAlgebra.ReducedModulus
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_1210_4670.JoinRepresentations

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Section 3 (Part I): Reduced Minimum Modulus, Block Compressions, and Spectral Gap

This module formalizes the first half of Section 3 of Shanwen Hu and Yifeng Xue, *Completeness of
$n$--tuple of projections in $C^*$--algebras* (`arXiv:1210.4670v1`,
`main.tex`), covering the reduced minimum modulus summary, the
$C^*$-algebra spectral lower bound corollary (together with the counterexample and repaired
statement for Corollary 3.2(2)), the block operator compression on $H_0 = \bigoplus_{i=1}^n
\mathrm{Ran}(T_i)$ (Lemma 3.3), the Hermitian Levy–Desplanques lemma (Lemma 3.4), and the spectral
bounds and internal right-ideal decomposition for nearly orthogonal positive tuples
(Proposition 3.5):

* **Lemma 3.1** (`\label{lem4b}`, `Papers.arxiv_1210_4670.reducedMinModulus_properties`):
  five foundational properties of $\gamma(C)$ for $C \in \mathcal{B}(H) \setminus \{0\}$.
* **Corollary 3.2** (`\label{coro4a0}`,
  `Papers.arxiv_1210_4670.spectralLowerBound_pos_iff_zero_isolated`,
  `Papers.arxiv_1210_4670.spectralLowerBound_ge_inv_norm_of_mul_mul_eq`,
  `Papers.arxiv_1210_4670.counterexample_coro4a0_literal_target`):
  isolated-$0$ characterization of $\beta(a) > 0$, repaired bound $\beta(a) \ge \|c\|^{-1}$ when
  $a c a = a$ ($c \in \mathcal{A}_+ \setminus \{0\}$), and $2 \times 2$ diagonal counterexample
  disproving the literal typographic target $\beta(c) \ge \|c\|^{-1}$.
* **Lemma 3.3** (`\label{lem4a}`, `Papers.arxiv_1210_4670.blockGramMatrix`,
  `Papers.arxiv_1210_4670.blockRangeCompression`,
  `Papers.arxiv_1210_4670.blockRangeCompression_isUnit_properties`):
  block operators $T \in \mathrm{M}_n(\mathcal{B}(H))$ and $\hat{T} \in \mathcal{B}(H_0)$ on
  $H_0 = \bigoplus_{i=1}^n \mathrm{Ran}(T_i)$, establishing
  $\sigma(\hat{T}) = \sigma(\sum_{i=1}^n T_i^2) \setminus \{0\}$, isolatedness of $0$ in
  $\sigma(\sum_{i=1}^n T_i)$, and linear independence of $\{T_1 a_1, \dots, T_n a_n\}$.
* **Lemma 3.4** (`\label{lem4c}`,
  `Papers.arxiv_1210_4670.isUnit_and_posDef_of_isHermitian_strictDiagDom`):
  strictly diagonally dominant self-adjoint complex matrices with positive diagonal entries are
  invertible and positive definite.
* **Proposition 3.5** (`\label{prop4a}`,
  `Papers.arxiv_1210_4670.spectrum_sum_sq_subset_and_directSum_of_offDiag_lt`,
  `Papers.arxiv_1210_4670.counterexample_prop4a_literal_upper_bound`):
  for $T_1, \dots, T_n \in \mathcal{A}_+$ ($n \ge 2$) with $\gamma = \min_i \beta(T_i) > 0$,
  $\rho \in (0, \gamma]$, and $\max_{i \neq j} \|T_i T_j\| \le \delta < (n - 1)^{-1} \rho^2$:
  (1a) $\sigma(\sum T_i^2) \setminus \{0\} \subseteq [\rho^2 - (n - 1)\delta,
  M^2 + (n - 1)\delta]$ whenever $\|T_i\| \le M$ for all $i$ (giving
  $[\rho^2 - (n - 1)\delta, \rho^2 + (n - 1)\delta]$ when $\|T_i\| \le \rho$, as for projection
  tuples), (2) $0$ is not an accumulation point of $\sigma(\sum T_i)$, and
  (3) $(\sum T_i)\mathcal{A} = T_1\mathcal{A} \dotplus \cdots \dotplus T_n\mathcal{A}$ (modeled as
  `iSupIndep` of `rightIdealSubmodule (T i)` with `⨆ i, rightIdealSubmodule (T i) =
  rightIdealSubmodule (∑ i, T i)`), plus a $2 \times 2$ counterexample when $\|T_i\| > \rho$.

## Main declarations

- `Papers.arxiv_1210_4670.reducedMinModulus_properties`
- `Papers.arxiv_1210_4670.spectralLowerBound_pos_iff_zero_isolated`,
  `Papers.arxiv_1210_4670.spectralLowerBound_ge_inv_norm_of_mul_mul_eq`,
  `Papers.arxiv_1210_4670.counterexample_coro4a0_literal_target`
- `Papers.arxiv_1210_4670.blockGramMatrix`,
  `Papers.arxiv_1210_4670.blockRangeCompression`,
  `Papers.arxiv_1210_4670.blockRangeCompression_isUnit_properties`
- `Papers.arxiv_1210_4670.isUnit_and_posDef_of_isHermitian_strictDiagDom`
- `Papers.arxiv_1210_4670.spectrum_sum_sq_subset_and_directSum_of_offDiag_lt`,
  `Papers.arxiv_1210_4670.counterexample_prop4a_literal_upper_bound`

## Source correspondence

- `main.tex`:
  - Lemma 3.1 (`\label{lem4b}`, lines 477–486):
    `Papers.arxiv_1210_4670.reducedMinModulus_properties`.
  - Corollary 3.2 (`\label{coro4a0}`, lines 490–496):
    `Papers.arxiv_1210_4670.spectralLowerBound_pos_iff_zero_isolated`,
    `Papers.arxiv_1210_4670.spectralLowerBound_ge_inv_norm_of_mul_mul_eq`,
    `Papers.arxiv_1210_4670.counterexample_coro4a0_literal_target`.
  - Lemma 3.3 (`\label{lem4a}`, lines 498–550):
    `Papers.arxiv_1210_4670.blockGramMatrix`,
    `Papers.arxiv_1210_4670.blockRangeCompression`,
    `Papers.arxiv_1210_4670.blockRangeCompression_isUnit_properties`.
  - Lemma 3.4 (`\label{lem4c}`, lines 553–556):
    `Papers.arxiv_1210_4670.isUnit_and_posDef_of_isHermitian_strictDiagDom`.
  - Proposition 3.5 (`\label{prop4a}`, lines 558–625):
    `Papers.arxiv_1210_4670.spectrum_sum_sq_subset_and_directSum_of_offDiag_lt`,
    `Papers.arxiv_1210_4670.counterexample_prop4a_literal_upper_bound`.

## Formalization Notes

- **Corollary 3.2(2)** (`\label{coro4a0}`, line 494 of `arXiv:1210.4670v1`): the source prints
  `$\beta(c) \ge \|c\|^{-1}$ when $a c a = a$ for some $c \in \mathcal{A}_+ \setminus \{0\}$`; the
  left-hand side is $\beta(a)$ rather than $\beta(c)$
  (`Papers.arxiv_1210_4670.counterexample_coro4a0_literal_target`,
  `Papers.arxiv_1210_4670.spectralLowerBound_ge_inv_norm_of_mul_mul_eq`).
- **Proposition 3.5(1)** (`\label{prop4a}`, lines 567 and 603 of `arXiv:1210.4670v1`): the lower
  endpoint $\rho^2 - (n - 1)\delta$ of $\sigma(\sum_{i=1}^n T_i^2) \setminus \{0\}$ holds
  unconditionally, as do parts (2) and (3); the upper endpoint $\rho^2 + (n - 1)\delta$ uses
  $\|S_i \xi_i\| \le \rho \|\xi_i\|$ in line 603 and requires $\|T_i\| \le \rho$ (failing for e.g.
  $T_1 = \mathrm{diag}(2, 0)$, $T_2 = \mathrm{diag}(0, 2)$, $\rho = 1$, $\delta = 0$ in
  `Papers.arxiv_1210_4670.counterexample_prop4a_literal_upper_bound`; in Corollaries 3.6 and 3.8
  where $T_i$ are projections with $\rho = 1$, $\|T_i\| = 1 = \rho$ holds automatically). Documented
  in `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder DirectSum ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_1210_4670

open CStarAlgebra

/-! ### Section 3.1: Lemma 3.1 and Corollary 3.2 -/

section ReducedModulusSummary

open ContinuousLinearMap

/-- **Lemma 3.1**: for every nonzero operator $C \in \mathcal{B}(H) \setminus
\{0\}$ on a complex Hilbert space $H$:
1. $\|C x\| \ge \gamma(C) \|x\|$ for all $x \in (\ker C)^\perp$.
2. $\gamma(C) = \inf (\sigma(|C|) \setminus \{0\})$ where $|C| = (C^* C)^{1/2}$.
3. $\gamma(C) > 0$ iff $\mathrm{Ran}(C)$ is closed iff $0$ is isolated in $\sigma(|C|)$ whenever
   $0 \in \sigma(|C|)$.
4. When $C$ is invertible, $\gamma(C) = \|C^{-1}\|^{-1}$.
5. Whenever $C B C = C$ for $B \in \mathcal{B}(H) \setminus \{0\}$, $\gamma(C) \ge \|B\|^{-1}$. -/
theorem reducedMinModulus_properties {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {C : H →L[ℂ] H} (hC : C ≠ 0) :
    (∀ x ∈ C.kerᗮ, C.reducedMinModulus * ‖x‖ ≤ ‖C x‖) ∧
    C.reducedMinModulus = sInf (spectrum ℝ C.modulus \ {0}) ∧
    (0 < C.reducedMinModulus ↔ IsClosed (C.range : Set H)) ∧
    (0 < C.reducedMinModulus ↔
      ((0 : ℝ) ∈ spectrum ℝ C.modulus → ∃ δ > 0, ∀ t ∈ spectrum ℝ C.modulus, t = 0 ∨ δ ≤ t)) ∧
    (∀ (hu : IsUnit C),
      C.reducedMinModulus = ‖(hu.unit⁻¹ : (H →L[ℂ] H)ˣ).val‖⁻¹) ∧
    (∀ B : H →L[ℂ] H, B ≠ 0 → C ∘L B ∘L C = C → ‖B‖⁻¹ ≤ C.reducedMinModulus) := by
  have _ : Nontrivial H := by
    by_contra hsub
    have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hsub
    exact hC (Subsingleton.elim C 0)
  exact ⟨fun _ hx ↦ C.reducedMinModulus_mul_norm_le_norm_apply hx,
   reducedMinModulus_eq_sInf_spectrum_modulus hC,
   reducedMinModulus_pos_iff_isClosed_range hC,
   reducedMinModulus_pos_iff_zero_isolated hC,
   fun hu ↦ reducedMinModulus_eq_inv_norm_inv_of_isUnit hu,
   fun _ hB hCBC ↦ inv_norm_le_reducedMinModulus_of_comp_eq hC hB hCBC⟩

end ReducedModulusSummary

section Coro4a0

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Corollary 3.2(1)**: for $a \in \mathcal{A}_+$, $\beta(a) > 0$ if and only
if $0 \in \sigma_{\mathbb{R}}(a)$ is isolated whenever $a \notin \mathrm{GL}(\mathcal{A})$
(equivalently, $0$ is not an accumulation point of $\sigma_{\mathbb{R}}(a)$). -/
theorem spectralLowerBound_pos_iff_zero_isolated {a : A} (ha : 0 ≤ a) :
    (0 < spectralLowerBound a ↔
      (¬ IsUnit a → (0 : ℝ) ∈ spectrum ℝ a →
        ∃ δ > 0, ∀ t ∈ spectrum ℝ a, t = 0 ∨ δ ≤ t)) ∧
    (0 < spectralLowerBound a ↔ ¬ AccPt (0 : ℝ) (𝓟 (spectrum ℝ a))) :=
  ⟨spectralLowerBound_pos_iff ha, spectralLowerBound_pos_iff_not_accPt ha⟩

/-- **Corollary 3.2(2) (Repaired)**: for $a \in \mathcal{A}_+$ and
$c \in \mathcal{A}_+ \setminus \{0\}$ satisfying $a c a = a$, the spectral lower bound of $a$
satisfies $\beta(a) \ge \|c\|^{-1}$ (in `ℝ≥0∞`, and in `ℝ` when $a \neq 0$). -/
theorem spectralLowerBound_ge_inv_norm_of_mul_mul_eq {a c : A}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hc0 : c ≠ 0) (haca : a * c * a = a) :
    (ENNReal.ofReal ‖c‖)⁻¹ ≤ spectralLowerBound a ∧
      (a ≠ 0 → ‖c‖⁻¹ ≤ (spectralLowerBound a).toReal) :=
  ⟨inv_norm_le_spectralLowerBound_of_mul_mul_eq ha hc hc0 haca,
   fun ha0 ↦ inv_norm_le_toReal_spectralLowerBound_of_mul_mul_eq ha ha0 hc hc0 haca⟩

/-- **Counterexample to literal Corollary 3.2(2)** (`README.md#formalization-notes`): in the unital
$C^*$-algebra
$\mathcal{A} = \mathrm{M}_2(\mathbb{C})$ (`CStarMatrix (Fin 2) (Fin 2) ℂ`), the positive elements
$a = \mathrm{diag}(1, 0) \in \mathcal{A}_+$ and
$c = \mathrm{diag}(1, 1/2) \in \mathcal{A}_+ \setminus \{0\}$ satisfy $a c a = a$, while
$\beta(c) = 1/2 < 1 = \|c\|^{-1}$ (refuting the literal typographic inequality
$\beta(c) \ge \|c\|^{-1}$, whereas $\beta(a) = 1 \ge \|c\|^{-1}$ holds). -/
theorem counterexample_coro4a0_literal_target :
    ∃ a c : CStarMatrix (Fin 2) (Fin 2) ℂ,
      0 ≤ a ∧ a ≠ 0 ∧ 0 ≤ c ∧ c ≠ 0 ∧ a * c * a = a ∧
      ¬ ((ENNReal.ofReal ‖c‖)⁻¹ ≤ spectralLowerBound c) ∧
      (ENNReal.ofReal ‖c‖)⁻¹ ≤ spectralLowerBound a := by
  obtain ⟨a, c, ha_eq, _, ha_nn, hc_nn, hc_ne, haca, _, hle_a, _, hlt_c⟩ :=
    witness_diagOneZero_diagOneHalf_sharpness
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    rw [ha_eq] at h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [CStarMatrix.twoByTwo_apply] at h00
  exact ⟨a, c, ha_nn, ha_ne, hc_nn, hc_ne, haca, not_le_of_gt hlt_c, hle_a⟩

end Coro4a0

/-! ### Section 3.2: Lemma 3.3 — Block Operator Compression on $H_0$ -/

section BlockCompression

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The block operator matrix $T = [T_i T_j]_{1 \le i, j \le n} \in \mathrm{M}_n(\mathcal{B}(H))$
(Equation (3.1)) associated to an $n$-tuple `T : Fin n → (H →L[ℂ] H)`. -/
def blockGramMatrix {n : ℕ} (T : Fin n → (H →L[ℂ] H)) :
    CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H) :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ T i * T j)

/-- Definitional unfolding of `blockGramMatrix` on entries. -/
@[simp, grind =]
theorem blockGramMatrix_apply {n : ℕ} (T : Fin n → (H →L[ℂ] H)) (i j : Fin n) :
    blockGramMatrix T i j = T i * T j := rfl

/-- The Hilbert direct sum $H_0 = \bigoplus_{i=1}^n \mathrm{Ran}(T_i)$ modeled as the $\ell^2$-sum
`PiLp 2 (fun i : Fin n ↦ T i.range)`. -/
abbrev rangeDirectSum {n : ℕ} (T : Fin n → (H →L[ℂ] H)) : Type _ :=
  PiLp 2 (fun i : Fin n ↦ (T i).range)

/-- When each `T i` has closed range, every summand `(T i).range` is a completeSpace Hilbert
space. -/
theorem completeSpace_range_of_isClosed [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) :
    CompleteSpace T.range :=
  hT.completeSpace_coe

/-- The compressed block operator $\hat{T} = [T_{ij}]_{1 \le i, j \le n} \in \mathcal{B}(H_0)$
(Equation (3.1)) where $T_{ij} = T_i T_j|_{\mathrm{Ran}(T_j)} :
\mathrm{Ran}(T_j) \to \mathrm{Ran}(T_i)$, sending $\xi = (\xi_j)_j \in H_0$ to
$(\sum_{j=1}^n T_i (T_j \xi_j))_i \in H_0$. -/
noncomputable def blockRangeCompression {n : ℕ} (T : Fin n → (H →L[ℂ] H)) :
    rangeDirectSum T →L[ℂ] rangeDirectSum T :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun i : Fin n ↦ (T i).range)).symm.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin n,
        ((T i).codRestrict (T i).range (fun x ↦ ⟨x, rfl⟩)).comp
          ((T j).comp ((T j).range.subtypeL.comp (PiLp.proj 2 (fun k ↦ (T k).range) j)))

/-- Coordinate evaluation formula for `blockRangeCompression T`:
`((blockRangeCompression T ξ) i : H) = ∑ j, T i (T j (ξ j))`. -/
@[simp, grind =]
theorem blockRangeCompression_apply_coe {n : ℕ} (T : Fin n → (H →L[ℂ] H))
    (ξ : rangeDirectSum T) (i : Fin n) :
    ((blockRangeCompression T ξ) i : H) = ∑ j : Fin n, T i (T j (ξ j : H)) := by
  have h1 : (blockRangeCompression T ξ) i =
      ∑ j : Fin n, ((T i).codRestrict (T i).range (fun x ↦ ⟨x, rfl⟩)) (T j (ξ j : H)) := by
    simp [blockRangeCompression, sum_apply]
  rw [h1, Submodule.coe_sum]
  rfl

/-- Self-adjointness of `blockRangeCompression T` when each `T i` is self-adjoint and has
completeSpace
range. -/
theorem isSelfAdjoint_blockRangeCompression [CompleteSpace H] {n : ℕ} {T : Fin n → (H →L[ℂ] H)}
    [∀ i, CompleteSpace (T i).range] (hT_sa : ∀ i, IsSelfAdjoint (T i)) :
    IsSelfAdjoint (blockRangeCompression T) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro ξ η
  change ∑ i : Fin n, ⟪((blockRangeCompression T ξ) i : H), (η i : H)⟫_ℂ =
    ∑ i : Fin n, ⟪(ξ i : H), ((blockRangeCompression T η) i : H)⟫_ℂ
  simp_rw [blockRangeCompression_apply_coe, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  calc ⟪T i (T j (ξ j : H)), (η i : H)⟫_ℂ
      = ⟪T j (ξ j : H), (T i).adjoint (η i : H)⟫_ℂ := ((T i).adjoint_inner_right _ _).symm
    _ = ⟪T j (ξ j : H), T i (η i : H)⟫_ℂ := by rw [← (T i).star_eq_adjoint, (hT_sa i).star_eq]
    _ = ⟪(ξ j : H), (T j).adjoint (T i (η i : H))⟫_ℂ := ((T j).adjoint_inner_right _ _).symm
    _ = ⟪(ξ j : H), T j (T i (η i : H))⟫_ℂ := by rw [← (T j).star_eq_adjoint, (hT_sa j).star_eq]

/-- For a self-adjoint bounded operator `T` with closed range, `T.rangeᗮ = T.ker` and
`T.kerᗮ = T.range`. -/
theorem ker_compl_range_of_isSelfAdjoint_isClosed [CompleteSpace H] {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hcl : IsClosed (T.range : Set H)) :
    T.rangeᗮ = T.ker ∧ T.kerᗮ = T.range := by
  have _ : CompleteSpace T.range := hcl.completeSpace_coe
  have h1 : T.rangeᗮ = T.ker := by
    ext x
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker, coe_coe]
    constructor
    · intro hx
      have h0 : ⟪T x, T x⟫_ℂ = 0 := by
        have hmem : T (T x) ∈ T.range := ⟨T x, rfl⟩
        have horth := hx (T (T x)) hmem
        calc ⟪T x, T x⟫_ℂ = ⟪T.adjoint (T x), x⟫_ℂ := (T.adjoint_inner_left x (T x)).symm
          _ = ⟪T (T x), x⟫_ℂ := by rw [← T.star_eq_adjoint, hsa.star_eq]
          _ = 0 := horth
      exact inner_self_eq_zero.mp h0
    · intro hTx y hy
      obtain ⟨z, rfl⟩ := hy
      change ⟪T z, x⟫_ℂ = 0
      calc ⟪T z, x⟫_ℂ = ⟪z, T.adjoint x⟫_ℂ := (T.adjoint_inner_right z x).symm
        _ = ⟪z, T x⟫_ℂ := by rw [← T.star_eq_adjoint, hsa.star_eq]
        _ = 0 := by rw [hTx, inner_zero_right]
  refine ⟨h1, ?_⟩
  rw [← h1, Submodule.orthogonal_orthogonal]

private noncomputable def rowSumCLM {n : ℕ} (T : Fin n → (H →L[ℂ] H)) :
    rangeDirectSum T →L[ℂ] H :=
  ∑ j : Fin n, (T j).comp ((T j).range.subtypeL.comp (PiLp.proj 2 (fun k ↦ (T k).range) j))

private lemma rowSumCLM_apply {n : ℕ} (T : Fin n → (H →L[ℂ] H)) (ξ : rangeDirectSum T) :
    rowSumCLM T ξ = ∑ j : Fin n, T j (ξ j : H) := by
  simp [rowSumCLM, sum_apply]

private noncomputable def colCodRestrictCLM {n : ℕ} (T : Fin n → (H →L[ℂ] H)) :
    H →L[ℂ] rangeDirectSum T :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun i : Fin n ↦ (T i).range)).symm.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi fun i ↦ (T i).codRestrict (T i).range (fun x ↦ ⟨x, rfl⟩)

private lemma colCodRestrictCLM_apply_coe {n : ℕ} (T : Fin n → (H →L[ℂ] H)) (x : H) (i : Fin n) :
    ((colCodRestrictCLM T x) i : H) = T i x := rfl

private lemma colCodRestrict_comp_rowSum {n : ℕ} (T : Fin n → (H →L[ℂ] H)) :
    (colCodRestrictCLM T).comp (rowSumCLM T) = blockRangeCompression T := by
  ext ξ i
  change ((colCodRestrictCLM T (rowSumCLM T ξ)) i : H) = ((blockRangeCompression T ξ) i : H)
  rw [colCodRestrictCLM_apply_coe, rowSumCLM_apply, map_sum, blockRangeCompression_apply_coe]

private lemma rowSum_comp_colCodRestrict {n : ℕ} (T : Fin n → (H →L[ℂ] H)) :
    (rowSumCLM T).comp (colCodRestrictCLM T) = ∑ i : Fin n, T i ^ 2 := by
  ext x
  change rowSumCLM T (colCodRestrictCLM T x) = (∑ i : Fin n, T i ^ 2) x
  rw [rowSumCLM_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [colCodRestrictCLM_apply_coe, sq, mul_apply_eq_comp]

private lemma isUnit_sub_comp_comm_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {A : F →L[ℂ] E} {B : E →L[ℂ] F} {μ : ℂ}
    (hμ : μ ≠ 0) (hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) μ - A.comp B)) :
    IsUnit (algebraMap ℂ (F →L[ℂ] F) μ - B.comp A) := by
  obtain ⟨u, hu_eq⟩ := hu
  let R : E →L[ℂ] E := (↑u⁻¹ : E →L[ℂ] E)
  have hR_left : R * (algebraMap ℂ (E →L[ℂ] E) μ - A.comp B) = 1 := by rw [← hu_eq, u.inv_mul]
  have hR_right : (algebraMap ℂ (E →L[ℂ] E) μ - A.comp B) * R = 1 := by rw [← hu_eq, u.mul_inv]
  let S : F →L[ℂ] F := μ⁻¹ • (1 + B.comp (R.comp A))
  refine isUnit_iff_exists.mpr ⟨S, ?_, ?_⟩
  · dsimp only [S]
    have hAB_R : (A.comp B).comp R = algebraMap ℂ (E →L[ℂ] E) μ * R - 1 := by
      have h : algebraMap ℂ (E →L[ℂ] E) μ * R - (A.comp B).comp R = 1 := by
        calc algebraMap ℂ (E →L[ℂ] E) μ * R - (A.comp B).comp R
            = (algebraMap ℂ (E →L[ℂ] E) μ - A.comp B) * R := (sub_mul _ _ R).symm
          _ = 1 := hR_right
      exact eq_sub_of_add_eq (by rw [← h]; abel)
    ext y
    rw [mul_smul_comm]
    have hy : A (B (R (A y))) = μ • R (A y) - A y := by
      have h1 := DFunLike.congr_fun hAB_R (A y)
      simpa [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp] using h1
    have hBy : B (A (B (R (A y)))) = μ • B (R (A y)) - B (A y) := by
      rw [hy, map_sub, map_smul]
    have hlhs : ((algebraMap ℂ (F →L[ℂ] F) μ - B.comp A) * (1 + B.comp (R.comp A))) y =
        (μ • y + μ • B (R (A y))) - (B (A y) + B (A (B (R (A y))))) := by
      simp only [mul_apply_eq_comp, sub_apply, add_apply, comp_apply,
        Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, map_add]
      abel
    simp only [smul_apply, one_apply_eq_self, hlhs, hBy]
    calc μ⁻¹ • ((μ • y + μ • B (R (A y))) - (B (A y) + (μ • B (R (A y)) - B (A y))))
        = μ⁻¹ • (μ • y) := by congr 1; abel
      _ = y := inv_smul_smul₀ hμ y
  · dsimp only [S]
    have hR_AB : R.comp (A.comp B) = R * algebraMap ℂ (E →L[ℂ] E) μ - 1 := by
      have h : R * algebraMap ℂ (E →L[ℂ] E) μ - R.comp (A.comp B) = 1 := by
        calc R * algebraMap ℂ (E →L[ℂ] E) μ - R.comp (A.comp B)
            = R * (algebraMap ℂ (E →L[ℂ] E) μ - A.comp B) := (mul_sub R _ _).symm
          _ = 1 := hR_left
      exact eq_sub_of_add_eq (by rw [← h]; abel)
    ext y
    rw [smul_mul_assoc]
    have hR_AB_Ay : R (A (B (A y))) = μ • R (A y) - A y := by
      have h1 := DFunLike.congr_fun hR_AB (A y)
      simpa [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp] using h1
    have hlhs : ((1 + B.comp (R.comp A)) * (algebraMap ℂ (F →L[ℂ] F) μ - B.comp A)) y =
        (μ • y - B (A y)) + (μ • B (R (A y)) - B (R (A (B (A y))))) := by
      simp only [mul_apply_eq_comp, sub_apply, add_apply, comp_apply,
        Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, map_sub, map_smul,
        smul_add]
      abel
    simp only [smul_apply, one_apply_eq_self, hlhs, hR_AB_Ay, map_sub, map_smul]
    calc μ⁻¹ • ((μ • y - B (A y)) + (μ • B (R (A y)) - (μ • B (R (A y)) - B (A y))))
        = μ⁻¹ • (μ • y) := by congr 1; abel
      _ = y := inv_smul_smul₀ hμ y

private lemma spectrum_sdiff_zero_comp_comm_clm {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (A : F →L[ℂ] E) (B : E →L[ℂ] F) :
    spectrum ℂ (A.comp B) \ {0} = spectrum ℂ (B.comp A) \ {0} := by
  ext μ
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, spectrum.mem_iff]
  exact and_congr_left fun hμ ↦
    not_congr ⟨isUnit_sub_comp_comm_clm hμ, isUnit_sub_comp_comm_clm hμ⟩

/-- **Lemma 3.3**: let $(T_1, \dots, T_n)$ be positive operators in
$\mathcal{B}(H)$ with closed range (`IsClosed ((T i).range : Set H)`). Suppose the compressed
block operator $\hat{T} = \text{`blockRangeCompression T`}$ is invertible in $\mathcal{B}(H_0)$.
Then:
1. $\sigma_{\mathbb{C}}(\hat{T}) = \sigma_{\mathbb{C}}(\sum_{i=1}^n T_i^2) \setminus \{0\}$ (and
   likewise over $\mathbb{R}$).
2. $0$ is not an accumulation point of $\sigma_{\mathbb{R}}(\sum_{i=1}^n T_i)$ (so if
   $0 \in \sigma(\sum_{i=1}^n T_i)$, then $0$ is an isolated point of $\sigma(\sum_{i=1}^n T_i)$).
3. For any $a_1, \dots, a_n \in \mathcal{B}(H)$ (in particular, in any unital $C^*$-subalgebra
   $\mathcal{E} \subseteq \mathcal{B}(H)$) with $T_i a_i \neq 0$ for every $i$, the family
   $i \mapsto T_i a_i$ is $\mathbb{C}$-linearly independent in $\mathcal{B}(H)$. -/
theorem blockRangeCompression_isUnit_properties [CompleteSpace H] {n : ℕ} {T : Fin n → (H →L[ℂ] H)}
    (hT_pos : ∀ i, (0 : H →L[ℂ] H) ≤ T i)
    (hT_closed : ∀ i, IsClosed ((T i).range : Set H))
    (hThat_unit : IsUnit (blockRangeCompression T)) :
    spectrum ℂ (blockRangeCompression T) = spectrum ℂ (∑ i : Fin n, T i ^ 2) \ {0} ∧
    spectrum ℝ (blockRangeCompression T) = spectrum ℝ (∑ i : Fin n, T i ^ 2) \ {0} ∧
    ¬ AccPt (0 : ℝ) (𝓟 (spectrum ℝ (∑ i : Fin n, T i))) ∧
    (∀ a : Fin n → (H →L[ℂ] H), (∀ i, T i * a i ≠ 0) →
      LinearIndependent ℂ (fun i : Fin n ↦ T i * a i)) := by
  have _ : ∀ i, CompleteSpace (T i).range := fun i ↦ (hT_closed i).completeSpace_coe
  have h0_notMem_C : (0 : ℂ) ∉ spectrum ℂ (blockRangeCompression T) :=
    spectrum.zero_notMem ℂ hThat_unit
  have hspec_C : spectrum ℂ (blockRangeCompression T) =
      spectrum ℂ (∑ i : Fin n, T i ^ 2) \ {0} := by
    calc spectrum ℂ (blockRangeCompression T)
        = spectrum ℂ (blockRangeCompression T) \ {0} :=
            (Set.sdiff_singleton_eq_self h0_notMem_C).symm
      _ = spectrum ℂ ((colCodRestrictCLM T).comp (rowSumCLM T)) \ {0} := by
            rw [colCodRestrict_comp_rowSum]
      _ = spectrum ℂ ((rowSumCLM T).comp (colCodRestrictCLM T)) \ {0} :=
            spectrum_sdiff_zero_comp_comm_clm _ _
      _ = spectrum ℂ (∑ i : Fin n, T i ^ 2) \ {0} := by
            rw [rowSum_comp_colCodRestrict]
  have hsum_sq_nn : (0 : H →L[ℂ] H) ≤ ∑ i : Fin n, T i ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [sq]
    nth_rw 1 [← (hT_pos i).isSelfAdjoint.star_eq]
    exact star_mul_self_nonneg (T i)
  have hsum_nn : (0 : H →L[ℂ] H) ≤ ∑ i : Fin n, T i :=
    Finset.sum_nonneg fun i _ ↦ hT_pos i
  have hspec_R : spectrum ℝ (blockRangeCompression T) =
      spectrum ℝ (∑ i : Fin n, T i ^ 2) \ {0} := by
    ext r
    have h1 : r ∈ spectrum ℝ (blockRangeCompression T) ↔
        (r : ℂ) ∈ spectrum ℂ (blockRangeCompression T) :=
      (spectrum.algebraMap_mem_iff ℂ).symm
    have h2 : r ∈ spectrum ℝ (∑ i : Fin n, T i ^ 2) \ {0} ↔
        (r : ℂ) ∈ spectrum ℂ (∑ i : Fin n, T i ^ 2) \ {0} := by
      rw [Set.mem_sdiff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_singleton_iff,
        ← spectrum.algebraMap_mem_iff ℂ]
      exact and_congr_right' Complex.ofReal_eq_zero.not.symm
    rw [h1, h2, hspec_C]
  have hiso_sum : ¬ AccPt (0 : ℝ) (𝓟 (spectrum ℝ (∑ i : Fin n, T i))) := by
    have h0_notMem_R : (0 : ℝ) ∉ spectrum ℝ (blockRangeCompression T) :=
      spectrum.zero_notMem ℝ hThat_unit
    have hcl_R : IsClosed (spectrum ℝ (blockRangeCompression T)) :=
      (spectrum.isCompact (blockRangeCompression T)).isClosed
    obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.mem_nhds_iff.mp (hcl_R.isOpen_compl.mem_nhds h0_notMem_R)
    have hpos_sq : 0 < CStarAlgebra.spectralLowerBound (∑ i : Fin n, T i ^ 2) := by
      rw [CStarAlgebra.spectralLowerBound_pos_iff hsum_sq_nn]
      intro _ _
      refine ⟨δ₂, hδ₂_pos, fun t ht ↦ ?_⟩
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · refine Or.inr ?_
        have hmem_hat : t ∈ spectrum ℝ (blockRangeCompression T) := by
          rw [hspec_R]; exact ⟨ht, ht0⟩
        by_contra! hlt
        have ht_nn : 0 ≤ t := spectrum_nonneg_of_nonneg hsum_sq_nn ht
        exact hball₂ (by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht_nn] using hlt)
          hmem_hat
    let S₂ : H →L[ℂ] H := ∑ i : Fin n, T i ^ 2
    let S₁ : H →L[ℂ] H := ∑ i : Fin n, T i
    let G : H →L[ℂ] H := CStarAlgebra.moorePenrose S₂
    let Q₀ : H →L[ℂ] H := S₂ * G
    have hQ₀_proj : IsStarProjection Q₀ :=
      CStarAlgebra.isStarProjection_mul_moorePenrose hsum_sq_nn hpos_sq
    let P₀ : H →L[ℂ] H := 1 - Q₀
    have hP₀_proj : IsStarProjection P₀ := hQ₀_proj.one_sub
    have hP₀_S₂ : P₀ * S₂ = 0 := by
      dsimp only [P₀, Q₀, G]
      rw [sub_mul, one_mul, CStarAlgebra.mul_moorePenrose_mul_self hsum_sq_nn hpos_sq, sub_self]
    have hP₀_Ti : ∀ i : Fin n, P₀ * T i = 0 := fun i ↦ by
      have hle_i : T i ^ 2 ≤ S₂ := by
        refine Finset.single_le_sum (f := fun j : Fin n ↦ T j ^ 2) (fun j _ ↦ ?_)
          (Finset.mem_univ i)
        rw [sq]; nth_rw 1 [← (hT_pos j).isSelfAdjoint.star_eq]; exact star_mul_self_nonneg (T j)
      have hconj := hP₀_proj.isSelfAdjoint.conjugate_le_conjugate hle_i
      rw [hP₀_S₂, zero_mul] at hconj
      have hstar_eq : star (T i * P₀) * (T i * P₀) = P₀ * T i ^ 2 * P₀ := by
        rw [star_mul, hP₀_proj.isSelfAdjoint.star_eq, (hT_pos i).isSelfAdjoint.star_eq, sq]
        simp only [mul_assoc]
      have h0_sq : star (T i * P₀) * (T i * P₀) = 0 :=
        le_antisymm (hstar_eq ▸ hconj) (star_mul_self_nonneg _)
      have hTiP₀ : T i * P₀ = 0 := by
        have hn : ‖T i * P₀‖ ^ 2 = 0 := by
          rw [sq, ← CStarRing.norm_star_mul_self, h0_sq, norm_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
      have hs := congrArg star hTiP₀
      rwa [star_mul, hP₀_proj.isSelfAdjoint.star_eq, (hT_pos i).isSelfAdjoint.star_eq,
        star_zero] at hs
    have hQ₀_Ti : ∀ i : Fin n, Q₀ * T i = T i := fun i ↦ by
      have h := hP₀_Ti i
      dsimp only [P₀] at h
      exact (sub_eq_zero.mp (by rwa [sub_mul, one_mul] at h)).symm
    have hQ₀_S₁ : Q₀ * S₁ = S₁ := by
      dsimp only [S₁]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hQ₀_Ti i
    have hS₁_Q₀ : S₁ * Q₀ = S₁ := by
      have hs := congrArg star hQ₀_S₁
      rwa [star_mul, hQ₀_proj.isSelfAdjoint.star_eq, hsum_nn.isSelfAdjoint.star_eq] at hs
    let M : ℝ := (∑ i : Fin n, ‖T i‖) + 1
    have hM_pos : 0 < M := by
      dsimp only [M]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (T i)]
    have hS₂_le : S₂ ≤ M • S₁ := by
      dsimp only [S₂, S₁]
      rw [Finset.smul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsa_i : IsSelfAdjoint (T i) := (hT_pos i).isSelfAdjoint
      have hM_ge : ‖T i‖ ≤ M := by
        dsimp only [M]
        linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (T j)) (Finset.mem_univ i)]
      rw [← sub_nonneg]
      have hcfc : M • T i - T i ^ 2 = cfc (fun t : ℝ ↦ M * t - t ^ 2) (T i) := by
        have hsmul_cfc : M • T i = cfc (fun t : ℝ ↦ M * t) (T i) :=
          (cfc_const_mul_id M (T i) hsa_i).symm
        rw [cfc_sub (fun t : ℝ ↦ M * t) (fun t : ℝ ↦ t ^ 2) (T i)
            (continuous_const.mul continuous_id).continuousOn (continuous_id.pow 2).continuousOn,
          ← hsmul_cfc, cfc_pow_id (R := ℝ) (T i) 2 hsa_i]
      rw [hcfc]
      refine cfc_nonneg fun t ht ↦ ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (hT_pos i) ht
      have htn : t ≤ ‖T i‖ := by
        by_cases hnt : Nontrivial H
        · have h := spectrum.norm_le_norm_of_mem ht
          rwa [Real.norm_eq_abs, abs_of_nonneg ht0] at h
        · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
          have : Subsingleton (H →L[ℂ] H) := inferInstance
          exfalso
          exact ht (isUnit_of_subsingleton _)
      have htM : t ≤ M := htn.trans hM_ge
      nlinarith
    have hS₂P₀_inv : (S₂ + P₀) * (G + P₀) = 1 ∧ (G + P₀) * (S₂ + P₀) = 1 := by
      have hS₂_P₀ : S₂ * P₀ = 0 := by
        have hs := congrArg star hP₀_S₂
        rwa [star_mul, hP₀_proj.isSelfAdjoint.star_eq, hsum_sq_nn.isSelfAdjoint.star_eq,
          star_zero] at hs
      have hGP₀ : G * P₀ = 0 := by
        dsimp only [P₀, Q₀, G]
        rw [mul_sub, mul_one, ← mul_assoc,
          CStarAlgebra.moorePenrose_mul_self_mul hsum_sq_nn hpos_sq, sub_self]
      have hP₀G : P₀ * G = 0 := by
        have hs := congrArg star hGP₀
        rwa [star_mul, hP₀_proj.isSelfAdjoint.star_eq,
          (CStarAlgebra.moorePenrose_nonneg hsum_sq_nn).isSelfAdjoint.star_eq, star_zero] at hs
      have hSG : S₂ * G = Q₀ := rfl
      have hGS : G * S₂ = Q₀ := (CStarAlgebra.commute_moorePenrose S₂).symm
      have hQ₀P₀ : Q₀ + P₀ = 1 := by dsimp only [P₀]; abel
      constructor
      · calc (S₂ + P₀) * (G + P₀) = S₂ * G + S₂ * P₀ + P₀ * G + P₀ * P₀ := by noncomm_ring
          _ = Q₀ + P₀ := by rw [hSG, hS₂_P₀, hP₀G, hP₀_proj.isIdempotentElem.eq]; abel
          _ = 1 := hQ₀P₀
      · calc (G + P₀) * (S₂ + P₀) = G * S₂ + G * P₀ + P₀ * S₂ + P₀ * P₀ := by noncomm_ring
          _ = Q₀ + P₀ := by rw [hGS, hGP₀, hP₀_S₂, hP₀_proj.isIdempotentElem.eq]; abel
          _ = 1 := hQ₀P₀
    have hS₂P₀_unit : IsUnit (S₂ + P₀) :=
      isUnit_iff_exists.mpr ⟨G + P₀, hS₂P₀_inv.1, hS₂P₀_inv.2⟩
    have hS₂P₀_nn : 0 ≤ S₂ + P₀ := add_nonneg hsum_sq_nn hP₀_proj.nonneg
    let m : ℝ := min M⁻¹ 1
    have hm_pos : 0 < m := lt_min (inv_pos.mpr hM_pos) zero_lt_one
    have hS₁P₀_ge : m • (S₂ + P₀) ≤ S₁ + P₀ := by
      rw [smul_add]
      refine add_le_add ?_ ?_
      · have h1 : M⁻¹ • S₂ ≤ S₁ := by
          have h := smul_le_smul_of_nonneg_left hS₂_le (inv_nonneg.mpr hM_pos.le)
          rwa [inv_smul_smul₀ hM_pos.ne'] at h
        exact (smul_le_smul_of_nonneg_right (min_le_left M⁻¹ 1) hsum_sq_nn).trans h1
      · simpa only [one_smul] using
          smul_le_smul_of_nonneg_right (min_le_right M⁻¹ 1) hP₀_proj.nonneg
    have hS₁P₀_unit : IsUnit (S₁ + P₀) :=
      isUnit_of_ge_smul_pos_unit hS₂P₀_nn hS₂P₀_unit hm_pos hS₁P₀_ge
    have hQ₀S₁Q₀ : Q₀ * S₁ * Q₀ = S₁ := by rw [hQ₀_S₁, hS₁_Q₀]
    obtain ⟨W₁, _, hS₁W₁, _⟩ :=
      exists_corner_inv_of_add_compl_isUnit hQ₀_proj.isIdempotentElem
        hQ₀_proj.mul_one_sub_self hQ₀_proj.one_sub_mul_self hQ₀S₁Q₀ hS₁P₀_unit
    have hS₁_W₁_S₁ : S₁ * W₁ * S₁ = S₁ := by rw [hS₁W₁, hQ₀_S₁]
    change ¬ AccPt (0 : ℝ) (𝓟 (spectrum ℝ S₁))
    by_cases hS₁_zero : S₁ = 0
    · rw [hS₁_zero]
      exact (CStarAlgebra.spectralLowerBound_pos_iff_not_accPt (le_refl (0 : H →L[ℂ] H))).mp
        (by simp [CStarAlgebra.spectralLowerBound_zero])
    · have hW₁_ne : W₁ ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero, zero_mul] at hS₁_W₁_S₁
        exact hS₁_zero hS₁_W₁_S₁.symm
      have hcomp : S₁ ∘L W₁ ∘L S₁ = S₁ := hS₁_W₁_S₁
      have hle := inv_norm_le_reducedMinModulus_of_comp_eq hS₁_zero hW₁_ne hcomp
      have hpos_red : 0 < S₁.reducedMinModulus :=
        (inv_pos.mpr (norm_pos_iff.mpr hW₁_ne)).trans_le hle
      have hpos_beta : 0 < CStarAlgebra.spectralLowerBound S₁ := by
        rw [CStarAlgebra.spectralLowerBound_eq_reducedMinModulus
          (StarAlgHom.id ℂ (H →L[ℂ] H)) Function.injective_id hsum_nn hS₁_zero]
        exact ENNReal.ofReal_pos.mpr hpos_red
      exact (CStarAlgebra.spectralLowerBound_pos_iff_not_accPt hsum_nn).mp hpos_beta
  refine ⟨hspec_C, hspec_R, hiso_sum, fun a hTa_ne ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hTi_ne : ∀ i : Fin n, T i ≠ 0 := fun i h0 ↦ hTa_ne i (by rw [h0, zero_mul])
  have hTi_mp : ∀ i : Fin n, T i * CStarAlgebra.moorePenrose (T i) * T i = T i := fun i ↦ by
    have hpos_i : 0 < CStarAlgebra.spectralLowerBound (T i) := by
      rw [CStarAlgebra.spectralLowerBound_pos_iff_isClosed_range
        (StarAlgHom.id ℂ (H →L[ℂ] H)) Function.injective_id (hT_pos i) (hTi_ne i)]
      exact hT_closed i
    exact CStarAlgebra.mul_moorePenrose_mul_self (hT_pos i) hpos_i
  have hzero_on_vec : ∀ (v : H) (i : Fin n),
      c i • T i (CStarAlgebra.moorePenrose (T i) (a i v)) = 0 := fun v ↦ by
    let ξ : rangeDirectSum T :=
      WithLp.toLp 2 fun j : Fin n ↦
        (⟨c j • T j (CStarAlgebra.moorePenrose (T j) (a j v)),
          ⟨c j • CStarAlgebra.moorePenrose (T j) (a j v), map_smul (T j) _ _⟩⟩ : (T j).range)
    have hThat_ξ : blockRangeCompression T ξ = 0 := by
      ext k
      change ((blockRangeCompression T ξ) k : H) = 0
      rw [blockRangeCompression_apply_coe]
      change ∑ j : Fin n, T k (T j (c j • T j (CStarAlgebra.moorePenrose (T j) (a j v)))) = 0
      have hterm : ∀ j : Fin n,
          T k (T j (c j • T j (CStarAlgebra.moorePenrose (T j) (a j v)))) =
            c j • (T k ((T j * a j) v)) := fun j ↦ by
        rw [map_smul, map_smul]
        congr 1
        apply congrArg (T k)
        calc T j (T j (CStarAlgebra.moorePenrose (T j) (a j v)))
            = (T j * (T j * CStarAlgebra.moorePenrose (T j))) (a j v) := rfl
          _ = (T j * (CStarAlgebra.moorePenrose (T j) * T j)) (a j v) := by
                rw [CStarAlgebra.commute_moorePenrose (T j)]
          _ = ((T j * CStarAlgebra.moorePenrose (T j) * T j) * a j) v := by
                simp only [mul_assoc, mul_apply_eq_comp]
          _ = (T j * a j) v := by rw [hTi_mp j]
      simp_rw [hterm, ← map_smul (T k), ← map_sum]
      have hsum_v : ∑ j : Fin n, c j • (T j * a j) v = 0 := by
        simpa [sum_apply] using DFunLike.congr_fun hc v
      rw [hsum_v, map_zero]
    obtain ⟨u, hu⟩ := hThat_unit
    have hξ0 : ξ = 0 := by
      calc ξ = ((↑u⁻¹ : rangeDirectSum T →L[ℂ] rangeDirectSum T) * (u : _)) ξ := by
            rw [u.inv_mul, one_apply_eq_self]
        _ = (↑u⁻¹ : rangeDirectSum T →L[ℂ] rangeDirectSum T) (blockRangeCompression T ξ) := by
            rw [hu]; rfl
        _ = 0 := by rw [hThat_ξ, map_zero]
    intro i
    exact congrArg (fun z : rangeDirectSum T ↦ (z i : H)) hξ0
  intro i
  by_contra hci
  apply hTa_ne i
  ext v
  have hv := hzero_on_vec v i
  have hmp_v : T i (CStarAlgebra.moorePenrose (T i) (a i v)) = 0 :=
    (smul_eq_zero.mp hv).resolve_left hci
  calc (T i * a i) v
      = (T i * CStarAlgebra.moorePenrose (T i) * T i) (a i v) := by
          rw [hTi_mp i]; rfl
    _ = T i (T i (CStarAlgebra.moorePenrose (T i) (a i v))) := by
          rw [mul_assoc, ← CStarAlgebra.commute_moorePenrose (T i)]
          rfl
    _ = 0 := by rw [hmp_v, map_zero]

end BlockCompression

/-! ### Section 3.3: Lemma 3.4 and Proposition 3.5 -/

section MatrixDiagDom

open Matrix

/-- **Lemma 3.4** (`\label{lem4c}`, Hermitian Levy–Desplanques): if an $n \times n$ self-adjoint
complex matrix $C = [c_{ij}]$ satisfies $\sum_{j \neq i} |c_{ij}| < \mathrm{Re}(c_{ii})$ for every
$i$, then $C$ is invertible and positive definite (`IsUnit C ∧ C.PosDef`). -/
theorem isUnit_and_posDef_of_isHermitian_strictDiagDom {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hH : C.IsHermitian)
    (hdom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖C i j‖ < (C i i).re) :
    IsUnit C ∧ C.PosDef := by
  have hdiag_nn : ∀ i : Fin n, 0 ≤ RCLike.re (C i i) := fun i ↦ by
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖C i j‖ :=
      Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    exact hnn.trans (hdom i).le
  have hstrict : C.IsStrictlyRowDiagDominant := by
    rw [isStrictlyRowDiagDominant_iff]
    intro i
    have him : (C i i).im = 0 := by
      have hconj : star (C i i) = C i i := by simpa using congr_fun (congr_fun hH i) i
      exact Complex.conj_eq_iff_im.mp hconj
    have hnorm_diag : ‖C i i‖ = (C i i).re := by
      let r : ℝ := (C i i).re
      have hr_nn : 0 ≤ r := hdiag_nn i
      have hre : C i i = (r : ℂ) := Complex.ext rfl him
      calc ‖C i i‖ = ‖(r : ℂ)‖ := congrArg norm hre
        _ = |r| := Complex.norm_real r
        _ = r := abs_of_nonneg hr_nn
    rw [offDiagRowSum_def, hnorm_diag]
    exact hdom i
  exact ⟨hstrict.isUnit, hH.posDef_of_isStrictlyRowDiagDominant hdiag_nn hstrict⟩

end MatrixDiagDom

section Prop4a

private lemma posDef_real_rayleigh_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ α : ℝ, 0 < α ∧ ∀ x : Fin n → ℝ, α * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (M *ᵥ x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set E := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let i0 : Fin n := ⟨0, hn⟩
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single i0 1, by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]
    norm_num⟩
  let q : E → ℝ := fun v ↦ (v : Fin n → ℝ) ⬝ᵥ (M *ᵥ (v : Fin n → ℝ))
  have hq_cont : Continuous q := by
    let projE (k : Fin n) : E → ℝ := EuclideanSpace.proj k
    have hproj_cont (k : Fin n) : Continuous (projE k) := (EuclideanSpace.proj k).continuous
    have heq : q = fun v : E ↦ ∑ i : Fin n, ∑ j : Fin n, projE i v * M i j * projE j v := by
      ext v
      dsimp only [q, projE]
      rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
      rfl
    rw [heq]
    exact by fun_prop
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [S] using hv₀_mem
  have hv₀_ne : (v₀ : Fin n → ℝ) ≠ 0 := fun h0 ↦ by
    have hv0 : v₀ = 0 := by ext i; exact congr_fun h0 i
    rw [hv0, norm_zero] at hv₀_norm
    norm_num at hv₀_norm
  let α : ℝ := q v₀
  have hα_pos : 0 < α := by
    have hpos := hM.dotProduct_mulVec_pos hv₀_ne
    simpa [α, q] using hpos
  refine ⟨α, hα_pos, fun x ↦ ?_⟩
  let vx : E := WithLp.toLp 2 x
  have hnorm_sq : ‖vx‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs (x i) ▸ sq_abs (x i)
  by_cases hx0 : ‖vx‖ = 0
  · have hx_zero : x = 0 := by
      have hvx0 : vx = 0 := norm_eq_zero.mp hx0
      ext i; exact congrArg (fun w : E ↦ w i) hvx0
    subst hx_zero
    simp
  · have r_pos : 0 < ‖vx‖ := lt_of_le_of_ne (norm_nonneg vx) (Ne.symm hx0)
    let u : E := ‖vx‖⁻¹ • vx
    have hu_mem : u ∈ S := by
      simp [S, u, norm_smul, inv_mul_cancel₀ hx0]
    have hmin_u : α ≤ q u := hv₀_min hu_mem
    have hq_scale : q u = (‖vx‖ ^ 2)⁻¹ * (x ⬝ᵥ (M *ᵥ x)) := by
      have hu_coe : (u : Fin n → ℝ) = ‖vx‖⁻¹ • x := rfl
      dsimp only [q]
      rw [hu_coe, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hq_scale, le_inv_mul_iff₀ (sq_pos_of_pos r_pos), mul_comm, hnorm_sq] at hmin_u
    exact hmin_u

private lemma isUnit_selfAdjoint_of_re_inner_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {L : E →L[ℂ] E} (hsa : IsSelfAdjoint L)
    {α : ℝ} (hα : 0 < α) (hge : ∀ x : E, α * ‖x‖ ^ 2 ≤ (⟪L x, x⟫_ℂ).re) :
    IsUnit L := by
  have hle : algebraMap ℝ (E →L[ℂ] E) α ≤ L := by
    rw [ContinuousLinearMap.le_def]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      refine hsa.sub ?_
      rw [Algebra.algebraMap_eq_smul_one, IsSelfAdjoint, ← Complex.coe_smul, star_smul,
        Complex.star_def, Complex.conj_ofReal, star_one]
    · change 0 ≤ (⟪(L - algebraMap ℝ (E →L[ℂ] E) α) x, x⟫_ℂ).re
      have hre_xx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x
      rw [sub_apply, Algebra.algebraMap_eq_smul_one,
        ← Complex.coe_smul α (1 : E →L[ℂ] E), smul_apply,
        one_apply_eq_self, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, hre_xx, sub_nonneg]
      exact hge x
  exact isUnit_of_algebraMap_le hα hle

/-- Construct a real symmetric strictly diagonally dominant comparison matrix
$S_0 = (d \text{ on diag}, -w_{ij} \text{ off diag})$ and extract its positive-definite Rayleigh
lower bound via Lemma 3.4 (`isUnit_and_posDef_of_isHermitian_strictDiagDom`). -/
private lemma exists_rayleigh_of_symm_offDiag_lt {n : ℕ} (hn : 2 ≤ n)
    {d : ℝ} {w : Fin n → Fin n → ℝ}
    (hw_symm : ∀ i j, w i j = w j i)
    (hw_nn : ∀ i j, i ≠ j → 0 ≤ w i j)
    (hsum_lt : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i j < d) :
    ∃ α : ℝ, 0 < α ∧ ∀ x : Fin n → ℝ,
      α * ∑ i, x i ^ 2 ≤
        ∑ i, d * x i ^ 2 - ∑ i, ∑ j ∈ Finset.univ.erase i, w i j * x i * x j := by
  let S₀_R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i = j then d else -w i j
  let S₀_C : Matrix (Fin n) (Fin n) ℂ := S₀_R.map Complex.ofReal
  have hH_C : S₀_C.IsHermitian := by
    ext i j
    simp only [S₀_C, S₀_R, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.of_apply,
      Complex.star_def, Complex.conj_ofReal]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji, hw_symm j i]
  have hdom_C : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖S₀_C i j‖ < (S₀_C i i).re := fun i ↦ by
    have hdiag : (S₀_C i i).re = d := by simp [S₀_C, S₀_R]
    have hoff : ∀ j ∈ Finset.univ.erase i, ‖S₀_C i j‖ = w i j := fun j hj ↦ by
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [S₀_C, S₀_R, hji, abs_of_nonneg (hw_nn i j hji)]
    rw [hdiag, Finset.sum_congr rfl hoff]
    exact hsum_lt i
  have hpos_C : S₀_C.PosDef := (isUnit_and_posDef_of_isHermitian_strictDiagDom hH_C hdom_C).2
  have hH_R : S₀_R.IsHermitian := by
    ext i j
    simp only [S₀_R, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij, hw_symm j i]
  have hpos_R : S₀_R.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH_R fun x hx ↦ ?_
    let xC : Fin n → ℂ := fun i ↦ (x i : ℂ)
    have hxC_ne : xC ≠ 0 := fun h0 ↦ hx (funext fun i ↦ Complex.ofReal_eq_zero.mp (congr_fun h0 i))
    have hpos := hpos_C.dotProduct_mulVec_pos hxC_ne
    have heq : star xC ⬝ᵥ (S₀_C *ᵥ xC) = ((x ⬝ᵥ (S₀_R *ᵥ x) : ℝ) : ℂ) := by
      rw [Matrix.dot_mulVec_eq_sum_sum, Matrix.dot_mulVec_eq_sum_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [S₀_C, xC]
    rw [heq] at hpos
    exact Complex.zero_lt_real.mp hpos
  obtain ⟨α, hα_pos, hray⟩ := posDef_real_rayleigh_lower_bound (by omega) hpos_R
  refine ⟨α, hα_pos, fun x ↦ (hray x).trans_eq ?_⟩
  rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n, x i * S₀_R i j * x j) =
        d * x i ^ 2 - ∑ j ∈ Finset.univ.erase i, w i j * x i * x j := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag_i : S₀_R i i = d := by simp [S₀_R]
    rw [hdiag_i]
    have hrest : ∑ j ∈ Finset.univ.erase i, x i * S₀_R i j * x j =
        -∑ j ∈ Finset.univ.erase i, w i j * x i * x j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hoff_ij : S₀_R i j = -w i j := by simp [S₀_R, hij]
      rw [hoff_ij]
      ring
    rw [hrest]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_sub_distrib]

/-- **Proposition 3.5** (`\label{prop4a}`, with repaired upper bound in (1)):
let $T_1, \dots, T_n \in \mathcal{A}_+$ ($n \ge 2$) in a unital complex $C^*$-algebra $\mathcal{A}$,
and suppose $\rho > 0$ satisfies $\mathrm{ofReal}(\rho) \le \beta(T_i)$ for all $i \in \{1, \dots,
n\}$ and $\delta \in [0, (n - 1)^{-1} \rho^2)$ satisfies $\|T_i T_j\| \le \delta$ whenever $i \neq
j$ (with $\delta > 0$ if $\max_{i \neq j} \|T_i T_j\| = \delta$, i.e. $\max_{i \neq j} \|T_i T_j\| <
(n - 1)^{-1} \rho^2$):
1. Every $\lambda \in \sigma_{\mathbb{R}}(\sum_{i=1}^n T_i^2) \setminus \{0\}$ satisfies
   $\rho^2 - (n - 1)\delta \le \lambda$, and for any $M \ge 0$ with $\forall i, \|T_i\| \le M$ one
   has $\lambda \le M^2 + (n - 1)\delta$ (in particular, when $\forall i, \|T_i\| \le \rho$,
   $\sigma_{\mathbb{R}}(\sum_{i=1}^n T_i^2) \setminus \{0\} \subseteq [\rho^2 - (n - 1)\delta,
   \rho^2 + (n - 1)\delta]$).
2. $0$ is not an accumulation point of $\sigma_{\mathbb{R}}(\sum_{i=1}^n T_i)$ (so $0$ is isolated
   whenever $0 \in \sigma_{\mathbb{R}}(\sum_{i=1}^n T_i)$).
3. $(\sum_{i=1}^n T_i)\mathcal{A} = T_1\mathcal{A} \dotplus \cdots \dotplus T_n\mathcal{A}$:
   `iSupIndep (fun i ↦ rightIdealSubmodule (T i))` and
   `(⨆ i, rightIdealSubmodule (T i)) = rightIdealSubmodule (∑ i, T i)`. -/
theorem spectrum_sum_sq_subset_and_directSum_of_offDiag_lt {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : ℕ} (hn : 2 ≤ n) {T : Fin n → A}
    (hT_nn : ∀ i, 0 ≤ T i)
    {ρ δ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_le : ∀ i, ENNReal.ofReal ρ ≤ spectralLowerBound (T i))
    (hδ_bound : ∀ i j, i ≠ j → ‖T i * T j‖ ≤ δ)
    (hδ_lt : δ < ((n : ℝ) - 1)⁻¹ * ρ ^ 2) :
    (∀ lam ∈ spectrum ℝ (∑ i, T i ^ 2) \ {0}, ρ ^ 2 - ((n : ℝ) - 1) * δ ≤ lam) ∧
    (∀ M : ℝ, (∀ i, ‖T i‖ ≤ M) →
      ∀ lam ∈ spectrum ℝ (∑ i, T i ^ 2) \ {0}, lam ≤ M ^ 2 + ((n : ℝ) - 1) * δ) ∧
    ((∀ i, ‖T i‖ ≤ ρ) →
      spectrum ℝ (∑ i, T i ^ 2) \ {0} ⊆
        Set.Icc (ρ ^ 2 - ((n : ℝ) - 1) * δ) (ρ ^ 2 + ((n : ℝ) - 1) * δ)) ∧
    ¬ AccPt (0 : ℝ) (𝓟 (spectrum ℝ (∑ i, T i))) ∧
    iSupIndep (fun i : Fin n ↦ rightIdealSubmodule (T i)) ∧
    (⨆ i : Fin n, rightIdealSubmodule (T i)) = rightIdealSubmodule (∑ i, T i) := by
  classical
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨H, _, _, _, ψ, hψ_iso⟩ := exists_unital_isometric_starAlgHom A
  have hψ_inj : Function.Injective ψ := hψ_iso.injective
  let S : Fin n → (H →L[ℂ] H) := fun i ↦ ψ (T i)
  have hS_pos : ∀ i : Fin n, (0 : H →L[ℂ] H) ≤ S i := fun i ↦ by
    simpa only [map_zero] using OrderHomClass.mono ψ (hT_nn i)
  have hS_sa : ∀ i : Fin n, IsSelfAdjoint (S i) := fun i ↦ (hS_pos i).isSelfAdjoint
  have hS_closed : ∀ i : Fin n, IsClosed ((S i).range : Set H) := fun i ↦ by
    by_cases hTi0 : T i = 0
    · have hSi0 : S i = 0 := by dsimp [S]; rw [hTi0, map_zero]
      rw [hSi0]
      have hbot : ((0 : H →L[ℂ] H).range : Set H) = {0} := by
        ext y; simp
      rw [hbot]; exact isClosed_singleton
    · have hpos_i : 0 < spectralLowerBound (T i) :=
        (ENNReal.ofReal_pos.mpr hρ_pos).trans_le (hρ_le i)
      exact (spectralLowerBound_pos_iff_isClosed_range ψ hψ_inj (hT_nn i) hTi0).mp hpos_i
  have _ : ∀ i : Fin n, CompleteSpace (S i).range := fun i ↦ (hS_closed i).completeSpace_coe
  let S_hat := blockRangeCompression S
  have hS_hat_sa : IsSelfAdjoint S_hat :=
    isSelfAdjoint_blockRangeCompression hS_sa
  have hSi_lower : ∀ (i : Fin n) (v : (S i).range), ρ * ‖(v : H)‖ ≤ ‖S i (v : H)‖ := fun i v ↦ by
    by_cases hTi0 : T i = 0
    · have hSi0 : S i = 0 := by dsimp [S]; rw [hTi0, map_zero]
      obtain ⟨y, hy⟩ := v.2
      have hv0 : (v : H) = 0 := by rw [← hy, hSi0]; rfl
      simp [hv0]
    · have hker_eq := (ker_compl_range_of_isSelfAdjoint_isClosed
        (hS_sa i) (hS_closed i)).2
      have hv_orth : (v : H) ∈ (S i).kerᗮ := hker_eq.symm ▸ v.2
      have h1 := (S i).reducedMinModulus_mul_norm_le_norm_apply hv_orth
      have hred_ge : ρ ≤ (S i).reducedMinModulus := by
        have hbeta := hρ_le i
        rw [spectralLowerBound_eq_reducedMinModulus ψ hψ_inj (hT_nn i) hTi0] at hbeta
        exact (ENNReal.ofReal_le_ofReal_iff (S i).reducedMinModulus_nonneg).mp hbeta
      exact (mul_le_mul_of_nonneg_right hred_ge (norm_nonneg (v : H))).trans h1
  let w : Fin n → Fin n → ℝ := fun i j ↦ if i = j then 0 else ‖T i * T j‖
  have hw_symm : ∀ i j, w i j = w j i := fun i j ↦ by
    dsimp only [w]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte]
      calc ‖T i * T j‖ = ‖star (T i * T j)‖ := (norm_star _).symm
        _ = ‖T j * T i‖ := by
              rw [star_mul, (hT_nn j).isSelfAdjoint.star_eq, (hT_nn i).isSelfAdjoint.star_eq]
  have hw_nn : ∀ i j, i ≠ j → 0 ≤ w i j := fun i j hij ↦ by simp [w, hij]
  have hw_le_δ : ∀ i j, i ≠ j → w i j ≤ δ := fun i j hij ↦ by
    simp only [w, hij, ↓reduceIte]; exact hδ_bound i j hij
  have hw_sum_le : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i j ≤ ((n : ℝ) - 1) * δ := fun i ↦ by
    calc ∑ j ∈ Finset.univ.erase i, w i j
        ≤ ∑ _j ∈ Finset.univ.erase i, δ :=
          Finset.sum_le_sum fun j hj ↦ hw_le_δ i j (Finset.mem_erase.mp hj).1.symm
      _ = ((Finset.univ.erase i).card : ℝ) * δ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℝ) - 1) * δ := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega), Nat.cast_one]
  have hoff_inner : ∀ (ξ : rangeDirectSum S) (i j : Fin n), i ≠ j →
      |(⟪S i (S j (ξ j : H)), (ξ i : H)⟫_ℂ).re| ≤ w i j * ‖(ξ i : H)‖ * ‖(ξ j : H)‖ :=
    fun ξ i j hij ↦ by
      have hnorm_SiSj : ‖S i * S j‖ = ‖T i * T j‖ := by
        dsimp only [S]
        rw [← map_mul]
        exact NonUnitalStarAlgHom.norm_map ψ.toNonUnitalStarAlgHom hψ_inj (T i * T j)
      calc |(⟪S i (S j (ξ j : H)), (ξ i : H)⟫_ℂ).re|
          ≤ ‖⟪S i (S j (ξ j : H)), (ξ i : H)⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖S i (S j (ξ j : H))‖ * ‖(ξ i : H)‖ := norm_inner_le_norm _ _
        _ = ‖(S i * S j) (ξ j : H)‖ * ‖(ξ i : H)‖ := rfl
        _ ≤ (‖S i * S j‖ * ‖(ξ j : H)‖) * ‖(ξ i : H)‖ :=
              mul_le_mul_of_nonneg_right ((S i * S j).le_opNorm _) (norm_nonneg _)
        _ = w i j * ‖(ξ i : H)‖ * ‖(ξ j : H)‖ := by
              simp only [w, hij, ↓reduceIte, hnorm_SiSj]; ring
  have hS_hat_re : ∀ ξ : rangeDirectSum S,
      (⟪S_hat ξ, ξ⟫_ℂ).re =
        ∑ i : Fin n, ‖S i (ξ i : H)‖ ^ 2 +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (⟪S i (S j (ξ j : H)), (ξ i : H)⟫_ℂ).re :=
    fun ξ ↦ by
      have hinner : ⟪S_hat ξ, ξ⟫_ℂ =
          ∑ i : Fin n, ∑ j : Fin n, ⟪S i (S j (ξ j : H)), (ξ i : H)⟫_ℂ := by
        change ∑ i : Fin n, ⟪((S_hat ξ) i : H), (ξ i : H)⟫_ℂ = _
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [blockRangeCompression_apply_coe, sum_inner]
      have hre := congrArg Complex.re hinner
      rw [Complex.re_sum] at hre
      rw [hre]
      have hsplit : ∀ i : Fin n,
          (∑ j : Fin n, ⟪S i (S j (ξ j : H)), (ξ i : H)⟫_ℂ).re =
            ‖S i (ξ i : H)‖ ^ 2 +
              ∑ j ∈ Finset.univ.erase i, (⟪S i (S j (ξ j : H)), (ξ i : H)⟫_ℂ).re := fun i ↦ by
        rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        calc (⟪S i (S i (ξ i : H)), (ξ i : H)⟫_ℂ).re
            = (⟪S i (ξ i : H), (S i).adjoint (ξ i : H)⟫_ℂ).re := by
                rw [(S i).adjoint_inner_right]
          _ = (⟪S i (ξ i : H), S i (ξ i : H)⟫_ℂ).re := by
                rw [← (S i).star_eq_adjoint, (hS_sa i).star_eq]
          _ = ‖S i (ξ i : H)‖ ^ 2 := by
                simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (S i (ξ i : H))
      rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib]
  have hS_hat_sub_unit : ∀ lam : ℝ, lam < ρ ^ 2 - ((n : ℝ) - 1) * δ →
      IsUnit (S_hat - algebraMap ℝ _ lam) := fun lam hlam ↦ by
    have hsum_lt : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i j < ρ ^ 2 - lam := fun i ↦ by
      have h1 := hw_sum_le i
      linarith
    obtain ⟨α, hα_pos, hray⟩ := exists_rayleigh_of_symm_offDiag_lt hn hw_symm hw_nn hsum_lt
    have hsa_L : IsSelfAdjoint (S_hat - algebraMap ℝ _ lam) := by
      refine hS_hat_sa.sub ?_
      rw [Algebra.algebraMap_eq_smul_one, IsSelfAdjoint, ← Complex.coe_smul, star_smul,
        Complex.star_def, Complex.conj_ofReal, star_one]
    refine isUnit_selfAdjoint_of_re_inner_ge hsa_L hα_pos fun ξ ↦ ?_
    have hre_ξ : (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ξ
    have hnorm_sq_ξ : ‖ξ‖ ^ 2 = ∑ i : Fin n, ‖(ξ i : H)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      rfl
    rw [sub_apply, Algebra.algebraMap_eq_smul_one,
      ← Complex.coe_smul lam (1 : _), smul_apply,
      one_apply_eq_self, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, hre_ξ, hS_hat_re ξ]
    have h1 := hray (fun i ↦ ‖(ξ i : H)‖)
    rw [← hnorm_sq_ξ] at h1
    refine h1.trans ?_
    have hdiag_ge : ∑ i : Fin n, (ρ ^ 2 - lam) * ‖(ξ i : H)‖ ^ 2 ≤
        (∑ i : Fin n, ‖S i (ξ i : H)‖ ^ 2) - lam * ‖ξ‖ ^ 2 := by
      rw [hnorm_sq_ξ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlow := hSi_lower i (ξ i)
      have hsq : (ρ * ‖(ξ i : H)‖) ^ 2 ≤ ‖S i (ξ i : H)‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hρ_pos.le (norm_nonneg _)) hlow 2
      linarith [show (ρ * ‖(ξ i : H)‖) ^ 2 = ρ ^ 2 * ‖(ξ i : H)‖ ^ 2 by ring]
    have hoff_ge : -∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          w i j * ‖(ξ i : H)‖ * ‖(ξ j : H)‖ ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (⟪S i (S j (ξ j : H)), (ξ i : H)⟫_ℂ).re := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact neg_le_of_abs_le (hoff_inner ξ i j hij)
    linarith
  have hgap_pos : 0 < ρ ^ 2 - ((n : ℝ) - 1) * δ := by
    have h : ((n : ℝ) - 1) * δ < ρ ^ 2 := by
      have h1 := mul_lt_mul_of_pos_left hδ_lt hn1_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hn1_pos.ne', one_mul] at h1
    linarith
  have hS_hat_unit : IsUnit S_hat := by
    simpa using hS_hat_sub_unit 0 hgap_pos
  obtain ⟨_, hspec_S_R, hiso_S, -⟩ :=
    blockRangeCompression_isUnit_properties hS_pos hS_closed hS_hat_unit
  have hsum_sq_nn : 0 ≤ ∑ i : Fin n, T i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by
      rw [sq]; nth_rw 1 [← (hT_nn i).isSelfAdjoint.star_eq]; exact star_mul_self_nonneg (T i)
  have hsum_nn : 0 ≤ ∑ i : Fin n, T i := Finset.sum_nonneg fun i _ ↦ hT_nn i
  have hmap_sq : ψ (∑ i : Fin n, T i ^ 2) = ∑ i : Fin n, S i ^ 2 := by
    simp [S, map_sum, map_pow]
  have hmap_sum : ψ (∑ i : Fin n, T i) = ∑ i : Fin n, S i := by
    simp [S, map_sum]
  have hspec_sq_eq : spectrum ℝ (∑ i : Fin n, S i ^ 2) = spectrum ℝ (∑ i : Fin n, T i ^ 2) := by
    rw [← hmap_sq]
    exact hsum_sq_nn.isSelfAdjoint.map_spectrum_real ψ hψ_inj
  have hspec_sum_eq : spectrum ℝ (∑ i : Fin n, S i) = spectrum ℝ (∑ i : Fin n, T i) := by
    rw [← hmap_sum]
    exact hsum_nn.isSelfAdjoint.map_spectrum_real ψ hψ_inj
  have hpart1_low : ∀ lam ∈ spectrum ℝ (∑ i, T i ^ 2) \ {0},
      ρ ^ 2 - ((n : ℝ) - 1) * δ ≤ lam := by
    intro lam hlam
    rw [← hspec_sq_eq, ← hspec_S_R] at hlam
    by_contra! hlt
    have hu := (hS_hat_sub_unit lam hlt).neg
    rw [neg_sub] at hu
    exact hlam hu
  have hpart1_up : ∀ M : ℝ, (∀ i, ‖T i‖ ≤ M) →
      ∀ lam ∈ spectrum ℝ (∑ i, T i ^ 2) \ {0}, lam ≤ M ^ 2 + ((n : ℝ) - 1) * δ := by
    intro M hM_bound lam hlam
    rw [← hspec_sq_eq, ← hspec_S_R] at hlam
    by_contra! hgt
    have hsum_lt : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i j < lam - M ^ 2 := fun i ↦ by
      have h1 := hw_sum_le i
      linarith
    obtain ⟨α, hα_pos, hray⟩ := exists_rayleigh_of_symm_offDiag_lt hn hw_symm hw_nn hsum_lt
    have hsa_L : IsSelfAdjoint (algebraMap ℝ _ lam - S_hat) := by
      refine IsSelfAdjoint.sub ?_ hS_hat_sa
      rw [Algebra.algebraMap_eq_smul_one, IsSelfAdjoint, ← Complex.coe_smul, star_smul,
        Complex.star_def, Complex.conj_ofReal, star_one]
    have hu : IsUnit (algebraMap ℝ _ lam - S_hat) := by
      refine isUnit_selfAdjoint_of_re_inner_ge hsa_L hα_pos fun ξ ↦ ?_
      have hre_ξ : (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ξ
      have hnorm_sq_ξ : ‖ξ‖ ^ 2 = ∑ i : Fin n, ‖(ξ i : H)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        rfl
      rw [sub_apply, Algebra.algebraMap_eq_smul_one,
        ← Complex.coe_smul lam (1 : _), smul_apply,
        one_apply_eq_self, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, hre_ξ, hS_hat_re ξ]
      have h1 := hray (fun i ↦ ‖(ξ i : H)‖)
      rw [← hnorm_sq_ξ] at h1
      refine h1.trans ?_
      have hdiag_le : ∑ i : Fin n, ‖S i (ξ i : H)‖ ^ 2 ≤
          ∑ i : Fin n, M ^ 2 * ‖(ξ i : H)‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hnorm_Si : ‖S i‖ = ‖T i‖ :=
          NonUnitalStarAlgHom.norm_map ψ.toNonUnitalStarAlgHom hψ_inj (T i)
        have hle_M : ‖S i (ξ i : H)‖ ≤ M * ‖(ξ i : H)‖ :=
          ((S i).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hnorm_Si ▸ hM_bound i) (norm_nonneg _))
        exact (pow_le_pow_left₀ (norm_nonneg _) hle_M 2).trans_eq (by ring)
      have hdiag_ge : ∑ i : Fin n, (lam - M ^ 2) * ‖(ξ i : H)‖ ^ 2 ≤
          lam * ‖ξ‖ ^ 2 - ∑ i : Fin n, ‖S i (ξ i : H)‖ ^ 2 := by
        have hid : ∑ i : Fin n, (lam - M ^ 2) * ‖(ξ i : H)‖ ^ 2 =
            lam * ‖ξ‖ ^ 2 - ∑ i : Fin n, M ^ 2 * ‖(ξ i : H)‖ ^ 2 := by
          rw [hnorm_sq_ξ, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      have hoff_le : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (⟪S i (S j (ξ j : H)), (ξ i : H)⟫_ℂ).re ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i j * ‖(ξ i : H)‖ * ‖(ξ j : H)‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        exact (le_abs_self _).trans (hoff_inner ξ i j hij)
      linarith
    exact hlam hu
  have hpart1_Icc : (∀ i, ‖T i‖ ≤ ρ) →
      spectrum ℝ (∑ i, T i ^ 2) \ {0} ⊆
        Set.Icc (ρ ^ 2 - ((n : ℝ) - 1) * δ) (ρ ^ 2 + ((n : ℝ) - 1) * δ) :=
    fun hnorm lam hlam ↦ ⟨hpart1_low lam hlam, hpart1_up ρ hnorm lam hlam⟩
  have hpart2 : ¬ AccPt (0 : ℝ) (𝓟 (spectrum ℝ (∑ i, T i))) :=
    hspec_sum_eq ▸ hiso_S
  have hindep : iSupIndep (fun i : Fin n ↦ rightIdealSubmodule (T i)) := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv_mem hv_sum i hi
    have hex_a : ∀ j : Fin n, ∃ a : A, T j * a = if j ∈ s then v j else 0 := fun j ↦ by
      by_cases hjs : j ∈ s
      · simp only [hjs, ↓reduceIte]; exact hv_mem j hjs
      · exact ⟨0, by simp [hjs]⟩
    choose a ha using hex_a
    have hsum_Ta : ∑ j : Fin n, T j * a j = 0 := by
      have h1 : ∑ j : Fin n, T j * a j = ∑ j : Fin n, (if j ∈ s then v j else 0) :=
        Finset.sum_congr rfl fun j _ ↦ ha j
      rw [h1, ← Finset.sum_filter]
      have hfilt : Finset.filter (· ∈ s) Finset.univ = s := by
        ext j; simp
      rw [hfilt]
      exact hv_sum
    have hSj_mp : ∀ j : Fin n, S j * moorePenrose (S j) * S j = S j := fun j ↦ by
      by_cases hSj0 : S j = 0
      · simp [hSj0]
      · have hpos_j : 0 < spectralLowerBound (S j) := by
          rw [spectralLowerBound_pos_iff_isClosed_range (StarAlgHom.id ℂ (H →L[ℂ] H))
            Function.injective_id (hS_pos j) hSj0]
          exact hS_closed j
        exact mul_moorePenrose_mul_self (hS_pos j) hpos_j
    have hSi_ai_zero : S i * ψ (a i) = 0 := by
      ext y
      let ξ : rangeDirectSum S :=
        WithLp.toLp 2 fun j : Fin n ↦
          (⟨S j (moorePenrose (S j) (ψ (a j) y)),
            ⟨moorePenrose (S j) (ψ (a j) y), rfl⟩⟩ : (S j).range)
      have hS_hat_ξ : S_hat ξ = 0 := by
        ext k
        change ((S_hat ξ) k : H) = 0
        dsimp only [S_hat]
        rw [blockRangeCompression_apply_coe]
        change ∑ j : Fin n, S k (S j (S j (moorePenrose (S j) (ψ (a j) y)))) = 0
        have hterm : ∀ j : Fin n,
            S j (S j (moorePenrose (S j) (ψ (a j) y))) = (S j * ψ (a j)) y := fun j ↦ by
          calc S j (S j (moorePenrose (S j) (ψ (a j) y)))
              = (S j * (S j * moorePenrose (S j))) (ψ (a j) y) := rfl
            _ = (S j * (moorePenrose (S j) * S j)) (ψ (a j) y) := by
                  rw [commute_moorePenrose (S j)]
            _ = ((S j * moorePenrose (S j) * S j) * ψ (a j)) y := by
                  simp only [mul_assoc, mul_apply_eq_comp]
            _ = (S j * ψ (a j)) y := by rw [hSj_mp j]
        simp_rw [hterm, ← map_sum (S k)]
        have hsum_y : ∑ j : Fin n, (S j * ψ (a j)) y = 0 := by
          have hpsi := congrArg (fun x : A ↦ ψ x y) hsum_Ta
          simpa [S, map_sum, map_mul, sum_apply] using hpsi
        rw [hsum_y, map_zero]
      obtain ⟨u, hu⟩ := hS_hat_unit
      let u_inv : rangeDirectSum S →L[ℂ] rangeDirectSum S := (↑u⁻¹ : _)
      have hξ0 : ξ = 0 := by
        calc ξ = (u_inv * (u : _)) ξ := by
              dsimp only [u_inv]; rw [u.inv_mul, one_apply_eq_self]
          _ = u_inv (S_hat ξ) := by rw [hu]; rfl
          _ = 0 := by rw [hS_hat_ξ, map_zero]
      have hi_zero : S i (moorePenrose (S i) (ψ (a i) y)) = 0 :=
        congrArg (fun z : rangeDirectSum S ↦ (z i : H)) hξ0
      calc (S i * ψ (a i)) y
          = (S i * moorePenrose (S i) * S i) (ψ (a i) y) := by rw [hSj_mp i]; rfl
        _ = S i (S i (moorePenrose (S i) (ψ (a i) y))) := by
              rw [mul_assoc, ← commute_moorePenrose (S i)]; rfl
        _ = 0 := by rw [hi_zero, map_zero]
    have hTi_ai_zero : T i * a i = 0 := by
      apply hψ_inj
      rw [map_mul, map_zero]
      exact hSi_ai_zero
    have hai := ha i
    simp only [hi, ↓reduceIte] at hai
    exact hai.symm.trans hTi_ai_zero
  have hsup_eq : (⨆ i : Fin n, rightIdealSubmodule (T i)) = rightIdealSubmodule (∑ i, T i) := by
    let T_sum : A := ∑ i : Fin n, T i
    have hpos_T_sum : 0 < spectralLowerBound T_sum :=
      (spectralLowerBound_pos_iff_not_accPt hsum_nn).mpr hpart2
    let E_proj : A := T_sum * moorePenrose T_sum
    have hE_proj : IsStarProjection E_proj :=
      isStarProjection_mul_moorePenrose hsum_nn hpos_T_sum
    have hE_Tsum : E_proj * T_sum = T_sum :=
      mul_moorePenrose_mul_self hsum_nn hpos_T_sum
    have hE_Ti : ∀ i : Fin n, E_proj * T i = T i := fun i ↦ by
      have h1E_Tsum : (1 - E_proj) * T_sum = 0 := by rw [sub_mul, one_mul, hE_Tsum, sub_self]
      have hle_i : T i ≤ T_sum := Finset.single_le_sum (fun j _ ↦ hT_nn j) (Finset.mem_univ i)
      have hconj := hE_proj.one_sub.isSelfAdjoint.conjugate_le_conjugate hle_i
      rw [h1E_Tsum, zero_mul] at hconj
      have hsq : star (CFC.sqrt (T i) * (1 - E_proj)) * (CFC.sqrt (T i) * (1 - E_proj)) = 0 := by
        have hid : star (CFC.sqrt (T i) * (1 - E_proj)) * (CFC.sqrt (T i) * (1 - E_proj)) =
            (1 - E_proj) * T i * (1 - E_proj) := by
          rw [star_mul, hE_proj.one_sub.isSelfAdjoint.star_eq,
            (CFC.sqrt_nonneg (T i)).isSelfAdjoint.star_eq]
          calc ((1 - E_proj) * CFC.sqrt (T i)) * (CFC.sqrt (T i) * (1 - E_proj))
              = (1 - E_proj) * (CFC.sqrt (T i) * CFC.sqrt (T i)) * (1 - E_proj) := by
                  simp only [mul_assoc]
            _ = (1 - E_proj) * T i * (1 - E_proj) := by rw [CFC.sqrt_mul_sqrt_self (T i) (hT_nn i)]
        exact le_antisymm (hid ▸ hconj) (star_mul_self_nonneg _)
      have hhalf : CFC.sqrt (T i) * (1 - E_proj) = 0 := by
        have hn : ‖CFC.sqrt (T i) * (1 - E_proj)‖ ^ 2 = 0 := by
          rw [sq, ← CStarRing.norm_star_mul_self, hsq, norm_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
      have hTi_1E : T i * (1 - E_proj) = 0 := by
        calc T i * (1 - E_proj) = CFC.sqrt (T i) * (CFC.sqrt (T i) * (1 - E_proj)) := by
              rw [← mul_assoc, CFC.sqrt_mul_sqrt_self (T i) (hT_nn i)]
          _ = 0 := by rw [hhalf, mul_zero]
      have hs := congrArg star hTi_1E
      rw [star_mul, hE_proj.one_sub.isSelfAdjoint.star_eq, (hT_nn i).isSelfAdjoint.star_eq,
        star_zero, sub_mul, one_mul] at hs
      exact (sub_eq_zero.mp hs).symm
    refine le_antisymm ?_ ?_
    · rw [iSup_le_iff]
      intro i x ⟨b, hb⟩
      refine ⟨moorePenrose T_sum * (T i * b), ?_⟩
      calc T_sum * (moorePenrose T_sum * (T i * b))
          = (E_proj * T i) * b := by dsimp only [E_proj]; simp only [mul_assoc]
        _ = x := by rw [hE_Ti i, hb]
    · rintro x ⟨b, rfl⟩
      have hsum_mem : ∑ i : Fin n, T i * b ∈ ⨆ j : Fin n, rightIdealSubmodule (T j) :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨b, rfl⟩
      rwa [← Finset.sum_mul] at hsum_mem
  exact ⟨hpart1_low, hpart1_up, hpart1_Icc, hpart2, hindep, hsup_eq⟩

/-- **Counterexample to literal upper bound in Proposition 3.5(1)**
(`README.md#formalization-notes`): in
$\mathcal{A} = \mathrm{M}_2(\mathbb{C})$, the nonzero orthogonal positive operators
$T_1 = \mathrm{diag}(2, 0)$ and $T_2 = \mathrm{diag}(0, 1)$ satisfy $\beta(T_1) = 2$ and
$\beta(T_2) = 1$, so $\gamma = \min\{\beta(T_1), \beta(T_2)\} = 1 > 0$ and
$\eta = \max_{i \neq j} \|T_i T_j\| = 0$. However, $T_1^2 + T_2^2 = \mathrm{diag}(4, 1)$ has
nonzero spectral value $4 \in \sigma_{\mathbb{R}}(T_1^2 + T_2^2) \setminus \{0\}$, which lies
outside $[\rho^2 - \delta, \rho^2 + \delta]$ for **every** $\rho \in (0, \gamma] = (0, 1]$ and
$\delta \in [\eta, (2 - 1)^{-1} \rho^2) = [0, \rho^2)$. -/
theorem counterexample_prop4a_literal_upper_bound :
    ∃ (T : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ),
      (∀ i, 0 ≤ T i) ∧
      (∀ i, T i ≠ 0) ∧
      spectralLowerBound (T 0) = ENNReal.ofReal 2 ∧
      spectralLowerBound (T 1) = 1 ∧
      (∀ i j, i ≠ j → ‖T i * T j‖ = 0) ∧
      (4 : ℝ) ∈ spectrum ℝ (∑ i, T i ^ 2) \ {0} ∧
      (∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ico (0 : ℝ) (((2 : ℝ) - 1)⁻¹ * ρ ^ 2),
        (4 : ℝ) ∉ Set.Icc (ρ ^ 2 - ((2 : ℝ) - 1) * δ) (ρ ^ 2 + ((2 : ℝ) - 1) * δ)) := by
  obtain ⟨d, _, hd_eq, -, hd_nn, hbeta_d, -⟩ := witness_diagTwoZero_moorePenrose
  let P₀ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 1 0 0 0
  let P₁ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 0 0 0 1
  have hP₀_proj : IsStarProjection P₀ :=
    ⟨by rw [IsIdempotentElem]; dsimp only [P₀]; rw [CStarMatrix.twoByTwo_mul]; norm_num,
     by rw [IsSelfAdjoint]; dsimp only [P₀]; simp⟩
  have hP₁_proj : IsStarProjection P₁ :=
    ⟨by rw [IsIdempotentElem]; dsimp only [P₁]; rw [CStarMatrix.twoByTwo_mul]; norm_num,
     by rw [IsSelfAdjoint]; dsimp only [P₁]; simp⟩
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; simp [P₀, CStarMatrix.twoByTwo_apply] at h00
  have hP₁_ne : P₁ ≠ 0 := fun h0 ↦ by
    have h11 := congr_fun (congr_fun h0 1) 1; simp [P₁, CStarMatrix.twoByTwo_apply] at h11
  let T : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ
    | 0 => d
    | 1 => P₁
  have hd_eq_smul : d = (2 : ℝ) • P₀ := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [hd_eq, P₀, CStarMatrix.twoByTwo_apply]
  have hT_nn : ∀ i : Fin 2, 0 ≤ T i := fun i ↦ by
    fin_cases i
    · exact hd_nn
    · exact hP₁_proj.nonneg
  have hT_ne : ∀ i : Fin 2, T i ≠ 0 := fun i ↦ by
    fin_cases i
    · rw [show T 0 = (2 : ℝ) • P₀ from hd_eq_smul]
      exact fun h0 ↦ hP₀_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
    · exact hP₁_ne
  have hbeta_1 : spectralLowerBound (T 1) = 1 := by
    have hnorm_P₁ : ‖P₁‖ = 1 := by
      have hsq : ‖P₁‖ ^ 2 = ‖P₁‖ := by
        rw [sq, ← CStarRing.norm_star_mul_self, hP₁_proj.isSelfAdjoint.star_eq,
          hP₁_proj.isIdempotentElem.eq]
      have hpos : 0 < ‖P₁‖ := norm_pos_iff.mpr hP₁_ne
      nlinarith
    have hlow : (1 : ℝ≥0∞) ≤ spectralLowerBound P₁ := by
      have hmul : P₁ * P₁ * P₁ = P₁ := by
        rw [hP₁_proj.isIdempotentElem.eq, hP₁_proj.isIdempotentElem.eq]
      have hle := inv_norm_le_spectralLowerBound_of_mul_mul_eq hP₁_proj.nonneg hP₁_proj.nonneg
        hP₁_ne hmul
      simpa [hnorm_P₁] using hle
    have h1_mem : (1 : ℝ) ∈ spectrum ℝ P₁ \ {0} := by
      refine ⟨?_, one_ne_zero⟩
      rw [spectrum.mem_iff]
      intro hu
      have hmul0 : P₁ * (algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ) 1 - P₁) = 0 := by
        rw [map_one, mul_sub, mul_one, hP₁_proj.isIdempotentElem.eq, sub_self]
      have h0 : P₁ = 0 := by
        calc P₁ = P₁ * (hu.unit * ↑hu.unit⁻¹) := by rw [Units.mul_inv, mul_one]
          _ = (P₁ * (algebraMap ℝ _ 1 - P₁)) * ↑hu.unit⁻¹ := by rw [hu.unit_spec, mul_assoc]
          _ = 0 := by rw [hmul0, zero_mul]
      exact hP₁_ne h0
    have hup : spectralLowerBound P₁ ≤ 1 := by
      rw [spectralLowerBound_eq_ofReal_sInf hP₁_proj.nonneg hP₁_ne, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (csInf_le ⟨0, fun t ht ↦
        spectrum_nonneg_of_nonneg hP₁_proj.nonneg ht.1⟩ h1_mem)
    exact le_antisymm hup hlow
  have hoff : ∀ i j : Fin 2, i ≠ j → ‖T i * T j‖ = 0 := fun i j hij ↦ by
    have h01 : P₀ * P₁ = 0 := by dsimp only [P₀, P₁]; rw [CStarMatrix.twoByTwo_mul]; norm_num
    have h10 : P₁ * P₀ = 0 := by dsimp only [P₀, P₁]; rw [CStarMatrix.twoByTwo_mul]; norm_num
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change ‖d * P₁‖ = 0; rw [hd_eq_smul, smul_mul_assoc, h01, smul_zero, norm_zero]
    · change ‖P₁ * d‖ = 0; rw [hd_eq_smul, mul_smul_comm, h10, smul_zero, norm_zero]
    · exact absurd rfl hij
  have hsum_sq : ∑ i : Fin 2, T i ^ 2 = (4 : ℝ) • P₀ + P₁ := by
    rw [Fin.sum_univ_two, sq, sq]
    change d * d + P₁ * P₁ = (4 : ℝ) • P₀ + P₁
    rw [hd_eq_smul, smul_mul_smul_comm, hP₀_proj.isIdempotentElem.eq, hP₁_proj.isIdempotentElem.eq]
    norm_num
  have h4_mem : (4 : ℝ) ∈ spectrum ℝ (∑ i : Fin 2, T i ^ 2) \ {0} := by
    refine ⟨?_, by norm_num⟩
    rw [spectrum.mem_iff, hsum_sq]
    intro hu
    have h01 : P₀ * P₁ = 0 := by dsimp only [P₀, P₁]; rw [CStarMatrix.twoByTwo_mul]; norm_num
    have hmul0 : P₀ * (algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ) 4 - ((4 : ℝ) • P₀ + P₁)) =
        0 := by
      rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_comm, mul_one, mul_add, mul_smul_comm,
        hP₀_proj.isIdempotentElem.eq, h01, add_zero, sub_self]
    have h0 : P₀ = 0 := by
      calc P₀ = P₀ * (hu.unit * ↑hu.unit⁻¹) := by rw [Units.mul_inv, mul_one]
        _ = (P₀ * (algebraMap ℝ _ 4 - ((4 : ℝ) • P₀ + P₁))) * ↑hu.unit⁻¹ := by
            rw [hu.unit_spec, mul_assoc]
        _ = 0 := by rw [hmul0, zero_mul]
    exact hP₀_ne h0
  have h4_notMem : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ico (0 : ℝ) (((2 : ℝ) - 1)⁻¹ * ρ ^ 2),
      (4 : ℝ) ∉ Set.Icc (ρ ^ 2 - ((2 : ℝ) - 1) * δ) (ρ ^ 2 + ((2 : ℝ) - 1) * δ) := by
    intro ρ hρ δ hδ hmem
    have hρ_pos : 0 < ρ := hρ.1
    have hρ_le : ρ ≤ 1 := hρ.2
    have hρ_sq : ρ ^ 2 ≤ 1 := by nlinarith
    have hδ_lt : δ < ρ ^ 2 := by linarith [hδ.2]
    have hup : 4 ≤ ρ ^ 2 + ((2 : ℝ) - 1) * δ := hmem.2
    linarith
  exact ⟨T, hT_nn, hT_ne, hbeta_d, hbeta_1, hoff, h4_mem, h4_notMem⟩

end Prop4a

end Papers.arxiv_1210_4670
