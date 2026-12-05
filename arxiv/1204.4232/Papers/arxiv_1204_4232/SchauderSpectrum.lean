module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Cao, Geng Tian, Bingzhe Hou, "Schauder
   Bases and Operator Theory III: Schauder Spectrums", arXiv:1204.4232v1,
   https://arxiv.org/abs/1204.4232. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_1204_4232.Basic
public import Papers.arxiv_1204_4232.SpectralHelpers

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Properties of the Schauder Spectrum and Compact Operator Classification

This module formalizes the spectral properties and examples of Schauder operators from Section 2
of Cao, Tian, and Hou (*Schauder Bases and Operator Theory III: Schauder Spectrums*,
`arXiv:1204.4232v1`):

1. **Injectivity and dense-range criterion** (Theorem 2.3): on a separable infinite-dimensional
   complex Hilbert space, `μ ∉ σ_S(T)` (equivalently `μ ∈ ρ_S(T)`) iff `μ • 1 - T` is injective
   and has dense range.
2. **Self-adjoint operators** (Proposition 2.4): for self-adjoint `A`, `σ_S(A) = σ_p(A) ⊆ ℝ`;
   a self-adjoint operator with empty point spectrum has empty Schauder spectrum (Example 2.5).
3. **Diagonal operators** (Example 2.6): for a bounded diagonal operator `D = diag(m_n)` with
   `m_n ≠ 0` and `m_n → 0`, `σ_S(D) = {m_n | n ∈ ℕ}`, specialized to the harmonic diagonal
   `m_n = 1 / (n + 1)`.
4. **`GL(H)` invariance of `0 ∈ σ_S(T)`** (Proposition 2.7): for invertible `X`,
   `0 ∈ σ_S(T) ↔ 0 ∈ σ_S(X ∘L T)`.
5. **Compact and compact self-adjoint operators** (Corollary 2.8 & Theorem 2.9): for compact `K`,
   `σ(K) \ {0} ⊆ σ_S(K)` and `0 ∈ σ_S(K) ↔ 0 ∈ σ_p(K) ∨ ¬ DenseRange K`; when `K` is also
   self-adjoint, `0 ∈ σ_S(K) ↔ 0 ∈ σ_p(K)`.
6. **Compact injective bilateral weighted shift** (Example 2.10): explicit construction of a
   compact operator `K` with `σ(K) = {0}` and `σ_S(K) = ∅`.
7. **Six-case classification for compact operators** (Theorem 2.11): `σ_S(K)` falls into one of
   six mutually exclusive descriptions depending on whether `0 ∈ σ_S(K)` and whether
   `σ_S(K) \ {0}` is empty, nonempty finite, or countably infinite converging to `0`.

## Source correspondence

- `main.tex` (Section 2, lines 166--250).

-/

namespace Papers.arxiv_1204_4232

open Filter Function Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section BasicAndSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 2.3 (Basic Characterization)**: On a separable infinite-dimensional complex
Hilbert space `H`, `μ ∉ σ_S(T)` if and only if `μ • 1 - T` is injective and has dense range. -/
theorem not_mem_schauderSpectrum_iff_injective_and_denseRange
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    (T : H →L[ℂ] H) (μ : ℂ) :
    μ ∉ schauderSpectrum T ↔
      Function.Injective (μ • (1 : H →L[ℂ] H) - T) ∧
        DenseRange (μ • (1 : H →L[ℂ] H) - T) := by
  rw [mem_schauderSpectrum_iff, not_not]
  exact isSchauderOperator_iff_injective_and_denseRange hinf _

/-- On a separable infinite-dimensional complex Hilbert space `H`, `μ` belongs to the Schauder
resolvent set `ρ_S(T)` if and only if `μ • 1 - T` is injective and has dense range. -/
theorem mem_schauderResolventSet_iff_injective_and_denseRange
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    (T : H →L[ℂ] H) (μ : ℂ) :
    μ ∈ schauderResolventSet T ↔
      Function.Injective (μ • (1 : H →L[ℂ] H) - T) ∧
        DenseRange (μ • (1 : H →L[ℂ] H) - T) := by
  rw [mem_schauderResolventSet_iff]
  exact isSchauderOperator_iff_injective_and_denseRange hinf _

/-- **Proposition 2.4 (Self-Adjoint Schauder Spectrum)**: On a separable infinite-dimensional
complex Hilbert space `H`, the Schauder spectrum of a self-adjoint operator `A` coincides with its
point spectrum: `σ_S(A) = σ_p(A)`. -/
theorem schauderSpectrum_eq_pointSpectrum_of_isSelfAdjoint
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    schauderSpectrum A = A.pointSpectrum ℂ := by
  ext μ
  rw [mem_schauderSpectrum_iff, isSchauderOperator_iff_injective_and_denseRange hinf,
    injective_sub_smul_iff_not_mem_pointSpectrum,
    denseRange_sub_smul_iff_not_mem_pointSpectrum_of_isSelfAdjoint hA,
    and_self, not_not]

/-- **Corollary 2.8 (Real Schauder Spectrum)**: Every element of the Schauder spectrum of a
self-adjoint operator `A` on a separable infinite-dimensional Hilbert space is real. -/
theorem schauderSpectrum_subset_real_of_isSelfAdjoint
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {μ : ℂ} (hμ : μ ∈ schauderSpectrum A) :
    μ.im = 0 := by
  rw [schauderSpectrum_eq_pointSpectrum_of_isSelfAdjoint hinf hA] at hμ
  exact hA.im_eq_zero_of_mem_spectrum (A.pointSpectrum_subset_spectrum hμ)

/-- **Example 2.5**: If `A` is a self-adjoint operator on a separable infinite-dimensional
complex Hilbert space with `σ_p(A) = ∅` (for instance, when `σ(A) = [a, b]`), then `σ_S(A) = ∅`. -/
theorem schauderSpectrum_eq_empty_of_isSelfAdjoint_pointSpectrum_empty
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hp : A.pointSpectrum ℂ = ∅) :
    schauderSpectrum A = ∅ := by
  rw [schauderSpectrum_eq_pointSpectrum_of_isSelfAdjoint hinf hA, hp]

end BasicAndSelfAdjoint

section DiagonalOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def lpDiagAux (m : ℕ → ℂ) (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖m n‖ ≤ C) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := by
  classical
  let C₀ : ℝ := Classical.choose hbdd
  have hC₀ : ∀ n : ℕ, ‖m n‖ ≤ C₀ := Classical.choose_spec hbdd
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hC : ∀ n : ℕ, ‖m n‖ ≤ C := fun n ↦ (hC₀ n).trans (le_max_left _ _)
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, Memℓp (fun n ↦ m n * x n) 2 := by
    intro x
    rw [memℓp_gen_iff hp2]
    have hsumx : Summable (fun n ↦ ‖x n‖ ^ (2 : ℝ)) := (lp.memℓp x).summable hp2
    refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_)
      (hsumx.mul_left (C ^ 2))
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ENNReal.toReal_ofNat,
      Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC n) 2) (by positivity)
  let L : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun n ↦ m n * x n, hmem x⟩
      map_add' := fun x y ↦ by
        ext n
        change m n * (x n + y n) = m n * x n + m n * y n
        ring
      map_smul' := fun c x ↦ by
        ext n
        change m n * (c * x n) = c * (m n * x n)
        ring }
  refine L.mkContinuous C fun x ↦ ?_
  have hsq : ‖L x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    have h1 : ‖L x‖ ^ 2 = ∑' n : ℕ, ‖m n * x n‖ ^ 2 := by
      have hp := lp.norm_rpow_eq_tsum hp2 (L x)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hp
      exact hp
    have h2 : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
      have hp := lp.norm_rpow_eq_tsum hp2 x
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hp
      exact hp
    have hs1 : Summable (fun n : ℕ ↦ ‖m n * x n‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (hmem x).summable hp2
    have hs2 : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp x).summable hp2
    rw [h1, mul_pow, h2, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hs1 (hs2.mul_left (C ^ 2))
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC n) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (L x), mul_nonneg hC_nonneg (norm_nonneg x)]

private lemma lpDiagAux_apply (m : ℕ → ℂ) (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖m n‖ ≤ C)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    lpDiagAux m hbdd x n = m n * x n := rfl

private lemma norm_lpDiagAux_le (m : ℕ → ℂ) {C : ℝ} (hC_nonneg : 0 ≤ C)
    (hC : ∀ n : ℕ, ‖m n‖ ≤ C) :
    ‖lpDiagAux m ⟨C, hC⟩‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun x ↦ ?_
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖lpDiagAux m ⟨C, hC⟩ x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    have h1 : ‖lpDiagAux m ⟨C, hC⟩ x‖ ^ 2 = ∑' n : ℕ, ‖m n * x n‖ ^ 2 := by
      have hp := lp.norm_rpow_eq_tsum hp2 (lpDiagAux m ⟨C, hC⟩ x)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, lpDiagAux_apply] at hp
      exact hp
    have h2 : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
      have hp := lp.norm_rpow_eq_tsum hp2 x
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hp
      exact hp
    have hs1 : Summable (fun n : ℕ ↦ ‖m n * x n‖ ^ 2) := by
      have hp := (lp.memℓp (lpDiagAux m ⟨C, hC⟩ x)).summable hp2
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, lpDiagAux_apply] at hp
      exact hp
    have hs2 : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp x).summable hp2
    rw [h1, mul_pow, h2, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hs1 (hs2.mul_left (C ^ 2))
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC n) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (lpDiagAux m ⟨C, hC⟩ x), mul_nonneg hC_nonneg (norm_nonneg x)]

/-- The bounded diagonal operator `diag(m_0, m_1, ...)` on `H` relative to an `ℕ`-indexed
Hilbert basis `e`, mapping `e n` to `m n • e n`. -/
noncomputable def diagOp (e : HilbertBasis ℕ ℂ H) (m : ℕ → ℂ)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖m n‖ ≤ C) : H →L[ℂ] H :=
  e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lpDiagAux m hbdd).comp e.repr.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem diagOp_apply_basis (e : HilbertBasis ℕ ℂ H) (m : ℕ → ℂ)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖m n‖ ≤ C) (n : ℕ) :
    diagOp e m hbdd (e n) = m n • e n := by
  rw [diagOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change e.repr.symm (lpDiagAux m hbdd (e.repr (e n))) = m n • e n
  apply e.repr.injective
  rw [e.repr.apply_symm_apply, map_smul, e.repr_self]
  ext k
  rw [lpDiagAux_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [hkn]

private lemma norm_diagOp_le (e : HilbertBasis ℕ ℂ H) (m : ℕ → ℂ) {C : ℝ} (hC_nonneg : 0 ≤ C)
    (hC : ∀ n : ℕ, ‖m n‖ ≤ C) :
    ‖diagOp e m ⟨C, hC⟩‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun x ↦ ?_
  rw [diagOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ‖e.repr.symm (lpDiagAux m ⟨C, hC⟩ (e.repr x))‖ ≤ C * ‖x‖
  rw [e.repr.symm.norm_map]
  calc ‖lpDiagAux m ⟨C, hC⟩ (e.repr x)‖
      ≤ ‖lpDiagAux m ⟨C, hC⟩‖ * ‖e.repr x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖e.repr x‖ := mul_le_mul_of_nonneg_right (norm_lpDiagAux_le m hC_nonneg hC)
        (norm_nonneg _)
    _ = C * ‖x‖ := by rw [e.repr.norm_map]

private lemma diagOp_adjoint [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (m : ℕ → ℂ)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖m n‖ ≤ C) :
    ∃ hbdd' : ∃ C : ℝ, ∀ n : ℕ, ‖star (m n)‖ ≤ C,
      (diagOp e m hbdd)† = diagOp e (fun n ↦ star (m n)) hbdd' := by
  obtain ⟨C, hC⟩ := hbdd
  have hC' : ∀ n : ℕ, ‖star (m n)‖ ≤ C := fun n ↦ by simpa using hC n
  refine ⟨⟨C, hC'⟩, ?_⟩
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  let D1 := diagOp e (fun n ↦ star (m n)) ⟨C, hC'⟩
  let D2 := diagOp e m ⟨C, hC⟩
  have hbasis : ∀ i j : ℕ, ⟪D1 (e i), e j⟫_ℂ = ⟪e i, D2 (e j)⟫_ℂ := by
    intro i j
    simp only [D1, D2, diagOp_apply_basis, inner_smul_left, inner_smul_right]
    by_cases hij : i = j
    · subst hij; simp [e.orthonormal.1 i]
    · simp [e.orthonormal.2 hij]
  have hx : HasSum (fun i ↦ e.repr x i • e i) x := e.hasSum_repr x
  have hy : HasSum (fun j ↦ e.repr y j • e j) y := e.hasSum_repr y
  have h1 : HasSum (fun i ↦ star (e.repr x i) * ⟪D1 (e i), y⟫_ℂ) ⟪D1 x, y⟫_ℂ := by
    have hmap := ((innerSL ℂ y).comp D1).hasSum hx
    have hstar := HasSum.map hmap (starL ℂ) (starL ℂ).continuous
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
      inner_smul_right, smul_eq_mul, starL_apply, star_mul', RCLike.star_def, inner_conj_symm,
      mul_comm] using hstar
  have h2 : HasSum (fun i ↦ star (e.repr x i) * ⟪e i, D2 y⟫_ℂ) ⟪x, D2 y⟫_ℂ := by
    have hmap := (innerSL ℂ (D2 y)).hasSum hx
    have hstar := HasSum.map hmap (starL ℂ) (starL ℂ).continuous
    simpa only [Function.comp_def, innerSL_apply_apply, map_smul, inner_smul_right, smul_eq_mul,
      starL_apply, star_mul', RCLike.star_def, inner_conj_symm, mul_comm] using hstar
  refine h1.unique ?_
  convert h2 using 2 with i
  have hy1 : HasSum (fun j ↦ e.repr y j * ⟪D1 (e i), e j⟫_ℂ) ⟪D1 (e i), y⟫_ℂ := by
    have hmap := (innerSL ℂ (D1 (e i))).hasSum hy
    simpa [innerSL_apply_apply, map_smul, inner_smul_right] using hmap
  have hy2 : HasSum (fun j ↦ e.repr y j * ⟪e i, D2 (e j)⟫_ℂ) ⟪e i, D2 y⟫_ℂ := by
    have hmap := ((innerSL ℂ (e i)).comp D2).hasSum hy
    simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
      inner_smul_right] using hmap
  simp_rw [hbasis i] at hy1
  exact congrArg (star (e.repr x i) * ·) (hy1.unique hy2)

/-- The point spectrum of `diagOp e m hbdd` is the range of the diagonal sequence `m`. -/
theorem pointSpectrum_diagOp [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (m : ℕ → ℂ)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖m n‖ ≤ C) :
    (diagOp e m hbdd).pointSpectrum ℂ = Set.range m := by
  ext μ
  rw [mem_pointSpectrum_iff_exists_ne_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx0, hx⟩
    have hne : ∃ n : ℕ, e.repr x n ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx0
      apply e.repr.injective
      ext n
      simp [hall n]
    obtain ⟨n, hn⟩ := hne
    obtain ⟨hbdd', hadj⟩ := diagOp_adjoint e m hbdd
    have hadj_in : ⟪e n, diagOp e m hbdd x⟫_ℂ = ⟪((diagOp e m hbdd)†) (e n), x⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left (diagOp e m hbdd) x (e n)).symm
    have hinner1 : ⟪e n, diagOp e m hbdd x⟫_ℂ = m n * e.repr x n := by
      rw [hadj_in, hadj, diagOp_apply_basis, inner_smul_left, starRingEnd_apply, star_star,
        HilbertBasis.repr_apply_apply]
    have hinner2 : ⟪e n, μ • x⟫_ℂ = μ * e.repr x n := by
      rw [inner_smul_right, HilbertBasis.repr_apply_apply]
    rw [hx] at hinner1
    have heq : m n * e.repr x n = μ * e.repr x n := hinner1.symm.trans hinner2
    exact ⟨n, mul_right_cancel₀ hn heq⟩
  · rintro ⟨n, rfl⟩
    exact ⟨e n, e.orthonormal.ne_zero n, diagOp_apply_basis e m hbdd n⟩

/-- **Example 2.6**: On a separable infinite-dimensional Hilbert space, any bounded diagonal
operator `D = diag(m_0, m_1, ...)` (in particular when `m_n ≠ 0` and `m_n → 0`) has Schauder
spectrum `σ_S(D) = {m_n | n ∈ ℕ}`. -/
theorem schauderSpectrum_diagOp [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) (e : HilbertBasis ℕ ℂ H) (m : ℕ → ℂ)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖m n‖ ≤ C) :
    schauderSpectrum (diagOp e m hbdd) = Set.range m := by
  ext μ
  rw [mem_schauderSpectrum_iff, isSchauderOperator_iff_injective_and_denseRange hinf,
    injective_sub_smul_iff_not_mem_pointSpectrum, pointSpectrum_diagOp,
    denseRange_sub_smul_iff_not_mem_pointSpectrum_adjoint]
  obtain ⟨hbdd', hadj⟩ := diagOp_adjoint e m hbdd
  rw [hadj, pointSpectrum_diagOp]
  have hstar : star μ ∉ Set.range (fun n ↦ star (m n)) ↔ μ ∉ Set.range m := by
    simp only [Set.mem_range, not_exists]
    refine ⟨fun h n hmn ↦ h n (congrArg star hmn), fun h n hsmn ↦ h n ?_⟩
    simpa using congrArg star hsmn
  rw [hstar, and_self, not_not]

/-- **Example 2.6 (Harmonic Specialization)**: For `m n = 1 / (n + 1 : ℂ)`, the diagonal
operator `diag(1, 1/2, 1/3, ...)` has Schauder spectrum `{1 / (n + 1) | n ∈ ℕ}`. -/
theorem schauderSpectrum_harmonicDiagOp [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) (e : HilbertBasis ℕ ℂ H)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1)‖ ≤ C) :
    schauderSpectrum (diagOp e (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1)) hbdd) =
      Set.range (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1)) :=
  schauderSpectrum_diagOp hinf e _ hbdd

end DiagonalOperators

section CompactAndGLInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Proposition 2.7**: Left multiplication by an invertible operator `X` preserves membership of
`0` in the Schauder spectrum: `0 ∈ σ_S(T) ↔ 0 ∈ σ_S(X ∘L T)`. -/
theorem zero_mem_schauderSpectrum_iff_comp_of_isUnit {T X : H →L[ℂ] H} (hX : IsUnit X) :
    (0 : ℂ) ∈ schauderSpectrum T ↔ (0 : ℂ) ∈ schauderSpectrum (X ∘L T) := by
  simp only [mem_schauderSpectrum_iff, zero_smul, zero_sub]
  have hneg1 : IsUnit (-(1 : H →L[ℂ] H)) := ⟨⟨-1, -1, by simp, by simp⟩, rfl⟩
  have h1 : IsSchauderOperator (-T) ↔ IsSchauderOperator T := by
    have heq : -T = (-(1 : H →L[ℂ] H)) ∘L T := by ext x; simp
    rw [heq]
    exact isSchauderOperator_comp_iff_of_isUnit hneg1
  have h2 : IsSchauderOperator (-(X ∘L T)) ↔ IsSchauderOperator (X ∘L T) := by
    have heq : -(X ∘L T) = (-(1 : H →L[ℂ] H)) ∘L (X ∘L T) := by ext x; simp
    rw [heq]
    exact isSchauderOperator_comp_iff_of_isUnit hneg1
  rw [h1, h2, isSchauderOperator_comp_iff_of_isUnit hX]

/-- **Corollary 2.8 (Part 1)**: On a separable infinite-dimensional complex Hilbert space `H`,
every nonzero spectral value of a compact operator `K` belongs to its Schauder spectrum:
`σ(K) \ {0} ⊆ σ_S(K)`. -/
theorem sdiff_zero_spectrum_subset_schauderSpectrum_of_isCompactOperator
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {K : H →L[ℂ] H} (hK : IsCompactOperator K) :
    spectrum ℂ K \ {0} ⊆ schauderSpectrum K := by
  rintro μ ⟨hμ_spec, hμ_ne⟩
  have hμ0 : μ ≠ 0 := by simpa using hμ_ne
  have heig : Module.End.HasEigenvalue (K : Module.End ℂ H) μ :=
    (hK.hasEigenvalue_iff_mem_spectrum hμ0).mpr hμ_spec
  obtain ⟨x, hx_eig, hx0⟩ := Module.End.HasEigenvalue.exists_hasEigenvector heig
  have hpt : μ ∈ K.pointSpectrum ℂ :=
    mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨x, hx0, by simpa using hx_eig⟩
  rw [mem_schauderSpectrum_iff, isSchauderOperator_iff_injective_and_denseRange hinf,
    injective_sub_smul_iff_not_mem_pointSpectrum]
  exact fun h ↦ h.1 hpt

/-- **Corollary 2.8 (Part 2)**: On a separable infinite-dimensional complex Hilbert space `H`, for
any bounded operator `K` (in particular any compact operator), `0 ∈ σ_S(K)` if and only if
`0 ∈ σ_p(K)` or `K` does not have dense range. -/
theorem zero_mem_schauderSpectrum_iff_of_isCompactOperator
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    (K : H →L[ℂ] H) :
    (0 : ℂ) ∈ schauderSpectrum K ↔ (0 : ℂ) ∈ K.pointSpectrum ℂ ∨ ¬ DenseRange K := by
  have h0 : (0 : ℂ) • (1 : H →L[ℂ] H) - K = -K := by simp
  rw [mem_schauderSpectrum_iff, isSchauderOperator_iff_injective_and_denseRange hinf, h0]
  have hinj_neg : Function.Injective (-K) ↔ Function.Injective K := by
    refine ⟨fun h x y hxy ↦ h (by simp [hxy]), fun h x y hxy ↦ h ?_⟩
    have h1 : -(K x) = -(K y) := hxy
    exact neg_injective h1
  have hinj_pt : Function.Injective K ↔ (0 : ℂ) ∉ K.pointSpectrum ℂ := by
    have h := injective_sub_smul_iff_not_mem_pointSpectrum (T := K) (μ := 0)
    rw [h0] at h
    exact hinj_neg.symm.trans h
  have hdense_neg : DenseRange (-K) ↔ DenseRange K := by
    have hnegK : (⇑K : H → H) = Neg.neg ∘ ⇑(-K) := by ext x; simp
    refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
    · rw [hnegK]
      exact (neg_surjective.denseRange).comp hd (continuous_neg : Continuous (Neg.neg : H → H))
    · have hsmulK : (⇑(-K) : H → H) = (fun y : H ↦ (-1 : ℂ) • y) ∘ ⇑K := by ext x; simp
      rw [hsmulK]
      have hsurj : Function.Surjective (fun y : H ↦ (-1 : ℂ) • y) :=
        fun y ↦ ⟨(-1 : ℂ) • y, by simp⟩
      exact hsurj.denseRange.comp hd (continuous_const_smul (-1 : ℂ))
  rw [hinj_neg, hinj_pt, hdense_neg, not_and_or, not_not]

/-- **Theorem 2.9**: For a self-adjoint operator `K` (in particular a compact self-adjoint operator)
on a separable infinite-dimensional complex Hilbert space `H`, `0 ∈ σ_S(K)` if and only if
`0 ∈ σ_p(K)`. -/
theorem zero_mem_schauderSpectrum_iff_of_isCompactOperator_isSelfAdjoint
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {K : H →L[ℂ] H} (hAsa : IsSelfAdjoint K) :
    (0 : ℂ) ∈ schauderSpectrum K ↔ (0 : ℂ) ∈ K.pointSpectrum ℂ := by
  rw [zero_mem_schauderSpectrum_iff_of_isCompactOperator hinf K,
    denseRange_iff_not_mem_pointSpectrum_of_isSelfAdjoint hAsa, not_not, or_self]

end CompactAndGLInvariance

section Example29CIBWS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def cibwsToFun (n : ℕ) : ℕ :=
  if Even n then n + 2 else if n = 1 then 0 else n - 2

private def cibwsInvFun (n : ℕ) : ℕ :=
  if Even n then if n = 0 then 1 else n - 2 else n + 2

private lemma cibws_left_inv (n : ℕ) : cibwsInvFun (cibwsToFun n) = n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    have hev2 : Even (k + k + 2) := ⟨k + 1, by omega⟩
    have hne0 : k + k + 2 ≠ 0 := by omega
    simp only [cibwsToFun, cibwsInvFun, hev, hev2, hne0, ↓reduceIte]
    omega
  · have hodd : ¬ Even (2 * k + 1) := by
      rintro ⟨m, hm⟩; omega
    simp only [cibwsToFun, hodd, ↓reduceIte]
    rcases k with _ | k
    · simp [cibwsInvFun]
    · have hne1 : 2 * (k + 1) + 1 ≠ 1 := by omega
      have hodd2 : ¬ Even (2 * (k + 1) + 1 - 2) := by
        rintro ⟨m, hm⟩; omega
      simp only [cibwsInvFun, hne1, hodd2, ↓reduceIte]
      omega

private lemma cibws_right_inv (n : ℕ) : cibwsToFun (cibwsInvFun n) = n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    simp only [cibwsInvFun, hev, ↓reduceIte]
    rcases k with _ | k
    · simp [cibwsToFun]
    · have hne0 : (k + 1) + (k + 1) ≠ 0 := by omega
      have hev2 : Even ((k + 1) + (k + 1) - 2) := ⟨k, by omega⟩
      simp only [cibwsToFun, hne0, hev2, ↓reduceIte]
      omega
  · have hodd : ¬ Even (2 * k + 1) := by
      rintro ⟨m, hm⟩; omega
    have hodd2 : ¬ Even (2 * k + 1 + 2) := by
      rintro ⟨m, hm⟩; omega
    have hne1 : 2 * k + 1 + 2 ≠ 1 := by omega
    simp only [cibwsInvFun, cibwsToFun, hodd, hodd2, hne1, ↓reduceIte]
    omega

/-- The bilateral shift bijection on `ℕ` from Example 2.10:
`... → 5 → 3 → 1 → 0 → 2 → 4 → 6 → ...`. -/
def cibwsPerm : ℕ ≃ ℕ where
  toFun := cibwsToFun
  invFun := cibwsInvFun
  left_inv := cibws_left_inv
  right_inv := cibws_right_inv

@[simp]
theorem cibwsPerm_apply_zero : cibwsPerm 0 = 2 := by
  simp [cibwsPerm, cibwsToFun]

@[simp]
theorem cibwsPerm_apply_one : cibwsPerm 1 = 0 := by
  simp [cibwsPerm, cibwsToFun]

@[simp]
theorem cibwsPerm_apply_two_mul (k : ℕ) : cibwsPerm (2 * k) = 2 * k + 2 := by
  have hev : Even (2 * k) := ⟨k, by omega⟩
  simp [cibwsPerm, cibwsToFun, hev]

@[simp]
theorem cibwsPerm_apply_two_mul_add_three (k : ℕ) : cibwsPerm (2 * k + 3) = 2 * k + 1 := by
  have hodd : ¬ Even (2 * k + 3) := by
    rintro ⟨m, hm⟩; omega
  have hne1 : 2 * k + 3 ≠ 1 := by omega
  simp [cibwsPerm, cibwsToFun, hodd, hne1]

/-- The bilateral shift weights on `ℕ` from Example 2.10: `w_{-(k+1)} = 1 / (k + 2)` at
even index `2 * k`, and `w_k = 1 / (k + 1)` at odd index `2 * k + 1`. -/
noncomputable def cibwsWeights (n : ℕ) : ℂ :=
  if Even n then 1 / ((n / 2 : ℕ) + 2 : ℂ) else 1 / ((n / 2 : ℕ) + 1 : ℂ)

@[simp]
theorem cibwsWeights_apply_two_mul (k : ℕ) :
    cibwsWeights (2 * k) = 1 / ((k : ℂ) + 2) := by
  have hev : Even (2 * k) := ⟨k, by omega⟩
  have hdiv : 2 * k / 2 = k := by omega
  simp [cibwsWeights, hev, hdiv]

@[simp]
theorem cibwsWeights_apply_two_mul_add_one (k : ℕ) :
    cibwsWeights (2 * k + 1) = 1 / ((k : ℂ) + 1) := by
  have hodd : ¬ Even (2 * k + 1) := by
    rintro ⟨m, hm⟩; omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [cibwsWeights, hodd, hdiv]

private lemma cibwsWeights_ne_zero (n : ℕ) : cibwsWeights n ≠ 0 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k, cibwsWeights_apply_two_mul]
    have hne : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
    exact div_ne_zero one_ne_zero hne
  · rw [cibwsWeights_apply_two_mul_add_one]
    have hne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    exact div_ne_zero one_ne_zero hne

private lemma norm_cibwsWeights_le_one_div (n : ℕ) :
    ‖cibwsWeights n‖ ≤ 1 / (((n / 2 : ℕ) : ℝ) + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv, h2k, cibwsWeights_apply_two_mul, one_div, norm_inv]
    have hcast : ((k : ℂ) + 2) = (((k : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv, cibwsWeights_apply_two_mul_add_one, one_div, norm_inv]
    have hcast : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), one_div]

private lemma norm_cibwsWeights_le_one (n : ℕ) : ‖cibwsWeights n‖ ≤ 1 := by
  refine (norm_cibwsWeights_le_one_div n).trans ?_
  have hnonneg : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by positivity
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Uniform norm bound `1` on the weights `cibwsWeights`. -/
theorem cibwsWeights_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖cibwsWeights n‖ ≤ C :=
  ⟨1, norm_cibwsWeights_le_one⟩

/-- **Example 2.10**: The compact injective bilateral weighted shift operator
`K = permOp e cibwsPerm ∘L diagOp e cibwsWeights ...` on `H`. -/
noncomputable def cibwsOp [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) : H →L[ℂ] H :=
  permOp e cibwsPerm ∘L diagOp e cibwsWeights cibwsWeights_bdd

lemma cibwsOp_def [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) :
    cibwsOp e = permOp e cibwsPerm ∘L diagOp e cibwsWeights cibwsWeights_bdd := by
  rw [cibwsOp]

@[simp]
theorem cibwsOp_apply_basis [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (n : ℕ) :
    cibwsOp e (e n) = cibwsWeights n • e (cibwsPerm n) := by
  rw [cibwsOp, ContinuousLinearMap.comp_apply, diagOp_apply_basis, map_smul, permOp_apply_basis]

/-- The bilateral weighted shift `cibwsOp e` of Example 2.10 is a compact operator. -/
theorem isCompactOperator_cibwsOp [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) :
    IsCompactOperator (cibwsOp e) := by
  let trunc : ℕ → ℕ → ℂ := fun N n ↦ if n < N then cibwsWeights n else 0
  have htrunc_bdd : ∀ N : ℕ, ∃ C : ℝ, ∀ n : ℕ, ‖trunc N n‖ ≤ C := fun N ↦ ⟨1, fun n ↦ by
    dsimp [trunc]; split_ifs
    · exact norm_cibwsWeights_le_one n
    · simp⟩
  let KN : ℕ → H →L[ℂ] H := fun N ↦ permOp e cibwsPerm ∘L diagOp e (trunc N) (htrunc_bdd N)
  have hKN_comp : ∀ N : ℕ, IsCompactOperator (KN N) := by
    intro N
    refine LinearMap.HasFiniteRange.isCompactOperator ?_
    rw [LinearMap.hasFiniteRange_iff_range]
    let img : Set H := (fun n ↦ e (cibwsPerm n)) '' (Finset.range N : Set ℕ)
    let V : Submodule ℂ H := Submodule.span ℂ img
    have hV_fg : V.FG := Submodule.fg_span ((Finset.finite_toSet _).image _)
    have hle : LinearMap.range ((KN N : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ V := by
      rintro _ ⟨x, rfl⟩
      have hx : HasSum (fun n ↦ e.repr x n • KN N (e n)) (KN N x) := by
        simpa [map_smul] using (KN N).hasSum (e.hasSum_repr x)
      have hfin_sum : (∑ n ∈ Finset.range N, e.repr x n • KN N (e n)) = KN N x := by
        refine (hasSum_sum_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_).unique hx
        rw [Finset.mem_range, not_lt] at hn
        have htr : trunc N n = 0 := by simp [trunc, not_lt.mpr hn]
        simp [KN, ContinuousLinearMap.comp_apply, diagOp_apply_basis, htr]
      change KN N x ∈ V
      rw [← hfin_sum]
      refine Submodule.sum_mem V fun n hn ↦ ?_
      have hmem : e (cibwsPerm n) ∈ V :=
        Submodule.subset_span ⟨n, Finset.mem_coe.mpr hn, rfl⟩
      have hterm : e.repr x n • KN N (e n) = (e.repr x n * trunc N n) • e (cibwsPerm n) := by
        simp [KN, ContinuousLinearMap.comp_apply, diagOp_apply_basis, permOp_apply_basis,
          smul_smul]
      rw [hterm]
      exact Submodule.smul_mem V _ hmem
    exact Submodule.FG.of_le hV_fg hle
  refine isCompactOperator_of_tendsto (l := atTop) ?_ (Filter.Eventually.of_forall hKN_comp)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨2 * M, fun N hN ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  let tail : ℕ → ℂ := fun n ↦ if n < N then 0 else cibwsWeights n
  let cN : ℝ := 1 / (((N / 2 : ℕ) : ℝ) + 1)
  have hcN_nonneg : 0 ≤ cN := by positivity
  have htail_le : ∀ n : ℕ, ‖tail n‖ ≤ cN := by
    intro n
    dsimp [tail]
    split_ifs with hlt
    · simpa using hcN_nonneg
    · have hge : N ≤ n := not_lt.mp hlt
      have hdiv : ((N / 2 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_le_div_right hge
      refine (norm_cibwsWeights_le_one_div n).trans ?_
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hdiff : cibwsOp e - KN N = permOp e cibwsPerm ∘L diagOp e tail ⟨cN, htail_le⟩ := by
    refine clm_ext_hilbertBasis e fun n ↦ ?_
    simp only [sub_apply, cibwsOp_apply_basis, KN,
      ContinuousLinearMap.comp_apply, diagOp_apply_basis, map_smul, permOp_apply_basis,
      tail, trunc]
    split_ifs <;> simp
  have hnorm_le : ‖cibwsOp e - KN N‖ ≤ cN := by
    rw [hdiff]
    refine ContinuousLinearMap.opNorm_le_bound _ hcN_nonneg fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, permOp_def]
    have hisom : ‖permEquiv e cibwsPerm (diagOp e tail ⟨cN, htail_le⟩ x)‖ =
        ‖diagOp e tail ⟨cN, htail_le⟩ x‖ :=
      (permEquiv e cibwsPerm).norm_map _
    change ‖permEquiv e cibwsPerm (diagOp e tail ⟨cN, htail_le⟩ x)‖ ≤ cN * ‖x‖
    rw [hisom]
    calc ‖diagOp e tail ⟨cN, htail_le⟩ x‖
        ≤ ‖diagOp e tail ⟨cN, htail_le⟩‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ cN * ‖x‖ := mul_le_mul_of_nonneg_right (norm_diagOp_le e tail hcN_nonneg htail_le)
          (norm_nonneg _)
  have hcN_lt : cN < ε := by
    have hNdiv_nat : M ≤ N / 2 := by omega
    have hNdiv : (M : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hNdiv_nat
    have hpos1 : 0 < ((N / 2 : ℕ) : ℝ) + 1 := by positivity
    calc cN = 1 / (((N / 2 : ℕ) : ℝ) + 1) := rfl
      _ < 1 / (1 / ε) := div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
      _ = ε := one_div_one_div ε
  exact lt_of_le_of_lt hnorm_le hcN_lt

private def cibwsPos (n : ℕ) : ℤ :=
  if Even n then ((n / 2 : ℕ) : ℤ) else -(((n / 2 : ℕ) : ℤ) + 1)

private lemma cibwsPos_cibwsPerm (n : ℕ) : cibwsPos (cibwsPerm n) = cibwsPos n + 1 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    have hev1 : Even (2 * k) := ⟨k, by omega⟩
    have hev2 : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    have hd1 : (2 * k) / 2 = k := by omega
    have hd2 : (2 * k + 2) / 2 = k + 1 := by omega
    rw [h2k, cibwsPerm_apply_two_mul]
    simp only [cibwsPos, hev1, hev2, ↓reduceIte, hd1, hd2]
    push_cast
    ring
  · rcases k with _ | k
    · have hodd : ¬ Even 1 := by rintro ⟨m, hm⟩; omega
      have hev0 : Even 0 := ⟨0, rfl⟩
      simp [cibwsPos, hodd, hev0]
    · have heq : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      have hodd1 : ¬ Even (2 * k + 3) := by rintro ⟨m, hm⟩; omega
      have hodd2 : ¬ Even (2 * k + 1) := by rintro ⟨m, hm⟩; omega
      have hd1 : (2 * k + 3) / 2 = k + 1 := by omega
      have hd2 : (2 * k + 1) / 2 = k := by omega
      rw [heq, cibwsPerm_apply_two_mul_add_three]
      simp only [cibwsPos, hodd1, hodd2, ↓reduceIte, hd1, hd2]
      push_cast
      ring

private lemma cibwsPos_iterate (j n : ℕ) : cibwsPos (cibwsPerm^[j] n) = cibwsPos n + (j : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', cibwsPos_cibwsPerm, ih]
    push_cast
    ring

private lemma norm_cibwsWeights_le_inv_natAbs_cibwsPos (n : ℕ) {M : ℕ} (hM : 0 < M)
    (habs : M ≤ (cibwsPos n).natAbs) :
    ‖cibwsWeights n‖ ≤ 1 / (M : ℝ) := by
  refine (norm_cibwsWeights_le_one_div n).trans ?_
  refine div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hM) ?_
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    have hd : (k + k) / 2 = k := by omega
    simp only [cibwsPos, hev, ↓reduceIte, hd, Int.natAbs_natCast] at habs
    have hMle : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast habs
    rw [hd]
    linarith
  · have hodd : ¬ Even (2 * k + 1) := by rintro ⟨m, hm⟩; omega
    have hd : (2 * k + 1) / 2 = k := by omega
    simp only [cibwsPos, hodd, ↓reduceIte, hd] at habs
    have hnat : (-(((k : ℤ) + 1))).natAbs = k + 1 := by omega
    rw [hnat] at habs
    have hMle : (M : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast habs
    rw [hd]
    linarith

private noncomputable def cibwsIterWeight (N n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range N, cibwsWeights (cibwsPerm^[j] n)

private lemma cibwsOp_pow_apply_basis [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (N n : ℕ) :
    ((cibwsOp e) ^ N) (e n) = cibwsIterWeight N n • e (cibwsPerm^[N] n) := by
  induction N generalizing n with
  | zero => simp [cibwsIterWeight]
  | succ N ih =>
    rw [pow_succ']
    change cibwsOp e (((cibwsOp e) ^ N) (e n)) = _
    rw [ih, map_smul, cibwsOp_apply_basis, smul_smul, Function.iterate_succ_apply']
    congr 1
    simp [cibwsIterWeight, Finset.prod_range_succ, mul_comm]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma norm_cibwsIterWeight_le_pow (M : ℕ) (hM : 0 < M) (n : ℕ) :
    ‖cibwsIterWeight (4 * M) n‖ ≤ (1 / (M : ℝ)) ^ M := by
  have hle1 : ∀ j : ℕ, ‖cibwsWeights (cibwsPerm^[j] n)‖ ≤ 1 :=
    fun j ↦ norm_cibwsWeights_le_one _
  have hex_shift : ∃ s : ℕ, s + M ≤ 4 * M ∧
      ∀ k ∈ Finset.range M, M ≤ (cibwsPos (cibwsPerm^[s + k] n)).natAbs := by
    by_cases h0 : (0 : ℤ) ≤ cibwsPos n
    · refine ⟨M, by omega, fun k _ ↦ ?_⟩
      rw [cibwsPos_iterate]
      push_cast
      omega
    · by_cases hneg : cibwsPos n ≤ -(2 * (M : ℤ))
      · refine ⟨0, by omega, fun k hk ↦ ?_⟩
        rw [Finset.mem_range] at hk
        rw [cibwsPos_iterate]
        push_cast
        omega
      · refine ⟨3 * M, by omega, fun k _ ↦ ?_⟩
        rw [cibwsPos_iterate]
        push_cast
        omega
  obtain ⟨s, hsM, hgood⟩ := hex_shift
  let S : Finset ℕ := (Finset.range M).image (fun k ↦ s + k)
  have hS_sub : S ⊆ Finset.range (4 * M) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range] at hk ⊢
    omega
  have hS_card : S.card = M := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by omega), Finset.card_range]
  have hS_bound : ∀ j ∈ S, ‖cibwsWeights (cibwsPerm^[j] n)‖ ≤ 1 / (M : ℝ) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact norm_cibwsWeights_le_inv_natAbs_cibwsPos _ hM (hgood k hk)
  rw [cibwsIterWeight, norm_prod, ← Finset.prod_sdiff hS_sub]
  have hp1 : ∏ j ∈ Finset.range (4 * M) \ S, ‖cibwsWeights (cibwsPerm^[j] n)‖ ≤
      ∏ j ∈ Finset.range (4 * M) \ S, (1 : ℝ) :=
    prod_le_prod_nonneg _ _ _ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hle1 j)
  have hp2 : ∏ j ∈ S, ‖cibwsWeights (cibwsPerm^[j] n)‖ ≤ ∏ j ∈ S, (1 / (M : ℝ)) :=
    prod_le_prod_nonneg _ _ _ (fun _ _ ↦ norm_nonneg _) hS_bound
  calc (∏ j ∈ Finset.range (4 * M) \ S, ‖cibwsWeights (cibwsPerm^[j] n)‖) *
        (∏ j ∈ S, ‖cibwsWeights (cibwsPerm^[j] n)‖)
      ≤ (∏ _j ∈ Finset.range (4 * M) \ S, (1 : ℝ)) * (∏ _j ∈ S, (1 / (M : ℝ))) :=
        mul_le_mul hp1 hp2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = (1 / (M : ℝ)) ^ M := by simp [hS_card]

/-- The ordinary spectrum of the compact injective bilateral weighted shift `cibwsOp e` is
`{0}`. -/
theorem spectrum_cibwsOp_eq_zero [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) :
    spectrum ℂ (cibwsOp e) = {0} := by
  have : Nontrivial H := ⟨⟨e 0, 0, e.orthonormal.ne_zero 0⟩⟩
  have hsub : spectrum ℂ (cibwsOp e) ⊆ {0} := by
    intro μ hμ
    rw [Set.mem_singleton_iff]
    by_contra hμ0
    rw [spectrum.mem_iff] at hμ
    apply hμ
    let K := cibwsOp e
    let A : H →L[ℂ] H := μ⁻¹ • K
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * (‖μ‖⁻¹) ^ 4)
    let M : ℕ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hM_gt : 2 * (‖μ‖⁻¹) ^ 4 < (M : ℝ) :=
      lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_left M₀ 1)
    let C : ℝ := (1 / (M : ℝ)) ^ M
    have hC_nonneg : 0 ≤ C := by positivity
    have hW_bdd : ∀ n : ℕ, ‖cibwsIterWeight (4 * M) n‖ ≤ C := norm_cibwsIterWeight_le_pow M hM_pos
    have hKN_eq : K ^ (4 * M) =
        permOp e (cibwsPerm ^ (4 * M)) ∘L diagOp e (cibwsIterWeight (4 * M)) ⟨C, hW_bdd⟩ := by
      refine clm_ext_hilbertBasis e fun n ↦ ?_
      rw [cibwsOp_pow_apply_basis, ContinuousLinearMap.comp_apply, diagOp_apply_basis, map_smul,
        permOp_apply_basis, Equiv.Perm.coe_pow]
    have hKN_norm : ‖K ^ (4 * M)‖ ≤ C := by
      rw [hKN_eq]
      refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun x ↦ ?_
      rw [ContinuousLinearMap.comp_apply, permOp_def]
      have hisom : ‖permEquiv e (cibwsPerm ^ (4 * M))
          (diagOp e (cibwsIterWeight (4 * M)) ⟨C, hW_bdd⟩ x)‖ =
          ‖diagOp e (cibwsIterWeight (4 * M)) ⟨C, hW_bdd⟩ x‖ :=
        (permEquiv e (cibwsPerm ^ (4 * M))).norm_map _
      change ‖permEquiv e (cibwsPerm ^ (4 * M))
        (diagOp e (cibwsIterWeight (4 * M)) ⟨C, hW_bdd⟩ x)‖ ≤ C * ‖x‖
      rw [hisom]
      calc ‖diagOp e (cibwsIterWeight (4 * M)) ⟨C, hW_bdd⟩ x‖
          ≤ ‖diagOp e (cibwsIterWeight (4 * M)) ⟨C, hW_bdd⟩‖ * ‖x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right
            (norm_diagOp_le e (cibwsIterWeight (4 * M)) hC_nonneg hW_bdd) (norm_nonneg _)
    have hAN_lt : ‖A ^ (4 * M)‖ < 1 := by
      have hpow : A ^ (4 * M) = (μ⁻¹ ^ (4 * M)) • (K ^ (4 * M)) := smul_pow μ⁻¹ K (4 * M)
      rw [hpow, norm_smul, norm_pow, norm_inv]
      have h1 : (‖μ‖⁻¹) ^ (4 * M) * ‖K ^ (4 * M)‖ ≤ ((‖μ‖⁻¹) ^ 4 / (M : ℝ)) ^ M := by
        calc (‖μ‖⁻¹) ^ (4 * M) * ‖K ^ (4 * M)‖
            ≤ (‖μ‖⁻¹) ^ (4 * M) * C :=
              mul_le_mul_of_nonneg_left hKN_norm (by positivity)
          _ = (((‖μ‖⁻¹) ^ 4) ^ M) * (1 / (M : ℝ)) ^ M := by
              dsimp [C]
              rw [← pow_mul]
          _ = ((‖μ‖⁻¹) ^ 4 / (M : ℝ)) ^ M := by
              rw [← mul_pow, mul_one_div]
      have hbase : (‖μ‖⁻¹) ^ 4 / (M : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by exact_mod_cast hM_pos) (by norm_num)]
        linarith
      have hpow2 : ((‖μ‖⁻¹) ^ 4 / (M : ℝ)) ^ M ≤ (1 / 2 : ℝ) ^ M :=
        pow_le_pow_left₀ (by positivity) hbase.le M
      have hhalf : (1 / 2 : ℝ) ^ M < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hM_pos.ne'
      linarith
    have hunitN : IsUnit (1 - A ^ (4 * M)) := isUnit_one_sub_of_norm_lt_one hAN_lt
    have hunit1 : IsUnit (1 - A) := by
      let S : H →L[ℂ] H := ∑ k ∈ Finset.range (4 * M), A ^ (4 * M - 1 - k)
      have hgeom1 : S * (1 - A) = 1 - A ^ (4 * M) := by
        simpa [S] using (Commute.one_left A).geom_sum₂_mul (4 * M)
      have hcomm_AS : Commute A S :=
        Commute.sum_right _ _ _ fun k _ ↦ Commute.self_pow A _
      have hcomm_1A_S : Commute (1 - A) S := (Commute.one_left S).sub_left hcomm_AS
      have hgeom2 : (1 - A) * S = 1 - A ^ (4 * M) := hcomm_1A_S.eq.trans hgeom1
      obtain ⟨uN, huN⟩ := hunitN
      have hcomm_uN : (uN : H →L[ℂ] H) * (1 - A) = (1 - A) * (uN : H →L[ℂ] H) := by
        rw [huN]
        have hcomm_pow : Commute (A ^ (4 * M)) (1 - A) :=
          ((Commute.one_left (A ^ (4 * M))).sub_left (Commute.self_pow A (4 * M))).symm
        exact ((Commute.one_left (1 - A)).sub_left hcomm_pow).eq
      have hcomm_inv : (↑uN⁻¹ : H →L[ℂ] H) * (1 - A) = (1 - A) * (↑uN⁻¹ : H →L[ℂ] H) := by
        calc (↑uN⁻¹ : H →L[ℂ] H) * (1 - A)
            = (↑uN⁻¹ : H →L[ℂ] H) * ((1 - A) * 1) := by rw [mul_one]
          _ = (↑uN⁻¹ : H →L[ℂ] H) * ((1 - A) * ((uN : H →L[ℂ] H) * (↑uN⁻¹ : H →L[ℂ] H))) := by
              rw [Units.mul_inv]
          _ = (↑uN⁻¹ : H →L[ℂ] H) * (((uN : H →L[ℂ] H) * (1 - A)) * (↑uN⁻¹ : H →L[ℂ] H)) := by
              rw [← mul_assoc (1 - A), hcomm_uN]
          _ = (((↑uN⁻¹ : H →L[ℂ] H) * (uN : H →L[ℂ] H)) * (1 - A)) * (↑uN⁻¹ : H →L[ℂ] H) := by
              simp only [mul_assoc]
          _ = (1 - A) * (↑uN⁻¹ : H →L[ℂ] H) := by rw [Units.inv_mul, one_mul]
      refine ⟨⟨1 - A, S * (↑uN⁻¹ : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
      · rw [← mul_assoc, hgeom2, ← huN, Units.mul_inv]
      · rw [mul_assoc S, hcomm_inv, ← mul_assoc, hgeom1, ← huN, Units.mul_inv]
    have heq_alg : algebraMap ℂ (H →L[ℂ] H) μ - K =
        (algebraMap ℂ (H →L[ℂ] H) μ) * (1 - A) := by
      have h1 : (algebraMap ℂ (H →L[ℂ] H) μ) * A = K := by
        ext x
        simp [A, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hμ0]
      rw [mul_sub, mul_one, h1]
    rw [heq_alg]
    exact (Units.map (algebraMap ℂ (H →L[ℂ] H)).toMonoidHom (Ne.isUnit hμ0).unit).isUnit.mul hunit1
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (by
    obtain ⟨μ, hμ⟩ := spectrum.nonempty (cibwsOp e)
    have h0 := hsub hμ
    rw [Set.mem_singleton_iff] at h0
    rwa [← h0]))

/-- **Example 2.10**: On a separable infinite-dimensional complex Hilbert space `H`, the
compact injective bilateral weighted shift `cibwsOp e` has empty Schauder spectrum
`σ_S(cibwsOp e) = ∅`, even though `σ(cibwsOp e) = {0}`. -/
theorem schauderSpectrum_cibwsOp_eq_empty [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    (e : HilbertBasis ℕ ℂ H) :
    schauderSpectrum (cibwsOp e) = ∅ := by
  have hsub : schauderSpectrum (cibwsOp e) ⊆ {0} :=
    (schauderSpectrum_subset_spectrum ⟨e⟩ (cibwsOp e)).trans
      (spectrum_cibwsOp_eq_zero e).subset
  have h0not : (0 : ℂ) ∉ schauderSpectrum (cibwsOp e) := by
    have hU : IsUnit (permOp e cibwsPerm) :=
      Unitary.isUnit_coe (U := ⟨permOp e cibwsPerm, permOp_mem_unitary e cibwsPerm⟩)
    rw [cibwsOp_def, ← zero_mem_schauderSpectrum_iff_comp_of_isUnit hU,
      schauderSpectrum_diagOp hinf e cibwsWeights cibwsWeights_bdd]
    rintro ⟨n, hn⟩
    exact cibwsWeights_ne_zero n hn
  ext μ
  refine ⟨fun hμ ↦ ?_, False.elim⟩
  have h0 : μ = 0 := by simpa using hsub hμ
  subst h0
  exact h0not hμ

end Example29CIBWS

section CompactClassification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The six spectral cases in Theorem 2.11 for the Schauder spectrum `σ_S(K)` of a compact
operator `K`. -/
def compactSchauderSpectrumCase (K : H →L[ℂ] H) : Fin 6 → Prop
  | 0 => schauderSpectrum K = ∅
  | 1 => schauderSpectrum K = {0}
  | 2 => ∃ (n : ℕ) (_ : 0 < n) (lam : Fin n → ℂ),
      Function.Injective lam ∧
      (∀ i, lam i ≠ 0 ∧
        FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam i))) ∧
      schauderSpectrum K = Set.range lam
  | 3 => ∃ (n : ℕ) (_ : 0 < n) (lam : Fin n → ℂ),
      Function.Injective lam ∧
      (∀ i, lam i ≠ 0 ∧
        FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam i))) ∧
      schauderSpectrum K = insert 0 (Set.range lam)
  | 4 => ∃ (lam : ℕ → ℂ),
      Function.Injective lam ∧
      (∀ k, lam k ≠ 0 ∧
        FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam k))) ∧
      Tendsto lam atTop (𝓝 0) ∧
      schauderSpectrum K = Set.range lam
  | 5 => ∃ (lam : ℕ → ℂ),
      Function.Injective lam ∧
      (∀ k, lam k ≠ 0 ∧
        FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam k))) ∧
      Tendsto lam atTop (𝓝 0) ∧
      schauderSpectrum K = insert 0 (Set.range lam)

lemma compactSchauderSpectrumCase_def (K : H →L[ℂ] H) (i : Fin 6) :
    compactSchauderSpectrumCase K i =
      match i with
      | 0 => schauderSpectrum K = ∅
      | 1 => schauderSpectrum K = {0}
      | 2 => ∃ (n : ℕ) (_ : 0 < n) (lam : Fin n → ℂ),
          Function.Injective lam ∧
          (∀ i, lam i ≠ 0 ∧
            FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam i))) ∧
          schauderSpectrum K = Set.range lam
      | 3 => ∃ (n : ℕ) (_ : 0 < n) (lam : Fin n → ℂ),
          Function.Injective lam ∧
          (∀ i, lam i ≠ 0 ∧
            FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam i))) ∧
          schauderSpectrum K = insert 0 (Set.range lam)
      | 4 => ∃ (lam : ℕ → ℂ),
          Function.Injective lam ∧
          (∀ k, lam k ≠ 0 ∧
            FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam k))) ∧
          Tendsto lam atTop (𝓝 0) ∧
          schauderSpectrum K = Set.range lam
      | 5 => ∃ (lam : ℕ → ℂ),
          Function.Injective lam ∧
          (∀ k, lam k ≠ 0 ∧
            FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam k))) ∧
          Tendsto lam atTop (𝓝 0) ∧
          schauderSpectrum K = insert 0 (Set.range lam) := by
  fin_cases i <;> rfl

@[simp]
lemma compactSchauderSpectrumCase_zero (K : H →L[ℂ] H) :
    compactSchauderSpectrumCase K 0 ↔ schauderSpectrum K = ∅ := Iff.rfl

@[simp]
lemma compactSchauderSpectrumCase_one (K : H →L[ℂ] H) :
    compactSchauderSpectrumCase K 1 ↔ schauderSpectrum K = {0} := Iff.rfl

@[simp]
lemma compactSchauderSpectrumCase_two (K : H →L[ℂ] H) :
    compactSchauderSpectrumCase K 2 ↔
      ∃ (n : ℕ) (_ : 0 < n) (lam : Fin n → ℂ),
        Function.Injective lam ∧
        (∀ i, lam i ≠ 0 ∧
          FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam i))) ∧
        schauderSpectrum K = Set.range lam := Iff.rfl

@[simp]
lemma compactSchauderSpectrumCase_three (K : H →L[ℂ] H) :
    compactSchauderSpectrumCase K 3 ↔
      ∃ (n : ℕ) (_ : 0 < n) (lam : Fin n → ℂ),
        Function.Injective lam ∧
        (∀ i, lam i ≠ 0 ∧
          FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam i))) ∧
        schauderSpectrum K = insert 0 (Set.range lam) := Iff.rfl

@[simp]
lemma compactSchauderSpectrumCase_four (K : H →L[ℂ] H) :
    compactSchauderSpectrumCase K 4 ↔
      ∃ (lam : ℕ → ℂ),
        Function.Injective lam ∧
        (∀ k, lam k ≠ 0 ∧
          FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam k))) ∧
        Tendsto lam atTop (𝓝 0) ∧
        schauderSpectrum K = Set.range lam := Iff.rfl

@[simp]
lemma compactSchauderSpectrumCase_five (K : H →L[ℂ] H) :
    compactSchauderSpectrumCase K 5 ↔
      ∃ (lam : ℕ → ℂ),
        Function.Injective lam ∧
        (∀ k, lam k ≠ 0 ∧
          FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam k))) ∧
        Tendsto lam atTop (𝓝 0) ∧
        schauderSpectrum K = insert 0 (Set.range lam) := Iff.rfl

private def caseSignature (K : H →L[ℂ] H) : Prop × Prop × Prop :=
  ((0 : ℂ) ∈ schauderSpectrum K, (schauderSpectrum K).Finite,
    (schauderSpectrum K \ {0}).Nonempty)

private lemma caseSignature_of_case {K : H →L[ℂ] H} {i : Fin 6}
    (hi : compactSchauderSpectrumCase K i) :
    caseSignature K =
      match i with
      | 0 => (False, True, False)
      | 1 => (True, True, False)
      | 2 => (False, True, True)
      | 3 => (True, True, True)
      | 4 => (False, False, True)
      | 5 => (True, False, True) := by
  fin_cases i <;> simp only [compactSchauderSpectrumCase_def] at hi
  · simp [caseSignature, hi]
  · simp [caseSignature, hi]
  · obtain ⟨n, hn, lam, _, hlam0, heq⟩ := hi
    have h0 : (0 : ℂ) ∉ schauderSpectrum K := by
      rw [heq]; rintro ⟨k, hk⟩; exact (hlam0 k).1 hk
    have hfin : (schauderSpectrum K).Finite := by
      rw [heq]; exact Set.finite_range lam
    have hne : (schauderSpectrum K).Nonempty := ⟨lam ⟨0, hn⟩, heq ▸ ⟨⟨0, hn⟩, rfl⟩⟩
    simp [caseSignature, h0, hfin, hne]
  · obtain ⟨n, hn, lam, _, hlam0, heq⟩ := hi
    have h0 : (0 : ℂ) ∈ schauderSpectrum K := by rw [heq]; exact Set.mem_insert 0 _
    have hfin : (schauderSpectrum K).Finite := by
      rw [heq]; exact (Set.finite_range lam).insert 0
    have hne : (schauderSpectrum K \ {0}).Nonempty := by
      refine ⟨lam ⟨0, hn⟩, ?_, ?_⟩
      · rw [heq]; exact Set.mem_insert_of_mem 0 ⟨⟨0, hn⟩, rfl⟩
      · simpa using (hlam0 ⟨0, hn⟩).1
    simp [caseSignature, h0, hfin, hne]
  · obtain ⟨lam, hinj, hlam0, _, heq⟩ := hi
    have h0 : (0 : ℂ) ∉ schauderSpectrum K := by
      rw [heq]; rintro ⟨k, hk⟩; exact (hlam0 k).1 hk
    have hinf : ¬ (schauderSpectrum K).Finite := by
      rw [heq]; exact Set.infinite_range_of_injective hinj
    have hne : (schauderSpectrum K).Nonempty := ⟨lam 0, heq ▸ ⟨0, rfl⟩⟩
    simp [caseSignature, h0, hinf, hne]
  · obtain ⟨lam, hinj, hlam0, _, heq⟩ := hi
    have h0 : (0 : ℂ) ∈ schauderSpectrum K := by rw [heq]; exact Set.mem_insert 0 _
    have hinf : ¬ (schauderSpectrum K).Finite := by
      rw [heq]
      exact (Set.infinite_range_of_injective hinj).mono (Set.subset_insert _ _)
    have hne : (schauderSpectrum K \ {0}).Nonempty := by
      refine ⟨lam 0, ?_, ?_⟩
      · rw [heq]; exact Set.mem_insert_of_mem 0 ⟨0, rfl⟩
      · simpa using (hlam0 0).1
    simp [caseSignature, h0, hinf, hne]

/-- **Theorem 2.11 (Mutual Exclusivity)**: No two of the six spectral cases in Theorem 2.11
can occur simultaneously for the same operator `K`. -/
theorem compact_schauderSpectrum_cases_disjoint (K : H →L[ℂ] H) :
    ∀ i j : Fin 6, i ≠ j →
      ¬ (compactSchauderSpectrumCase K i ∧ compactSchauderSpectrumCase K j) := by
  intro i j hij ⟨hi, hj⟩
  have h := (caseSignature_of_case hi).symm.trans (caseSignature_of_case hj)
  fin_cases i <;> fin_cases j <;> first | exact hij rfl | simp at h

/-- **Theorem 2.11 (Classification of Schauder Spectrum of Compact Operators)**: On a separable
infinite-dimensional complex Hilbert space `H`, for every compact operator `K`, one of the six
mutually exclusive spectral descriptions holds. -/
theorem compact_schauderSpectrum_classification [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {K : H →L[ℂ] H} (hK : IsCompactOperator K) :
    schauderSpectrum K = ∅ ∨
    schauderSpectrum K = {0} ∨
    (∃ (n : ℕ) (_ : 0 < n) (lam : Fin n → ℂ),
      Function.Injective lam ∧
      (∀ i, lam i ≠ 0 ∧
        FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam i))) ∧
      schauderSpectrum K = Set.range lam) ∨
    (∃ (n : ℕ) (_ : 0 < n) (lam : Fin n → ℂ),
      Function.Injective lam ∧
      (∀ i, lam i ≠ 0 ∧
        FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam i))) ∧
      schauderSpectrum K = insert 0 (Set.range lam)) ∨
    (∃ (lam : ℕ → ℂ),
      Function.Injective lam ∧
      (∀ k, lam k ≠ 0 ∧
        FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam k))) ∧
      Tendsto lam atTop (𝓝 0) ∧
      schauderSpectrum K = Set.range lam) ∨
    (∃ (lam : ℕ → ℂ),
      Function.Injective lam ∧
      (∀ k, lam k ≠ 0 ∧
        FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam k))) ∧
      Tendsto lam atTop (𝓝 0) ∧
      schauderSpectrum K = insert 0 (Set.range lam)) := by
  let S : Set ℂ := schauderSpectrum K \ {0}
  have hS_eq : S = spectrum ℂ K \ {0} := by
    change schauderSpectrum K \ {0} = spectrum ℂ K \ {0}
    exact Set.Subset.antisymm
      (Set.sdiff_subset_sdiff_left
        (schauderSpectrum_subset_spectrum
          (nonempty_hilbertBasis_nat_of_separable_infiniteDimensional hinf) K))
      (Set.subset_sdiff.mpr
        ⟨sdiff_zero_spectrum_subset_schauderSpectrum_of_isCompactOperator hinf hK,
          disjoint_sdiff_left⟩)
  have hS_sub_spec : S ⊆ spectrum ℂ K := hS_eq ▸ Set.sdiff_subset
  have hS_eig : ∀ μ ∈ S, μ ≠ 0 ∧
      FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) μ) := by
    intro μ hμ
    have hμ0 : μ ≠ 0 := by simpa using hμ.2
    exact ⟨hμ0, hK.finiteDimensional_eigenspace hμ0⟩
  by_cases hSfin : S.Finite
  · let F : Finset ℂ := hSfin.toFinset
    have hF_coe : (F : Set ℂ) = S := hSfin.coe_toFinset
    by_cases hcard : F.card = 0
    · have hSempty : S = ∅ := by
        rw [← hF_coe, Finset.card_eq_zero.mp hcard, Finset.coe_empty]
      by_cases h0 : (0 : ℂ) ∈ schauderSpectrum K
      · right; left
        ext μ
        simp only [Set.mem_singleton_iff]
        refine ⟨fun hμ ↦ ?_, fun hμ ↦ hμ ▸ h0⟩
        by_contra hμ0
        have hmemS : μ ∈ S := ⟨hμ, by simpa using hμ0⟩
        rw [hSempty] at hmemS
        exact hmemS
      · left
        ext μ
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hμ
        have hμ0 : μ ≠ 0 := fun h ↦ h0 (h ▸ hμ)
        have hmemS : μ ∈ S := ⟨hμ, by simpa using hμ0⟩
        rw [hSempty] at hmemS
        exact hmemS
    · have hpos : 0 < F.card := Nat.pos_of_ne_zero hcard
      let eF : Fin F.card ≃ F :=
        (finCongr (Fintype.card_coe F).symm).trans (Fintype.equivFin F).symm
      let lam : Fin F.card → ℂ := fun i ↦ (eF i).1
      have hlam_inj : Function.Injective lam := Subtype.val_injective.comp eF.injective
      have hlam_range : Set.range lam = S := by
        rw [← hF_coe]
        ext μ
        simp only [Set.mem_range, Finset.mem_coe, lam]
        refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eF i).2, fun hμ ↦ ?_⟩
        refine ⟨eF.symm ⟨μ, hμ⟩, ?_⟩
        simp
      have hlam_prop : ∀ i : Fin F.card, lam i ≠ 0 ∧
          FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam i)) := by
        intro i
        apply hS_eig
        rw [← hlam_range]
        exact ⟨i, rfl⟩
      by_cases h0 : (0 : ℂ) ∈ schauderSpectrum K
      · right; right; right; left
        refine ⟨F.card, hpos, lam, hlam_inj, hlam_prop, ?_⟩
        rw [hlam_range]
        ext μ
        simp only [S, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        by_cases hμ0 : μ = 0
        · subst hμ0; simp [h0]
        · simp [hμ0]
      · right; right; left
        refine ⟨F.card, hpos, lam, hlam_inj, hlam_prop, ?_⟩
        rw [hlam_range]
        exact (Set.sdiff_singleton_eq_self h0).symm
  · have hScount : S.Countable := hK.countable_spectrum.mono hS_sub_spec
    have hSinf : S.Infinite := hSfin
    have : Infinite S := Set.infinite_coe_iff.mpr hSinf
    have : Countable S := hScount.to_subtype
    obtain ⟨eS⟩ := nonempty_equiv_of_countable (α := ℕ) (β := S)
    let lam : ℕ → ℂ := fun k ↦ (eS k).1
    have hlam_inj : Function.Injective lam := Subtype.val_injective.comp eS.injective
    have hlam_range : Set.range lam = S := by
      ext μ
      simp only [Set.mem_range, lam]
      refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (eS k).2, fun hμ ↦ ⟨eS.symm ⟨μ, hμ⟩, by simp⟩⟩
    have hlam_prop : ∀ k : ℕ, lam k ≠ 0 ∧
        FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) (lam k)) := by
      intro k
      apply hS_eig
      rw [← hlam_range]
      exact ⟨k, rfl⟩
    have hlam_lim : Tendsto lam atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let Eε : Set ℂ := {μ : ℂ | μ ∈ spectrum ℂ K ∧ ε ≤ ‖μ‖}
      have hEfin : Eε.Finite := hK.finite_spectrum_norm_ge hε
      have hpre_fin : (lam ⁻¹' Eε).Finite := hEfin.preimage hlam_inj.injOn
      let Fε : Finset ℕ := hpre_fin.toFinset
      refine ⟨Fε.sup id + 1, fun k hk ↦ ?_⟩
      rw [dist_zero_right]
      have hnot_mem : k ∉ Fε := by
        intro hmem
        have hle : k ≤ Fε.sup id := Finset.le_sup (f := id) hmem
        omega
      rw [Set.Finite.mem_toFinset, Set.mem_preimage] at hnot_mem
      by_contra hge
      push Not at hge
      apply hnot_mem
      refine ⟨hS_sub_spec ?_, hge⟩
      rw [← hlam_range]
      exact ⟨k, rfl⟩
    by_cases h0 : (0 : ℂ) ∈ schauderSpectrum K
    · right; right; right; right; right
      refine ⟨lam, hlam_inj, hlam_prop, hlam_lim, ?_⟩
      rw [hlam_range]
      ext μ
      simp only [S, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hμ0 : μ = 0
      · subst hμ0; simp [h0]
      · simp [hμ0]
    · right; right; right; right; left
      refine ⟨lam, hlam_inj, hlam_prop, hlam_lim, ?_⟩
      rw [hlam_range]
      exact (Set.sdiff_singleton_eq_self h0).symm

end CompactClassification

end

end Papers.arxiv_1204_4232
