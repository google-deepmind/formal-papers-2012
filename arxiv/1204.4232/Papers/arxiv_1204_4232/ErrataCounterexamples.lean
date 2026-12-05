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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_1204_4232.Basic
public import Papers.arxiv_1204_4232.BasisEquivalence
public import Papers.arxiv_1204_4232.SchauderSpectrum
public import Papers.arxiv_1204_4232.SpectralHelpers
public import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Counterexamples for Literal Statement Discrepancies

This module formalizes concrete counterexamples on the canonical separable infinite-dimensional
complex Hilbert space `l2Seq := lp (fun _ : ℕ ↦ ℂ) 2` refuting four literal statement
discrepancies in Cao, Tian, and Hou (*Schauder Bases and Operator Theory III: Schauder Spectrums*,
`arXiv:1204.4232v1`):

1. **Theorem 2.3 (`main.tex:167-169`)**: the literal statement writes `T` instead of
   `λI - T` on the right-hand side of `λ ∉ σ_S(T)`; witnessed by `T = 1` and `μ = 1`
   (`basicPros_literal_counterexample`).
2. **Proposition 2.4 (`main.tex:172-174`)**: the literal statement writes
   `σ_S(A) = σ(A) \ σ_p(A)` instead of `σ_S(A) = σ_p(A)`; witnessed by `A = 1`
   (`selfAdjoint_schauderSpectrum_sdiff_counterexample`).
3. **Corollary 3.21 (`main.tex:722-724`)**: the literal statement claims
   `σ_S(U ∘L T) = {0}` for a compact Schauder operator `T`, whereas `0 ∉ σ_S(U ∘L T)` for every
   Schauder operator `T` and unitary `U`
   (`compactSchauder_schauderSpectrum_eq_singleton_zero_false`,
   with non-vacuity witnessed by `cibwsOp` in `compactSchauder_erratum_witness_exists`).
4. **Theorem 3.24 (`main.tex:837-848`)**: the literal statement omits the
   invertibility hypothesis `0 ∉ σ(A)` (`IsUnit A`); witnessed by a positive self-adjoint diagonal
   operator whose eigenvalues accumulate at both `0` and `1`
   (`similarity_without_isUnit_counterexample`).

## Main declarations

- `Papers.arxiv_1204_4232.l2Seq`,
  `Papers.arxiv_1204_4232.separableSpace_l2Seq`,
  `Papers.arxiv_1204_4232.not_finiteDimensional_l2Seq`: separable infinite-dimensional complex
  Hilbert space witness `ℓ²(ℕ, ℂ)`.
- `Papers.arxiv_1204_4232.basicPros_literal_counterexample`: counterexample to literal Theorem 2.3.
- `Papers.arxiv_1204_4232.selfAdjoint_schauderSpectrum_sdiff_counterexample`: counterexample to
  literal Proposition 2.4.
- `Papers.arxiv_1204_4232.compactSchauder_schauderSpectrum_eq_singleton_zero_false`,
  `Papers.arxiv_1204_4232.compactSchauder_erratum_witness_exists`: counterexample and witness for
  literal Corollary 3.21.
- `Papers.arxiv_1204_4232.similarity_without_isUnit_counterexample`: counterexample to Theorem 3.24
  when `0 ∈ σ(A)`.

## Source correspondence

- `main.tex` (Section 2, lines 167--169, 172--174; Section 3.3,
  lines 722--724, 837--848).
-/

namespace Papers.arxiv_1204_4232

open Filter Function Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section AmbientSpace

/-- The canonical separable infinite-dimensional complex Hilbert space `ℓ²(ℕ, ℂ)`. -/
noncomputable abbrev l2Seq := lp (fun _ : ℕ ↦ ℂ) 2

/-- `l2Seq` is separable. -/
theorem separableSpace_l2Seq : TopologicalSpace.SeparableSpace l2Seq :=
  lp.separableSpace (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num)

/-- `l2Seq` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_l2Seq : ¬ FiniteDimensional ℂ l2Seq := by
  intro hfin
  have _ : FiniteDimensional ℂ l2Seq := hfin
  have hli : LinearIndependent ℂ (default : HilbertBasis ℕ ℂ l2Seq) :=
    (default : HilbertBasis ℕ ℂ l2Seq).orthonormal.linearIndependent
  have _ : Finite ℕ := hli.finite
  exact _root_.not_finite ℕ

private lemma not_isSchauderOperator_zero_l2Seq :
    ¬ IsSchauderOperator (0 : l2Seq →L[ℂ] l2Seq) := by
  intro h0
  have hinj := h0.injective
  have heq : (0 : l2Seq →L[ℂ] l2Seq) (lp.single 2 0 (1 : ℂ)) =
      (0 : l2Seq →L[ℂ] l2Seq) 0 := by simp
  have hsingle0 : lp.single 2 0 (1 : ℂ) = 0 := hinj heq
  have hcoord : (lp.single 2 0 (1 : ℂ) : l2Seq) 0 = (0 : l2Seq) 0 :=
    congrArg (fun f : l2Seq ↦ f 0) hsingle0
  simp at hcoord

end AmbientSpace

section Section2Errata

/-- **Theorem 2.3 counterexample (`main.tex:167-169`)**: `T = 1` on `l2Seq` is injective and has
dense range, yet `1 ∈ σ_S(T)` because `1 • 1 - T = 0` is not a Schauder operator. -/
theorem basicPros_literal_counterexample :
    ∃ (T : l2Seq →L[ℂ] l2Seq) (μ : ℂ),
      Function.Injective T ∧ DenseRange T ∧ μ ∈ schauderSpectrum T ∧
        ¬ (μ ∉ schauderSpectrum T ↔ Function.Injective T ∧ DenseRange T) := by
  refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    simpa using hxy
  · have hid : (⇑(1 : l2Seq →L[ℂ] l2Seq) : l2Seq → l2Seq) = id := by
      ext x; simp
    rw [hid]
    exact Function.surjective_id.denseRange
  · rw [mem_schauderSpectrum_iff, one_smul, sub_self]
    exact not_isSchauderOperator_zero_l2Seq
  · rintro heqv
    have hmem : (1 : ℂ) ∈ schauderSpectrum (1 : l2Seq →L[ℂ] l2Seq) := by
      rw [mem_schauderSpectrum_iff, one_smul, sub_self]
      exact not_isSchauderOperator_zero_l2Seq
    have hnot : (1 : ℂ) ∉ schauderSpectrum (1 : l2Seq →L[ℂ] l2Seq) :=
      heqv.mpr ⟨fun _ _ h ↦ by simpa using h, by
        have hid : (⇑(1 : l2Seq →L[ℂ] l2Seq) : l2Seq → l2Seq) = id := by ext x; simp
        rw [hid]
        exact Function.surjective_id.denseRange⟩
    exact hnot hmem

/-- **Proposition 2.4 counterexample (`main.tex:172-174`)**: `A = 1` on `l2Seq` is
self-adjoint, yet `1 ∈ σ_S(A)` while `1 ∈ σ_p(A)`, so `σ_S(A) ≠ σ(A) \ σ_p(A)`. -/
theorem selfAdjoint_schauderSpectrum_sdiff_counterexample :
    ∃ A : l2Seq →L[ℂ] l2Seq,
      IsSelfAdjoint A ∧ schauderSpectrum A ≠ spectrum ℂ A \ A.pointSpectrum ℂ := by
  refine ⟨1, by rw [IsSelfAdjoint, star_one], fun heq ↦ ?_⟩
  have h1s : (1 : ℂ) ∈ schauderSpectrum (1 : l2Seq →L[ℂ] l2Seq) := by
    rw [mem_schauderSpectrum_iff, one_smul, sub_self]
    exact not_isSchauderOperator_zero_l2Seq
  have h1p : (1 : ℂ) ∈ (1 : l2Seq →L[ℂ] l2Seq).pointSpectrum ℂ := by
    rw [mem_pointSpectrum_iff_exists_ne_zero]
    refine ⟨lp.single 2 0 (1 : ℂ), ?_, by simp⟩
    intro h0
    have hcoord : (lp.single 2 0 (1 : ℂ) : l2Seq) 0 = (0 : l2Seq) 0 :=
      congrArg (fun f : l2Seq ↦ f 0) h0
    simp at hcoord
  have hmem : (1 : ℂ) ∈ spectrum ℂ (1 : l2Seq →L[ℂ] l2Seq) \
      (1 : l2Seq →L[ℂ] l2Seq).pointSpectrum ℂ := by
    rw [← heq]
    exact h1s
  exact hmem.2 h1p

end Section2Errata

section CompactCorollaryErratum

/-- **Corollary 3.21 counterexample (`main.tex:722-724`)**: for every Schauder
operator `T` (in particular any compact Schauder operator) and every unitary operator `U`,
`U ∘L T` is a Schauder operator, so `0 ∉ σ_S(U ∘L T)` and in particular `σ_S(U ∘L T) ≠ {0}`. -/
theorem compactSchauder_schauderSpectrum_eq_singleton_zero_false
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T U : H →L[ℂ] H} (hT : IsSchauderOperator T)
    (hU : U ∈ unitary (H →L[ℂ] H)) :
    schauderSpectrum (U ∘L T) ≠ {0} := by
  intro heq
  have hunit : IsUnit U := Unitary.isUnit_coe (U := ⟨U, hU⟩)
  have hUT : IsSchauderOperator (U ∘L T) := hT.comp_of_isUnit hunit
  have hneg1 : IsUnit (-(1 : H →L[ℂ] H)) := ⟨⟨-1, -1, by simp, by simp⟩, rfl⟩
  have hnegUT : IsSchauderOperator ((0 : ℂ) • (1 : H →L[ℂ] H) - U ∘L T) := by
    have hsub : (0 : ℂ) • (1 : H →L[ℂ] H) - U ∘L T = (-(1 : H →L[ℂ] H)) ∘L (U ∘L T) := by
      ext x; simp
    rw [hsub]
    exact hUT.comp_of_isUnit hneg1
  have h0_mem : (0 : ℂ) ∈ schauderSpectrum (U ∘L T) := by
    rw [heq]
    exact Set.mem_singleton 0
  rw [mem_schauderSpectrum_iff] at h0_mem
  exact h0_mem hnegUT

/-- Non-vacuity witness for `compactSchauder_schauderSpectrum_eq_singleton_zero_false`: the compact
injective bilateral weighted shift `cibwsOp` on `l2Seq` is both compact and Schauder. -/
theorem compactSchauder_erratum_witness_exists :
    ∃ T : l2Seq →L[ℂ] l2Seq,
      IsCompactOperator T ∧ IsSchauderOperator T ∧
        ∀ U ∈ unitary (l2Seq →L[ℂ] l2Seq), schauderSpectrum (U ∘L T) ≠ {0} := by
  have _ : TopologicalSpace.SeparableSpace l2Seq := separableSpace_l2Seq
  let e : HilbertBasis ℕ ℂ l2Seq := default
  refine ⟨cibwsOp e, isCompactOperator_cibwsOp e,
    isSchauderOperator_cibwsOp not_finiteDimensional_l2Seq e, fun U hU ↦ ?_⟩
  exact compactSchauder_schauderSpectrum_eq_singleton_zero_false
    (isSchauderOperator_cibwsOp not_finiteDimensional_l2Seq e) hU

end CompactCorollaryErratum

section SimilarityErratum

private noncomputable def erratumWeight (n : ℕ) : ℂ :=
  if Even n then 1 / ((n / 2 : ℕ) + 1 : ℂ) else 1 + 1 / ((n / 2 : ℕ) + 1 : ℂ)

private lemma erratumWeight_two_mul (k : ℕ) :
    erratumWeight (2 * k) = 1 / ((k : ℂ) + 1) := by
  have hev : Even (2 * k) := ⟨k, by omega⟩
  have hdiv : (2 * k) / 2 = k := by omega
  simp [erratumWeight, hev, hdiv]

private lemma erratumWeight_two_mul_add_one (k : ℕ) :
    erratumWeight (2 * k + 1) = 1 + 1 / ((k : ℂ) + 1) := by
  have hodd : ¬ Even (2 * k + 1) := by rintro ⟨m, hm⟩; omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [erratumWeight, hodd, hdiv]

private lemma erratumWeight_star (n : ℕ) : star (erratumWeight n) = erratumWeight n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k, erratumWeight_two_mul]
    simp
  · rw [erratumWeight_two_mul_add_one]
    simp

private lemma erratumWeight_ne_zero (n : ℕ) : erratumWeight n ≠ 0 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k, erratumWeight_two_mul]
    have hne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact div_ne_zero one_ne_zero hne
  · rw [erratumWeight_two_mul_add_one]
    have hpos : (0 : ℝ) < 1 + 1 / ((k : ℝ) + 1) := by positivity
    have hcast : (1 : ℂ) + 1 / ((k : ℂ) + 1) = (((1 + 1 / ((k : ℝ) + 1)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma norm_erratumWeight_le_two (n : ℕ) : ‖erratumWeight n‖ ≤ 2 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k, erratumWeight_two_mul, one_div, norm_inv]
    have hcast : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  · rw [erratumWeight_two_mul_add_one]
    have hinv : ‖(1 : ℂ) / ((k : ℂ) + 1)‖ ≤ 1 := by
      rw [one_div, norm_inv]
      have hcast : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith)
    calc ‖(1 : ℂ) + 1 / ((k : ℂ) + 1)‖
        ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) / ((k : ℂ) + 1)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by simpa using add_le_add_left hinv 1
      _ = 2 := by norm_num

private lemma erratumWeight_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖erratumWeight n‖ ≤ C :=
  ⟨2, norm_erratumWeight_le_two⟩

private lemma isSelfAdjoint_diagOp_of_star_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (w : ℕ → ℂ)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C) (hstar : ∀ n : ℕ, star (w n) = w n) :
    IsSelfAdjoint (diagOp e w hbdd) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine clm_ext_hilbertBasis e fun i ↦ ?_
  apply e.repr.injective
  ext j
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    ContinuousLinearMap.adjoint_inner_right, diagOp_apply_basis, diagOp_apply_basis,
    inner_smul_left, inner_smul_right, starRingEnd_apply, hstar j]
  by_cases hij : j = i
  · subst hij; rfl
  · simp [e.orthonormal.2 hij]

/-- **Theorem 3.24 counterexample (`main.tex:837-848`)**: omitting the hypothesis `0 ∉ σ(A)`
(`IsUnit A`) makes the similarity theorem false. The diagonal operator `A = diag(w_n)` on `l2Seq`
with `w (2k) = 1 / (k + 1)` and `w (2k + 1) = 1 + 1 / (k + 1)` is self-adjoint, has eigenvectors
spanning a dense subspace, has `1 ≠ 0` as an accumulation point of `σ(A)`, and has dense range,
yet `A` is not invertible and hence `X ∘L (U ∘L A) ≠ (t₀ • V) ∘L X` for all `t₀ ≠ 0`, unitary
`U, V`, and invertible `X`. -/
theorem similarity_without_isUnit_counterexample :
    ∃ A : l2Seq →L[ℂ] l2Seq,
      IsSelfAdjoint A ∧
      (⨆ μ ∈ A.pointSpectrum ℂ,
        LinearMap.ker
          ((A - μ • (1 : l2Seq →L[ℂ] l2Seq)) : l2Seq →ₗ[ℂ] l2Seq)).topologicalClosure = ⊤ ∧
      (∃ t₀ : ℂ, t₀ ≠ 0 ∧ AccPt t₀ (𝓟 (spectrum ℂ A))) ∧
      DenseRange A ∧
      ¬ IsUnit A ∧
      ∀ (t₀ : ℂ), t₀ ≠ 0 →
        ∀ (U V X : l2Seq →L[ℂ] l2Seq),
          U ∈ unitary (l2Seq →L[ℂ] l2Seq) →
          V ∈ unitary (l2Seq →L[ℂ] l2Seq) →
          IsUnit X →
          X ∘L (U ∘L A) ≠ (t₀ • V) ∘L X := by
  let e : HilbertBasis ℕ ℂ l2Seq := default
  let A : l2Seq →L[ℂ] l2Seq := diagOp e erratumWeight erratumWeight_bdd
  have hAsa : IsSelfAdjoint A :=
    isSelfAdjoint_diagOp_of_star_eq e erratumWeight erratumWeight_bdd erratumWeight_star
  have hpt : A.pointSpectrum ℂ = Set.range erratumWeight :=
    pointSpectrum_diagOp e erratumWeight erratumWeight_bdd
  have hspan :
      (⨆ μ ∈ A.pointSpectrum ℂ,
        LinearMap.ker
          ((A - μ • (1 : l2Seq →L[ℂ] l2Seq)) : l2Seq →ₗ[ℂ] l2Seq)).topologicalClosure = ⊤ := by
    let S : Submodule ℂ l2Seq := ⨆ μ ∈ A.pointSpectrum ℂ,
      LinearMap.ker ((A - μ • (1 : l2Seq →L[ℂ] l2Seq)) : l2Seq →ₗ[ℂ] l2Seq)
    have he_mem : ∀ n : ℕ, e n ∈ S := by
      intro n
      have hμ : erratumWeight n ∈ A.pointSpectrum ℂ := hpt ▸ ⟨n, rfl⟩
      have hker : e n ∈
          LinearMap.ker ((A - erratumWeight n • (1 : l2Seq →L[ℂ] l2Seq)) : l2Seq →ₗ[ℂ] l2Seq) := by
        rw [LinearMap.mem_ker]
        change A (e n) - erratumWeight n • e n = 0
        rw [diagOp_apply_basis, sub_self]
      exact (le_iSup₂ (f := fun μ (_ : μ ∈ A.pointSpectrum ℂ) ↦
        LinearMap.ker ((A - μ • (1 : l2Seq →L[ℂ] l2Seq)) : l2Seq →ₗ[ℂ] l2Seq))
        (erratumWeight n) hμ) hker
    have hle : Submodule.span ℂ (Set.range (e : ℕ → l2Seq)) ≤ S :=
      Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact he_mem n)
    exact top_unique (e.dense_span.symm.le.trans (Submodule.topologicalClosure_mono hle))
  have hacc : ∃ t₀ : ℂ, t₀ ≠ 0 ∧ AccPt t₀ (𝓟 (spectrum ℂ A)) := by
    refine ⟨1, one_ne_zero, ?_⟩
    rw [accPt_iff_nhds]
    intro U hU
    have hlim_real : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun k : ℕ ↦ erratumWeight (2 * k + 1)) atTop (𝓝 (1 : ℂ)) := by
      have hcast : (fun k : ℕ ↦ erratumWeight (2 * k + 1)) =
          fun k : ℕ ↦ (((1 + 1 / ((k : ℝ) + 1)) : ℝ) : ℂ) := by
        ext k
        rw [erratumWeight_two_mul_add_one]
        push_cast
        rfl
      rw [hcast]
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hlim_real
      rw [add_zero] at h1
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp h1
    obtain ⟨k, hk⟩ := (hlim.eventually (Filter.eventually_mem_set.mpr hU)).exists
    refine ⟨erratumWeight (2 * k + 1), ⟨hk, ?_⟩, ?_⟩
    · exact A.pointSpectrum_subset_spectrum (hpt ▸ ⟨2 * k + 1, rfl⟩)
    · rw [erratumWeight_two_mul_add_one]
      intro h1
      have h0 : (1 : ℂ) / ((k : ℂ) + 1) = 0 := by
        have hadd := congrArg (fun z : ℂ ↦ z - 1) h1
        simpa using hadd
      have hne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      exact one_ne_zero (div_eq_zero_iff.mp h0 |>.resolve_right hne)
  have hdense : DenseRange A := by
    rw [denseRange_iff_not_mem_pointSpectrum_of_isSelfAdjoint hAsa, hpt]
    rintro ⟨n, hn⟩
    exact erratumWeight_ne_zero n hn
  have hnot_unit : ¬ IsUnit A := by
    rintro ⟨u, hu⟩
    let B : l2Seq →L[ℂ] l2Seq := (↑u⁻¹ : l2Seq →L[ℂ] l2Seq)
    obtain ⟨k, hk⟩ := exists_nat_gt ‖B‖
    have hid : B (A (e (2 * k))) = e (2 * k) := by
      rw [← hu]
      change ((u⁻¹ : (l2Seq →L[ℂ] l2Seq)ˣ) * u : l2Seq →L[ℂ] l2Seq) (e (2 * k)) = e (2 * k)
      simp
    have hnorm1 : ‖e (2 * k)‖ = 1 := e.orthonormal.1 (2 * k)
    have hnormA : ‖A (e (2 * k))‖ = 1 / ((k : ℝ) + 1) := by
      rw [diagOp_apply_basis, erratumWeight_two_mul, norm_smul, hnorm1, mul_one, one_div, norm_inv]
      have hcast : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
    have hle : 1 ≤ ‖B‖ * (1 / ((k : ℝ) + 1)) := by
      calc (1 : ℝ)
          = ‖e (2 * k)‖ := hnorm1.symm
        _ = ‖B (A (e (2 * k)))‖ := by rw [hid]
        _ ≤ ‖B‖ * ‖A (e (2 * k))‖ := ContinuousLinearMap.le_opNorm B _
        _ = ‖B‖ * (1 / ((k : ℝ) + 1)) := by rw [hnormA]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlt : ‖B‖ * (1 / ((k : ℝ) + 1)) < 1 := by
      rw [mul_one_div, div_lt_one hpos]
      linarith
    linarith
  refine ⟨A, hAsa, hspan, hacc, hdense, hnot_unit, ?_⟩
  intro t₀ ht₀ U V X hU hV hX heq
  have ht₀_unit : IsUnit t₀ := Ne.isUnit ht₀
  have hV_unit : IsUnit V := Unitary.isUnit_coe (U := ⟨V, hV⟩)
  have ht₀V_unit : IsUnit (t₀ • V) := by
    have hsmul : t₀ • V = algebraMap ℂ (l2Seq →L[ℂ] l2Seq) t₀ * V := by
      ext x
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hsmul]
    exact (Units.map (algebraMap ℂ (l2Seq →L[ℂ] l2Seq)).toMonoidHom ht₀_unit.unit).isUnit.mul
      hV_unit
  have hrhs_unit : IsUnit ((t₀ • V) ∘L X) := by
    change IsUnit ((t₀ • V) * X)
    exact ht₀V_unit.mul hX
  have hlhs_unit : IsUnit (X * (U * A)) := by
    change IsUnit (X ∘L (U ∘L A))
    rw [heq]
    exact hrhs_unit
  obtain ⟨uX, huX⟩ := hX
  have hU_unit : IsUnit U := Unitary.isUnit_coe (U := ⟨U, hU⟩)
  obtain ⟨uU, huU⟩ := hU_unit
  have hUA_unit : IsUnit (U * A) := by
    have h1 := (Units.isUnit uX⁻¹).mul hlhs_unit
    simpa [← huX, ← mul_assoc] using h1
  have hA_unit : IsUnit A := by
    have h2 := (Units.isUnit uU⁻¹).mul hUA_unit
    rw [← huU, ← mul_assoc] at h2
    simpa using h2
  exact hnot_unit hA_unit

end SimilarityErratum

end

end Papers.arxiv_1204_4232
