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

public import Papers.arxiv_1204_4232.Basic
public import Papers.arxiv_1204_4232.SpectralHelpers

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

/-!
# Orbit Path-Connectedness, Unitary Basis-Constant Invariance, and Shift Spreads

This module formalizes Section 3.1 and the shift examples of Section 3.2 in Cao, Tian, and Hou
(*Schauder Bases and Operator Theory III: Schauder Spectrums*, `arXiv:1204.4232v1`):

- Unitary left-multiplication preserves Schauder operator equivalence as well as all finite-subset
  and initial-segment projection norms (`unitaryCompSchauderBasis`,
  `norm_unitaryCompSchauderBasis_proj_eq`, `isEquivalentSchauderOp_unitary_comp`).
- Operators without nontrivial closed invariant subspaces have empty Schauder spectrum
  (`schauderSpectrum_eq_empty_of_no_nontrivial_closed_invariant_subspace`).
- Path-connectedness of the invertible bounded operators `GL(H)` and of every `GL(H)`-orbit
  `O_{gl}(T)` (`isPathConnected_units_clm`, `isPathConnected_glOrbit`).
- Gowers--Maurey spread realizations of the backward unilateral shift and the bilateral shift,
  together with empty point spectrum of the bilateral shift and its adjoint
  (`backwardShift_eq_spreadCLM`, `bilateralShiftOp_eq_add_spreadCLM`,
  `isFiniteUnitarySpread_bilateralShiftOp`, `pointSpectrum_bilateralShiftOp_eq_empty`,
  `pointSpectrum_bilateralShiftOp_adjoint_eq_empty`).

## Main declarations

- `Papers.arxiv_1204_4232.unitaryCompSchauderBasis`,
  `Papers.arxiv_1204_4232.norm_unitaryCompSchauderBasis_proj_eq`,
  `Papers.arxiv_1204_4232.isEquivalentSchauderOp_unitary_comp`: unitary invariance of basis
  and unconditional projection constants.
- `Papers.arxiv_1204_4232.schauderSpectrum_eq_empty_of_no_nontrivial_closed_invariant_subspace`:
  empty Schauder spectrum for operators lacking nontrivial closed invariant subspaces.
- `Papers.arxiv_1204_4232.isPathConnected_units_clm`,
  `Papers.arxiv_1204_4232.isPathConnected_glOrbit`: path-connectedness of `GL(H)` and
  `O_{gl}(T)`.
- `Papers.arxiv_1204_4232.backwardShift_eq_spreadCLM`,
  `Papers.arxiv_1204_4232.bilateralShiftPerm`, `Papers.arxiv_1204_4232.bilateralShiftOp`,
  `Papers.arxiv_1204_4232.bilateralShiftOp_eq_add_spreadCLM`,
  `Papers.arxiv_1204_4232.isFiniteUnitarySpread_bilateralShiftOp`,
  `Papers.arxiv_1204_4232.pointSpectrum_bilateralShiftOp_eq_empty`,
  `Papers.arxiv_1204_4232.pointSpectrum_bilateralShiftOp_adjoint_eq_empty`: shift spread
  representations and point spectra.

## Source correspondence

- `main.tex` (Section 3.1, lines 276--282, 341--350, 367--372;
  Section 3.2, lines 398--410).

-/

namespace Papers.arxiv_1204_4232

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section UnitaryBasisInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma unitary_adjoint_apply_apply {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (x : H) : (U†) (U x) = x := by
  have hmul : (star U * U : H →L[ℂ] H) x = (1 : H →L[ℂ] H) x :=
    DFunLike.congr_fun (Unitary.mem_iff.mp hU).1 x
  simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using hmul

private lemma unitary_apply_adjoint_apply {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (x : H) : U ((U†) x) = x := by
  have hmul : (U * star U : H →L[ℂ] H) x = (1 : H →L[ℂ] H) x :=
    DFunLike.congr_fun (Unitary.mem_iff.mp hU).2 x
  simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using hmul

private lemma norm_unitary_apply {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) (x : H) :
    ‖U x‖ = ‖x‖ := by
  have hℂ : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, unitary_adjoint_apply_apply hU]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hℂ
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hℂ
  nlinarith [norm_nonneg (U x), norm_nonneg x]

private lemma norm_unitary_conj_eq {U P : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    ‖U ∘L P ∘L U†‖ = ‖P‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, norm_unitary_apply hU]
    calc ‖P ((U†) x)‖
        ≤ ‖P‖ * ‖(U†) x‖ := ContinuousLinearMap.le_opNorm P _
      _ = ‖P‖ * ‖U ((U†) x)‖ := by rw [norm_unitary_apply hU]
      _ = ‖P‖ * ‖x‖ := by rw [unitary_apply_adjoint_apply hU]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (U ∘L P ∘L U†)) fun y ↦ ?_
    have hy : P y = (U†) ((U ∘L P ∘L U†) (U y)) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        unitary_adjoint_apply_apply hU, unitary_adjoint_apply_apply hU]
    calc ‖P y‖
        = ‖(U†) ((U ∘L P ∘L U†) (U y))‖ := by rw [hy]
      _ = ‖U ((U†) ((U ∘L P ∘L U†) (U y)))‖ := (norm_unitary_apply hU _).symm
      _ = ‖(U ∘L P ∘L U†) (U y)‖ := by rw [unitary_apply_adjoint_apply hU]
      _ ≤ ‖U ∘L P ∘L U†‖ * ‖U y‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖U ∘L P ∘L U†‖ * ‖y‖ := by rw [norm_unitary_apply hU]

/-- Left-multiplying a Schauder basis `b` by a unitary operator `U` produces a Schauder basis
`n ↦ U (b n)` with coordinate functionals `n ↦ (b.coord n).comp (U†)`. -/
noncomputable def unitaryCompSchauderBasis {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (b : SchauderBasis ℂ H) : SchauderBasis ℂ H where
  basis := fun n ↦ U (b n)
  coord := fun n ↦ (b.coord n).comp (U†)
  ortho := fun i j ↦ by
    simp [ContinuousLinearMap.comp_apply, unitary_adjoint_apply_apply hU, b.ortho]
  expansion := fun x ↦ by
    have hexp := U.hasSum (b.expansion ((U†) x))
    simpa [ContinuousLinearMap.comp_apply, map_smul, unitary_apply_adjoint_apply hU] using hexp

@[simp]
theorem unitaryCompSchauderBasis_apply {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (b : SchauderBasis ℂ H) (n : ℕ) :
    (unitaryCompSchauderBasis hU b) n = U (b n) := by rfl

@[simp]
theorem unitaryCompSchauderBasis_coord {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (b : SchauderBasis ℂ H) (n : ℕ) :
    (unitaryCompSchauderBasis hU b).coord n = (b.coord n).comp (U†) := by rfl

/-- The `n`-th basis projection of `unitaryCompSchauderBasis hU b` is `U ∘L b.proj n ∘L U†`. -/
theorem unitaryCompSchauderBasis_proj_eq {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (b : SchauderBasis ℂ H) (n : ℕ) :
    (unitaryCompSchauderBasis hU b).proj n = U ∘L b.proj n ∘L U† := by
  ext x
  simp [SchauderBasis.proj_apply, map_sum, map_smul]

/-- Unitary left-multiplication preserves every initial-segment projection norm `‖b.proj n‖`. -/
theorem norm_unitaryCompSchauderBasis_proj_eq {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (b : SchauderBasis ℂ H) (n : ℕ) :
    ‖(unitaryCompSchauderBasis hU b).proj n‖ = ‖b.proj n‖ := by
  rw [unitaryCompSchauderBasis_proj_eq]
  exact norm_unitary_conj_eq hU

/-- Unitary left-multiplication preserves the Schauder basis constant `nnNormProjBound`. -/
theorem nnnormProjBound_unitaryCompSchauderBasis {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (b : SchauderBasis ℂ H) :
    (unitaryCompSchauderBasis hU b).nnNormProjBound = b.nnNormProjBound := by
  simp only [SchauderBasis.nnNormProjBound]
  congr 1
  ext n
  exact norm_unitaryCompSchauderBasis_proj_eq hU b n

/-- Unitary left-multiplication preserves every finite-subset projection norm (and hence the
unconditional basis constant). -/
theorem norm_unitaryCompSchauderBasis_generalProj_eq {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (b : SchauderBasis ℂ H) (F : Finset ℕ) :
    ‖GeneralSchauderBasis.proj (unitaryCompSchauderBasis hU b) F‖ =
      ‖GeneralSchauderBasis.proj b F‖ := by
  have hproj : GeneralSchauderBasis.proj (unitaryCompSchauderBasis hU b) F =
      U ∘L GeneralSchauderBasis.proj b F ∘L U† := by
    ext x
    simp [GeneralSchauderBasis.proj_apply, map_sum, map_smul]
  rw [hproj]
  exact norm_unitary_conj_eq hU

/-- Vector norm identity for finite partial sums under unitary left-multiplication of a Schauder
basis. -/
theorem norm_unitaryCompSchauderBasis_finset_sum_eq {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (b : SchauderBasis ℂ H) (F : Finset ℕ) (x : H) :
    ‖∑ i ∈ F, (unitaryCompSchauderBasis hU b).coord i x • (unitaryCompSchauderBasis hU b) i‖ =
      ‖∑ i ∈ F, b.coord i ((U†) x) • b i‖ := by
  have hvec : (∑ i ∈ F, (unitaryCompSchauderBasis hU b).coord i x •
      (unitaryCompSchauderBasis hU b) i) = U (∑ i ∈ F, b.coord i ((U†) x) • b i) := by
    simp [map_sum, map_smul]
  rw [hvec, norm_unitary_apply hU]

/-- Left-multiplying a Schauder operator `T` by a unitary operator `U` produces an equivalent
Schauder operator `U ∘L T`. -/
theorem isEquivalentSchauderOp_unitary_comp {T U : H →L[ℂ] H} (hT : IsSchauderOperator T)
    (hU : U ∈ unitary (H →L[ℂ] H)) :
    IsEquivalentSchauderOp T (U ∘L T) := by
  have hunit : IsUnit U := Unitary.isUnit_coe (U := ⟨U, hU⟩)
  rw [isEquivalentSchauderOp_iff]
  refine ⟨hT, hT.comp_of_isUnit hunit, ?_⟩
  rw [mem_glOrbit_iff]
  exact ⟨U, hunit, rfl⟩

end UnitaryBasisInvariance

section InvariantSubspaceAndPathConnected

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `T : H →L[ℂ] H` on a separable infinite-dimensional complex Hilbert space has no nontrivial
closed invariant subspace, then its Schauder spectrum `σ_S(T)` is empty. -/
theorem schauderSpectrum_eq_empty_of_no_nontrivial_closed_invariant_subspace
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hnontriv : ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = ⊤) :
    schauderSpectrum T = ∅ := by
  have hnot_scalar : ∀ μ : ℂ, (μ • (1 : H →L[ℂ] H) - T).ker ≠ ⊤ := by
    intro μ hker_top
    have hHnt : Nontrivial H := by
      by_contra hsub
      have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hsub
      exact hinf inferInstance
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
    let L : Submodule ℂ H := Submodule.span ℂ {x₀}
    have hLclosed : IsClosed (L : Set H) := Submodule.isClosed_of_finiteDimensional L
    have hLinv : ∀ x ∈ L, T x ∈ L := by
      intro x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      obtain ⟨c, rfl⟩ := hx
      have hTx₀ : T x₀ = μ • x₀ := by
        have hm : x₀ ∈ (μ • (1 : H →L[ℂ] H) - T).ker := by rw [hker_top]; trivial
        rw [LinearMap.mem_ker] at hm
        change μ • x₀ - T x₀ = 0 at hm
        exact (sub_eq_zero.mp hm).symm
      refine ⟨c * μ, ?_⟩
      rw [map_smul, hTx₀, mul_smul]
    rcases hnontriv L hLclosed hLinv with hbot | htop
    · have hmem0 : x₀ ∈ (⊥ : Submodule ℂ H) := hbot ▸ Submodule.mem_span_singleton_self x₀
      exact hx₀ ((Submodule.mem_bot ℂ).mp hmem0)
    · have hfinL : FiniteDimensional ℂ L :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_singleton x₀)
      have hfinTop : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := htop ▸ hfinL
      exact hinf (Submodule.topEquiv (R := ℂ) (M := H)).finiteDimensional
  ext μ
  simp only [mem_schauderSpectrum_iff, mem_empty_iff_false, iff_false, not_not]
  rw [isSchauderOperator_iff_injective_and_denseRange hinf]
  let S : H →L[ℂ] H := μ • (1 : H →L[ℂ] H) - T
  have hScomm : ∀ x : H, S (T x) = T (S x) := by
    intro x
    change μ • T x - T (T x) = T (μ • x - T x)
    rw [map_sub, map_smul]
  refine ⟨?_, ?_⟩
  · let W : Submodule ℂ H := S.ker
    have hWclosed : IsClosed (W : Set H) :=
      isClosed_eq S.continuous continuous_const
    have hWinv : ∀ x ∈ W, T x ∈ W := by
      intro x hx
      simp only [W, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
      rw [hScomm, hx, map_zero]
    rcases hnontriv W hWclosed hWinv with hbot | htop
    · exact LinearMap.ker_eq_bot.mp hbot
    · exact absurd htop (hnot_scalar μ)
  · let R : Submodule ℂ H := S.range.topologicalClosure
    have hRclosed : IsClosed (R : Set H) := Submodule.isClosed_topologicalClosure _
    have hR_eq : (R : Set H) = closure (Set.range S) := by
      simp [R, Submodule.topologicalClosure_coe, LinearMap.coe_range]
    have hRinv : ∀ x ∈ R, T x ∈ R := by
      intro x hx
      change x ∈ (R : Set H) at hx
      change T x ∈ (R : Set H)
      rw [hR_eq] at hx ⊢
      have himg : T x ∈ T '' closure (Set.range S) := Set.mem_image_of_mem T hx
      refine closure_mono ?_ (image_closure_subset_closure_image T.continuous himg)
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨T z, hScomm z⟩
    rcases hnontriv R hRclosed hRinv with hbot | htop
    · exfalso
      apply hnot_scalar μ
      rw [eq_top_iff]
      intro x _
      rw [LinearMap.mem_ker]
      have hxR : S x ∈ R := subset_closure ⟨x, rfl⟩
      rw [hbot] at hxR
      exact (Submodule.mem_bot ℂ).mp hxR
    · rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
      intro x
      have hx : x ∈ (R : Set H) := by rw [htop]; trivial
      rwa [hR_eq] at hx

private lemma isUnit_of_isSelfAdjoint_of_forall_le_norm {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ x : H, δ * ‖x‖ ≤ ‖A x‖) : IsUnit A := by
  have hinj : Function.Injective A := by
    intro x y hxy
    rw [← sub_eq_zero]
    have h0 : δ * ‖x - y‖ ≤ 0 := by
      have h1 := hlow (x - y)
      rw [map_sub, hxy, sub_self, norm_zero] at h1
      exact h1
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h0 hδ)
  have hclosed : IsClosed (Set.range A) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hy
    choose v hv using hu
    have hcauchy : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (δ * ε) (mul_pos hδ hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 : δ * ‖v m - v n‖ ≤ ‖A (v m - v n)‖ := hlow _
      rw [map_sub, hv m, hv n] at h1
      have h2 : dist (u m) (u n) < δ * ε := hN m hm n hn
      rw [dist_eq_norm] at h2 ⊢
      nlinarith
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨w, tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp hw) ?_⟩
    simpa only [Function.comp_def, hv] using hy
  have hdense : DenseRange A := by
    rw [denseRange_iff_closure_range, hclosed.closure_eq, Set.eq_univ_iff_forall]
    intro z
    by_contra hz
    let R : Submodule ℂ H :=
      { carrier := Set.range A
        add_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u + v, map_add A u v⟩
        zero_mem' := ⟨0, map_zero A⟩
        smul_mem' := by rintro c _ ⟨u, rfl⟩; exact ⟨c • u, map_smul A c u⟩ }
    have hRclosed : IsClosed (R : Set H) := hclosed
    have : CompleteSpace R := hRclosed.completeSpace_coe
    let w : H := z - (R.orthogonalProjectionOnto z : H)
    have hw_ne : w ≠ 0 := fun hw0 ↦ hz (sub_eq_zero.mp hw0 ▸ (R.orthogonalProjectionOnto z).2)
    have hw_ortho : ∀ v : H, ⟪A v, w⟫_ℂ = 0 := fun v ↦
      (Submodule.mem_orthogonal R w).mp (Submodule.sub_starProjection_mem_orthogonal z)
        (A v) ⟨v, rfl⟩
    have hAw0 : A w = 0 := by
      have hinner : ⟪A w, A w⟫_ℂ = 0 := by
        have hsym : ⟪A w, A w⟫_ℂ = ⟪w, A (A w)⟫_ℂ := hA.isSymmetric w (A w)
        rw [hsym, ← inner_conj_symm, hw_ortho (A w), map_zero]
      exact inner_self_eq_zero.mp hinner
    have hw0 : δ * ‖w‖ ≤ 0 := by simpa [hAw0] using hlow w
    exact hw_ne (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hw0 hδ))
  have hsurj : Function.Surjective A := by
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, ← denseRange_iff_closure_range]
    exact hdense
  let e : H ≃ₗ[ℂ] H := LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩
  let eCLM : H ≃L[ℂ] H :=
    { e with
      continuous_toFun := A.continuous
      continuous_invFun := by
        refine AddMonoidHomClass.continuous_of_bound e.symm.toLinearMap δ⁻¹ fun y ↦ ?_
        have h1 : δ * ‖e.symm y‖ ≤ ‖A (e.symm y)‖ := hlow _
        have hAy : A (e.symm y) = y := e.apply_symm_apply y
        rw [hAy] at h1
        calc ‖e.symm y‖
            = δ⁻¹ * (δ * ‖e.symm y‖) := by field_simp [hδ.ne']
          _ ≤ δ⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le) }
  exact ⟨eCLM.toUnit, rfl⟩

private noncomputable def unitaryArgBorel (U : H →L[ℂ] H) :
    TauCeti.BoundedBorelFunction (spectrum ℂ U) :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun z : spectrum ℂ U ↦ (Complex.arg (z : ℂ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (Complex.measurable_arg.comp measurable_subtype_coe))
    ⟨Real.pi, Real.pi_nonneg, fun z ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_arg_le_pi _⟩

private lemma isSelfAdjoint_borelCalculus_unitaryArg {U : H →L[ℂ] H}
    [IsStarNormal U] :
    IsSelfAdjoint (U.borelCalculus (unitaryArgBorel U)) := by
  rw [IsSelfAdjoint, ← map_star]
  congr 1
  ext z
  simp [unitaryArgBorel]

private lemma exp_I_smul_borelCalculus_unitaryArg {U : H →L[ℂ] H}
    [IsStarNormal U] (hU : U ∈ unitary (H →L[ℂ] H)) :
    NormedSpace.exp (Complex.I • U.borelCalculus (unitaryArgBorel U)) = U := by
  let _ : NormedAlgebra ℚ (TauCeti.BoundedBorelFunction (spectrum ℂ U)) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) :=
    NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  let calcU := U.borelCalculus
  have hcont : Continuous calcU :=
    AddMonoidHomClass.continuous_of_bound calcU.toAddMonoidHom 1 fun f ↦ by
      rw [one_mul]
      exact U.norm_borelCalculus_le (norm_nonneg f) fun z ↦
        TauCeti.BoundedBorelFunction.norm_coe_le_norm f z
  have hexp_op : NormedSpace.exp (Complex.I • calcU (unitaryArgBorel U)) =
      calcU (NormedSpace.exp (Complex.I • unitaryArgBorel U)) := by
    rw [← map_smul calcU,
      NormedSpace.map_exp calcU hcont (Complex.I • unitaryArgBorel U)]
  have hfn_eq : NormedSpace.exp (Complex.I • unitaryArgBorel U) =
      TauCeti.BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ U)) := by
    ext z
    let evZ : TauCeti.BoundedBorelFunction (spectrum ℂ U) →+* ℂ :=
      { toFun := fun f ↦ f z
        map_one' := TauCeti.BoundedBorelFunction.one_apply z
        map_mul' := fun f g ↦ TauCeti.BoundedBorelFunction.mul_apply f g z
        map_zero' := TauCeti.BoundedBorelFunction.zero_apply z
        map_add' := fun f g ↦ TauCeti.BoundedBorelFunction.add_apply f g z }
    have hev_cont : Continuous evZ :=
      AddMonoidHomClass.continuous_of_bound evZ.toAddMonoidHom 1 fun f ↦ by
        rw [one_mul]
        exact TauCeti.BoundedBorelFunction.norm_coe_le_norm f z
    have hev_c := NormedSpace.map_exp evZ hev_cont (Complex.I • unitaryArgBorel U)
    have hev_apply : ∀ f, evZ f = f z := fun _ ↦ rfl
    rw [hev_apply, hev_apply, TauCeti.BoundedBorelFunction.smul_apply, unitaryArgBorel,
      TauCeti.BoundedBorelFunction.ofFunction_apply] at hev_c
    rw [TauCeti.BoundedBorelFunction.ofContinuousMap_apply]
    change (NormedSpace.exp (Complex.I • unitaryArgBorel U)) z = (z : ℂ)
    rw [unitaryArgBorel, hev_c, ← Complex.exp_eq_exp_ℂ, mul_comm]
    have hz_circle : (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
      Unitary.spectrum_subset_circle (⟨U, hU⟩ : unitary (H →L[ℂ] H)) z.2
    have hznorm : ‖(z : ℂ)‖ = 1 := by simpa using hz_circle
    have harg : (‖(z : ℂ)‖ : ℂ) * Complex.exp ((Complex.arg (z : ℂ) : ℂ) * Complex.I) =
        (z : ℂ) := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [hznorm, Complex.ofReal_one, one_mul] at harg
    exact harg
  change NormedSpace.exp (Complex.I • calcU (unitaryArgBorel U)) = U
  rw [hexp_op, hfn_eq, U.borelCalculus_restrict_id]

/-- The group `GL(H)` of invertible bounded linear operators on a complex Hilbert space `H` is
path-connected in the operator norm topology. -/
theorem isPathConnected_units_clm :
    IsPathConnected {X : H →L[ℂ] H | IsUnit X} := by
  refine ⟨1, isUnit_one, fun {X} hX ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hX
  have hinj : Function.Injective (u : H →L[ℂ] H) := by
    intro x y hxy
    have h1 : ((u⁻¹ * u : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x =
        ((u⁻¹ * u : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) y :=
      DFunLike.congr_arg (↑u⁻¹ : H →L[ℂ] H) hxy
    simpa using h1
  have hsurj : Function.Surjective (u : H →L[ℂ] H) := fun y ↦
    ⟨(↑u⁻¹ : H →L[ℂ] H) y, by
      change ((u : (H →L[ℂ] H)ˣ) * u⁻¹ : H →L[ℂ] H) y = y
      simp⟩
  let U : H →L[ℂ] H := (u : H →L[ℂ] H).polarFactor
  let M : H →L[ℂ] H := (u : H →L[ℂ] H).modulus
  have hU : U ∈ unitary (H →L[ℂ] H) :=
    polarFactor_mem_unitary_of_injective_denseRange hinj hsurj.denseRange
  have hdecomp : (u : H →L[ℂ] H) = U ∘L M := by
    ext x
    exact ((u : H →L[ℂ] H).polarFactor_modulus_apply x).symm
  have hMunit : IsUnit M := by
    let uStar : (H →L[ℂ] H)ˣ :=
      ⟨U†, U, by
        have h1 : (star U * U : H →L[ℂ] H) = 1 := (Unitary.mem_iff.mp hU).1
        simpa [ContinuousLinearMap.star_eq_adjoint] using h1,
       by
        have h2 : (U * star U : H →L[ℂ] H) = 1 := (Unitary.mem_iff.mp hU).2
        simpa [ContinuousLinearMap.star_eq_adjoint] using h2⟩
    refine ⟨uStar * u, ?_⟩
    ext x
    change (U†) ((u : H →L[ℂ] H) x) = M x
    rw [hdecomp, ContinuousLinearMap.comp_apply, unitary_adjoint_apply_apply hU]
  have : IsStarNormal U := ⟨by
    rw [Unitary.mem_iff] at hU
    rw [ContinuousLinearMap.star_eq_adjoint] at hU ⊢
    exact hU.1.trans hU.2.symm⟩
  let A : selfAdjoint (H →L[ℂ] H) :=
    ⟨U.borelCalculus (unitaryArgBorel U), isSelfAdjoint_borelCalculus_unitaryArg⟩
  let γ₁ : Path (1 : unitary (H →L[ℂ] H)) (selfAdjoint.expUnitary A) :=
    selfAdjoint.expUnitaryPathToOne A
  let γ₂ : unitInterval → H →L[ℂ] H :=
    fun t ↦ (1 - (t : ℝ)) • (1 : H →L[ℂ] H) + (t : ℝ) • M
  have hγ₂_cont : Continuous γ₂ := by fun_prop
  have hγ₂_unit : ∀ t : unitInterval, IsUnit (γ₂ t) := by
    intro t
    by_cases ht1 : (t : ℝ) = 1
    · have heq : γ₂ t = M := by simp [γ₂, ht1]
      rw [heq]
      exact hMunit
    · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
      have hδ : 0 < 1 - (t : ℝ) := sub_pos.mpr htlt
      have hMsa : IsSelfAdjoint M := (u : H →L[ℂ] H).isSelfAdjoint_modulus
      have hMpos : (u : H →L[ℂ] H).modulus.IsPositive :=
        (u : H →L[ℂ] H).isPositive_modulus
      have hγsa : IsSelfAdjoint (γ₂ t) := by
        rw [IsSelfAdjoint, star_add, star_smul, star_smul, star_one, hMsa.star_eq]
        simp [γ₂]
      refine isUnit_of_isSelfAdjoint_of_forall_le_norm hγsa hδ fun x ↦ ?_
      have hre_M : 0 ≤ (⟪M x, x⟫_ℂ).re := (Complex.nonneg_iff.mp (hMpos.inner_nonneg_left x)).1
      have hsmul_re : ∀ (r : ℝ) (v : H), (⟪r • v, x⟫_ℂ).re = r * (⟪v, x⟫_ℂ).re := by
        intro r v
        have hrc : r • v = (r : ℂ) • v := (IsScalarTower.algebraMap_smul ℂ r v).symm
        rw [hrc, inner_smul_left, Complex.conj_ofReal, Complex.mul_re]
        simp
      have hlin : (⟪γ₂ t x, x⟫_ℂ).re =
          (1 - (t : ℝ)) * ‖x‖ ^ 2 + (t : ℝ) * (⟪M x, x⟫_ℂ).re := by
        have h1 : γ₂ t x = (1 - (t : ℝ)) • x + (t : ℝ) • M x := by
          simp [γ₂]
        rw [h1, inner_add_left, Complex.add_re, hsmul_re, hsmul_re]
        have hself_re : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
          have hs : ⟪x, x⟫_ℂ = (‖x‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K x
          rw [hs, ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hself_re]
      have hcs : (⟪γ₂ t x, x⟫_ℂ).re ≤ ‖γ₂ t x‖ * ‖x‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hlow_sq : (1 - (t : ℝ)) * ‖x‖ ^ 2 ≤ ‖γ₂ t x‖ * ‖x‖ := by
        nlinarith [t.2.1]
      nlinarith [norm_nonneg x, norm_nonneg (γ₂ t x)]
  refine ⟨{ toFun := fun t ↦ (γ₁ t : H →L[ℂ] H) ∘L γ₂ t
            continuous_toFun := by fun_prop
            source' := by simp [γ₁, γ₂, ContinuousLinearMap.one_def]
            target' := by
              have hUeq : (selfAdjoint.expUnitary A : H →L[ℂ] H) = U :=
                exp_I_smul_borelCalculus_unitaryArg hU
              simp only [Path.target, γ₁, γ₂, Set.Icc.coe_one, sub_self, zero_smul, one_smul,
                zero_add]
              rw [hUeq, hdecomp] }, fun t ↦ ?_⟩
  change IsUnit ((γ₁ t : H →L[ℂ] H) * γ₂ t)
  exact (Unitary.isUnit_coe (U := γ₁ t)).mul (hγ₂_unit t)

/-- For every operator `T : H →L[ℂ] H`, its `GL(H)`-orbit `glOrbit T` is path-connected in the
operator norm topology. -/
theorem isPathConnected_glOrbit (T : H →L[ℂ] H) :
    IsPathConnected (glOrbit T) := by
  have heq : glOrbit T =
      (fun X : H →L[ℂ] H ↦ X ∘L T) '' {X : H →L[ℂ] H | IsUnit X} := by
    ext S
    simp only [mem_glOrbit_iff, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨X, hX, hS⟩ ↦ ⟨X, hX, hS.symm⟩, fun ⟨X, hX, hS⟩ ↦ ⟨X, hX, hS.symm⟩⟩
  rw [heq]
  have hcont : Continuous (fun X : H →L[ℂ] H ↦ X ∘L T) :=
    ((ContinuousLinearMap.compL ℂ H H H).flip T).continuous
  exact isPathConnected_units_clm.image hcont

end InvariantSubspaceAndPathConnected

section ShiftExamples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- General `Nat.nth` evaluation lemma for any strictly monotone enumeration `f : ℕ → ℕ` of a
subset `A : Set ℕ`. -/
theorem nth_eq_of_strictMono {A : Set ℕ} {f : ℕ → ℕ} (hf : StrictMono f)
    (hrange : Set.range f = A) (k : ℕ) :
    Nat.nth (· ∈ A) k = f k := by
  have hA : A.Infinite := hrange ▸ Set.infinite_range_of_injective hf.injective
  induction k with
  | zero =>
    have h0mem : f 0 ∈ A := hrange ▸ ⟨0, rfl⟩
    have hle : Nat.nth (· ∈ A) 0 ≤ f 0 := by
      rw [Nat.nth_zero]
      exact Nat.sInf_le h0mem
    have hmem0 : Nat.nth (· ∈ A) 0 ∈ Set.range f := hrange ▸ Nat.nth_mem_of_infinite hA 0
    obtain ⟨j, hj⟩ := hmem0
    have hge : f 0 ≤ f j := hf.monotone (Nat.zero_le j)
    omega
  | succ k ih =>
    have hlt : f k < Nat.nth (· ∈ A) (k + 1) :=
      ih ▸ Nat.nth_strictMono hA (Nat.lt_succ_self k)
    have hmem : Nat.nth (· ∈ A) (k + 1) ∈ Set.range f :=
      hrange ▸ Nat.nth_mem_of_infinite hA (k + 1)
    obtain ⟨j, hj⟩ := hmem
    have hkj : k < j := hf.lt_iff_lt.mp (hj ▸ hlt)
    have hle1 : f (k + 1) ≤ f j := hf.monotone (Nat.succ_le_of_lt hkj)
    have hk1mem : f (k + 1) ∈ A := hrange ▸ ⟨k + 1, rfl⟩
    have hle2 : Nat.nth (· ∈ A) (k + 1) ≤ f (k + 1) := by
      classical
      rw [← Nat.nth_count (p := (· ∈ A)) hk1mem]
      refine (Nat.nth_strictMono hA).monotone ?_
      rw [Nat.count_eq_card_filter_range]
      have hsub : (Finset.range (k + 1)).image f ⊆
          (Finset.range (f (k + 1))).filter (· ∈ A) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_range] at hi
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hf hi, hrange ▸ ⟨i, rfl⟩⟩
      calc k + 1 = ((Finset.range (k + 1)).image f).card := by
            rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range]
        _ ≤ ((Finset.range (f (k + 1))).filter (· ∈ A)).card := Finset.card_le_card hsub
    exact le_antisymm hle2 (hj ▸ hle1)

private lemma nth_ge_one (k : ℕ) : Nat.nth (· ∈ ({n : ℕ | 1 ≤ n} : Set ℕ)) k = k + 1 := by
  refine nth_eq_of_strictMono (f := fun n ↦ n + 1)
    (fun a b hab ↦ by dsimp only at hab ⊢; omega) ?_ k
  ext n
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨m, hm⟩ ↦ by omega, fun hn ↦ ⟨n - 1, by omega⟩⟩

private lemma nth_univ (k : ℕ) : Nat.nth (· ∈ (Set.univ : Set ℕ)) k = k := by
  refine nth_eq_of_strictMono (f := id) strictMono_id ?_ k
  ext n
  simp

/-- With `A = {n : ℕ | 1 ≤ n}` and `B = Set.univ`, the spread operator `spreadCLM e A B` is the
backward unilateral shift sending `e 0 ↦ 0` and `e (n + 1) ↦ e n`. -/
theorem backwardShift_eq_spreadCLM (e : HilbertBasis ℕ ℂ H) :
    spreadCLM e {n : ℕ | 1 ≤ n} Set.univ (e 0) = 0 ∧
      ∀ n : ℕ, spreadCLM e {n : ℕ | 1 ≤ n} Set.univ (e (n + 1)) = e n := by
  have hA : ({n : ℕ | 1 ≤ n} : Set ℕ).Infinite :=
    Set.infinite_of_forall_exists_gt fun n ↦ ⟨n + 1, by simp, Nat.lt_succ_self n⟩
  have hB : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  refine ⟨spreadCLM_apply_notMem e hA hB (by simp), fun n ↦ ?_⟩
  rw [← nth_ge_one n, spreadCLM_apply_nth e hA hB n, nth_univ]

/-- The permutation of `ℕ` realizing the bilateral shift (`0 ↦ 2`, `1 ↦ 0`, `2k + 1 ↦ 2k - 1`
for `k ≥ 1`, `2k ↦ 2k + 2`). -/
def bilateralShiftPerm : ℕ ≃ ℕ where
  toFun n := if Even n then n + 2 else if n = 1 then 0 else n - 2
  invFun n := if n = 0 then 1 else if Even n then n - 2 else n + 2
  left_inv n := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hev : Even (k + k) := ⟨k, rfl⟩
      have hev2 : Even (k + k + 2) := ⟨k + 1, by omega⟩
      have hne0 : k + k + 2 ≠ 0 := by omega
      simp only [hev, ↓reduceIte, hev2, hne0]
      omega
    · have hodd : ¬ Even (2 * k + 1) := by
        rintro ⟨m, hm⟩
        omega
      simp only [hodd, ↓reduceIte]
      by_cases hk : k = 0
      · subst hk; simp
      · have hne1 : 2 * k + 1 ≠ 1 := by omega
        have hne0 : 2 * k + 1 - 2 ≠ 0 := by omega
        have hodd2 : ¬ Even (2 * k + 1 - 2) := by
          rintro ⟨m, hm⟩
          omega
        simp only [hne1, hne0, hodd2, ↓reduceIte]
        omega
  right_inv n := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [hn0, ↓reduceIte]
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hev : Even (k + k) := ⟨k, rfl⟩
        have hev2 : Even (k + k - 2) := ⟨k - 1, by omega⟩
        simp only [hev, ↓reduceIte, hev2]
        omega
      · have hodd : ¬ Even (2 * k + 1) := by
          rintro ⟨m, hm⟩
          omega
        have hodd2 : ¬ Even (2 * k + 1 + 2) := by
          rintro ⟨m, hm⟩
          omega
        have hne1 : 2 * k + 1 + 2 ≠ 1 := by omega
        simp only [hodd, hodd2, hne1, ↓reduceIte]
        omega

@[simp]
theorem bilateralShiftPerm_apply (n : ℕ) :
    bilateralShiftPerm n = if Even n then n + 2 else if n = 1 then 0 else n - 2 := by
  rw [bilateralShiftPerm]
  rfl

@[simp]
theorem bilateralShiftPerm_symm_apply (n : ℕ) :
    bilateralShiftPerm.symm n = if n = 0 then 1 else if Even n then n - 2 else n + 2 := by
  rw [bilateralShiftPerm]
  rfl

private lemma infinite_even : ({n : ℕ | Even n} : Set ℕ).Infinite :=
  Set.infinite_of_forall_exists_gt fun n ↦ ⟨2 * (n + 1), ⟨n + 1, by omega⟩, by omega⟩

private lemma infinite_even_ge_two : ({n : ℕ | Even n ∧ 2 ≤ n} : Set ℕ).Infinite :=
  Set.infinite_of_forall_exists_gt fun n ↦ ⟨2 * (n + 1), ⟨⟨n + 1, by omega⟩, by omega⟩, by omega⟩

private lemma infinite_odd : ({n : ℕ | Odd n} : Set ℕ).Infinite :=
  Set.infinite_of_forall_exists_gt fun n ↦ ⟨2 * n + 1, ⟨n, rfl⟩, by omega⟩

private lemma infinite_zero_union_odd : (({0} ∪ {n : ℕ | Odd n}) : Set ℕ).Infinite :=
  infinite_odd.mono Set.subset_union_right

private lemma nth_even (k : ℕ) : Nat.nth (· ∈ ({n : ℕ | Even n} : Set ℕ)) k = 2 * k := by
  refine nth_eq_of_strictMono (f := fun m ↦ 2 * m)
    (fun a b hab ↦ by dsimp only at hab ⊢; omega) ?_ k
  ext n
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩⟩

private lemma nth_even_ge_two (k : ℕ) :
    Nat.nth (· ∈ ({n : ℕ | Even n ∧ 2 ≤ n} : Set ℕ)) k = 2 * k + 2 := by
  refine nth_eq_of_strictMono (f := fun m ↦ 2 * m + 2)
    (fun a b hab ↦ by dsimp only at hab ⊢; omega) ?_ k
  ext n
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨⟨m + 1, by omega⟩, by omega⟩, ?_⟩
  rintro ⟨⟨m, hm⟩, hge⟩
  exact ⟨m - 1, by omega⟩

private lemma nth_odd (k : ℕ) : Nat.nth (· ∈ ({n : ℕ | Odd n} : Set ℕ)) k = 2 * k + 1 := by
  refine nth_eq_of_strictMono (f := fun m ↦ 2 * m + 1)
    (fun a b hab ↦ by dsimp only at hab ⊢; omega) ?_ k
  ext n
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩⟩

private lemma nth_zero_union_odd (k : ℕ) :
    Nat.nth (· ∈ (({0} ∪ {n : ℕ | Odd n}) : Set ℕ)) k = if k = 0 then 0 else 2 * k - 1 := by
  refine nth_eq_of_strictMono (f := fun m ↦ if m = 0 then 0 else 2 * m - 1)
    (fun a b hab ↦ by dsimp only at hab ⊢; split_ifs <;> omega) ?_ k
  ext n
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, rfl⟩
    by_cases hm : m = 0
    · left; simp [hm]
    · right; rw [ite_eq_right hm]; refine ⟨m - 1, by omega⟩
  · rintro (rfl | ⟨m, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨m + 1, by simp; omega⟩

/-- Two-sided `ℤ`-indexing of `ℕ` along the bilateral shift orbit
`... → 5 → 3 → 1 → 0 → 2 → 4 → 6 → ...`. -/
def bilateralChain : ℤ ≃ ℕ where
  toFun
    | Int.ofNat m => 2 * m
    | Int.negSucc m => 2 * m + 1
  invFun n := if Even n then Int.ofNat (n / 2) else Int.negSucc (n / 2)
  left_inv z := by
    cases z with
    | ofNat m =>
      have hev : Even (2 * m) := ⟨m, by omega⟩
      simp only [hev, ↓reduceIte]
      congr 1
      omega
    | negSucc m =>
      have hodd : ¬ Even (2 * m + 1) := by
        rintro ⟨k, hk⟩
        omega
      simp only [hodd, ↓reduceIte]
      congr 1
      omega
  right_inv n := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hev : Even (k + k) := ⟨k, rfl⟩
      simp only [hev, ↓reduceIte]
      omega
    · have hodd : ¬ Even (2 * k + 1) := by
        rintro ⟨m, hm⟩
        omega
      simp only [hodd, ↓reduceIte]
      omega

/-- The bilateral shift permutation advances `bilateralChain z` to `bilateralChain (z + 1)`. -/
theorem bilateralShiftPerm_bilateralChain (z : ℤ) :
    bilateralShiftPerm (bilateralChain z) = bilateralChain (z + 1) := by
  cases z with
  | ofNat m =>
    have hev : Even (2 * m) := ⟨m, by omega⟩
    have heq : (Int.ofNat m : ℤ) + 1 = Int.ofNat (m + 1) := rfl
    rw [heq]
    change bilateralShiftPerm (2 * m) = 2 * (m + 1)
    rw [bilateralShiftPerm_apply, ite_eq_left hev]
    omega
  | negSucc m =>
    cases m with
    | zero =>
      have heq : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
      rw [heq]
      change bilateralShiftPerm 1 = 0
      rw [bilateralShiftPerm_apply]
      simp
    | succ m =>
      have hodd : ¬ Even (2 * (m + 1) + 1) := by rintro ⟨k, hk⟩; omega
      have hne1 : 2 * (m + 1) + 1 ≠ 1 := by omega
      have heq : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
      rw [heq]
      change bilateralShiftPerm (2 * (m + 1) + 1) = 2 * m + 1
      rw [bilateralShiftPerm_apply, ite_eq_right hodd, ite_eq_right hne1]
      omega

section CompleteShiftExamples

variable [CompleteSpace H]

/-- Any permutation unitary operator `permOp e σ` whose bijection `σ` is conjugate to translation
`z ↦ z + 1` on `ℤ` via `f : ℤ ≃ ℕ` has empty point spectrum. -/
theorem pointSpectrum_permOp_eq_empty_of_chain {σ : ℕ ≃ ℕ} (f : ℤ ≃ ℕ)
    (hf : ∀ z : ℤ, σ (f z) = f (z + 1)) (e : HilbertBasis ℕ ℂ H) :
    (permOp e σ).pointSpectrum ℂ = ∅ := by
  ext μ
  simp only [mem_pointSpectrum_iff_exists_ne_zero, mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro x hx0 hμx
  have hU : permOp e σ ∈ unitary (H →L[ℂ] H) := permOp_mem_unitary e σ
  have hnorm_eq : ‖μ‖ * ‖x‖ = ‖x‖ := by
    calc ‖μ‖ * ‖x‖
        = ‖μ • x‖ := (norm_smul μ x).symm
      _ = ‖permOp e σ x‖ := by rw [hμx]
      _ = ‖x‖ := norm_unitary_apply hU x
  have hμ_norm : ‖μ‖ = 1 :=
    mul_right_cancel₀ (norm_ne_zero_iff.mpr hx0) (hnorm_eq.trans (one_mul ‖x‖).symm)
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ_norm
  have hrepr_step : ∀ z : ℤ, μ * e.repr x (f (z + 1)) = e.repr x (f z) := by
    intro z
    have h1 : e.repr (permOp e σ x) (f (z + 1)) = μ * e.repr x (f (z + 1)) := by
      rw [hμx, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have hadj_in :
        ⟪e (f (z + 1)), permOp e σ x⟫_ℂ =
          ⟪ContinuousLinearMap.adjoint (permOp e σ) (e (f (z + 1))), x⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left (permOp e σ) x (e (f (z + 1)))).symm
    have h2 : e.repr (permOp e σ x) (f (z + 1)) = e.repr x (f z) := by
      calc e.repr (permOp e σ x) (f (z + 1))
          = ⟪e (f (z + 1)), permOp e σ x⟫_ℂ := HilbertBasis.repr_apply_apply e _ _
        _ = ⟪ContinuousLinearMap.adjoint (permOp e σ) (e (f (z + 1))), x⟫_ℂ := hadj_in
        _ = ⟪e (σ.symm (f (z + 1))), x⟫_ℂ := by rw [permOp_adjoint_apply_basis]
        _ = ⟪e (f z), x⟫_ℂ := by rw [← hf z, σ.symm_apply_apply]
        _ = e.repr x (f z) := (HilbertBasis.repr_apply_apply e x (f z)).symm
    exact h1.symm.trans h2
  have hnorm_step : ∀ z : ℤ, ‖e.repr x (f (z + 1))‖ = ‖e.repr x (f z)‖ := by
    intro z
    rw [← hrepr_step z, norm_mul, hμ_norm, one_mul]
  have hnorm_nat : ∀ k : ℕ, ‖e.repr x (f (k : ℤ))‖ = ‖e.repr x (f 0)‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, hnorm_step, ih]
  have hf0 : e.repr x (f 0) = 0 := by
    by_contra hne0
    have hpos : 0 < ‖e.repr x (f 0)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne0)
    have hsumm : Summable (fun n : ℕ ↦ ‖e.repr x n‖ ^ 2) := by
      have hp := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (e.repr x)
      simpa [Real.rpow_two] using hp.summable
    obtain ⟨M, hM⟩ :=
      exists_nat_gt ((∑' n : ℕ, ‖e.repr x n‖ ^ 2) / ‖e.repr x (f 0)‖ ^ 2)
    let F : Finset ℕ := (Finset.range M).image (fun k : ℕ ↦ f (k : ℤ))
    have hinjF : Set.InjOn (fun k : ℕ ↦ f (k : ℤ)) (Finset.range M) := fun a _ b _ hab ↦
      Nat.cast_injective (f.injective hab)
    have hsum_F : ∑ n ∈ F, ‖e.repr x n‖ ^ 2 = (M : ℝ) * ‖e.repr x (f 0)‖ ^ 2 := by
      rw [Finset.sum_image hinjF]
      simp [hnorm_nat]
    have hle_tsum : ∑ n ∈ F, ‖e.repr x n‖ ^ 2 ≤ ∑' n : ℕ, ‖e.repr x n‖ ^ 2 :=
      hsumm.sum_le_tsum F fun _ _ ↦ sq_nonneg _
    rw [hsum_F] at hle_tsum
    have hlt := (div_lt_iff₀ hpos).mp hM
    linarith
  have hall_z : ∀ z : ℤ, e.repr x (f z) = 0 := by
    intro z
    cases z with
    | ofNat k =>
      induction k with
      | zero => exact hf0
      | succ k ih =>
        have hcast : (Int.ofNat (k + 1) : ℤ) = Int.ofNat k + 1 := rfl
        have hmul : μ * e.repr x (f (Int.ofNat (k + 1))) = 0 := by
          rw [hcast, hrepr_step, ih]
        exact (mul_eq_zero.mp hmul).resolve_left hμ_ne
    | negSucc k =>
      induction k with
      | zero =>
        have h1 : Int.negSucc 0 + 1 = (0 : ℤ) := rfl
        have hmul : μ * e.repr x (f 0) = 0 := by rw [hf0, mul_zero]
        have hstep := hrepr_step (Int.negSucc 0)
        rw [h1] at hstep
        exact hstep.symm.trans hmul
      | succ k ih =>
        have h1 : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
        have hmul : μ * e.repr x (f (Int.negSucc k)) = 0 := by rw [ih, mul_zero]
        have hstep := hrepr_step (Int.negSucc (k + 1))
        rw [h1] at hstep
        exact hstep.symm.trans hmul
  apply hx0
  apply e.repr.injective
  ext n
  simpa [f.apply_symm_apply] using hall_z (f.symm n)

/-- The bilateral shift operator on `H` relative to an `ℕ`-indexed Hilbert basis `e`. -/
noncomputable def bilateralShiftOp (e : HilbertBasis ℕ ℂ H) : H →L[ℂ] H :=
  permOp e bilateralShiftPerm

lemma bilateralShiftOp_def (e : HilbertBasis ℕ ℂ H) :
    bilateralShiftOp e = permOp e bilateralShiftPerm := by rw [bilateralShiftOp]

@[simp]
theorem bilateralShiftOp_apply_basis (e : HilbertBasis ℕ ℂ H) (n : ℕ) :
    bilateralShiftOp e (e n) = e (bilateralShiftPerm n) := by
  rw [bilateralShiftOp, permOp_apply_basis]

/-- The bilateral shift operator decomposes as the sum of two Gowers--Maurey spreads: one on
even indices and one on odd indices. -/
theorem bilateralShiftOp_eq_add_spreadCLM (e : HilbertBasis ℕ ℂ H) :
    bilateralShiftOp e =
      spreadCLM e {n : ℕ | Even n} {n : ℕ | Even n ∧ 2 ≤ n} +
        spreadCLM e {n : ℕ | Odd n} ({0} ∪ {n : ℕ | Odd n}) := by
  refine clm_ext_hilbertBasis e fun n ↦ ?_
  rw [add_apply, bilateralShiftOp, permOp_apply_basis]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    have hnot_odd : k + k ∉ ({m : ℕ | Odd m} : Set ℕ) := by
      rintro ⟨m, hm⟩
      omega
    rw [spreadCLM_apply_notMem e infinite_odd infinite_zero_union_odd hnot_odd, add_zero]
    have hnth : Nat.nth (· ∈ ({m : ℕ | Even m} : Set ℕ)) k = k + k := by
      rw [nth_even, h2k]
    rw [← hnth, spreadCLM_apply_nth e infinite_even infinite_even_ge_two k, nth_even_ge_two, hnth]
    have hev : Even (k + k) := ⟨k, rfl⟩
    rw [bilateralShiftPerm_apply, ite_eq_left hev]
    congr 1
    omega
  · have hnot_even : 2 * k + 1 ∉ ({m : ℕ | Even m} : Set ℕ) := by
      rintro ⟨m, hm⟩
      omega
    have hnot_even' : ¬ Even (2 * k + 1) := by
      rintro ⟨m, hm⟩
      omega
    rw [spreadCLM_apply_notMem e infinite_even infinite_even_ge_two hnot_even, zero_add]
    rw [← nth_odd k, spreadCLM_apply_nth e infinite_odd infinite_zero_union_odd k,
      nth_zero_union_odd, nth_odd]
    rw [bilateralShiftPerm_apply, ite_eq_right hnot_even']
    by_cases hk : k = 0
    · subst hk; simp
    · have hne1 : 2 * k + 1 ≠ 1 := by omega
      rw [ite_eq_right hne1, ite_eq_right hk]
      congr 1

/-- The bilateral shift operator is a finite unitary spread. -/
theorem isFiniteUnitarySpread_bilateralShiftOp (e : HilbertBasis ℕ ℂ H) :
    IsFiniteUnitarySpread (bilateralShiftOp e) := by
  rw [isFiniteUnitarySpread_iff]
  refine ⟨permOp_mem_unitary e bilateralShiftPerm, e, 2, fun _ ↦ 1,
    ![{n : ℕ | Even n}, {n : ℕ | Odd n}],
    ![{n : ℕ | Even n ∧ 2 ≤ n}, {0} ∪ {n : ℕ | Odd n}], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨infinite_even, infinite_even_ge_two⟩
    · exact ⟨infinite_odd, infinite_zero_union_odd⟩
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    exact bilateralShiftOp_eq_add_spreadCLM e

/-- The bilateral shift operator has empty point spectrum. -/
theorem pointSpectrum_bilateralShiftOp_eq_empty (e : HilbertBasis ℕ ℂ H) :
    (bilateralShiftOp e).pointSpectrum ℂ = ∅ :=
  pointSpectrum_permOp_eq_empty_of_chain bilateralChain bilateralShiftPerm_bilateralChain e

/-- The adjoint of the bilateral shift operator has empty point spectrum. -/
theorem pointSpectrum_bilateralShiftOp_adjoint_eq_empty (e : HilbertBasis ℕ ℂ H) :
    ((bilateralShiftOp e)†).pointSpectrum ℂ = ∅ := by
  rw [bilateralShiftOp, permOp_adjoint_eq_symm]
  let revChain : ℤ ≃ ℕ := (Equiv.neg ℤ).trans bilateralChain
  refine pointSpectrum_permOp_eq_empty_of_chain revChain (fun z ↦ ?_) e
  apply bilateralShiftPerm.injective
  rw [bilateralShiftPerm.apply_symm_apply]
  change bilateralChain (-z) = bilateralShiftPerm (bilateralChain (-(z + 1)))
  rw [bilateralShiftPerm_bilateralChain]
  congr 1
  omega

end CompleteShiftExamples

end ShiftExamples

end

end Papers.arxiv_1204_4232
