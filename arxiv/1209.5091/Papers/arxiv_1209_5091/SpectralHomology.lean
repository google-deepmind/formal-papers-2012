module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.SpectralGap

/-!
# Nonzero Laplacian Spectra, Homological Vanishing, and Fiedler Connectivity

Nonzero spectrum union and degree-shift identities for combinatorial up/down Laplacians,
homological and cohomological vanishing criteria for $\lambda_k$ and $\lambda^k$, equality
$\lambda^k = \lambda_{k+1}$ for nonzero spectral gaps, and reduced degree-$0$ Fiedler algebraic
connectivity for `arXiv:1209.5091` (*A Cheeger-type inequality on simplicial complexes* by John
Steenbergen, Caroline Klivans, and Sayan Mukherjee).

## Main declarations

- **Nonzero spectrum identities and homological/cohomological vanishing**
  (`Papers.arxiv_1209_5091`):
  `hasEigenvalue_laplacian_iff`, `hasEigenvalue_upLaplacian_iff_downLaplacian_succ`,
  `downSpectralGap_eq_zero_iff`, `downSpectralGap_top_eq_zero_iff`, `upSpectralGap_eq_zero_iff`,
  `range_inCoboundaryMap_pred_ne_top`, `upSpectralGap_pred_eq_zero_iff`,
  `upSpectralGap_eq_downSpectralGap_succ`.
- **Reduced degree-$0$ Fiedler algebraic connectivity** (`Papers.arxiv_1209_5091`):
  `reducedUpSpectralGapZero`, `reducedUpSpectralGapZero_eq_sInf_sum_eq_zero`,
  `reducedUpSpectralGapZero_nonneg`, `reducedUpSpectralGapZero_le_rayleigh`,
  `reducedUpSpectralGapZero_eq_zero_iff`, `reducedUpSpectralGapZero_eq_downSpectralGap_one`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 2.3 (lines 195–206): nonzero spectrum union $L_k = L_k^{\mathrm{up}} +
    L_k^{\mathrm{down}}$, nonzero spectrum equality between $L_k^{\mathrm{up}}$ and
    $L_{k+1}^{\mathrm{down}}$, $\lambda^k = \lambda_{k+1}$ whenever both are nonzero,
    $\lambda_k = 0 \iff H_k(K; \mathbb{R}) \neq 0$, $\lambda^k = 0 \iff H^k(K; \mathbb{R}) \neq 0$,
    and reduced degree-$0$ Fiedler algebraic connectivity $\widetilde{\lambda}^0$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

universe u

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. Nonzero spectra and homology/cohomology vanishing -/

section NonzeroSpectrumAndHomology

variable {ι : Type u} [LinearOrder ι]

/-- Nonzero spectrum decomposition: for every $\mu \neq 0$, $\mu$ is an eigenvalue of $L_k$ if and
only if $\mu$ is an eigenvalue of $L_k^{\mathrm{up}}$ or $L_k^{\mathrm{down}}$. -/
theorem hasEigenvalue_laplacian_iff (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) {μ : ℝ} (hμ : μ ≠ 0) :
    Module.End.HasEigenvalue (laplacian K k).toLinearMap μ ↔
      Module.End.HasEigenvalue (upLaplacian K k).toLinearMap μ ∨
        Module.End.HasEigenvalue (downLaplacian K k).toLinearMap μ := by
  constructor
  · intro hL
    obtain ⟨v, hv⟩ := hL.exists_hasEigenvector
    have hv_eq : upLaplacian K k v + downLaplacian K k v = μ • v := by
      simpa [laplacian_eq_upLaplacian_add_downLaplacian] using hv.apply_eq_smul
    have hsum_ne : upLaplacian K k v + downLaplacian K k v ≠ 0 :=
      hv_eq ▸ smul_ne_zero hμ hv.2
    by_cases hUv : upLaplacian K k v = 0
    · right
      have hDv_ne : downLaplacian K k v ≠ 0 := fun h0 ↦ hsum_ne (by rw [hUv, h0, add_zero])
      refine Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, hDv_ne⟩
      change downLaplacian K k (downLaplacian K k v) = μ • downLaplacian K k v
      have happ := congrArg (downLaplacian K k) hv_eq
      rw [map_add, map_smul, ← ContinuousLinearMap.comp_apply (downLaplacian K k) (upLaplacian K k),
        downLaplacian_comp_upLaplacian, zero_apply, zero_add] at happ
      exact happ
    · left
      refine Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, hUv⟩
      change upLaplacian K k (upLaplacian K k v) = μ • upLaplacian K k v
      have happ := congrArg (upLaplacian K k) hv_eq
      rw [map_add, map_smul, ← ContinuousLinearMap.comp_apply (upLaplacian K k) (downLaplacian K k),
        upLaplacian_comp_downLaplacian, zero_apply, add_zero] at happ
      exact happ
  · rintro (hU | hD)
    · obtain ⟨v, hv⟩ := hU.exists_hasEigenvector
      have hUv : upLaplacian K k v = μ • v := hv.apply_eq_smul
      have hDv : downLaplacian K k v = 0 := by
        have hv' : v = μ⁻¹ • upLaplacian K k v := by rw [hUv, inv_smul_smul₀ hμ]
        rw [hv', map_smul, ← ContinuousLinearMap.comp_apply, downLaplacian_comp_upLaplacian,
          zero_apply, smul_zero]
      refine Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv.2⟩
      change laplacian K k v = μ • v
      rw [laplacian_eq_upLaplacian_add_downLaplacian, add_apply, hUv, hDv, add_zero]
    · obtain ⟨v, hv⟩ := hD.exists_hasEigenvector
      have hDv : downLaplacian K k v = μ • v := hv.apply_eq_smul
      have hUv : upLaplacian K k v = 0 := by
        have hv' : v = μ⁻¹ • downLaplacian K k v := by rw [hDv, inv_smul_smul₀ hμ]
        rw [hv', map_smul, ← ContinuousLinearMap.comp_apply, upLaplacian_comp_downLaplacian,
          zero_apply, smul_zero]
      refine Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv.2⟩
      change laplacian K k v = μ • v
      rw [laplacian_eq_upLaplacian_add_downLaplacian, add_apply, hUv, hDv, zero_add]

/-- Nonzero spectrum shift: for every $\mu \neq 0$, $\mu$ is an eigenvalue of $L_k^{\mathrm{up}}$
if and only if $\mu$ is an eigenvalue of $L_{k + 1}^{\mathrm{down}}$. -/
theorem hasEigenvalue_upLaplacian_iff_downLaplacian_succ (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) {μ : ℝ} (hμ : μ ≠ 0) :
    Module.End.HasEigenvalue (upLaplacian K k).toLinearMap μ ↔
      Module.End.HasEigenvalue (downLaplacian K (k + 1)).toLinearMap μ := by
  constructor
  · intro hU
    obtain ⟨v, hv⟩ := hU.exists_hasEigenvector
    have hUv : upLaplacian K k v = μ • v := hv.apply_eq_smul
    have hδv_ne : hilbertCoboundary K k v ≠ 0 := fun h0 ↦ by
      have : μ • v = 0 := by rw [← hUv, upLaplacian_apply, h0, map_zero]
      exact smul_ne_zero hμ hv.2 this
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, hδv_ne⟩
    change downLaplacian K (k + 1) (hilbertCoboundary K k v) = μ • hilbertCoboundary K k v
    rw [downLaplacian_succ, ContinuousLinearMap.comp_apply, ← upLaplacian_apply, hUv, map_smul]
  · intro hD
    obtain ⟨w, hw⟩ := hD.exists_hasEigenvector
    have hDw : downLaplacian K (k + 1) w = μ • w := hw.apply_eq_smul
    let dk := K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k
    have hdkw_ne : dk w ≠ 0 := fun h0 ↦ by
      have : μ • w = 0 := by
        rw [← hDw, downLaplacian_succ, ContinuousLinearMap.comp_apply, h0, map_zero]
      exact smul_ne_zero hμ hw.2 this
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, hdkw_ne⟩
    change upLaplacian K k (dk w) = μ • dk w
    rw [upLaplacian_apply, ← ContinuousLinearMap.comp_apply (hilbertCoboundary K k) dk,
      ← downLaplacian_succ, hDw, map_smul]

/-- Homological vanishing criterion for $\lambda_k(K)$: whenever $\mathrm{im}\, \partial_{k + 1}
\neq C_k(K; \mathbb{R})$, $\lambda_k(K) = 0$ if and only if $H_k(K; \mathbb{R})$ is nontrivial. -/
theorem downSpectralGap_eq_zero_iff {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ}
    (hrange : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ k) ≠ ⊤) :
    downSpectralGap K k = 0 ↔ Nontrivial (K.SimplicialHomology ℝ k) := by
  have hS : LinearMap.range
      (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k).toLinearMap ≠ ⊤ :=
    (range_weightedBoundary_ne_top_iff K k).mpr hrange
  rw [downSpectralGap_def, ← rayleighQuotientSet_def,
    sInf_rayleighQuotientSet_eq_zero_iff (weightedOutBoundary_eq_zero_of_mem_range K k) hS,
    nontrivial_simplicialHomology_iff]
  constructor
  · rintro ⟨f, hbf, hf_not⟩
    refine ⟨hilbertToChainEquiv K k f, ?_, fun hmem ↦
      hf_not ((hilbertToChainEquiv_mem_range_boundary_iff K k f).mp hmem)⟩
    exact LinearMap.mem_ker.mp ((K.weightScaleEquiv_mem_ker_iff
      K.isPositiveSimplicialWeight_unitSimplicialWeight k f).mpr (LinearMap.mem_ker.mpr hbf))
  · rintro ⟨c, hbc, hc_not⟩
    refine ⟨(hilbertToChainEquiv K k).symm c, ?_, fun hmem ↦ hc_not ?_⟩
    · have hker : (hilbertToChainEquiv K k).symm c ∈ LinearMap.ker
          (K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k).toLinearMap :=
        (K.weightScaleEquiv_mem_ker_iff K.isPositiveSimplicialWeight_unitSimplicialWeight k _).mp
          (by simpa [hilbertToChainEquiv_def] using LinearMap.mem_ker.mpr hbc)
      exact LinearMap.mem_ker.mp hker
    · simpa using (hilbertToChainEquiv_mem_range_boundary_iff K k _).mpr hmem

private theorem range_boundary_top_ne_top_real' {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hK : IsSimplicialMComplex K m) :
    LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ m) ≠ ⊤ := by
  have _ : IsEmpty (K.RealizationCell (m + 1)) := hK.2.2
  obtain ⟨σ⟩ := hK.2.1
  intro htop
  have hmem : Finsupp.single σ (1 : ℝ) ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ m) :=
    htop ▸ Submodule.mem_top
  obtain ⟨u, hu⟩ := hmem
  have hu0 : u = 0 := Finsupp.ext fun c ↦ IsEmpty.elim ‹_› c
  rw [hu0, map_zero] at hu
  have h1 : (1 : ℝ) = 0 := by simpa using congrArg (fun z ↦ z σ) hu.symm
  exact one_ne_zero h1

/-- Top-dimensional homological vanishing criterion on any simplicial $m$-complex $K$:
$\lambda_m(K) = 0$ if and only if $H_m(K; \mathbb{R})$ is nontrivial. -/
theorem downSpectralGap_top_eq_zero_iff {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hK : IsSimplicialMComplex K m) :
    downSpectralGap K m = 0 ↔ Nontrivial (K.SimplicialHomology ℝ m) :=
  downSpectralGap_eq_zero_iff (range_boundary_top_ne_top_real' hK)

/-- Cohomological vanishing criterion for $\lambda^k(K)$: whenever
$\mathrm{im}\, \delta^{\mathrm{in}}_k \neq C^k(K; \mathbb{R})$, $\lambda^k(K) = 0$ if and only if
$H^k(K; \mathbb{R})$ is nontrivial. -/
theorem upSpectralGap_eq_zero_iff {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ}
    (hrange : LinearMap.range (inCoboundaryMap K ℝ k) ≠ ⊤) :
    upSpectralGap K k = 0 ↔ Nontrivial (SimplicialCohomology K ℝ k) := by
  have hS : LinearMap.range (hilbertInCoboundary K k).toLinearMap ≠ ⊤ :=
    (range_hilbertInCoboundary_ne_top_iff K k).mpr hrange
  rw [upSpectralGap_def, ← rayleighQuotientSet_def,
    sInf_rayleighQuotientSet_eq_zero_iff (hilbertCoboundary_eq_zero_of_mem_range K k) hS,
    nontrivial_simplicialCohomology_iff]
  constructor
  · rintro ⟨f, hdf, hf_not⟩
    refine ⟨hilbertToCochainEquiv K k f, ?_, fun hmem ↦
      hf_not ((hilbertToCochainEquiv_mem_range_inCoboundaryMap_iff K k f).mp hmem)⟩
    rw [← hilbertToCochainEquiv_hilbertCoboundary, hdf, map_zero]
  · rintro ⟨φ, hdφ, hφ_not⟩
    refine ⟨(hilbertToCochainEquiv K k).symm φ, ?_, fun hmem ↦ hφ_not ?_⟩
    · apply (hilbertToCochainEquiv K (k + 1)).injective
      rw [hilbertToCochainEquiv_hilbertCoboundary, LinearEquiv.apply_symm_apply, hdφ, map_zero]
    · simpa using (hilbertToCochainEquiv_mem_range_inCoboundaryMap_iff K k _).mpr hmem

/-- On any simplicial $m$-complex $K$ with $1 \le m$, the incoming $(m - 1)$-coboundary map is not
surjective onto $C^{m - 1}(K; \mathbb{R})$ because every $m$-cell supports a cochain with nonzero
coboundary. -/
theorem range_inCoboundaryMap_pred_ne_top {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m) :
    LinearMap.range (inCoboundaryMap K ℝ (m - 1)) ≠ ⊤ := by
  classical
  cases m with
  | zero => omega
  | succ k =>
    obtain ⟨τ⟩ := hK.2.1
    intro htop
    let φ : SimplicialCochain K ℝ k := fun s ↦ if s = τ.face 0 then 1 else 0
    have hmem : φ ∈ LinearMap.range (inCoboundaryMap K ℝ k) := htop ▸ Submodule.mem_top
    have hker : coboundaryMap K ℝ k φ = 0 :=
      LinearMap.mem_ker.mp (range_inCoboundaryMap_le_ker_coboundaryMap K ℝ k hmem)
    have hval : coboundaryMap K ℝ k φ τ = 1 := by
      rw [coboundaryMap_apply, Finset.sum_eq_single 0]
      · simp [φ]
      · intro j _ hj0
        have hne : τ.face j ≠ τ.face 0 := fun h ↦ hj0 (τ.face_injective h)
        simp [φ, hne]
      · simp
    have h0 : coboundaryMap K ℝ k φ τ = 0 := congrFun hker τ
    exact one_ne_zero (hval.symm.trans h0)

/-- Sub-top cohomological vanishing criterion on any simplicial $m$-complex $K$ with $1 \le m$:
$\lambda^{m - 1}(K) = 0$ if and only if $H^{m - 1}(K; \mathbb{R})$ is nontrivial. -/
theorem upSpectralGap_pred_eq_zero_iff {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m) :
    upSpectralGap K (m - 1) = 0 ↔ Nontrivial (SimplicialCohomology K ℝ (m - 1)) :=
  upSpectralGap_eq_zero_iff (range_inCoboundaryMap_pred_ne_top hm hK)

/-- Spectral gap shift identity: whenever $\lambda^k(K) \neq 0$ and $\lambda_{k + 1}(K) \neq 0$,
$\lambda^k(K) = \lambda_{k + 1}(K)$. -/
theorem upSpectralGap_eq_downSpectralGap_succ {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ}
    (hup : upSpectralGap K k ≠ 0) (hdown : downSpectralGap K (k + 1) ≠ 0) :
    upSpectralGap K k = downSpectralGap K (k + 1) := by
  apply le_antisymm
  · have hS_down : LinearMap.range
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight (k + 1)).toLinearMap ≠
        ⊤ :=
      ne_top_of_sInf_rayleighQuotientSet_ne_zero hdown
    obtain ⟨w, -, hw0, hDw, -⟩ := exists_eigenvector_downSpectralGap
      ((range_weightedBoundary_ne_top_iff K (k + 1)).mp hS_down)
    have heigD : Module.End.HasEigenvalue (downLaplacian K (k + 1)).toLinearMap
        (downSpectralGap K (k + 1)) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hDw, hw0⟩
    have heigU : Module.End.HasEigenvalue (upLaplacian K k).toLinearMap
        (downSpectralGap K (k + 1)) :=
      (hasEigenvalue_upLaplacian_iff_downLaplacian_succ K k hdown).mpr heigD
    obtain ⟨v, hv⟩ := heigU.exists_hasEigenvector
    have hv_eq : ContinuousLinearMap.adjoint (hilbertCoboundary K k) (hilbertCoboundary K k v) =
        downSpectralGap K (k + 1) • v := by
      rw [hilbertCoboundary_def, ContinuousLinearMap.adjoint_adjoint, ← hilbertCoboundary_def]
      exact hv.apply_eq_smul
    exact sInf_rayleighQuotientSet_le_of_eigenvector
      (hilbertCoboundary_eq_zero_of_mem_range K k) hdown hv.2 hv_eq
  · have hS_up : LinearMap.range (hilbertInCoboundary K k).toLinearMap ≠ ⊤ :=
      ne_top_of_sInf_rayleighQuotientSet_ne_zero hup
    obtain ⟨f, -, hf0, hUf, -⟩ := exists_eigenvector_upSpectralGap
      ((range_hilbertInCoboundary_ne_top_iff K k).mp hS_up)
    have heigU : Module.End.HasEigenvalue (upLaplacian K k).toLinearMap (upSpectralGap K k) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hUf, hf0⟩
    have heigD : Module.End.HasEigenvalue (downLaplacian K (k + 1)).toLinearMap
        (upSpectralGap K k) :=
      (hasEigenvalue_upLaplacian_iff_downLaplacian_succ K k hup).mp heigU
    obtain ⟨w, hw⟩ := heigD.exists_hasEigenvector
    exact sInf_rayleighQuotientSet_le_of_eigenvector
      (weightedOutBoundary_eq_zero_of_mem_range K (k + 1)) hup hw.2 hw.apply_eq_smul

end NonzeroSpectrumAndHomology

/-! ### 2. Reduced degree-zero Fiedler algebraic connectivity -/

section ReducedDegreeZeroSpectralGap

variable {ι : Type u}

@[simp, grind =]
theorem mem_orthogonal_span_hilbertConstantZero_iff (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {f : K.HilbertChain 0} :
    f ∈ (Submodule.span ℝ {hilbertConstantZero K})ᗮ ↔ ⟪hilbertConstantZero K, f⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

/-- On a finite vertex cell type, the inner product with `hilbertConstantZero K` equals the sum of
all vertex coordinates. -/
theorem inner_hilbertConstantZero_left (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] [Fintype (K.RealizationCell 0)] (f : K.HilbertChain 0) :
    ⟪hilbertConstantZero K, f⟫_ℝ = ∑ c : K.RealizationCell 0, f c := by
  rw [lp.inner_eq_tsum, tsum_fintype]
  simp

private theorem hilbertToCochainEquiv_mem_range_constantCochainMap_iff
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (f : K.HilbertChain 0) :
    hilbertToCochainEquiv K 0 f ∈ LinearMap.range (constantCochainMap K ℝ) ↔
      f ∈ Submodule.span ℝ {hilbertConstantZero K} := by
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    ext c
    have hc := congrFun hr c
    simpa using hc
  · rintro ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    ext c
    simp

variable [LinearOrder ι]

/-- Reduced degree-$0$ coboundary spectral gap (Fiedler algebraic connectivity)
$\widetilde{\lambda}^0(K)$ of a finite simplicial complex $K$, defined as the Rayleigh quotient
infimum of $\lVert \delta^0 f \rVert_2^2 / \lVert f \rVert_2^2$ over nonzero $0$-chains orthogonal
to the constant-one vector `hilbertConstantZero K`. -/
def reducedUpSpectralGapZero (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] : ℝ :=
  sInf ((fun f : K.HilbertChain 0 ↦ ‖hilbertCoboundary K 0 f‖ ^ 2 / ‖f‖ ^ 2) ''
    {f | f ∈ (Submodule.span ℝ {hilbertConstantZero K})ᗮ ∧ f ≠ 0})

/-- Definitional equation for `reducedUpSpectralGapZero`. -/
theorem reducedUpSpectralGapZero_def (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] :
    reducedUpSpectralGapZero K =
      sInf ((fun f : K.HilbertChain 0 ↦ ‖hilbertCoboundary K 0 f‖ ^ 2 / ‖f‖ ^ 2) ''
        {f | f ∈ (Submodule.span ℝ {hilbertConstantZero K})ᗮ ∧ f ≠ 0}) :=
  rfl

/-- Equivalence between `reducedUpSpectralGapZero K` and the Rayleigh infimum over nonzero
mean-zero $0$-chains $\sum_{c \in \mathcal{C}_0(K)} f(c) = 0$. -/
theorem reducedUpSpectralGapZero_eq_sInf_sum_eq_zero (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] [Fintype (K.RealizationCell 0)] :
    reducedUpSpectralGapZero K =
      sInf ((fun f : K.HilbertChain 0 ↦ ‖hilbertCoboundary K 0 f‖ ^ 2 / ‖f‖ ^ 2) ''
        {f | (∑ c : K.RealizationCell 0, f c = 0) ∧ f ≠ 0}) := by
  rw [reducedUpSpectralGapZero_def]
  congr 2
  ext f
  simp [inner_hilbertConstantZero_left]

private theorem hilbertCoboundary_zero_eq_zero_of_mem_span_constant
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] :
    ∀ g ∈ Submodule.span ℝ {hilbertConstantZero K}, hilbertCoboundary K 0 g = 0 := by
  intro g hg
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hg
  rw [map_smul]
  suffices h0 : hilbertCoboundary K 0 (hilbertConstantZero K) = 0 by rw [h0, smul_zero]
  apply (hilbertToCochainEquiv K 1).injective
  rw [hilbertToCochainEquiv_hilbertCoboundary, hilbertConstantZero_def,
    LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply,
    coboundaryMap_zero_comp_constantCochainMap, LinearMap.zero_apply, map_zero]

private theorem span_hilbertConstantZero_ne_top (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] [Nontrivial ι] :
    Submodule.span ℝ {hilbertConstantZero K} ≠ ⊤ := by
  obtain ⟨v₁, v₂, hne⟩ := exists_pair_ne ι
  let c₁ : K.RealizationCell 0 := ⟨⟨{v₁}, K.singleton_mem v₁⟩, Finset.card_singleton v₁⟩
  let c₂ : K.RealizationCell 0 := ⟨⟨{v₂}, K.singleton_mem v₂⟩, Finset.card_singleton v₂⟩
  have hc_ne : c₂ ≠ c₁ := fun heq ↦ by
    have hval : ({v₂} : Finset ι) = {v₁} := congrArg (fun x : K.RealizationCell 0 ↦ x.1.1) heq
    exact hne (Finset.singleton_injective hval).symm
  intro htop
  have hmem : K.hilbertBasis 0 c₁ ∈ Submodule.span ℝ {hilbertConstantZero K} :=
    htop ▸ Submodule.mem_top
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  have hr1 : r = 1 := by
    have h := congrArg (fun x : K.HilbertChain 0 ↦ x c₁) hr
    simpa using h
  have hr0 : r = 0 := by
    have h := congrArg (fun x : K.HilbertChain 0 ↦ x c₂) hr
    simpa [K.hilbertBasis_apply_of_ne 0 hc_ne] using h
  exact one_ne_zero (hr1.symm.trans hr0)

/-- Nonnegativity of the reduced degree-$0$ spectral gap $\widetilde{\lambda}^0(K) \ge 0$. -/
theorem reducedUpSpectralGapZero_nonneg (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] : 0 ≤ reducedUpSpectralGapZero K :=
  sInf_rayleighQuotientSet_nonneg (hilbertCoboundary K 0)
    (Submodule.span ℝ {hilbertConstantZero K})

/-- Rayleigh upper bound on $\widetilde{\lambda}^0(K)$ for any nonzero $0$-chain orthogonal to
`hilbertConstantZero K`. -/
theorem reducedUpSpectralGapZero_le_rayleigh {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {f : K.HilbertChain 0}
    (hforth : f ∈ (Submodule.span ℝ {hilbertConstantZero K})ᗮ) (hf0 : f ≠ 0) :
    reducedUpSpectralGapZero K ≤ ‖hilbertCoboundary K 0 f‖ ^ 2 / ‖f‖ ^ 2 :=
  sInf_rayleighQuotientSet_le hforth hf0

/-- Reduced degree-$0$ cohomological vanishing criterion: when $\iota$ has at least two vertices,
$\widetilde{\lambda}^0(K) = 0$ if and only if $\widetilde{H}^0(K; \mathbb{R})$ is nontrivial. -/
theorem reducedUpSpectralGapZero_eq_zero_iff (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] [Nontrivial ι] :
    reducedUpSpectralGapZero K = 0 ↔ Nontrivial (ReducedCohomologyZero K ℝ) := by
  rw [reducedUpSpectralGapZero_def, ← rayleighQuotientSet_def,
    sInf_rayleighQuotientSet_eq_zero_iff (hilbertCoboundary_zero_eq_zero_of_mem_span_constant K)
      (span_hilbertConstantZero_ne_top K),
    nontrivial_reducedCohomologyZero_iff]
  constructor
  · rintro ⟨f, hdf, hf_not⟩
    refine ⟨hilbertToCochainEquiv K 0 f, ?_, fun hmem ↦
      hf_not ((hilbertToCochainEquiv_mem_range_constantCochainMap_iff K f).mp hmem)⟩
    rw [← hilbertToCochainEquiv_hilbertCoboundary, hdf, map_zero]
  · rintro ⟨φ, hdφ, hφ_not⟩
    refine ⟨(hilbertToCochainEquiv K 0).symm φ, ?_, fun hmem ↦ hφ_not ?_⟩
    · apply (hilbertToCochainEquiv K 1).injective
      rw [hilbertToCochainEquiv_hilbertCoboundary, LinearEquiv.apply_symm_apply, hdφ, map_zero]
    · simpa using (hilbertToCochainEquiv_mem_range_constantCochainMap_iff K _).mpr hmem

/-- Reduced degree-$0$ spectral gap shift identity: whenever $\widetilde{\lambda}^0(K) \neq 0$ and
$\lambda_1(K) \neq 0$, $\widetilde{\lambda}^0(K) = \lambda_1(K)$. -/
theorem reducedUpSpectralGapZero_eq_downSpectralGap_one {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)]
    (h0 : reducedUpSpectralGapZero K ≠ 0) (h1 : downSpectralGap K 1 ≠ 0) :
    reducedUpSpectralGapZero K = downSpectralGap K 1 := by
  apply le_antisymm
  · have hS_down : LinearMap.range
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight 1).toLinearMap ≠
        ⊤ :=
      ne_top_of_sInf_rayleighQuotientSet_ne_zero h1
    obtain ⟨w, -, hw0, hDw, -⟩ := exists_eigenvector_downSpectralGap
      ((range_weightedBoundary_ne_top_iff K 1).mp hS_down)
    have heigD : Module.End.HasEigenvalue (downLaplacian K 1).toLinearMap (downSpectralGap K 1) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hDw, hw0⟩
    have heigU : Module.End.HasEigenvalue (upLaplacian K 0).toLinearMap (downSpectralGap K 1) :=
      (hasEigenvalue_upLaplacian_iff_downLaplacian_succ K 0 h1).mpr heigD
    obtain ⟨v, hv⟩ := heigU.exists_hasEigenvector
    have hv_eq : ContinuousLinearMap.adjoint (hilbertCoboundary K 0) (hilbertCoboundary K 0 v) =
        downSpectralGap K 1 • v := by
      rw [hilbertCoboundary_def, ContinuousLinearMap.adjoint_adjoint, ← hilbertCoboundary_def]
      exact hv.apply_eq_smul
    exact sInf_rayleighQuotientSet_le_of_eigenvector
      (hilbertCoboundary_zero_eq_zero_of_mem_span_constant K) h1 hv.2 hv_eq
  · have hS0 : Submodule.span ℝ {hilbertConstantZero K} ≠ ⊤ :=
      ne_top_of_sInf_rayleighQuotientSet_ne_zero h0
    obtain ⟨f, -, hf0, hUf, -⟩ := exists_eigenvector_rayleighQuotientSet
      (hilbertCoboundary_zero_eq_zero_of_mem_span_constant K) hS0
    rw [hilbertCoboundary_def, ContinuousLinearMap.adjoint_adjoint, ← hilbertCoboundary_def] at hUf
    have heigU : Module.End.HasEigenvalue (upLaplacian K 0).toLinearMap
        (reducedUpSpectralGapZero K) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hUf, hf0⟩
    have heigD : Module.End.HasEigenvalue (downLaplacian K 1).toLinearMap
        (reducedUpSpectralGapZero K) :=
      (hasEigenvalue_upLaplacian_iff_downLaplacian_succ K 0 h0).mp heigU
    obtain ⟨w, hw⟩ := heigD.exists_hasEigenvector
    exact sInf_rayleighQuotientSet_le_of_eigenvector
      (weightedOutBoundary_eq_zero_of_mem_range K 1) h0 hw.2 hw.apply_eq_smul

end ReducedDegreeZeroSpectralGap

end Papers.arxiv_1209_5091
