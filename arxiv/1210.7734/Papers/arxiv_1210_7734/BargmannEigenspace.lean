module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Askour, "Phase deformed magnetic Berezin
   transforms on $\mathbb{C}^{n}$: A formula representing phase deformed magnetic Berezin
   transforms as functions of the magnetic Laplacian on $\mathbb{C}^{n}$", arXiv:1210.7734 (v1),
   https://arxiv.org/abs/1210.7734. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Papers.arxiv_1210_7734.MagneticLaplacian

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Generalized Bargmann Eigenspaces $A_\tau^2(\mathbb{C}^n)$ and Reproducing Kernel $K_m$

Defines the generalized Bargmann eigenspaces $A_\tau^2(\mathbb{C}^n) = \ker(\widetilde{\Delta}
- \tau I)$, proves vanishing outside $\mathbb{N}$ (`[AIZ:00]` part (i)), identifies singleton
spectral projections of `magneticLaplacian n`, constructs `bargmannKernelFunLp n m z`, and proves
the reproducing-kernel projection formula and `RKHS` structure on $A_m^2(\mathbb{C}^n)$
(`arXiv:1210.7734v1`, eqs. (1.3), (1.5)–(1.6), Section 2) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1210_7734

open MeasureTheory InnerProductSpace Filter
open scoped ENNReal NNReal Topology LinearPMap

/-! ### 4. Generalized Bargmann Eigenspaces $A_\tau^2(\mathbb{C}^n)$ and Reproducing Kernel $K_m$ -/

/-- The generalized Bargmann eigenspace
$A_\tau^2(\mathbb{C}^n) = \ker(\widetilde{\Delta} - \tau I) \subset
L^2(\mathbb{C}^n, d\gamma_n)$. -/
noncomputable def generalizedBargmannSubmodule (n : ℕ) (τ : ℂ) :
    Submodule ℂ (Lp ℂ 2 (complexGaussianMeasure n)) where
  carrier := {f | ∃ h : f ∈ (magneticLaplacian n).domain, magneticLaplacian n ⟨f, h⟩ = τ • f}
  zero_mem' := ⟨(magneticLaplacian n).domain.zero_mem, by
    change (magneticLaplacian n) 0 = τ • (0 : Lp ℂ 2 (complexGaussianMeasure n))
    rw [LinearPMap.map_zero, smul_zero]⟩
  add_mem' := by
    rintro f g ⟨hf, hfe⟩ ⟨hg, hge⟩
    refine ⟨(magneticLaplacian n).domain.add_mem hf hg, ?_⟩
    change (magneticLaplacian n) (⟨f, hf⟩ + ⟨g, hg⟩) = τ • (f + g)
    rw [LinearPMap.map_add, hfe, hge, smul_add]
  smul_mem' := by
    rintro c f ⟨hf, hfe⟩
    refine ⟨(magneticLaplacian n).domain.smul_mem c hf, ?_⟩
    change (magneticLaplacian n) (c • ⟨f, hf⟩) = τ • (c • f)
    rw [LinearPMap.map_smul, hfe, smul_comm]

@[simp, grind =]
theorem mem_generalizedBargmannSubmodule_iff {n : ℕ} {τ : ℂ}
    {f : Lp ℂ 2 (complexGaussianMeasure n)} :
    f ∈ generalizedBargmannSubmodule n τ ↔
      ∃ h : f ∈ (magneticLaplacian n).domain, magneticLaplacian n ⟨f, h⟩ = τ • f := Iff.rfl

/-- `generalizedBargmannSubmodule n τ` is a closed subspace of $L^2(\mathbb{C}^n, d\gamma_n)$. -/
theorem isClosed_generalizedBargmannSubmodule (n : ℕ) (τ : ℂ) :
    IsClosed (generalizedBargmannSubmodule n τ : Set (Lp ℂ 2 (complexGaussianMeasure n))) := by
  have hpre : (generalizedBargmannSubmodule n τ : Set (Lp ℂ 2 (complexGaussianMeasure n))) =
      (fun f ↦ (f, τ • f)) ⁻¹' ((magneticLaplacian n).graph : Set _) := by
    ext f
    simp only [SetLike.mem_coe, mem_generalizedBargmannSubmodule_iff, Set.mem_preimage,
      LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨h, heq⟩; exact ⟨⟨f, h⟩, rfl, heq⟩
    · rintro ⟨x, rfl, heq⟩; exact ⟨x.2, heq⟩
  rw [hpre]
  exact (isSelfAdjoint_magneticLaplacian n).isClosed.preimage
    (continuous_id.prodMk (continuous_const_smul τ))

instance instCompleteSpaceGeneralizedBargmannSubmodule (n : ℕ) (τ : ℂ) :
    CompleteSpace (generalizedBargmannSubmodule n τ) :=
  (isClosed_generalizedBargmannSubmodule n τ).completeSpace_coe

instance instHasOrthogonalProjectionGeneralizedBargmannSubmodule (n : ℕ) (τ : ℂ) :
    (generalizedBargmannSubmodule n τ).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_generalizedBargmannSubmodule n τ)

/-- Every complex Hermite basis vector `complexHermiteHilbertBasis n (α, β)` lies in the
eigenspace `generalizedBargmannSubmodule n ((∑ j, β j : ℕ) : ℂ)`. -/
theorem complexHermiteHilbertBasis_mem_generalizedBargmannSubmodule {n : ℕ}
    (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    complexHermiteHilbertBasis n p ∈
      generalizedBargmannSubmodule n ((∑ j : Fin n, p.2 j : ℕ) : ℂ) :=
  ⟨complexHermiteHilbertBasis_mem_magneticLaplacian_domain p,
    magneticLaplacian_complexHermiteHilbertBasis p⟩

/-- Spectrum/eigenspace vanishing (`[AIZ:00]` part (i)): if $\tau \notin \mathbb{N}$, then
$A_\tau^2(\mathbb{C}^n) = \{0\}$. -/
theorem generalizedBargmannSubmodule_eq_bot_of_not_nat (n : ℕ) {τ : ℂ}
    (hτ : ∀ m : ℕ, τ ≠ (m : ℂ)) : generalizedBargmannSubmodule n τ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f ⟨hf, hfe⟩
  apply (complexHermiteHilbertBasis n).repr.injective
  ext p
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
  have hsymm : ⟪complexHermiteHilbertBasis n p, magneticLaplacian n ⟨f, hf⟩⟫_ℂ =
      ⟪magneticLaplacian n ⟨complexHermiteHilbertBasis n p,
        complexHermiteHilbertBasis_mem_magneticLaplacian_domain p⟩, f⟫_ℂ :=
    ((isSelfAdjoint_magneticLaplacian n).isFormalAdjoint
      ⟨complexHermiteHilbertBasis n p,
        complexHermiteHilbertBasis_mem_magneticLaplacian_domain p⟩ ⟨f, hf⟩).symm
  have heq : (τ - ((∑ j : Fin n, p.2 j : ℕ) : ℂ)) *
      ⟪complexHermiteHilbertBasis n p, f⟫_ℂ = 0 := by
    have hL : ⟪complexHermiteHilbertBasis n p, τ • f⟫_ℂ =
        τ * ⟪complexHermiteHilbertBasis n p, f⟫_ℂ := inner_smul_right _ _ _
    have hR : ⟪((∑ j : Fin n, p.2 j : ℕ) : ℂ) • complexHermiteHilbertBasis n p, f⟫_ℂ =
        ((∑ j : Fin n, p.2 j : ℕ) : ℂ) * ⟪complexHermiteHilbertBasis n p, f⟫_ℂ := by
      rw [inner_smul_left]; simp
    rw [← hfe, hsymm, magneticLaplacian_complexHermiteHilbertBasis p, hR] at hL
    linear_combination hL.symm
  exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr (hτ (∑ j : Fin n, p.2 j)))

private lemma magneticLaplacian_eigenbasis_real (n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    ∃ h : complexHermiteHilbertBasis n p ∈ (magneticLaplacian n).domain,
      magneticLaplacian n ⟨complexHermiteHilbertBasis n p, h⟩ =
        (((∑ j : Fin n, p.2 j : ℕ) : ℝ) : ℂ) • complexHermiteHilbertBasis n p :=
  ⟨complexHermiteHilbertBasis_mem_magneticLaplacian_domain p, by
    simpa using magneticLaplacian_complexHermiteHilbertBasis p⟩

/-- Basis-coefficient characterization of $A_m^2(\mathbb{C}^n)$ for $m \in \mathbb{N}$:
$f \in A_m^2(\mathbb{C}^n)$ iff all coefficients with $\sum_j \beta_j \neq m$ vanish. -/
theorem mem_generalizedBargmannSubmodule_nat_iff_inner_eq_zero {n m : ℕ}
    (f : Lp ℂ 2 (complexGaussianMeasure n)) :
    f ∈ generalizedBargmannSubmodule n (m : ℂ) ↔
      ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
        ∑ j : Fin n, p.2 j ≠ m → ⟪complexHermiteHilbertBasis n p, f⟫_ℂ = 0 := by
  constructor
  · rintro ⟨hf, hfe⟩ p hp
    have hsymm : ⟪complexHermiteHilbertBasis n p, magneticLaplacian n ⟨f, hf⟩⟫_ℂ =
        ⟪magneticLaplacian n ⟨complexHermiteHilbertBasis n p,
          complexHermiteHilbertBasis_mem_magneticLaplacian_domain p⟩, f⟫_ℂ :=
      ((isSelfAdjoint_magneticLaplacian n).isFormalAdjoint
        ⟨complexHermiteHilbertBasis n p,
          complexHermiteHilbertBasis_mem_magneticLaplacian_domain p⟩ ⟨f, hf⟩).symm
    have hL : ⟪complexHermiteHilbertBasis n p, (m : ℂ) • f⟫_ℂ =
        (m : ℂ) * ⟪complexHermiteHilbertBasis n p, f⟫_ℂ := inner_smul_right _ _ _
    have hR : ⟪((∑ j : Fin n, p.2 j : ℕ) : ℂ) • complexHermiteHilbertBasis n p, f⟫_ℂ =
        ((∑ j : Fin n, p.2 j : ℕ) : ℂ) * ⟪complexHermiteHilbertBasis n p, f⟫_ℂ := by
      rw [inner_smul_left]; simp
    rw [← hfe, hsymm, magneticLaplacian_complexHermiteHilbertBasis p, hR] at hL
    have heq : ((m : ℂ) - ((∑ j : Fin n, p.2 j : ℕ) : ℂ)) *
        ⟪complexHermiteHilbertBasis n p, f⟫_ℂ = 0 := by linear_combination hL.symm
    exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hp.symm))
  · intro hzero
    have hdom : f ∈ (magneticLaplacian n).domain := by
      rw [LinearPMap.mem_domain_iff_summable_sq_mul_norm_sq_of_hilbertBasis
        (isSelfAdjoint_magneticLaplacian n) (complexHermiteHilbertBasis n)
        (magneticLaplacian_eigenbasis_real n) f]
      have hsq : Summable fun p ↦ ‖⟪complexHermiteHilbertBasis n p, f⟫_ℂ‖ ^ 2 := by
        have hmem := (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by norm_num)).mp
          (lp.memℓp ((complexHermiteHilbertBasis n).repr f))
        simpa [HilbertBasis.repr_apply_apply, Real.rpow_two] using hmem
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
        (hsq.mul_left ((m : ℝ) ^ 2))
      by_cases hp : ∑ j : Fin n, p.2 j = m
      · rw [hp]
      · simp [hzero p hp]
    refine ⟨hdom, ?_⟩
    apply (complexHermiteHilbertBasis n).repr.injective
    ext p
    simp only [HilbertBasis.repr_apply_apply, inner_smul_right]
    have hsymm : ⟪complexHermiteHilbertBasis n p, magneticLaplacian n ⟨f, hdom⟩⟫_ℂ =
        ⟪magneticLaplacian n ⟨complexHermiteHilbertBasis n p,
          complexHermiteHilbertBasis_mem_magneticLaplacian_domain p⟩, f⟫_ℂ :=
      ((isSelfAdjoint_magneticLaplacian n).isFormalAdjoint
        ⟨complexHermiteHilbertBasis n p,
          complexHermiteHilbertBasis_mem_magneticLaplacian_domain p⟩ ⟨f, hdom⟩).symm
    rw [hsymm, magneticLaplacian_complexHermiteHilbertBasis p, inner_smul_left]
    simp only [Complex.conj_natCast]
    by_cases hp : ∑ j : Fin n, p.2 j = m
    · rw [hp]
    · simp [hzero p hp]

/-- The singleton spectral projection of `magneticLaplacian n` at `m : ℕ` equals the orthogonal
projection onto `generalizedBargmannSubmodule n (m : ℂ)`. -/
theorem realSpectralPVM_magneticLaplacian_proj_singleton (n m : ℕ) :
    ((magneticLaplacian n).realSpectralPVM (isSelfAdjoint_magneticLaplacian n)).proj {(m : ℝ)}
        (measurableSet_singleton (m : ℝ)) =
      (generalizedBargmannSubmodule n (m : ℂ)).starProjection := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  set P := ((magneticLaplacian n).realSpectralPVM (isSelfAdjoint_magneticLaplacian n)).proj
    {(m : ℝ)} (measurableSet_singleton (m : ℝ)) with hP
  have hmem : P x ∈ generalizedBargmannSubmodule n (m : ℂ) := by
    rw [mem_generalizedBargmannSubmodule_nat_iff_inner_eq_zero]
    intro p hp
    rw [hP, LinearPMap.inner_eigenbasis_realSpectralPVM_proj (isSelfAdjoint_magneticLaplacian n)
      (complexHermiteHilbertBasis n) (magneticLaplacian_eigenbasis_real n) {(m : ℝ)}
      (measurableSet_singleton _) x p, Set.mem_singleton_iff, Nat.cast_inj, ite_eq_right hp]
  have horth : x - P x ∈ (generalizedBargmannSubmodule n (m : ℂ))ᗮ := by
    intro y hy
    rw [mem_generalizedBargmannSubmodule_nat_iff_inner_eq_zero] at hy
    rw [inner_eq_zero_symm]
    have hproj_inn : ∀ p, ⟪x - P x, complexHermiteHilbertBasis n p⟫_ℂ =
        if ∑ j : Fin n, p.2 j = m then 0 else ⟪x, complexHermiteHilbertBasis n p⟫_ℂ := fun p ↦ by
      rw [← inner_conj_symm (x - P x) (complexHermiteHilbertBasis n p), inner_sub_right, hP,
        LinearPMap.inner_eigenbasis_realSpectralPVM_proj (isSelfAdjoint_magneticLaplacian n)
          (complexHermiteHilbertBasis n) (magneticLaplacian_eigenbasis_real n) {(m : ℝ)}
          (measurableSet_singleton _) x p, Set.mem_singleton_iff, Nat.cast_inj]
      by_cases hp : ∑ j : Fin n, p.2 j = m
      · rw [ite_eq_left hp, ite_eq_left hp, sub_self, map_zero]
      · rw [ite_eq_right hp, ite_eq_right hp, sub_zero, inner_conj_symm]
    have hhas : HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
        ⟪complexHermiteHilbertBasis n p, y⟫_ℂ * ⟪x - P x, complexHermiteHilbertBasis n p⟫_ℂ)
        ⟪x - P x, y⟫_ℂ := by
      have hrepr := (complexHermiteHilbertBasis n).hasSum_repr y
      have hmap := HasSum.map hrepr (innerSL ℂ (x - P x)).toLinearMap
        (innerSL ℂ (x - P x)).continuous
      refine hmap.congr_fun fun p ↦ ?_
      rw [Function.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_smul_right,
        HilbertBasis.repr_apply_apply, mul_comm]
    have hzero : ∀ p, ⟪complexHermiteHilbertBasis n p, y⟫_ℂ *
        ⟪x - P x, complexHermiteHilbertBasis n p⟫_ℂ = 0 := fun p ↦ by
      rw [hproj_inn p]
      by_cases hp : ∑ j : Fin n, p.2 j = m
      · simp [hp]
      · simp [hp, hy p hp]
    simpa [hzero] using hhas.tsum_eq.symm
  exact (Submodule.eq_starProjection_of_mem_orthogonal hmem horth).symm

private lemma coeFn_tsum_hilbertBasis_of_summable_norm_sq {n : ℕ} {ι : Type*} [Countable ι]
    {μ : Measure (EuclideanSpace ℂ (Fin n))} {b : ι → Lp ℂ 2 μ}
    {u : ι → EuclideanSpace ℂ (Fin n) → ℂ}
    (hb : ∀ i, (b i : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[μ] u i)
    {c : ι → ℂ} {f : Lp ℂ 2 μ} (hhas : HasSum (fun i ↦ c i • b i) f)
    (hc : Summable fun i ↦ ‖c i‖ ^ 2)
    (hu : ∀ z, Summable fun i ↦ ‖u i z‖ ^ 2) :
    (f : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[μ] fun z ↦ ∑' i, c i * u i z := by
  have hsum_pt : ∀ z, Summable fun i ↦ c i * u i z := fun z ↦ by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (((hc.add (hu z)).mul_left (1 / 2 : ℝ)))
    rw [norm_mul]
    nlinarith [sq_nonneg (‖c i‖ - ‖u i z‖)]
  rcases finite_or_infinite ι with hfin | hinf
  · have : Fintype ι := Fintype.ofFinite ι
    obtain rfl := hhas.unique (hasSum_fintype _)
    have hae : ∀ᵐ z ∂μ, ∀ i : ι, (b i : _ → ℂ) z = u i z := ae_all_iff.mpr hb
    have hsmul : ∀ᵐ z ∂μ, ∀ i : ι, ((c i • b i : Lp ℂ 2 μ) : _ → ℂ) z =
        c i * ((b i : _ → ℂ) z) :=
      ae_all_iff.mpr fun i ↦ (Lp.coeFn_smul (c i) (b i)).mono fun z hz ↦ by
        rw [hz, Pi.smul_apply, smul_eq_mul]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ c i • b i), hae, hsmul] with
        z hz hzi hzsm
    rw [hz, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hzsm i, hzi i]
  · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
    have hhasN : HasSum (fun k : ℕ ↦ c (e k) • b (e k)) f :=
      (e.hasSum_iff).mpr hhas
    obtain ⟨ns, hns, hns_lim⟩ :=
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hhasN.tendsto_sum_nat).exists_seq_tendsto_ae
    have hae_b : ∀ᵐ z ∂μ, ∀ i : ι, (b i : _ → ℂ) z = u i z := ae_all_iff.mpr hb
    have hae_sum : ∀ᵐ z ∂μ, ∀ N : ℕ,
        ((∑ k ∈ Finset.range N, c (e k) • b (e k) : Lp ℂ 2 μ) : _ → ℂ) z =
          ∑ k ∈ Finset.range N, c (e k) * ((b (e k) : _ → ℂ) z) := by
      rw [ae_all_iff]; intro N
      filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) (fun k ↦ c (e k) • b (e k)),
        ae_all_iff.mpr fun k ↦ Lp.coeFn_smul (c (e k)) (b (e k))] with z hz1 hz2
      rw [hz1]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hz2 k, Pi.smul_apply, smul_eq_mul]
    filter_upwards [hae_b, hae_sum, hns_lim] with z hzb hzsum hzlim
    have hz_eq : ∀ r, ((∑ k ∈ Finset.range (ns r), c (e k) • b (e k) : Lp ℂ 2 μ) : _ → ℂ) z =
        ∑ k ∈ Finset.range (ns r), c (e k) * u (e k) z := fun r ↦ by
      rw [hzsum (ns r)]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hzb (e k)]
    have hlim1 : Tendsto (fun r ↦ ∑ k ∈ Finset.range (ns r), c (e k) * u (e k) z) atTop
        (𝓝 ((f : _ → ℂ) z)) := by
      simpa only [hz_eq] using hzlim
    have hlim2 : Tendsto (fun r ↦ ∑ k ∈ Finset.range (ns r), c (e k) * u (e k) z) atTop
        (𝓝 (∑' i, c i * u i z)) := by
      rw [← e.tsum_eq (fun i ↦ c i * u i z)]
      exact ((e.summable_iff.mpr (hsum_pt z)).hasSum.tendsto_sum_nat).comp hns.tendsto_atTop
    exact tendsto_nhds_unique hlim1 hlim2

private noncomputable abbrev BargmannLevelIdx (n m : ℕ) :=
  {β : Fin n → ℕ // ∑ j : Fin n, β j = m} × (Fin n → ℕ)

private def bargmannLevelEquiv (n m : ℕ) :
    BargmannLevelIdx n m ≃ {q : (Fin n → ℕ) × (Fin n → ℕ) // ∑ j : Fin n, q.2 j = m} where
  toFun p := ⟨(p.2, p.1.1), p.1.2⟩
  invFun q := (⟨q.1.2, q.2⟩, q.1.1)
  left_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl
  right_inv q := by rcases q with ⟨⟨_, _⟩, _⟩; rfl

private lemma summable_norm_sq_complexHermiteFun_level {n : ℕ} [NeZero n] (m : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    Summable fun p : BargmannLevelIdx n m ↦ ‖complexHermiteFun p.2 p.1.1 z‖ ^ 2 := by
  have hhas := Complex.reCLM.hasSum (hasSum_complexHermiteFun_generalizedBargmannKernel m z z)
  refine hhas.summable.congr fun p ↦ ?_
  change (complexHermiteFun p.2 p.1.1 z * starRingEnd ℂ (complexHermiteFun p.2 p.1.1 z)).re = _
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The $L^2(\mathbb{C}^n, d\gamma_n)$ vector representing the reproducing kernel function
$w \mapsto K_m(w, z) = \overline{K_m(z, w)}$ for $n \ge 1$. -/
noncomputable def bargmannKernelFunLp (n m : ℕ) [NeZero n]
    (z : EuclideanSpace ℂ (Fin n)) : Lp ℂ 2 (complexGaussianMeasure n) :=
  let coeff : (Fin n → ℕ) × (Fin n → ℕ) → ℂ := fun q ↦
    if ∑ j : Fin n, q.2 j = m then starRingEnd ℂ (complexHermiteFun q.1 q.2 z) else 0
  have hsumm : Summable fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦ ‖coeff q‖ ^ 2 := by
    have hs1 : Summable fun q : {q : (Fin n → ℕ) × (Fin n → ℕ) // ∑ j : Fin n, q.2 j = m} ↦
        ‖starRingEnd ℂ (complexHermiteFun q.1.1 q.1.2 z)‖ ^ 2 :=
      ((bargmannLevelEquiv n m).summable_iff (f := fun q :
          {q : (Fin n → ℕ) × (Fin n → ℕ) // ∑ j : Fin n, q.2 j = m} ↦
          ‖starRingEnd ℂ (complexHermiteFun q.1.1 q.1.2 z)‖ ^ 2)).mp
        ((summable_norm_sq_complexHermiteFun_level m z).congr fun p ↦ by
          dsimp [bargmannLevelEquiv]; rw [Complex.norm_conj])
    have hs2 : Summable fun q : {q : (Fin n → ℕ) × (Fin n → ℕ) // ∑ j : Fin n, q.2 j = m} ↦
        ‖coeff q.1‖ ^ 2 :=
      hs1.congr fun q ↦ by simp [coeff, q.2]
    have hsupp : Function.support (fun q ↦ ‖coeff q‖ ^ 2) ⊆ {q | ∑ j : Fin n, q.2 j = m} :=
      fun q hq ↦ by_contra fun h ↦ hq (by simp [coeff, show ∑ j : Fin n, q.2 j ≠ m from h])
    exact ((hasSum_subtype_iff_of_support_subset hsupp).mp hs2.hasSum).summable
  have hmem : Memℓp coeff 2 :=
    (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by norm_num)).mpr <| hsumm.congr fun q ↦ by
      simp [ENNReal.toReal_ofNat]
  (complexHermiteHilbertBasis n).repr.symm ⟨coeff, hmem⟩

private lemma hasSum_bargmannKernelFunLp {n : ℕ} [NeZero n] (m : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    HasSum (fun p : BargmannLevelIdx n m ↦
        starRingEnd ℂ (complexHermiteFun p.2 p.1.1 z) •
          complexHermiteHilbertBasis n (p.2, p.1.1))
      (bargmannKernelFunLp n m z) := by
  let coeff : (Fin n → ℕ) × (Fin n → ℕ) → ℂ := fun q ↦
    if ∑ j : Fin n, q.2 j = m then starRingEnd ℂ (complexHermiteFun q.1 q.2 z) else 0
  have hrepr : ∀ q, (complexHermiteHilbertBasis n).repr (bargmannKernelFunLp n m z) q =
      coeff q := fun q ↦ by
    dsimp only [bargmannKernelFunLp]
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hhas_all : HasSum (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
      coeff q • complexHermiteHilbertBasis n q) (bargmannKernelFunLp n m z) :=
    ((complexHermiteHilbertBasis n).hasSum_repr (bargmannKernelFunLp n m z)).congr_fun fun q ↦ by
      rw [hrepr q]
  have hsupp : Function.support (fun q ↦ coeff q • complexHermiteHilbertBasis n q) ⊆
      {q | ∑ j : Fin n, q.2 j = m} :=
    fun q hq ↦ by_contra fun h ↦ hq (by simp [coeff, show ∑ j : Fin n, q.2 j ≠ m from h])
  rw [← hasSum_subtype_iff_of_support_subset hsupp] at hhas_all
  refine (bargmannLevelEquiv n m).hasSum_iff (f := fun q :
      {q : (Fin n → ℕ) × (Fin n → ℕ) // ∑ j : Fin n, q.2 j = m} ↦
      starRingEnd ℂ (complexHermiteFun q.1.1 q.1.2 z) •
        complexHermiteHilbertBasis n q.1) |>.mpr ?_
  exact hhas_all.congr_fun fun q ↦ by
    dsimp only [Function.comp_apply, coeff]
    rw [ite_eq_left (Set.mem_ofPred_eq.mp q.2)]

/-- Almost-everywhere evaluation of `bargmannKernelFunLp n m z` as $w \mapsto K_m(w, z)$. -/
theorem coeFn_bargmannKernelFunLp {n : ℕ} [NeZero n] (m : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    (bargmannKernelFunLp n m z : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n]
      fun w ↦ generalizedBargmannKernel n m w z := by
  have hcoe := coeFn_tsum_hilbertBasis_of_summable_norm_sq
    (b := fun p : BargmannLevelIdx n m ↦ complexHermiteHilbertBasis n (p.2, p.1.1))
    (u := fun p : BargmannLevelIdx n m ↦ complexHermiteFun p.2 p.1.1)
    (fun p ↦ coeFn_complexHermiteHilbertBasis (p.2, p.1.1))
    (hasSum_bargmannKernelFunLp m z)
    ((summable_norm_sq_complexHermiteFun_level m z).congr fun p ↦ by simp)
    (fun w ↦ summable_norm_sq_complexHermiteFun_level m w)
  refine hcoe.trans (Eventually.of_forall fun w ↦ ?_)
  have hhas_k := hasSum_complexHermiteFun_generalizedBargmannKernel m w z
  exact (hhas_k.congr_fun fun p ↦ mul_comm _ _).tsum_eq

/-- Every kernel function `bargmannKernelFunLp n m z` lies in the generalized Bargmann eigenspace
$A_m^2(\mathbb{C}^n)$. -/
theorem bargmannKernelFunLp_mem {n : ℕ} [NeZero n] (m : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    bargmannKernelFunLp n m z ∈ generalizedBargmannSubmodule n (m : ℂ) := by
  rw [mem_generalizedBargmannSubmodule_nat_iff_inner_eq_zero]
  intro q hq
  rw [← HilbertBasis.repr_apply_apply]
  dsimp only [bargmannKernelFunLp]
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp [hq]

/-- Reproducing-kernel integral representation (`main.tex` eq. (1.5) / Section 2) of the orthogonal
projection onto $A_m^2(\mathbb{C}^n)$: for every $f \in L^2(\mathbb{C}^n, d\gamma_n)$,
$(P_m f)(z) = \int_{\mathbb{C}^n} K_m(z, w) f(w) \, d\gamma_n(w)$ for a.e. $z$. -/
theorem starProjection_generalizedBargmannSubmodule_ae {n : ℕ} [NeZero n] (m : ℕ)
    (f : Lp ℂ 2 (complexGaussianMeasure n)) :
    (((generalizedBargmannSubmodule n (m : ℂ)).starProjection f :
        Lp ℂ 2 (complexGaussianMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ)
      =ᵐ[complexGaussianMeasure n]
        fun z ↦ ∫ w, generalizedBargmannKernel n m z w *
          (f : EuclideanSpace ℂ (Fin n) → ℂ) w ∂complexGaussianMeasure n := by
  have hhas_all : HasSum (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
      (if ∑ j : Fin n, q.2 j = m then
        ⟪complexHermiteHilbertBasis n q, f⟫_ℂ • complexHermiteHilbertBasis n q
      else 0)) ((generalizedBargmannSubmodule n (m : ℂ)).starProjection f) := by
    rw [← realSpectralPVM_magneticLaplacian_proj_singleton n m]
    simpa only [Set.mem_singleton_iff, Nat.cast_inj] using
      (LinearPMap.hasSum_realSpectralPVM_proj_of_hilbertBasis
        (isSelfAdjoint_magneticLaplacian n) (complexHermiteHilbertBasis n)
        (magneticLaplacian_eigenbasis_real n) {(m : ℝ)} (measurableSet_singleton _) f)
  have hhas_sub : HasSum (fun p : BargmannLevelIdx n m ↦
      ⟪complexHermiteHilbertBasis n (p.2, p.1.1), f⟫_ℂ •
        complexHermiteHilbertBasis n (p.2, p.1.1))
      ((generalizedBargmannSubmodule n (m : ℂ)).starProjection f) := by
    have hsupp : Function.support (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
        if ∑ j : Fin n, q.2 j = m then
          ⟪complexHermiteHilbertBasis n q, f⟫_ℂ • complexHermiteHilbertBasis n q
        else 0) ⊆ {q | ∑ j : Fin n, q.2 j = m} :=
      fun q hq ↦ by_contra fun h ↦ hq (by simp [show ∑ j : Fin n, q.2 j ≠ m from h])
    rw [← hasSum_subtype_iff_of_support_subset hsupp] at hhas_all
    exact (bargmannLevelEquiv n m).hasSum_iff (f := fun q :
        {q : (Fin n → ℕ) × (Fin n → ℕ) // ∑ j : Fin n, q.2 j = m} ↦
        ⟪complexHermiteHilbertBasis n q.1, f⟫_ℂ • complexHermiteHilbertBasis n q.1) |>.mpr
      (hhas_all.congr_fun fun q ↦ by
        dsimp only [Function.comp_apply]
        rw [ite_eq_left (Set.mem_ofPred_eq.mp q.2)])
  have hsq : Summable fun p : BargmannLevelIdx n m ↦
      ‖⟪complexHermiteHilbertBasis n (p.2, p.1.1), f⟫_ℂ‖ ^ 2 := by
    have hparseval : Summable fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
        ‖⟪complexHermiteHilbertBasis n q, f⟫_ℂ‖ ^ 2 := by
      have hmem := (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by norm_num)).mp
        (lp.memℓp ((complexHermiteHilbertBasis n).repr f))
      simpa [HilbertBasis.repr_apply_apply, Real.rpow_two] using hmem
    exact ((bargmannLevelEquiv n m).summable_iff (f := fun q :
        {q : (Fin n → ℕ) × (Fin n → ℕ) // ∑ j : Fin n, q.2 j = m} ↦
        ‖⟪complexHermiteHilbertBasis n q.1, f⟫_ℂ‖ ^ 2)).mpr
      (hparseval.subtype (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦ ∑ j : Fin n, q.2 j = m))
  have hcoe := coeFn_tsum_hilbertBasis_of_summable_norm_sq
    (b := fun p : BargmannLevelIdx n m ↦ complexHermiteHilbertBasis n (p.2, p.1.1))
    (u := fun p : BargmannLevelIdx n m ↦ complexHermiteFun p.2 p.1.1)
    (fun p ↦ coeFn_complexHermiteHilbertBasis (p.2, p.1.1))
    hhas_sub hsq (fun z ↦ summable_norm_sq_complexHermiteFun_level m z)
  refine hcoe.trans (Eventually.of_forall fun z ↦ ?_)
  have hk_inn : ⟪bargmannKernelFunLp n m z, f⟫_ℂ =
      ∑' p : BargmannLevelIdx n m,
        ⟪complexHermiteHilbertBasis n (p.2, p.1.1), f⟫_ℂ * complexHermiteFun p.2 p.1.1 z := by
    have h1 := HasSum.map (hasSum_bargmannKernelFunLp m z)
      (innerSL ℂ f).toLinearMap (innerSL ℂ f).continuous
    have h2 := HasSum.map h1 (Complex.conjCLE.toLinearMap) Complex.conjCLE.continuous
    calc ⟪bargmannKernelFunLp n m z, f⟫_ℂ
        = Complex.conjCLE (innerSL ℂ f (bargmannKernelFunLp n m z)) := by
            simp [inner_conj_symm]
      _ = ∑' p : BargmannLevelIdx n m, Complex.conjCLE (innerSL ℂ f
            (starRingEnd ℂ (complexHermiteFun p.2 p.1.1 z) •
              complexHermiteHilbertBasis n (p.2, p.1.1))) := h2.tsum_eq.symm
      _ = ∑' p : BargmannLevelIdx n m,
            ⟪complexHermiteHilbertBasis n (p.2, p.1.1), f⟫_ℂ * complexHermiteFun p.2 p.1.1 z := by
          refine tsum_congr fun p ↦ ?_
          change starRingEnd ℂ (⟪f, starRingEnd ℂ (complexHermiteFun p.2 p.1.1 z) •
            complexHermiteHilbertBasis n (p.2, p.1.1)⟫_ℂ) = _
          rw [inner_smul_right, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
            inner_conj_symm, mul_comm]
  dsimp only
  rw [← hk_inn, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bargmannKernelFunLp m z] with w hw
  rw [RCLike.inner_apply, hw, generalizedBargmannKernel_conj_symm, mul_comm]

/-- Reproducing-kernel Hilbert space (`RKHS`) structure on the $m$-th generalized Bargmann
eigenspace $A_m^2(\mathbb{C}^n)$ for $n \ge 1$. -/
@[instance_reducible]
noncomputable def generalizedBargmannRKHS (n m : ℕ) [NeZero n] :
    RKHS ℂ (generalizedBargmannSubmodule n (m : ℂ)) (EuclideanSpace ℂ (Fin n)) ℂ where
  coeCLM :=
    { toLinearMap :=
        { toFun := fun f z ↦ ⟪bargmannKernelFunLp n m z, f.1⟫_ℂ
          map_add' := fun f g ↦ by ext z; exact inner_add_right _ _ _
          map_smul' := fun c f ↦ by ext z; exact inner_smul_right _ _ _ }
      cont := continuous_pi fun z ↦
        (innerSL ℂ (bargmannKernelFunLp n m z)).continuous.comp continuous_subtype_val }
  coeCLM_injective := by
    intro f g hfg
    apply Subtype.ext
    have hpf : (generalizedBargmannSubmodule n (m : ℂ)).starProjection f.1 = f.1 :=
      (generalizedBargmannSubmodule n (m : ℂ)).starProjection_eq_self_iff.mpr f.2
    have hpg : (generalizedBargmannSubmodule n (m : ℂ)).starProjection g.1 = g.1 :=
      (generalizedBargmannSubmodule n (m : ℂ)).starProjection_eq_self_iff.mpr g.2
    have hae_eq : (f.1 : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n]
        (g.1 : EuclideanSpace ℂ (Fin n) → ℂ) := by
      have hae_f := hpf ▸ starProjection_generalizedBargmannSubmodule_ae m f.1
      have hae_g := hpg ▸ starProjection_generalizedBargmannSubmodule_ae m g.1
      have hkf : ∀ z, ⟪bargmannKernelFunLp n m z, f.1⟫_ℂ =
          ∫ w, generalizedBargmannKernel n m z w *
            (f.1 : EuclideanSpace ℂ (Fin n) → ℂ) w ∂complexGaussianMeasure n := fun z ↦ by
        rw [L2.inner_def]
        exact integral_congr_ae <| (coeFn_bargmannKernelFunLp m z).mono fun w hw ↦ by
          dsimp only
          rw [RCLike.inner_apply, hw, generalizedBargmannKernel_conj_symm, mul_comm]
      have hkg : ∀ z, ⟪bargmannKernelFunLp n m z, g.1⟫_ℂ =
          ∫ w, generalizedBargmannKernel n m z w *
            (g.1 : EuclideanSpace ℂ (Fin n) → ℂ) w ∂complexGaussianMeasure n := fun z ↦ by
        rw [L2.inner_def]
        exact integral_congr_ae <| (coeFn_bargmannKernelFunLp m z).mono fun w hw ↦ by
          dsimp only
          rw [RCLike.inner_apply, hw, generalizedBargmannKernel_conj_symm, mul_comm]
      filter_upwards [hae_f, hae_g] with z hzf hzg
      rw [hzf, hzg, ← hkf z, ← hkg z]
      exact congr_fun hfg z
    exact Lp.ext hae_eq

/-- Under `generalizedBargmannRKHS n m`, the abstract RKHS kernel equals
`generalizedBargmannKernel`:
`RKHS.kernel (generalizedBargmannSubmodule n (m : ℂ)) z w 1 = generalizedBargmannKernel n m z w`. -/
theorem rkhs_kernel_generalizedBargmannRKHS {n : ℕ} [NeZero n] (m : ℕ)
    (z w : EuclideanSpace ℂ (Fin n)) :
    let : RKHS ℂ (generalizedBargmannSubmodule n (m : ℂ)) (EuclideanSpace ℂ (Fin n)) ℂ :=
      generalizedBargmannRKHS n m
    RKHS.kernel (generalizedBargmannSubmodule n (m : ℂ)) z w 1 =
      generalizedBargmannKernel n m z w := by
  dsimp only
  let : RKHS ℂ (generalizedBargmannSubmodule n (m : ℂ)) (EuclideanSpace ℂ (Fin n)) ℂ :=
    generalizedBargmannRKHS n m
  have hkerFun : ∀ y : EuclideanSpace ℂ (Fin n),
      RKHS.kerFun (generalizedBargmannSubmodule n (m : ℂ)) y 1 =
        ⟨bargmannKernelFunLp n m y, bargmannKernelFunLp_mem m y⟩ := fun y ↦ by
    apply ext_inner_right ℂ
    intro f
    rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one]
    rfl
  rw [← RKHS.kerFun_apply (H := ↥(generalizedBargmannSubmodule n (m : ℂ))) w 1 z, hkerFun w]
  change (innerSL ℂ (bargmannKernelFunLp n m z)).toLinearMap (bargmannKernelFunLp n m w) = _
  have hhas := HasSum.map (hasSum_bargmannKernelFunLp m w)
    (innerSL ℂ (bargmannKernelFunLp n m z)).toLinearMap
    (innerSL ℂ (bargmannKernelFunLp n m z)).continuous
  rw [← hhas.tsum_eq]
  have hhas_k := hasSum_complexHermiteFun_generalizedBargmannKernel m z w
  rw [← hhas_k.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  change (innerSL ℂ (bargmannKernelFunLp n m z))
      (starRingEnd ℂ (complexHermiteFun p.2 p.1.1 w) •
        complexHermiteHilbertBasis n (p.2, p.1.1)) =
    complexHermiteFun p.2 p.1.1 z * starRingEnd ℂ (complexHermiteFun p.2 p.1.1 w)
  rw [map_smul, smul_eq_mul, innerSL_apply_apply]
  have hinn_eq : ⟪bargmannKernelFunLp n m z, complexHermiteHilbertBasis n (p.2, p.1.1)⟫_ℂ =
      complexHermiteFun p.2 p.1.1 z := by
    rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply]
    dsimp only [bargmannKernelFunLp]
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp [p.1.2]
  rw [hinn_eq, mul_comm]

/-- Evaluation formula for elements of `generalizedBargmannSubmodule n (m : ℂ)` viewed under
`generalizedBargmannRKHS n m`: $f(z) = \langle K_m(\cdot, z), f \rangle_{L^2(d\gamma_n)}$. -/
@[simp]
theorem coe_generalizedBargmannRKHS_apply {n : ℕ} [NeZero n] (m : ℕ)
    (f : generalizedBargmannSubmodule n (m : ℂ)) (z : EuclideanSpace ℂ (Fin n)) :
    let : RKHS ℂ (generalizedBargmannSubmodule n (m : ℂ)) (EuclideanSpace ℂ (Fin n)) ℂ :=
      generalizedBargmannRKHS n m
    f z = ⟪bargmannKernelFunLp n m z, f.1⟫_ℂ := by
  rfl

/-- Under `generalizedBargmannRKHS n m`, the reproducing kernel vector `RKHS.kerFun ... x 1`
equals `⟨bargmannKernelFunLp n m x, bargmannKernelFunLp_mem m x⟩`. -/
@[simp]
theorem kerFun_generalizedBargmannRKHS {n : ℕ} [NeZero n] (m : ℕ)
    (x : EuclideanSpace ℂ (Fin n)) :
    let : RKHS ℂ (generalizedBargmannSubmodule n (m : ℂ)) (EuclideanSpace ℂ (Fin n)) ℂ :=
      generalizedBargmannRKHS n m
    RKHS.kerFun (generalizedBargmannSubmodule n (m : ℂ)) x 1 =
      ⟨bargmannKernelFunLp n m x, bargmannKernelFunLp_mem m x⟩ := by
  dsimp only
  let : RKHS ℂ (generalizedBargmannSubmodule n (m : ℂ)) (EuclideanSpace ℂ (Fin n)) ℂ :=
    generalizedBargmannRKHS n m
  apply ext_inner_right ℂ
  intro g
  rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one]
  rfl

end Papers.arxiv_1210_7734
