module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "The Real and Complex
   Techniques in Harmonic Analysis from the Point of View of Covariant Transform",
   arXiv:1209.5072v4, https://arxiv.org/abs/1209.5072. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1209_5072.AffineGroup

/-!
# Generalized Hardy Spaces and Fourier Decomposition of $L^2(\mathbb{R})$

This module formalizes the second half of Section 3 (Definition 3.2, Eqs. (3.7)–(3.10),
Proposition 3.6) of Vladimir V. Kisil, *The Real and Complex Techniques in Harmonic Analysis from
the Point of View of Covariant Transform* (`arXiv:1209.5072v4`).

## Main declarations

* `Papers.arxiv_1209_5072.IsIrreducibleHardySubspace`,
  `Papers.arxiv_1209_5072.IsPrimaryHardySubspace`: generalized Hardy spaces as topologically
  irreducible or primary closed invariant subspaces (Definition 3.2).
* `Papers.arxiv_1209_5072.posFreqL2`, `Papers.arxiv_1209_5072.negFreqL2`,
  `Papers.arxiv_1209_5072.hardySpaceL2`, `Papers.arxiv_1209_5072.antiHardySpaceL2`:
  co-adjoint frequency half-line subspaces $L^2(0, \infty)$, $L^2(-\infty, 0)$ and Hardy
  subspaces $H^2(\mathbb{R})$, $(H^2(\mathbb{R}))^\perp$.
* `Papers.arxiv_1209_5072.fourier_affQuasiRegL2`,
  `Papers.arxiv_1209_5072.fourier_reflectionL2`: unitary intertwining of `affQuasiRegL2` and
  `affCoadjointL2` by the Fourier transform $\mathcal{F}$, and commutation with reflection $J$.
* `Papers.arxiv_1209_5072.isIrreducibleHardySubspace_hardySpaceL2`,
  `Papers.arxiv_1209_5072.isIrreducibleHardySubspace_antiHardySpaceL2`,
  `Papers.arxiv_1209_5072.intertwiner_hardy_antiHardy_eq_zero`,
  `Papers.arxiv_1209_5072.fourier_maps_hardy_decomposition`: topological irreducibility,
  unitary non-equivalence, and Fourier spatial decomposition (Proposition 3.6).

## Source correspondence

* Section 3.3 (`epal-real-complex-tech.tex:870-1055`): Definition 3.2, Example 3.3,
  Eqs. (3.7)–(3.10), and Proposition 3.6.
-/

public section

noncomputable section

namespace Papers.arxiv_1209_5072

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real FourierTransform ComplexConjugate InnerProductSpace

/-! ### Generalized Hardy Spaces (Definition 3.2) -/

/-- **Definition 3.2** (`\label{de:hardy-space}`): A closed subspace $H \subseteq V$ is an
**irreducible generalized Hardy space** for a continuous representation $\rho$ if $H$ is closed,
$\rho$-invariant, and topologically irreducible under the subrepresentation $\rho|_H$. -/
def IsIrreducibleHardySubspace {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (ρ : ContRepresentation 𝕜 G V)
    (H : Submodule 𝕜 V) : Prop :=
  IsClosed (H : Set V) ∧ ∃ hinv : ∀ g : G, ∀ v ∈ H, ρ g v ∈ H,
    (ρ.subrepresentation H hinv).IsTopIrreducible

theorem isIrreducibleHardySubspace_def {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (ρ : ContRepresentation 𝕜 G V) (H : Submodule 𝕜 V) :
    IsIrreducibleHardySubspace ρ H =
      (IsClosed (H : Set V) ∧ ∃ hinv : ∀ g : G, ∀ v ∈ H, ρ g v ∈ H,
        (ρ.subrepresentation H hinv).IsTopIrreducible) := by rfl

/-- **Definition 3.2** (`\label{de:hardy-space}`): A closed subspace $H \subseteq V$ is a
**primary generalized Hardy space** for $\rho$ (Section 7) if $H$ is closed, nonzero,
$\rho$-invariant, and cannot be written as an internal direct sum $W_1 \oplus W_2$ of two nonzero
closed $\rho$-invariant subspaces of $V$. -/
def IsPrimaryHardySubspace {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (ρ : ContRepresentation 𝕜 G V)
    (H : Submodule 𝕜 V) : Prop :=
  IsClosed (H : Set V) ∧ H ≠ ⊥ ∧ (∀ g : G, ∀ v ∈ H, ρ g v ∈ H) ∧
    ¬ ∃ W₁ W₂ : Submodule 𝕜 V, IsClosed (W₁ : Set V) ∧ IsClosed (W₂ : Set V) ∧
      W₁ ≠ ⊥ ∧ W₂ ≠ ⊥ ∧ (∀ g : G, ∀ v ∈ W₁, ρ g v ∈ W₁) ∧
      (∀ g : G, ∀ v ∈ W₂, ρ g v ∈ W₂) ∧ W₁ ⊔ W₂ = H ∧ Disjoint W₁ W₂

theorem isPrimaryHardySubspace_def {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (ρ : ContRepresentation 𝕜 G V) (H : Submodule 𝕜 V) :
    IsPrimaryHardySubspace ρ H =
      (IsClosed (H : Set V) ∧ H ≠ ⊥ ∧ (∀ g : G, ∀ v ∈ H, ρ g v ∈ H) ∧
        ¬ ∃ W₁ W₂ : Submodule 𝕜 V, IsClosed (W₁ : Set V) ∧ IsClosed (W₂ : Set V) ∧
          W₁ ≠ ⊥ ∧ W₂ ≠ ⊥ ∧ (∀ g : G, ∀ v ∈ W₁, ρ g v ∈ W₁) ∧
          (∀ g : G, ∀ v ∈ W₂, ρ g v ∈ W₂) ∧ W₁ ⊔ W₂ = H ∧ Disjoint W₁ W₂) := by rfl

/-- Every irreducible generalized Hardy space is a primary generalized Hardy space. -/
theorem IsIrreducibleHardySubspace.isPrimaryHardySubspace {𝕜 G V : Type*} [NormedField 𝕜]
    [Monoid G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {ρ : ContRepresentation 𝕜 G V} {H : Submodule 𝕜 V} (hH : IsIrreducibleHardySubspace ρ H) :
    IsPrimaryHardySubspace ρ H := by
  rcases hH with ⟨hcl, hinv, hirr⟩
  have hne : H ≠ ⊥ := by
    intro hbot
    subst hbot
    exact ContRepresentation.not_isTopIrreducible_of_subsingleton _ hirr
  refine ⟨hcl, hne, hinv, ?_⟩
  rintro ⟨W₁, W₂, hcl₁, _, hne₁, hne₂, hinv₁, _, hsup, hdisj⟩
  have hle₁ : W₁ ≤ H := le_sup_left.trans_eq hsup
  have hle₂ : W₂ ≤ H := le_sup_right.trans_eq hsup
  let U₁ : Submodule 𝕜 H := W₁.comap H.subtype
  have hU₁_closed : IsClosed (U₁ : Set H) := hcl₁.preimage continuous_subtype_val
  have hU₁_inv : ∀ g : G, ∀ u ∈ U₁, (ρ.subrepresentation H hinv) g u ∈ U₁ := fun g u hu ↦ by
    change ((ρ.subrepresentation H hinv) g u : V) ∈ W₁
    rw [ContRepresentation.coe_subrepresentation_apply]
    exact hinv₁ g u.1 hu
  rcases hirr.eq_bot_or_eq_top hU₁_closed hU₁_inv with hbot | htop
  · obtain ⟨w, hwW₁, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₁
    have hwU₁ : (⟨w, hle₁ hwW₁⟩ : H) ∈ U₁ := hwW₁
    rw [hbot, Submodule.mem_bot] at hwU₁
    exact hw0 (congrArg Subtype.val hwU₁)
  · obtain ⟨w, hwW₂, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₂
    have hwU₁ : (⟨w, hle₂ hwW₂⟩ : H) ∈ U₁ := by rw [htop]; trivial
    exact hw0 (Submodule.disjoint_def.mp hdisj w hwU₁ hwW₂)

/-! ### Frequency Subspaces, Hardy Spaces, and Orthogonality -/

/-- **Eq. (3.7)** (`\label{eq:co-adjoint-inv-decomp}`): Positive-frequency spatial subspace
$L^2(0, \infty) \subseteq L^2(\mathbb{R})$ consisting of functions vanishing a.e. outside
$(0, \infty)$. -/
def posFreqL2 : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := {f : Lp ℂ 2 (volume : Measure ℝ) | ∀ᵐ lam ∂volume, lam ≤ 0 → f lam = 0}
  zero_mem' := by
    change ∀ᵐ lam ∂volume, lam ≤ 0 → (0 : Lp ℂ 2 (volume : Measure ℝ)) lam = 0
    filter_upwards [ae_of_ae_eq (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))] with lam h0 _
    exact h0
  add_mem' {f g} hf hg := by
    change ∀ᵐ lam ∂volume, lam ≤ 0 → (f + g) lam = 0
    filter_upwards [ae_of_ae_eq (Lp.coeFn_add f g), hf, hg] with lam hadd h1 h2 hle
    rw [hadd, Pi.add_apply, h1 hle, h2 hle, add_zero]
  smul_mem' c {f} hf := by
    change ∀ᵐ lam ∂volume, lam ≤ 0 → (c • f) lam = 0
    filter_upwards [ae_of_ae_eq (Lp.coeFn_smul c f), hf] with lam hsm h1 hle
    rw [hsm, Pi.smul_apply, h1 hle, smul_zero]

/-- **Eq. (3.7)** (`\label{eq:co-adjoint-inv-decomp}`): Negative-frequency spatial subspace
$L^2(-\infty, 0) \subseteq L^2(\mathbb{R})$ consisting of functions vanishing a.e. outside
$(-\infty, 0)$. -/
def negFreqL2 : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := {f : Lp ℂ 2 (volume : Measure ℝ) | ∀ᵐ lam ∂volume, 0 ≤ lam → f lam = 0}
  zero_mem' := by
    change ∀ᵐ lam ∂volume, 0 ≤ lam → (0 : Lp ℂ 2 (volume : Measure ℝ)) lam = 0
    filter_upwards [ae_of_ae_eq (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))] with lam h0 _
    exact h0
  add_mem' {f g} hf hg := by
    change ∀ᵐ lam ∂volume, 0 ≤ lam → (f + g) lam = 0
    filter_upwards [ae_of_ae_eq (Lp.coeFn_add f g), hf, hg] with lam hadd h1 h2 hge
    rw [hadd, Pi.add_apply, h1 hge, h2 hge, add_zero]
  smul_mem' c {f} hf := by
    change ∀ᵐ lam ∂volume, 0 ≤ lam → (c • f) lam = 0
    filter_upwards [ae_of_ae_eq (Lp.coeFn_smul c f), hf] with lam hsm h1 hge
    rw [hsm, Pi.smul_apply, h1 hge, smul_zero]

@[simp]
theorem mem_posFreqL2_iff {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ posFreqL2 ↔ ∀ᵐ lam ∂volume, lam ≤ 0 → f lam = 0 := by rfl

@[simp]
theorem mem_negFreqL2_iff {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ negFreqL2 ↔ ∀ᵐ lam ∂volume, 0 ≤ lam → f lam = 0 := by rfl

/-- The classical Hardy space $H^2(\mathbb{R}) \subseteq L^2(\mathbb{R})$, defined canonically as
`MeasureTheory.Lp.paleyWienerSubmodule (Ioi 0)`. -/
abbrev hardySpaceL2 : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  Lp.paleyWienerSubmodule (Ioi (0 : ℝ))

/-- The complementary anti-Hardy space $(H^2(\mathbb{R}))^\perp =
\mathrm{PW}(-\infty, 0) \subseteq L^2(\mathbb{R})$. -/
abbrev antiHardySpaceL2 : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  Lp.paleyWienerSubmodule (Iio (0 : ℝ))

theorem mem_hardySpaceL2_iff_fourier_mem_posFreqL2 {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ hardySpaceL2 ↔ (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ∈ posFreqL2 := by
  rw [Lp.mem_paleyWienerSubmodule, Lp.isPaleyWienerOn_iff, mem_posFreqL2_iff]
  simp [not_lt]

theorem mem_antiHardySpaceL2_iff_fourier_mem_negFreqL2 {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ antiHardySpaceL2 ↔ (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ∈ negFreqL2 := by
  rw [Lp.mem_paleyWienerSubmodule, Lp.isPaleyWienerOn_iff, mem_negFreqL2_iff]
  simp [not_lt]

theorem isClosed_posFreqL2 : IsClosed (posFreqL2 : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  have heq : (posFreqL2 : Set (Lp ℂ 2 (volume : Measure ℝ))) =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm ⁻¹'
        (hardySpaceL2 : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
    ext g
    simp only [SetLike.mem_coe, mem_preimage, mem_hardySpaceL2_iff_fourier_mem_posFreqL2]
    have hfg : (𝓕 ((Lp.fourierTransformₗᵢ ℝ ℂ).symm g) : Lp ℂ 2 (volume : Measure ℝ)) = g :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply g
    rw [hfg]
  rw [heq]
  exact (Lp.isClosed_paleyWienerSubmodule _).preimage (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous

instance instIsClosedPosFreqL2 : IsClosed (posFreqL2 : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  isClosed_posFreqL2

instance instCompleteSpacePosFreqL2 : CompleteSpace posFreqL2 :=
  isClosed_posFreqL2.completeSpace_coe

theorem isClosed_negFreqL2 : IsClosed (negFreqL2 : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  have heq : (negFreqL2 : Set (Lp ℂ 2 (volume : Measure ℝ))) =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm ⁻¹'
        (antiHardySpaceL2 : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
    ext g
    simp only [SetLike.mem_coe, mem_preimage, mem_antiHardySpaceL2_iff_fourier_mem_negFreqL2]
    have hfg : (𝓕 ((Lp.fourierTransformₗᵢ ℝ ℂ).symm g) : Lp ℂ 2 (volume : Measure ℝ)) = g :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply g
    rw [hfg]
  rw [heq]
  exact (Lp.isClosed_paleyWienerSubmodule _).preimage (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous

instance instIsClosedNegFreqL2 : IsClosed (negFreqL2 : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  isClosed_negFreqL2

instance instCompleteSpaceNegFreqL2 : CompleteSpace negFreqL2 :=
  isClosed_negFreqL2.completeSpace_coe

/-- **Eq. (3.7)** (`\label{eq:co-adjoint-inv-decomp}`): Orthogonal complement identity
`negFreqL2 = posFreqL2ᗮ` realizing $L^2(\mathbb{R}) = L^2(-\infty, 0) \oplus L^2(0, \infty)$. -/
theorem negFreqL2_eq_posFreqL2_orthogonal : negFreqL2 = posFreqL2ᗮ := by
  ext f
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hf g hg
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hf, hg] with lam hflam hglam
    rcases le_total lam 0 with hle | hge
    · simp [hglam hle]
    · simp [hflam hge]
  · intro horth
    rw [mem_negFreqL2_iff]
    have hmem : MemLp ((Ioi (0 : ℝ)).indicator ⇑f) 2 volume :=
      MemLp.indicator measurableSet_Ioi.nullMeasurableSet (Lp.memLp f)
    let g : Lp ℂ 2 volume := hmem.toLp ((Ioi (0 : ℝ)).indicator ⇑f)
    have hg : g ∈ posFreqL2 := by
      rw [mem_posFreqL2_iff]
      filter_upwards [hmem.coeFn_toLp] with lam hlam hle
      rw [hlam, indicator_of_notMem (not_lt.mpr hle)]
    have h0 := horth g hg
    rw [L2.inner_def] at h0
    have hint_eq : (fun lam : ℝ ↦ ⟪g lam, f lam⟫_ℂ) =ᵐ[volume]
        fun lam : ℝ ↦ (((Ioi (0 : ℝ)).indicator (fun x ↦ ‖f x‖ ^ 2) lam : ℝ) : ℂ) := by
      filter_upwards [hmem.coeFn_toLp] with lam hlam
      rw [hlam]
      by_cases h : 0 < lam
      · simp [mem_Ioi.mpr h, inner_self_eq_norm_sq_to_K]
      · simp [mem_Ioi.not.mpr h]
    have hint_nn : Integrable (fun lam : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun x ↦ ‖f x‖ ^ 2) lam)
        volume := ((Lp.memLp f).integrable_norm_pow two_ne_zero).indicator measurableSet_Ioi
    have hre : ∫ lam : ℝ, (Ioi (0 : ℝ)).indicator (fun x ↦ ‖f x‖ ^ 2) lam = 0 := by
      have h1 := Complex.reCLM.integral_comp_comm hint_nn.ofReal
      dsimp at h1
      rw [integral_congr_ae hint_eq] at h0
      rw [h1, h0, Complex.zero_re]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun lam ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) lam)
      hint_nn).mp hre
    have hzero_at_zero : ∀ᵐ lam : ℝ ∂volume, lam ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae0, hzero_at_zero] with lam h1 hne hge
    have hpos : 0 < lam := lt_of_le_of_ne hge hne.symm
    simpa [mem_Ioi.mpr hpos] using h1

/-- **Proposition 3.6** (`\label{pr:fourier-decompos}`): Orthogonal complement identity
`antiHardySpaceL2 = hardySpaceL2ᗮ` realizing $L^2(\mathbb{R}) = H^2 \oplus (H^2)^\perp$. -/
theorem antiHardySpaceL2_eq_hardySpaceL2_orthogonal : antiHardySpaceL2 = hardySpaceL2ᗮ := by
  ext f
  rw [mem_antiHardySpaceL2_iff_fourier_mem_negFreqL2, negFreqL2_eq_posFreqL2_orthogonal,
    Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro hf g hg
    rw [← Lp.inner_fourier_eq]
    exact hf (𝓕 g) (mem_hardySpaceL2_iff_fourier_mem_posFreqL2.mp hg)
  · intro hf h hh
    let g : Lp ℂ 2 volume := 𝓕⁻ h
    have hg : g ∈ hardySpaceL2 := by
      rw [mem_hardySpaceL2_iff_fourier_mem_posFreqL2, FourierTransform.fourier_fourierInv_eq]
      exact hh
    have hinner := hf g hg
    rw [← Lp.inner_fourier_eq, FourierTransform.fourier_fourierInv_eq] at hinner
    exact hinner

theorem isCompl_posFreqL2_negFreqL2 : IsCompl posFreqL2 negFreqL2 := by
  rw [negFreqL2_eq_posFreqL2_orthogonal]
  exact posFreqL2.isCompl_orthogonal

theorem isCompl_hardySpaceL2_antiHardySpaceL2 : IsCompl hardySpaceL2 antiHardySpaceL2 := by
  rw [antiHardySpaceL2_eq_hardySpaceL2_orthogonal]
  exact hardySpaceL2.isCompl_orthogonal

/-! ### Unitary Fourier Intertwining and Reflection Commutation -/

private lemma fourier_affQuasiRegFun_two (g : AffGroup) (f : ℝ → ℂ) (lam : ℝ) :
    𝓕 (affQuasiRegFun 2 g f) lam = affCoadjointFun 2 g (𝓕 f) lam := by
  change ∫ x : ℝ, (Real.fourierChar (-inner ℝ x lam) : ℂ) * affQuasiRegFun 2 g f x = _
  have hinner : ∀ x : ℝ, -inner ℝ x lam = -(lam * x) := fun x ↦ by
    rw [RCLike.inner_apply, conj_trivial]
  simp_rw [hinner, affQuasiRegFun_def]
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun y : ℝ ↦ (Real.fourierChar (-(lam * (y + g.shift))) : ℂ) *
      (((g.scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (y / g.scale))) g.shift
  have hcongr₁ : (fun x : ℝ ↦ (Real.fourierChar (-(lam * x)) : ℂ) *
      (((g.scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f ((x - g.shift) / g.scale))) =
      fun x : ℝ ↦ (Real.fourierChar (-(lam * (x - g.shift + g.shift))) : ℂ) *
        (((g.scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f ((x - g.shift) / g.scale)) := by
    ext x; rw [sub_add_cancel]
  rw [hcongr₁, hshift]
  have hdil := Measure.integral_comp_div
    (fun u : ℝ ↦ (Real.fourierChar (-(lam * (g.scale * u + g.shift))) : ℂ) *
      (((g.scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f u)) g.scale
  simp only [abs_of_pos g.scale_pos] at hdil
  have hcongr₂ : (fun y : ℝ ↦ (Real.fourierChar (-(lam * (y + g.shift))) : ℂ) *
      (((g.scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (y / g.scale))) =
      fun y : ℝ ↦ (Real.fourierChar (-(lam * (g.scale * (y / g.scale) + g.shift))) : ℂ) *
        (((g.scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (y / g.scale)) := by
    ext y
    rw [mul_div_cancel₀ _ g.scale_ne_zero]
  rw [hcongr₂, hdil, Complex.real_smul]
  have hchar : ∀ u : ℝ, (Real.fourierChar (-(lam * (g.scale * u + g.shift))) : ℂ) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (g.shift : ℂ) * (lam : ℂ)) *
        (Real.fourierChar (-(g.scale * lam * u)) : ℂ) := fun u ↦ by
    have hsplit : -(lam * (g.scale * u + g.shift)) =
        -(g.shift * lam) + -(g.scale * lam * u) := by ring
    rw [hsplit, AddChar.map_add_eq_mul, Circle.coe_mul, Real.fourierChar_apply]
    congr 1
    push_cast
    ring_nf
  have hpull : (∫ u : ℝ, (Real.fourierChar (-(lam * (g.scale * u + g.shift))) : ℂ) *
      (((g.scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f u)) =
      (((g.scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (g.shift : ℂ) * (lam : ℂ))) *
        𝓕 f (g.scale * lam) := by
    change _ = _ * ∫ u : ℝ, (Real.fourierChar (-inner ℝ u (g.scale * lam)) : ℂ) * f u
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [hchar u, RCLike.inner_apply, conj_trivial]
    ring
  rw [hpull, affCoadjointFun_def]
  have hrpow : (g.scale : ℂ) * ((g.scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      ((g.scale ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    calc
      g.scale * g.scale ^ (-(1 / 2 : ℝ))
        = g.scale ^ (1 : ℝ) * g.scale ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = g.scale ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add g.scale_pos _ _).symm
      _ = g.scale ^ (1 / 2 : ℝ) := by norm_num
  calc
    (g.scale : ℂ) * ((((g.scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑g.shift * ↑lam)) * 𝓕 f (g.scale * lam))
      = ((g.scale : ℂ) * ((g.scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑g.shift * ↑lam) *
          𝓕 f (g.scale * lam) := by ring
    _ = _ := by rw [hrpow]

private lemma clm_ext_on_schwartz
    {L₁ L₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ φ : SchwartzMap ℝ ℂ, L₁ (φ.toLp 2) = L₂ (φ.toLp 2)) : L₁ = L₂ := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top
  have hsub : range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) ⊆
      {f | L₁ f = L₂ f} := by
    rintro _ ⟨φ, rfl⟩
    exact h φ
  have huniv := hd.closure_eq ▸ closure_minimal hsub (isClosed_eq L₁.continuous L₂.continuous)
  exact ContinuousLinearMap.ext fun f ↦ huniv (mem_univ f)

/-- The Fourier transform $\mathcal{F}$ on $L^2(\mathbb{R})$ intertwines the quasi-regular
representation $\rho_2(g)$ with the co-adjoint representation $\hat{\rho}_2(g)$
(`epal-real-complex-tech.tex:1004`). -/
theorem fourier_affQuasiRegL2 (g : AffGroup) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (𝓕 (affQuasiRegL2 g f) : Lp ℂ 2 (volume : Measure ℝ)) = affCoadjointL2 g (𝓕 f) := by
  let L₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap.comp (affQuasiRegL2 g)
  let L₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (affCoadjointL2 g).comp (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap
  change L₁ f = L₂ f
  suffices hL : L₁ = L₂ from congrFun (congrArg DFunLike.coe hL) f
  refine clm_ext_on_schwartz fun φ ↦ ?_
  change (𝓕 (affQuasiRegL2 g (φ.toLp 2)) : Lp ℂ 2 volume) = affCoadjointL2 g (𝓕 (φ.toLp 2))
  have hφ₁ : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ₂ : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2
  have hu₁ : Integrable (affQuasiRegFun 2 g φ) volume := by
    have hq : affQuasiRegFun 2 g φ = fun x : ℝ ↦ ((g.scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        φ ((x - g.shift) / g.scale) := funext fun x ↦ affQuasiRegFun_def 2 g φ x
    rw [hq]
    refine Integrable.const_mul ?_ _
    have hsub : (fun x : ℝ ↦ (φ : ℝ → ℂ) ((x - g.shift) / g.scale)) =
        fun x : ℝ ↦ (fun y : ℝ ↦ (φ : ℝ → ℂ) (g.scale⁻¹ * y)) (x - g.shift) := by
      ext x; simp [div_eq_inv_mul]
    rw [hsub]
    exact (hφ₁.comp_mul_left' (inv_ne_zero g.scale_ne_zero)).comp_sub_right g.shift
  have hu_ae : ⇑(affQuasiRegL2 g (φ.toLp 2)) =ᵐ[volume] affQuasiRegFun 2 g φ := by
    filter_upwards [coeFn_affQuasiRegL2 g (φ.toLp 2),
      ae_eq_comp_qmp (quasiMeasurePreserving_affineMap g) (φ.coeFn_toLp 2 volume)]
      with x hx hcomp
    rw [hx, affQuasiRegFun_def, hcomp]
  have hu₂ : MemLp (affQuasiRegFun 2 g φ) 2 volume :=
    (Lp.memLp (affQuasiRegL2 g (φ.toLp 2))).ae_eq hu_ae
  have htoLp_u : affQuasiRegL2 g (φ.toLp 2) = hu₂.toLp (affQuasiRegFun 2 g φ) :=
    Lp.ext (hu_ae.trans hu₂.coeFn_toLp.symm)
  have htoLp_φ : φ.toLp 2 = hφ₂.toLp φ :=
    Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
  rw [htoLp_u, htoLp_φ]
  refine Lp.ext ?_
  filter_upwards [hu₁.coeFn_fourier_toLp hu₂,
    coeFn_affCoadjointL2 g (𝓕 (hφ₂.toLp φ)),
    ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero)
      (hφ₁.coeFn_fourier_toLp hφ₂)] with lam h1 h2 h3
  rw [h1, fourier_affQuasiRegFun_two g φ lam, h2, affCoadjointFun_def, h3]

/-- The $L^2$ Fourier transform commutes with spatial reflection $J$: $\mathcal{F}(J f) =
J(\mathcal{F} f)$. -/
theorem fourier_reflectionL2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (𝓕 (reflectionL2 f) : Lp ℂ 2 (volume : Measure ℝ)) = reflectionL2 (𝓕 f) := by
  let L₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap.comp
      reflectionL2.toLinearIsometry.toContinuousLinearMap
  let L₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    reflectionL2.toLinearIsometry.toContinuousLinearMap.comp
      (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap
  change L₁ f = L₂ f
  suffices hL : L₁ = L₂ from congrFun (congrArg DFunLike.coe hL) f
  refine clm_ext_on_schwartz fun φ ↦ ?_
  change (𝓕 (reflectionL2 (φ.toLp 2)) : Lp ℂ 2 volume) = reflectionL2 (𝓕 (φ.toLp 2))
  have hφ₁ : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ₂ : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2
  have hr₁ : Integrable (fun x : ℝ ↦ (φ : ℝ → ℂ) (-x)) volume := hφ₁.comp_neg
  have hr_ae : ⇑(reflectionL2 (φ.toLp 2)) =ᵐ[volume] fun x : ℝ ↦ (φ : ℝ → ℂ) (-x) := by
    filter_upwards [coeFn_reflectionL2 (φ.toLp 2),
      ae_eq_comp_qmp quasiMeasurePreserving_neg_real (φ.coeFn_toLp 2 volume)] with x hx hcomp
    rw [hx]; exact hcomp
  have hr₂ : MemLp (fun x : ℝ ↦ (φ : ℝ → ℂ) (-x)) 2 volume :=
    (Lp.memLp (reflectionL2 (φ.toLp 2))).ae_eq hr_ae
  have htoLp_r : reflectionL2 (φ.toLp 2) = hr₂.toLp (fun x : ℝ ↦ φ (-x)) :=
    Lp.ext (hr_ae.trans hr₂.coeFn_toLp.symm)
  have htoLp_φ : φ.toLp 2 = hφ₂.toLp φ :=
    Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
  rw [htoLp_r, htoLp_φ]
  refine Lp.ext ?_
  filter_upwards [hr₁.coeFn_fourier_toLp hr₂,
    coeFn_reflectionL2 (𝓕 (hφ₂.toLp φ)),
    ae_eq_comp_qmp quasiMeasurePreserving_neg_real (hφ₁.coeFn_fourier_toLp hφ₂)] with lam h1 h2 h3
  rw [h1, h2, h3]
  change (∫ x : ℝ, Real.fourierChar (-inner ℝ x lam) • (φ : ℝ → ℂ) (-x)) =
    ∫ x : ℝ, Real.fourierChar (-inner ℝ x (-lam)) • (φ : ℝ → ℂ) x
  have hneg := Measure.integral_comp_div
    (fun x : ℝ ↦ Real.fourierChar (-inner ℝ x (-lam)) • (φ : ℝ → ℂ) x) (-1)
  simp only [div_neg, div_one, abs_neg, abs_one, one_smul] at hneg
  rw [← hneg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp

/-- Reflection $J$ swaps `posFreqL2` and `negFreqL2`. -/
theorem reflectionL2_mem_negFreqL2_iff {f : Lp ℂ 2 (volume : Measure ℝ)} :
    reflectionL2 f ∈ negFreqL2 ↔ f ∈ posFreqL2 := by
  rw [mem_negFreqL2_iff, mem_posFreqL2_iff]
  constructor
  · intro hf
    have hneg := ae_eq_comp_qmp quasiMeasurePreserving_neg_real (coeFn_reflectionL2 f)
    have hfneg := ae_comp_qmp quasiMeasurePreserving_neg_real hf
    filter_upwards [hneg, hfneg] with lam h1 h2 hle
    have h0 := h2 (neg_nonneg.mpr hle)
    rw [neg_neg] at h1
    rw [← h1]; exact h0
  · intro hf
    have hfneg := ae_comp_qmp quasiMeasurePreserving_neg_real hf
    filter_upwards [coeFn_reflectionL2 f, hfneg] with lam h1 h2 hge
    rw [h1]
    exact h2 (neg_nonpos.mpr hge)

/-- Reflection $J$ swaps `hardySpaceL2` and `antiHardySpaceL2`. -/
theorem reflectionL2_mem_antiHardySpaceL2_iff {f : Lp ℂ 2 (volume : Measure ℝ)} :
    reflectionL2 f ∈ antiHardySpaceL2 ↔ f ∈ hardySpaceL2 := by
  rw [mem_antiHardySpaceL2_iff_fourier_mem_negFreqL2, fourier_reflectionL2,
    reflectionL2_mem_negFreqL2_iff, mem_hardySpaceL2_iff_fourier_mem_posFreqL2]

/-- Reflection $J$ intertwines $\rho_2(a, b)$ and $\rho_2(a, -b)$ on $L^2(\mathbb{R})$. -/
theorem affQuasiRegL2_reflectAut_reflectionL2 (g : AffGroup)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    affQuasiRegL2 (AffGroup.reflectAut g) (reflectionL2 f) =
      reflectionL2 (affQuasiRegL2 g f) := by
  refine (Lp.fourierTransformₗᵢ ℝ ℂ).injective ?_
  change (𝓕 (affQuasiRegL2 (AffGroup.reflectAut g) (reflectionL2 f)) : Lp ℂ 2 volume) =
    𝓕 (reflectionL2 (affQuasiRegL2 g f))
  rw [fourier_affQuasiRegL2, fourier_reflectionL2, fourier_reflectionL2, fourier_affQuasiRegL2,
    affCoadjointL2_reflectAut_reflectionL2]

/-! ### Invariance, Irreducibility, Non-Equivalence, and Proposition 3.6 -/

theorem affCoadjointL2_mem_posFreqL2 (g : AffGroup) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ posFreqL2) : affCoadjointL2 g f ∈ posFreqL2 := by
  rw [mem_posFreqL2_iff] at hf ⊢
  filter_upwards [coeFn_affCoadjointL2 g f,
    ae_comp_qmp (quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero) hf] with lam h1 h2 hle
  rw [h1]
  have hmul : g.scale * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos g.scale_pos.le hle
  rw [h2 hmul, mul_zero]

theorem affCoadjointL2_mem_negFreqL2 (g : AffGroup) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ negFreqL2) : affCoadjointL2 g f ∈ negFreqL2 := by
  rw [mem_negFreqL2_iff] at hf ⊢
  filter_upwards [coeFn_affCoadjointL2 g f,
    ae_comp_qmp (quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero) hf] with lam h1 h2 hge
  rw [h1]
  have hmul : 0 ≤ g.scale * lam := mul_nonneg g.scale_pos.le hge
  rw [h2 hmul, mul_zero]

theorem affQuasiRegL2_mem_hardySpaceL2 (g : AffGroup) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ hardySpaceL2) : affQuasiRegL2 g f ∈ hardySpaceL2 := by
  rw [mem_hardySpaceL2_iff_fourier_mem_posFreqL2, fourier_affQuasiRegL2]
  exact affCoadjointL2_mem_posFreqL2 g (mem_hardySpaceL2_iff_fourier_mem_posFreqL2.mp hf)

theorem affQuasiRegL2_mem_antiHardySpaceL2 (g : AffGroup) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ antiHardySpaceL2) : affQuasiRegL2 g f ∈ antiHardySpaceL2 := by
  rw [mem_antiHardySpaceL2_iff_fourier_mem_negFreqL2, fourier_affQuasiRegL2]
  exact affCoadjointL2_mem_negFreqL2 g (mem_antiHardySpaceL2_iff_fourier_mem_negFreqL2.mp hf)

/-- Positive-frequency subrepresentation $\hat{\rho}_2^+$ of `AffGroup` on `posFreqL2`. -/
def affCoadjointPosL2 : ContRepresentation ℂ AffGroup posFreqL2 :=
  affCoadjointL2.subrepresentation posFreqL2 fun g _ hf ↦ affCoadjointL2_mem_posFreqL2 g hf

/-- Negative-frequency subrepresentation $\hat{\rho}_2^-$ of `AffGroup` on `negFreqL2`. -/
def affCoadjointNegL2 : ContRepresentation ℂ AffGroup negFreqL2 :=
  affCoadjointL2.subrepresentation negFreqL2 fun g _ hf ↦ affCoadjointL2_mem_negFreqL2 g hf

/-- Quasi-regular Hardy subrepresentation $\rho_2^+$ of `AffGroup` on `hardySpaceL2`. -/
def affQuasiRegHardyL2 : ContRepresentation ℂ AffGroup hardySpaceL2 :=
  affQuasiRegL2.subrepresentation hardySpaceL2 fun g _ hf ↦ affQuasiRegL2_mem_hardySpaceL2 g hf

theorem coe_affQuasiRegHardyL2_apply (g : AffGroup) (v : hardySpaceL2) :
    ((affQuasiRegHardyL2 g v : hardySpaceL2) : Lp ℂ 2 (volume : Measure ℝ)) =
      affQuasiRegL2 g v.1 := by
  simp only [affQuasiRegHardyL2, ContRepresentation.coe_subrepresentation_apply]

theorem isUnitary_affQuasiRegHardyL2 : affQuasiRegHardyL2.IsUnitary :=
  isUnitary_affQuasiRegL2.subrepresentation fun g _ hf ↦ affQuasiRegL2_mem_hardySpaceL2 g hf

/-- Quasi-regular anti-Hardy subrepresentation $\rho_2^-$ of `AffGroup` on `antiHardySpaceL2`. -/
def affQuasiRegAntiHardyL2 : ContRepresentation ℂ AffGroup antiHardySpaceL2 :=
  affQuasiRegL2.subrepresentation antiHardySpaceL2
    fun g _ hf ↦ affQuasiRegL2_mem_antiHardySpaceL2 g hf

theorem coe_affQuasiRegAntiHardyL2_apply (g : AffGroup) (v : antiHardySpaceL2) :
    ((affQuasiRegAntiHardyL2 g v : antiHardySpaceL2) : Lp ℂ 2 (volume : Measure ℝ)) =
      affQuasiRegL2 g v.1 := by
  simp only [affQuasiRegAntiHardyL2, ContRepresentation.coe_subrepresentation_apply]

theorem isUnitary_affQuasiRegAntiHardyL2 : affQuasiRegAntiHardyL2.IsUnitary :=
  isUnitary_affQuasiRegL2.subrepresentation fun g _ hf ↦ affQuasiRegL2_mem_antiHardySpaceL2 g hf

/-- Core Fourier-uniqueness and Tonelli lemma: if `w ∈ posFreqL2` is nonzero and `h ∈ L²(ℝ)` is
orthogonal to the entire `affCoadjointL2`-orbit of `w`, then `h ∈ negFreqL2`. -/
private lemma mem_negFreqL2_of_forall_inner_affCoadjointL2_eq_zero
    {w : Lp ℂ 2 (volume : Measure ℝ)} (hw_pos : w ∈ posFreqL2) (hw_ne : w ≠ 0)
    {h : Lp ℂ 2 (volume : Measure ℝ)} (horth : ∀ g : AffGroup, ⟪affCoadjointL2 g w, h⟫_ℂ = 0) :
    h ∈ negFreqL2 := by
  let w_mk : ℝ → ℂ := (Lp.aestronglyMeasurable w).mk w
  let h_mk : ℝ → ℂ := (Lp.aestronglyMeasurable h).mk h
  have hw_ae : ⇑w =ᵐ[volume] w_mk := (Lp.aestronglyMeasurable w).ae_eq_mk
  have hh_ae : ⇑h =ᵐ[volume] h_mk := (Lp.aestronglyMeasurable h).ae_eq_mk
  have hw_meas : Measurable w_mk :=
    (Lp.aestronglyMeasurable w).stronglyMeasurable_mk.measurable
  have hh_meas : Measurable h_mk :=
    (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
  have hae_mul_zero : ∀ a : ℝ, 0 < a →
      ∀ᵐ lam : ℝ ∂volume, star (w_mk (a * lam)) * h_mk lam = 0 := by
    intro a ha
    have hqmp := quasiMeasurePreserving_scaleMul a ha.ne'
    have hw_dil_mem : MemLp (fun lam : ℝ ↦ w_mk (a * lam)) 2 volume := by
      have hm := (Lp.memLp (affCoadjointL2 ⟨a, ha, 0⟩ w)).const_smul
        (((a ^ (1 / 2 : ℝ))⁻¹ : ℝ) : ℂ)
      refine hm.ae_eq ?_
      filter_upwards [coeFn_affCoadjointL2 ⟨a, ha, 0⟩ w, ae_eq_comp_qmp hqmp hw_ae]
        with lam h1 h2
      dsimp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
      rw [h1, ← h2]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, ← mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.rpow_pos_of_pos ha _).ne',
        Complex.ofReal_one, one_mul]
    have hq_int : Integrable (fun lam : ℝ ↦ star (w_mk (a * lam)) * h_mk lam) volume :=
      hw_dil_mem.star.integrable_mul ((Lp.memLp h).ae_eq hh_ae)
    have hfour_zero : ∀ b : ℝ, 𝓕 (fun lam : ℝ ↦ star (w_mk (a * lam)) * h_mk lam) b = 0 := by
      intro b
      have h0 := horth ⟨a, ha, -b⟩
      rw [L2.inner_def] at h0
      have hcongr : (fun lam : ℝ ↦ ⟪affCoadjointL2 ⟨a, ha, -b⟩ w lam, h lam⟫_ℂ) =ᵐ[volume]
          fun lam : ℝ ↦ ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            ((Real.fourierChar (-inner ℝ lam b) : ℂ) *
              (star (w_mk (a * lam)) * h_mk lam)) := by
        filter_upwards [coeFn_affCoadjointL2 ⟨a, ha, -b⟩ w, ae_eq_comp_qmp hqmp hw_ae, hh_ae]
          with lam h1 h2 h3
        rw [RCLike.inner_apply, h1, h2, h3, map_mul, map_mul, Complex.conj_ofReal,
          ← Complex.exp_conj]
        have hexp : starRingEnd ℂ
            (-2 * (Real.pi : ℂ) * Complex.I * ((-b : ℝ) : ℂ) * (lam : ℂ)) =
            2 * (Real.pi : ℂ) * Complex.I * (-(b * lam) : ℝ) := by
          simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        have hchar : (Real.fourierChar (-inner ℝ lam b) : ℂ) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(b * lam) : ℝ)) := by
          have hin : -inner ℝ lam b = -(b * lam) := by rw [RCLike.inner_apply, conj_trivial]
          rw [hin, Real.fourierChar_apply]
          congr 1; push_cast; ring
        rw [hexp, hchar]
        change _ = _ * (_ * (starRingEnd ℂ (w_mk (a * lam)) * h_mk lam))
        ring
      rw [integral_congr_ae hcongr, integral_const_mul] at h0
      have hane : ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha _).ne'
      exact (mul_eq_zero.mp h0).resolve_left hane
    exact hq_int.ae_eq_zero_of_fourier_ae_eq_zero (Eventually.of_forall hfour_zero)
  let μ_pos : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun a lam ↦ ‖w_mk (a * lam)‖ₑ ^ 2 * ‖h_mk lam‖ₑ ^ 2
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    change Measurable fun p : ℝ × ℝ ↦ ‖w_mk (p.1 * p.2)‖ₑ ^ 2 * ‖h_mk p.2‖ₑ ^ 2
    exact (((hw_meas.comp measurable_mul).eNorm.pow_const 2).mul
      ((hh_meas.comp measurable_snd).eNorm.pow_const 2))
  have hrow_zero : ∀ a > (0 : ℝ), ∫⁻ lam : ℝ, Φ a lam ∂volume = 0 := by
    intro a ha
    have hae_z : (fun lam : ℝ ↦ Φ a lam) =ᵐ[volume] 0 := by
      filter_upwards [hae_mul_zero a ha] with lam h0
      rcases mul_eq_zero.mp h0 with hw0 | hh0
      · rw [star_eq_zero] at hw0; simp [Φ, hw0]
      · simp [Φ, hh0]
    exact (lintegral_congr_ae hae_z).trans lintegral_zero
  have htot : ∫⁻ a : ℝ, ∫⁻ lam : ℝ, Φ a lam ∂volume ∂μ_pos = 0 := by
    have hae_z : (fun a : ℝ ↦ ∫⁻ lam : ℝ, Φ a lam ∂volume) =ᵐ[μ_pos] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      exact hrow_zero a ha
    exact (lintegral_congr_ae hae_z).trans lintegral_zero
  rw [lintegral_lintegral_swap hΦ_meas.aemeasurable] at htot
  have hcol_zero : ∀ᵐ lam : ℝ ∂volume, ∫⁻ a : ℝ, Φ a lam ∂μ_pos = 0 :=
    (lintegral_eq_zero_iff' (Measurable.lintegral_prod_left hΦ_meas).aemeasurable).mp htot
  have hw_int_ne : ∫⁻ y : ℝ, (Ioi (0 : ℝ)).indicator (fun y ↦ ‖w_mk y‖ₑ ^ 2) y ∂volume ≠ 0 := by
    have hae_ind : (fun y : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun y ↦ ‖w_mk y‖ₑ ^ 2) y) =ᵐ[volume]
        fun y : ℝ ↦ ‖w y‖ₑ ^ 2 := by
      filter_upwards [hw_ae, mem_posFreqL2_iff.mp hw_pos] with y hy hy_neg
      by_cases hpos : 0 < y
      · simp [mem_Ioi.mpr hpos, hy]
      · simp [mem_Ioi.not.mpr hpos, hy_neg (not_lt.mp hpos)]
    rw [lintegral_congr_ae hae_ind]
    intro h0
    have heLp : eLpNorm w 2 volume = 0 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable w)]
      simp only [ENNReal.toReal_ofNat, one_div]
      have hcongr : (fun x : ℝ ↦ ‖w x‖ₑ ^ (2 : ℝ)) = fun x : ℝ ↦ ‖w x‖ₑ ^ (2 : ℕ) := by
        ext x; norm_cast
      rw [hcongr, h0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact hw_ne (norm_eq_zero.mp (by rw [Lp.norm_def, heLp, ENNReal.toReal_zero]))
  have hzero_at_zero : ∀ᵐ lam : ℝ ∂(volume : Measure ℝ), lam ≠ 0 := by rw [ae_iff]; simp
  rw [mem_negFreqL2_iff]
  filter_upwards [hcol_zero, hh_ae, hzero_at_zero] with lam hcol hh_eq hlam_ne hge
  have hlam_pos : 0 < lam := lt_of_le_of_ne hge hlam_ne.symm
  dsimp only [Φ] at hcol
  have hm_a : Measurable fun a : ℝ ↦ ‖w_mk (a * lam)‖ₑ ^ 2 := by fun_prop
  rw [lintegral_mul_const _ hm_a] at hcol
  have ha_ne : ∫⁻ a : ℝ, ‖w_mk (a * lam)‖ₑ ^ 2 ∂μ_pos ≠ 0 := by
    change ∫⁻ a in Ioi (0 : ℝ), ‖w_mk (a * lam)‖ₑ ^ 2 ∂volume ≠ 0
    rw [← lintegral_indicator measurableSet_Ioi]
    have hind_eq : (Ioi (0 : ℝ)).indicator (fun a : ℝ ↦ ‖w_mk (a * lam)‖ₑ ^ 2) =
        fun a : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ ‖w_mk y‖ₑ ^ 2) (lam * a) := by
      ext a
      have hiff : a ∈ Ioi (0 : ℝ) ↔ lam * a ∈ Ioi (0 : ℝ) :=
        ⟨fun ha ↦ mul_pos hlam_pos ha, fun hmul ↦ (mul_pos_iff_of_pos_left hlam_pos).mp hmul⟩
      by_cases ha : a ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ha, indicator_of_mem (hiff.mp ha), mul_comm]
      · rw [indicator_of_notMem ha, indicator_of_notMem (mt hiff.mpr ha)]
    have hm_ind : Measurable ((Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ ‖w_mk y‖ₑ ^ 2)) :=
      (hw_meas.eNorm.pow_const 2).indicator measurableSet_Ioi
    rw [hind_eq, AffGroup.lintegral_real_mul_left hlam_pos.ne' hm_ind, abs_inv,
      abs_of_pos hlam_pos]
    exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hlam_pos)) hw_int_ne
  have hh0 : ‖h_mk lam‖ₑ ^ 2 = 0 := (mul_eq_zero.mp hcol).resolve_left ha_ne
  rw [hh_eq]
  have hn0 : ‖h_mk lam‖ₑ = 0 := by
    rw [sq, mul_eq_zero] at hh0
    exact hh0.elim id id
  exact eNorm_eq_zero.mp hn0

instance instNontrivialPosFreqL2 : Nontrivial posFreqL2 := by
  have hm : MemLp ((Ioo (1 : ℝ) 2).indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 (volume : Measure ℝ) :=
    memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet (1 : ℂ)
      (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
  let f₀ : Lp ℂ 2 (volume : Measure ℝ) :=
    hm.toLp ((Ioo (1 : ℝ) 2).indicator (fun _ : ℝ ↦ (1 : ℂ)))
  have hf₀_mem : f₀ ∈ posFreqL2 := by
    rw [mem_posFreqL2_iff]
    filter_upwards [ae_of_ae_eq hm.coeFn_toLp] with lam hlam hle
    rw [hlam, indicator_of_notMem]
    rintro ⟨h1, _⟩
    linarith
  have hf₀_ne : (⟨f₀, hf₀_mem⟩ : posFreqL2) ≠ 0 := by
    intro h0
    have hval : f₀ = 0 := congrArg Subtype.val h0
    have hz : ⇑f₀ =ᵐ[volume] (0 : ℝ → ℂ) := by
      rw [hval]; exact Lp.coeFn_zero ℂ 2 volume
    have hae0 := hm.coeFn_toLp.symm.trans hz
    have hmeas0 : volume (Ioo (1 : ℝ) 2) = 0 := by
      rw [← lintegral_indicator_one measurableSet_Ioo]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hae0] with x hx
      by_cases h : x ∈ Ioo (1 : ℝ) 2 <;> simp [h] at hx ⊢
    rw [Real.volume_Ioo] at hmeas0
    norm_num at hmeas0
  exact ⟨⟨f₀, hf₀_mem⟩, 0, hf₀_ne⟩

/-- The positive-frequency co-adjoint subrepresentation $\hat{\rho}_2^+$ on $L^2(0, \infty)$ is
topologically irreducible (`epal-real-complex-tech.tex:963`). -/
theorem isTopIrreducible_affCoadjointPosL2 : affCoadjointPosL2.IsTopIrreducible := by
  rw [ContRepresentation.isTopIrreducible_iff]
  refine ⟨inferInstance, fun W hW_closed hW_inv ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · refine Or.inr ?_
    obtain ⟨w, hwW, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have : CompleteSpace W := hW_closed.completeSpace_coe
    have horth_bot : Wᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      have hu_orth : ∀ g : AffGroup, ⟪affCoadjointL2 g w.1, u.1⟫_ℂ = 0 := fun g ↦ by
        have h1 := (Submodule.mem_orthogonal W u).mp hu (affCoadjointPosL2 g w) (hW_inv g w hwW)
        rw [Submodule.coe_inner] at h1
        simpa [affCoadjointPosL2] using h1
      have hu_neg : u.1 ∈ negFreqL2 :=
        mem_negFreqL2_of_forall_inner_affCoadjointL2_eq_zero w.2
          (fun h0 ↦ hw_ne (Subtype.ext h0)) hu_orth
      have hu0 : u.1 = 0 := Submodule.disjoint_def.mp isCompl_posFreqL2_negFreqL2.disjoint u.1 u.2
        hu_neg
      exact Subtype.ext hu0
    have htop := congrArg Submodule.orthogonal horth_bot
    rw [Submodule.orthogonal_orthogonal, Submodule.bot_orthogonal_eq_top] at htop
    exact htop

/-- Unitary intertwining equivalence between `affQuasiRegHardyL2` on $H^2(\mathbb{R})$ and
`affCoadjointPosL2` on $L^2(0, \infty)$ induced by the Fourier transform. -/
def hardyToPosFreqEquiv : affQuasiRegHardyL2.Equiv affCoadjointPosL2 :=
  let e : hardySpaceL2 ≃ₗᵢ[ℂ] posFreqL2 :=
    { toFun := fun f ↦ ⟨𝓕 f.1, mem_hardySpaceL2_iff_fourier_mem_posFreqL2.mp f.2⟩
      invFun := fun g ↦ ⟨𝓕⁻ g.1, by
        rw [mem_hardySpaceL2_iff_fourier_mem_posFreqL2, FourierTransform.fourier_fourierInv_eq]
        exact g.2⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext ((Lp.fourierTransformₗᵢ ℝ ℂ).map_add f₁.1 f₂.1)
      map_smul' := fun c f ↦ Subtype.ext ((Lp.fourierTransformₗᵢ ℝ ℂ).map_smul c f.1)
      left_inv := fun f ↦ Subtype.ext ((Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply f.1)
      right_inv := fun g ↦ Subtype.ext ((Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply g.1)
      norm_map' := fun f ↦ Lp.norm_fourier_eq f.1 }
  { toContinuousLinearEquiv := e.toContinuousLinearEquiv
    isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun f ↦ Subtype.ext <| by
      change (𝓕 (Subtype.val (affQuasiRegHardyL2 g f)) : Lp ℂ 2 volume) =
        Subtype.val (affCoadjointPosL2 g (e f))
      simp only [affQuasiRegHardyL2, affCoadjointPosL2,
        ContRepresentation.coe_subrepresentation_apply]
      exact fourier_affQuasiRegL2 g f.1 }

/-- Unitary intertwining equivalence between `affQuasiRegAntiHardyL2` on $(H^2(\mathbb{R}))^\perp$
and `affCoadjointNegL2` on $L^2(-\infty, 0)$ induced by the Fourier transform. -/
def antiHardyToNegFreqEquiv : affQuasiRegAntiHardyL2.Equiv affCoadjointNegL2 :=
  let e : antiHardySpaceL2 ≃ₗᵢ[ℂ] negFreqL2 :=
    { toFun := fun f ↦ ⟨𝓕 f.1, mem_antiHardySpaceL2_iff_fourier_mem_negFreqL2.mp f.2⟩
      invFun := fun g ↦ ⟨𝓕⁻ g.1, by
        rw [mem_antiHardySpaceL2_iff_fourier_mem_negFreqL2,
          FourierTransform.fourier_fourierInv_eq]
        exact g.2⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext ((Lp.fourierTransformₗᵢ ℝ ℂ).map_add f₁.1 f₂.1)
      map_smul' := fun c f ↦ Subtype.ext ((Lp.fourierTransformₗᵢ ℝ ℂ).map_smul c f.1)
      left_inv := fun f ↦ Subtype.ext ((Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply f.1)
      right_inv := fun g ↦ Subtype.ext ((Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply g.1)
      norm_map' := fun f ↦ Lp.norm_fourier_eq f.1 }
  { toContinuousLinearEquiv := e.toContinuousLinearEquiv
    isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun f ↦ Subtype.ext <| by
      change (𝓕 (Subtype.val (affQuasiRegAntiHardyL2 g f)) : Lp ℂ 2 volume) =
        Subtype.val (affCoadjointNegL2 g (e f))
      simp only [affQuasiRegAntiHardyL2, affCoadjointNegL2,
        ContRepresentation.coe_subrepresentation_apply]
      exact fourier_affQuasiRegL2 g f.1 }

instance instNontrivialNegFreqL2 : Nontrivial negFreqL2 := by
  obtain ⟨u, v, huv⟩ := (inferInstance : Nontrivial posFreqL2)
  refine ⟨⟨reflectionL2 u.1, reflectionL2_mem_negFreqL2_iff.mpr u.2⟩,
    ⟨reflectionL2 v.1, reflectionL2_mem_negFreqL2_iff.mpr v.2⟩, fun heq ↦ huv ?_⟩
  exact Subtype.ext (reflectionL2.injective (congrArg Subtype.val heq))

/-- The negative-frequency co-adjoint subrepresentation $\hat{\rho}_2^-$ on $L^2(-\infty, 0)$ is
topologically irreducible (`epal-real-complex-tech.tex:963`). -/
theorem isTopIrreducible_affCoadjointNegL2 : affCoadjointNegL2.IsTopIrreducible := by
  let J_sub : posFreqL2 ≃ₗᵢ[ℂ] negFreqL2 :=
    { toFun := fun f ↦ ⟨reflectionL2 f.1, reflectionL2_mem_negFreqL2_iff.mpr f.2⟩
      invFun := fun g ↦ ⟨reflectionL2 g.1, by
        have h := reflectionL2_mem_negFreqL2_iff (f := reflectionL2 g.1)
        rw [reflectionL2_reflectionL2] at h
        exact h.mp g.2⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (reflectionL2.map_add f₁.1 f₂.1)
      map_smul' := fun c f ↦ Subtype.ext (reflectionL2.map_smul c f.1)
      left_inv := fun f ↦ Subtype.ext (reflectionL2_reflectionL2 f.1)
      right_inv := fun g ↦ Subtype.ext (reflectionL2_reflectionL2 g.1)
      norm_map' := fun f ↦ reflectionL2.norm_map f.1 }
  rw [ContRepresentation.isTopIrreducible_iff]
  refine ⟨inferInstance, fun W hW_closed hW_inv ↦ ?_⟩
  let W' : Submodule ℂ posFreqL2 := W.comap J_sub.toLinearEquiv.toLinearMap
  have hW'_closed : IsClosed (W' : Set posFreqL2) := hW_closed.preimage J_sub.continuous
  have hW'_inv : ∀ g : AffGroup, ∀ u ∈ W', affCoadjointPosL2 g u ∈ W' := by
    intro g u hu
    change J_sub (affCoadjointPosL2 g u) ∈ W
    have hswap : J_sub (affCoadjointPosL2 g u) =
        affCoadjointNegL2 (AffGroup.reflectAut g) (J_sub u) := by
      refine Subtype.ext ?_
      change reflectionL2 ((affCoadjointPosL2 g u : posFreqL2) : Lp ℂ 2 volume) =
        ((affCoadjointNegL2 (AffGroup.reflectAut g) (J_sub u) : negFreqL2) : Lp ℂ 2 volume)
      simp only [affCoadjointPosL2, affCoadjointNegL2,
        ContRepresentation.coe_subrepresentation_apply]
      exact (affCoadjointL2_reflectAut_reflectionL2 g u.1).symm
    rw [hswap]
    exact hW_inv (AffGroup.reflectAut g) (J_sub u) hu
  rcases isTopIrreducible_affCoadjointPosL2.eq_bot_or_eq_top hW'_closed hW'_inv with hbot | htop
  · refine Or.inl ((Submodule.eq_bot_iff W).mpr fun v hv ↦ ?_)
    have hv' : J_sub.symm v ∈ W' := by change J_sub (J_sub.symm v) ∈ W; simp [hv]
    rw [hbot, Submodule.mem_bot] at hv'
    simpa using congrArg J_sub hv'
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun v ↦ ?_)
    have hv' : J_sub.symm v ∈ W' := by rw [htop]; trivial
    change J_sub (J_sub.symm v) ∈ W at hv'
    simpa using hv'

/-- The Hardy subrepresentation $\rho_2^+$ on $H^2(\mathbb{R})$ is topologically irreducible. -/
theorem isTopIrreducible_affQuasiRegHardyL2 : affQuasiRegHardyL2.IsTopIrreducible :=
  hardyToPosFreqEquiv.isTopIrreducible_iff.mpr isTopIrreducible_affCoadjointPosL2

theorem nontrivial_hardySpaceL2 : Nontrivial hardySpaceL2 :=
  (ContRepresentation.isTopIrreducible_iff.mp isTopIrreducible_affQuasiRegHardyL2).1

/-- The anti-Hardy subrepresentation $\rho_2^-$ on $(H^2(\mathbb{R}))^\perp$ is topologically
irreducible. -/
theorem isTopIrreducible_affQuasiRegAntiHardyL2 : affQuasiRegAntiHardyL2.IsTopIrreducible :=
  antiHardyToNegFreqEquiv.isTopIrreducible_iff.mpr isTopIrreducible_affCoadjointNegL2

theorem nontrivial_antiHardySpaceL2 : Nontrivial antiHardySpaceL2 :=
  (ContRepresentation.isTopIrreducible_iff.mp isTopIrreducible_affQuasiRegAntiHardyL2).1

/-- Classical $H^2(\mathbb{R})$ is an irreducible generalized Hardy space for `affQuasiRegL2`
(Example 3.3, `epal-real-complex-tech.tex:887-895`). -/
theorem isIrreducibleHardySubspace_hardySpaceL2 :
    IsIrreducibleHardySubspace affQuasiRegL2 hardySpaceL2 :=
  ⟨Lp.isClosed_paleyWienerSubmodule _,
    ⟨fun g _ hf ↦ affQuasiRegL2_mem_hardySpaceL2 g hf, isTopIrreducible_affQuasiRegHardyL2⟩⟩

/-- Complementary $(H^2(\mathbb{R}))^\perp$ is also an irreducible generalized Hardy space for
`affQuasiRegL2`. -/
theorem isIrreducibleHardySubspace_antiHardySpaceL2 :
    IsIrreducibleHardySubspace affQuasiRegL2 antiHardySpaceL2 :=
  ⟨Lp.isClosed_paleyWienerSubmodule _,
    ⟨fun g _ hf ↦ affQuasiRegL2_mem_antiHardySpaceL2 g hf,
      isTopIrreducible_affQuasiRegAntiHardyL2⟩⟩

/-- Every bounded linear operator intertwining `affCoadjointPosL2` and `affCoadjointNegL2` is
zero; in particular, $\hat{\rho}_2^+$ and $\hat{\rho}_2^-$ are not unitarily equivalent
(`epal-real-complex-tech.tex:968-974`). -/
theorem intertwiner_posFreq_negFreq_eq_zero (S : posFreqL2 →L[ℂ] negFreqL2)
    (hS : ∀ (g : AffGroup) (u : posFreqL2),
      S (affCoadjointPosL2 g u) = affCoadjointNegL2 g (S u)) :
    S = 0 := by
  ext u : 1
  let w_mk : ℝ → ℂ := (Lp.aestronglyMeasurable u.1).mk u.1
  let s_mk : ℝ → ℂ := (Lp.aestronglyMeasurable (S u).1).mk (S u).1
  let a_mk : ℝ → ℂ := (Lp.aestronglyMeasurable (S.adjoint (S u)).1).mk (S.adjoint (S u)).1
  have hw_ae : ⇑u.1 =ᵐ[volume] w_mk := (Lp.aestronglyMeasurable u.1).ae_eq_mk
  have hs_ae : ⇑(S u).1 =ᵐ[volume] s_mk := (Lp.aestronglyMeasurable (S u).1).ae_eq_mk
  have ha_ae : ⇑(S.adjoint (S u)).1 =ᵐ[volume] a_mk :=
    (Lp.aestronglyMeasurable (S.adjoint (S u)).1).ae_eq_mk
  let F : ℝ → ℂ := fun lam ↦ star (w_mk lam) * a_mk lam - star (s_mk lam) * s_mk lam
  have hF_int : Integrable F volume :=
    ((Lp.memLp u.1).ae_eq hw_ae).star.integrable_mul
      ((Lp.memLp (S.adjoint (S u)).1).ae_eq ha_ae) |>.sub
      (((Lp.memLp (S u).1).ae_eq hs_ae).star.integrable_mul
        ((Lp.memLp (S u).1).ae_eq hs_ae))
  have hF_four : ∀ b : ℝ, 𝓕 F b = 0 := by
    intro b
    let g : AffGroup := ⟨1, one_pos, -b⟩
    have hint : ⟪S (affCoadjointPosL2 g u), S u⟫_ℂ = ⟪affCoadjointNegL2 g (S u), S u⟫_ℂ := by
      rw [hS g u]
    rw [← ContinuousLinearMap.adjoint_inner_right, Submodule.coe_inner, Submodule.coe_inner] at hint
    simp only [affCoadjointPosL2, affCoadjointNegL2,
      ContRepresentation.coe_subrepresentation_apply] at hint
    rw [L2.inner_def, L2.inner_def, ← sub_eq_zero, ← integral_sub
      (L2.integrable_inner _ _) (L2.integrable_inner _ _)] at hint
    have hcongr : (fun lam : ℝ ↦ ⟪affCoadjointL2 g u.1 lam, (S.adjoint (S u)).1 lam⟫_ℂ -
        ⟪affCoadjointL2 g (S u).1 lam, (S u).1 lam⟫_ℂ) =ᵐ[volume]
        fun lam : ℝ ↦ (Real.fourierChar (-inner ℝ lam b) : ℂ) * F lam := by
      filter_upwards [coeFn_affCoadjointL2 g u.1, coeFn_affCoadjointL2 g (S u).1,
        hw_ae, hs_ae, ha_ae] with lam h1 h2 hw hs ha
      have hg_sc : g.scale = 1 := rfl
      have hg_sh : g.shift = -b := rfl
      have hexp : starRingEnd ℂ (-2 * (Real.pi : ℂ) * Complex.I * ((-b : ℝ) : ℂ) * (lam : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * (-(b * lam) : ℝ) := by
        simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      have hchar : (Real.fourierChar (-inner ℝ lam b) : ℂ) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(b * lam) : ℝ)) := by
        have hin : -inner ℝ lam b = -(b * lam) := by rw [RCLike.inner_apply, conj_trivial]
        rw [hin, Real.fourierChar_apply]
        congr 1; push_cast; ring
      rw [RCLike.inner_apply, RCLike.inner_apply, h1, h2, hg_sc, hg_sh]
      simp only [one_mul, Real.one_rpow, Complex.ofReal_one, hw, hs, ha]
      rw [map_mul, map_mul, ← Complex.exp_conj, hexp, hchar]
      change _ = _ * (starRingEnd ℂ (w_mk lam) * a_mk lam - starRingEnd ℂ (s_mk lam) * s_mk lam)
      ring
    rw [integral_congr_ae hcongr] at hint
    exact hint
  have hF_ae := hF_int.ae_eq_zero_of_fourier_ae_eq_zero (Eventually.of_forall hF_four)
  have hs_zero : (S u).1 = 0 := by
    refine Lp.ext ?_
    filter_upwards [hF_ae, hw_ae, hs_ae, mem_posFreqL2_iff.mp u.2,
      mem_negFreqL2_iff.mp (S u).2, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
      with lam hF0 hw hs hu_pos hs_neg h0
    rw [h0, Pi.zero_apply]
    rcases le_total lam 0 with hle | hge
    · have hw0 : w_mk lam = 0 := by rw [← hw]; exact hu_pos hle
      dsimp only [F] at hF0
      rw [hw0, star_zero, zero_mul, zero_sub, Pi.zero_apply, neg_eq_zero, mul_eq_zero,
        star_eq_zero] at hF0
      rw [hs]; exact hF0.elim id id
    · exact hs_neg hge
  exact Subtype.ext hs_zero

/-- Every bounded linear operator intertwining `affQuasiRegHardyL2` and `affQuasiRegAntiHardyL2`
is zero. -/
theorem intertwiner_hardy_antiHardy_eq_zero (S : hardySpaceL2 →L[ℂ] antiHardySpaceL2)
    (hS : ∀ (g : AffGroup) (f : hardySpaceL2),
      S (affQuasiRegHardyL2 g f) = affQuasiRegAntiHardyL2 g (S f)) :
    S = 0 := by
  let S' : posFreqL2 →L[ℂ] negFreqL2 :=
    antiHardyToNegFreqEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (S.comp hardyToPosFreqEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hS' : ∀ (g : AffGroup) (u : posFreqL2),
      S' (affCoadjointPosL2 g u) = affCoadjointNegL2 g (S' u) := by
    intro g u
    have h1 := congrFun (congrArg DFunLike.coe (hardyToPosFreqEquiv.symm.isIntertwining' g)) u
    have h2 := congrFun (congrArg DFunLike.coe (antiHardyToNegFreqEquiv.isIntertwining' g))
      (S (hardyToPosFreqEquiv.symm.toContinuousLinearEquiv u))
    dsimp [S'] at h1 h2 ⊢
    rw [h1, hS g _, h2]
  have hzero := intertwiner_posFreq_negFreq_eq_zero S' hS'
  ext f : 1
  have hf := congrFun (congrArg DFunLike.coe hzero) (hardyToPosFreqEquiv.toContinuousLinearEquiv f)
  dsimp [S'] at hf
  have hcancel : hardyToPosFreqEquiv.symm.toContinuousLinearEquiv
      (hardyToPosFreqEquiv.toContinuousLinearEquiv f) = f :=
    hardyToPosFreqEquiv.toContinuousLinearEquiv.symm_apply_apply f
  rw [hcancel] at hf
  exact antiHardyToNegFreqEquiv.toContinuousLinearEquiv.injective (by simpa using hf)

/-- **Proposition 3.6** (`\label{pr:fourier-decompos}`, `\label{eq:fourier}`): The unitary Fourier
transform $\mathcal{F}$ on $L^2(\mathbb{R})$ maps the irreducible `affQuasiRegL2`-invariant
subspaces $H^2(\mathbb{R})$ and $(H^2(\mathbb{R}))^\perp$ onto the irreducible
`affCoadjointL2`-invariant subspaces $L^2(0, \infty)$ and $L^2(-\infty, 0)$, respectively, with
orthogonal direct sum decomposition $L^2(\mathbb{R}) = H^2(\mathbb{R}) \oplus
(H^2(\mathbb{R}))^\perp$. -/
theorem fourier_maps_hardy_decomposition :
    IsIrreducibleHardySubspace affQuasiRegL2 hardySpaceL2 ∧
      IsIrreducibleHardySubspace affQuasiRegL2 antiHardySpaceL2 ∧
      IsIrreducibleHardySubspace affCoadjointL2 posFreqL2 ∧
      IsIrreducibleHardySubspace affCoadjointL2 negFreqL2 ∧
      hardySpaceL2.map (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearEquiv.toLinearMap = posFreqL2 ∧
      antiHardySpaceL2.map (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearEquiv.toLinearMap = negFreqL2 ∧
      antiHardySpaceL2 = hardySpaceL2ᗮ ∧
      IsCompl hardySpaceL2 antiHardySpaceL2 := by
  refine ⟨isIrreducibleHardySubspace_hardySpaceL2,
    isIrreducibleHardySubspace_antiHardySpaceL2,
    ⟨isClosed_posFreqL2, ⟨fun g _ hf ↦ affCoadjointL2_mem_posFreqL2 g hf,
      isTopIrreducible_affCoadjointPosL2⟩⟩,
    ⟨isClosed_negFreqL2, ⟨fun g _ hf ↦ affCoadjointL2_mem_negFreqL2 g hf,
      isTopIrreducible_affCoadjointNegL2⟩⟩,
    ?_, ?_, antiHardySpaceL2_eq_hardySpaceL2_orthogonal, isCompl_hardySpaceL2_antiHardySpaceL2⟩
  · ext h
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      mem_hardySpaceL2_iff_fourier_mem_posFreqL2]
    exact ⟨by rintro ⟨f, hf, rfl⟩; exact hf,
      fun hh ↦ ⟨(Lp.fourierTransformₗᵢ ℝ ℂ).symm h, by
        have hfg : (𝓕 ((Lp.fourierTransformₗᵢ ℝ ℂ).symm h) : Lp ℂ 2 volume) = h :=
          (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply h
        rwa [hfg], (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply h⟩⟩
  · ext h
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      mem_antiHardySpaceL2_iff_fourier_mem_negFreqL2]
    exact ⟨by rintro ⟨f, hf, rfl⟩; exact hf,
      fun hh ↦ ⟨(Lp.fourierTransformₗᵢ ℝ ℂ).symm h, by
        have hfg : (𝓕 ((Lp.fourierTransformₗᵢ ℝ ℂ).symm h) : Lp ℂ 2 volume) = h :=
          (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply h
        rwa [hfg], (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply h⟩⟩

/-- Strong (joint) continuity of the co-adjoint representation `affCoadjointL2` on
`AffGroup × L²(ℝ)`. -/
theorem isJointlyContinuous_affCoadjointL2 : affCoadjointL2.IsJointlyContinuous := by
  have hschwartz : ∀ φ : SchwartzMap ℝ ℂ,
      ContinuousAt (fun g : AffGroup ↦ affCoadjointL2 g (φ.toLp 2 volume)) 1 := by
    intro φ
    let φ₂ : Lp ℂ 2 (volume : Measure ℝ) := φ.toLp 2 volume
    change ContinuousAt (fun g : AffGroup ↦ affCoadjointL2 g φ₂) 1
    rw [isUnitary_affCoadjointL2.continuousAt_one_iff_re_inner]
    refine RCLike.continuous_re.continuousAt.comp ?_
    let F : AffGroup → ℝ → ℂ := fun g lam ↦
      ⟪((g.scale ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (g.shift : ℂ) * (lam : ℂ)) *
        φ (g.scale * lam), φ lam⟫_ℂ
    let B : ℝ → ℝ := fun lam ↦ 2 * ‖φ.toBoundedContinuousFunction‖ * ‖φ lam‖
    have hU : {g : AffGroup | g.scale < 4} ∈ 𝓝 (1 : AffGroup) :=
      (isOpen_gt' (4 : ℝ)).preimage AffGroup.continuous_scale |>.mem_nhds (by simp)
    have h_eq : (fun g : AffGroup ↦ ⟪affCoadjointL2 g φ₂, φ₂⟫_ℂ) =ᶠ[𝓝 1]
        fun g : AffGroup ↦ ∫ lam : ℝ, F g lam := Eventually.of_forall fun g ↦ by
      change ⟪affCoadjointL2 g φ₂, φ₂⟫_ℂ = ∫ lam : ℝ, F g lam
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_affCoadjointL2 g φ₂,
        ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero)
          (φ.coeFn_toLp 2 volume),
        φ.coeFn_toLp 2 volume] with lam h1 h2 h3
      rw [h1, h2, h3]
    have hF_meas : ∀ g : AffGroup, AEStronglyMeasurable (F g) volume := fun g ↦ by
      have hc₁ : Continuous fun lam : ℝ ↦
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (g.shift : ℂ) * (lam : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hc₂ : Continuous fun lam : ℝ ↦ φ (g.scale * lam) :=
        φ.continuous.comp (continuous_const.mul continuous_id)
      exact
        (Continuous.inner ((continuous_const.mul hc₁).mul hc₂) φ.continuous).aestronglyMeasurable
    have hF_cont_g : ∀ lam : ℝ, Continuous fun g : AffGroup ↦ F g lam := fun lam ↦ by
      have hg₁ : Continuous fun g : AffGroup ↦ ((g.scale ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp
          (AffGroup.continuous_scale.rpow_const fun _ ↦ Or.inr (by positivity))
      have hg₂ : Continuous fun g : AffGroup ↦
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (g.shift : ℂ) * (lam : ℂ)) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp AffGroup.continuous_shift)).mul
            continuous_const)
      have hg₃ : Continuous fun g : AffGroup ↦ φ (g.scale * lam) :=
        φ.continuous.comp (AffGroup.continuous_scale.mul continuous_const)
      exact Continuous.inner ((hg₁.mul hg₂).mul hg₃) continuous_const
    have h_lim : Tendsto (fun g : AffGroup ↦ ∫ lam : ℝ, F g lam) (𝓝 1)
        (𝓝 (∫ lam : ℝ, F 1 lam)) := by
      refine tendsto_integral_filter_of_dominated_convergence B
        (Eventually.of_forall hF_meas) ?_ (φ.integrable.norm.const_mul _)
        (Eventually.of_forall fun lam ↦ (hF_cont_g lam).tendsto 1)
      filter_upwards [hU] with g hg
      refine Eventually.of_forall fun lam ↦ ?_
      have hsc : g.scale ^ (1 / 2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_eq_rpow]
        have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
        exact (Real.sqrt_le_sqrt hg.le).trans_eq (by rw [h4, Real.sqrt_sq (by positivity)])
      have hexp : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑g.shift * ↑lam)‖ = 1 := by
        have heq : -2 * (Real.pi : ℂ) * Complex.I * (g.shift : ℂ) * (lam : ℂ) =
            ((-2 * Real.pi * g.shift * lam : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      calc
        ‖F g lam‖ ≤ ‖((g.scale ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑g.shift * ↑lam) *
            φ (g.scale * lam)‖ * ‖φ lam‖ := norm_inner_le_norm _ _
        _ = g.scale ^ (1 / 2 : ℝ) * ‖φ (g.scale * lam)‖ * ‖φ lam‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
              (Real.rpow_nonneg g.scale_pos.le _), hexp, mul_one]
        _ ≤ 2 * ‖φ.toBoundedContinuousFunction‖ * ‖φ lam‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hsc (φ.toBoundedContinuousFunction.norm_coe_le_norm (g.scale * lam))
                (norm_nonneg _) (by positivity)) (norm_nonneg _)
    have h_one : ∫ lam : ℝ, F 1 lam = ⟪affCoadjointL2 1 φ₂, φ₂⟫_ℂ :=
      (h_eq.self_of_nhds).symm
    rw [ContinuousAt, ← h_one]
    exact h_lim.congr' h_eq.symm
  refine isUnitary_affCoadjointL2.isJointlyContinuous_of_continuousAt_one fun f ↦ ?_
  rw [ContinuousAt, map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    Metric.tendsto_nhds]
  intro ε hε
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top f
  obtain ⟨u, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hdense (ε / 3) (by positivity)
  let φ₂ : Lp ℂ 2 (volume : Measure ℝ) := φ.toLp 2 volume
  change dist f φ₂ < ε / 3 at hdist
  rw [dist_eq_norm] at hdist
  have hφ_ev := Metric.tendsto_nhds.mp (hschwartz φ).tendsto (ε / 3) (by positivity)
  filter_upwards [hφ_ev] with g hφg
  change dist (affCoadjointL2 g φ₂) (affCoadjointL2 1 φ₂) < ε / 3 at hφg
  simp only [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    dist_eq_norm] at hφg ⊢
  calc
    ‖affCoadjointL2 g f - f‖
      = ‖affCoadjointL2 g (f - φ₂) + (affCoadjointL2 g φ₂ - φ₂) + (φ₂ - f)‖ := by
          congr 1; rw [map_sub]; abel
    _ ≤ ‖affCoadjointL2 g (f - φ₂)‖ + ‖affCoadjointL2 g φ₂ - φ₂‖ + ‖φ₂ - f‖ := norm_add₃_le
    _ = ‖f - φ₂‖ + ‖affCoadjointL2 g φ₂ - φ₂‖ + ‖f - φ₂‖ := by
          rw [isUnitary_affCoadjointL2.norm_map, norm_sub_rev φ₂ f]
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hdist hφg) hdist
    _ = ε := by ring

/-- Strong (joint) continuity of the quasi-regular representation `affQuasiRegL2` on
`AffGroup × L²(ℝ)`. -/
theorem isJointlyContinuous_affQuasiRegL2 : affQuasiRegL2.IsJointlyContinuous := by
  let e : affQuasiRegL2.Equiv affCoadjointL2 :=
    { toContinuousLinearEquiv := (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv
      isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun f ↦ fourier_affQuasiRegL2 g f }
  exact e.isJointlyContinuous_iff.mpr isJointlyContinuous_affCoadjointL2

/-- Strong (joint) continuity of the Hardy subrepresentation `affQuasiRegHardyL2`. -/
theorem isJointlyContinuous_affQuasiRegHardyL2 : affQuasiRegHardyL2.IsJointlyContinuous :=
  isJointlyContinuous_affQuasiRegL2.subrepresentation hardySpaceL2
    fun g _ hf ↦ affQuasiRegL2_mem_hardySpaceL2 g hf

/-- Strong (joint) continuity of the anti-Hardy subrepresentation `affQuasiRegAntiHardyL2`. -/
theorem isJointlyContinuous_affQuasiRegAntiHardyL2 : affQuasiRegAntiHardyL2.IsJointlyContinuous :=
  isJointlyContinuous_affQuasiRegL2.subrepresentation antiHardySpaceL2
    fun g _ hf ↦ affQuasiRegL2_mem_antiHardySpaceL2 g hf

end Papers.arxiv_1209_5072
