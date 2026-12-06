module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "The Real and Complex
   Techniques in Harmonic Analysis from the Point of View of Covariant Transform",
   arXiv:1209.5072, https://arxiv.org/abs/1209.5072. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_1209_5072.Composition

/-!
# Hilbert Transform Characterizations and Non-Tangential Boundary Limits

This module formalizes the second half of Section 7 (`sec:comp-covar-transfr`: Examples 7.7 and
7.9, Proposition 7.8 `pr:Hilbert-transf-charact`, Proposition 7.11 `pr:nt-limit`, Lemma 7.12
`eq:fiducial-from-wavelet`, and Remark 7.13) of Vladimir V. Kisil, *The Real and Complex
Techniques in Harmonic Analysis from the Point of View of Covariant Transform* (`arXiv:1209.5072`).

## Main declarations

* `Papers.arxiv_1209_5072.hilbertTransform_eq_hardy_sub_antiHardy`,
  `Papers.arxiv_1209_5072.hilbertTransform_commutes_affQuasiRegL2`,
  `Papers.arxiv_1209_5072.hilbertTransform_anticommutes_reflectionL2`,
  `Papers.arxiv_1209_5072.eq_smul_hilbertTransform_iff`: Proposition 7.8
  (`pr:Hilbert-transf-charact`) proving that bounded operators on $L^2(\mathbb{R})$ commuting with
  `affQuasiRegL2` and anticommuting with `reflectionL2` are uniquely the scalar multiples of
  `MeasureTheory.hilbertTransform`.
* `Papers.arxiv_1209_5072.diracFiducial`, `Papers.arxiv_1209_5072.hilbertReconVec`,
  `Papers.arxiv_1209_5072.hardyPairingAff_slice_dirac_hilbertReconVec`: Example 7.7
  (`eq:hilbert-transform`) realizing the truncated principal-value Hilbert integral via the Dirac
  fiducial functional and Hardy pairing.
* `Papers.arxiv_1209_5072.poissonWaveletL2`, `Papers.arxiv_1209_5072.conjPoissonWaveletL2`,
  `Papers.arxiv_1209_5072.poissonSliceL2`, `Papers.arxiv_1209_5072.conjPoissonSliceL2`,
  `Papers.arxiv_1209_5072.tendsto_conjPoissonSliceL2_hilbertTransform`: Example 7.9
  (`ex:hilbert-trans-analytic`, `eq:hilbert-trans-analytic`) proving $L^2(\mathbb{R})$ convergence
  of the conjugate-Poisson boundary slice to `MeasureTheory.hilbertTransform`.
* `Papers.arxiv_1209_5072.BUCReal`, `Papers.arxiv_1209_5072.affQuasiRegBUC`,
  `Papers.arxiv_1209_5072.tendsto_nontangential_covariantTransform_BUC`,
  `Papers.arxiv_1209_5072.l1FiducialBUC`,
  `Papers.arxiv_1209_5072.tendsto_nontangential_l1FiducialBUC`,
  `Papers.arxiv_1209_5072.tendsto_nontangential_poissonKernel_BUC`: Proposition 7.11
  (`pr:nt-limit`), Lemma 7.12 (`eq:fiducial-from-wavelet`), and Remark 7.13 on non-tangential
  boundary limits on bounded uniformly continuous functions.

## Source correspondence

* `sec:comp-covar-transfr` (`epal-real-complex-tech.tex:2157-2410`): `eq:hilbert-transform`,
  `pr:Hilbert-transf-charact`, `ex:hilbert-trans-analytic`, `eq:hilbert-trans-analytic`,
  `pr:nt-limit`, `eq:zero-limit-fiducial`, `eq:fiducial-from-wavelet`.
-/

public section

noncomputable section

namespace Papers.arxiv_1209_5072

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real FourierTransform ComplexConjugate InnerProductSpace
  BoundedContinuousFunction

/-! ### Section 7.5: Proposition 7.8 (`pr:Hilbert-transf-charact`) and Examples 7.7–7.9 -/

/-- Decomposition $\mathcal{H} = -i P_{H^2} + i P_{(H^2)^\perp}$ of the canonical Hilbert transform
`MeasureTheory.hilbertTransform` on $L^2(\mathbb{R})$ (`epal-real-complex-tech.tex:2195-2196`). -/
theorem hilbertTransform_eq_hardy_sub_antiHardy :
    MeasureTheory.hilbertTransform =
      (-Complex.I) • Lp.paleyWienerProj (Ioi (0 : ℝ)) +
        Complex.I • Lp.paleyWienerProj (Iio (0 : ℝ)) := by
  ext f : 1
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change (𝓕 (MeasureTheory.hilbertTransform f) : Lp ℂ 2 volume) =
    𝓕 (((-Complex.I) • Lp.paleyWienerProj (Ioi (0 : ℝ)) +
      Complex.I • Lp.paleyWienerProj (Iio (0 : ℝ))) f)
  rw [MeasureTheory.hilbertTransform_def, TauCeti.fourier_rieszTransform]
  refine Lp.ext ?_
  have hne0 : ∀ᵐ lam : ℝ ∂volume, lam ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ))
      (𝓕 f : Lp ℂ 2 volume),
    TauCeti.coeFn_rieszSymbolLp (1 : ℝ),
    fourier_intertwining_affQuasiRegL2 (-Complex.I) Complex.I f, hne0]
    with lam hsmul hsym hrhs hne
  rw [hsmul, Pi.smul_apply', hsym, smul_eq_mul, hrhs, TauCeti.rieszSymbol_apply]
  simp only [RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_of_neg hlt, indicator_of_notMem (not_lt.mpr hlt.le),
      indicator_of_mem (mem_Iio.mpr hlt), div_neg, div_self hne]
    simp
  · rw [abs_of_pos hgt, indicator_of_mem (mem_Ioi.mpr hgt),
      indicator_of_notMem (not_lt.mpr hgt.le), div_self hne]
    simp

theorem hilbertTransform_commutes_affQuasiRegL2 (g : AffGroup) :
    MeasureTheory.hilbertTransform.comp (affQuasiRegL2 g) =
      (affQuasiRegL2 g).comp MeasureTheory.hilbertTransform := by
  rw [hilbertTransform_eq_hardy_sub_antiHardy]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    paleyWienerProj_commutes_affQuasiRegL2_Ioi, paleyWienerProj_commutes_affQuasiRegL2_Iio]

private lemma reflectionL2_paleyWienerProj_Ioi (f : Lp ℂ 2 (volume : Measure ℝ)) :
    reflectionL2 (Lp.paleyWienerProj (Ioi (0 : ℝ)) f) =
      Lp.paleyWienerProj (Iio (0 : ℝ)) (reflectionL2 f) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change (𝓕 (reflectionL2 (Lp.paleyWienerProj (Ioi (0 : ℝ)) f)) : Lp ℂ 2 volume) =
    𝓕 (Lp.paleyWienerProj (Iio (0 : ℝ)) (reflectionL2 f))
  rw [fourier_reflectionL2]
  have hfour_refl :=
    Lp.coeFn_fourier_paleyWienerProj (Ω := Iio (0 : ℝ)) measurableSet_Iio (reflectionL2 f)
  rw [fourier_reflectionL2 f] at hfour_refl
  refine Lp.ext ?_
  filter_upwards [coeFn_reflectionL2 (𝓕 (Lp.paleyWienerProj (Ioi (0 : ℝ)) f)),
    ae_eq_comp_qmp quasiMeasurePreserving_neg_real
      (Lp.coeFn_fourier_paleyWienerProj measurableSet_Ioi f),
    hfour_refl,
    coeFn_reflectionL2 (𝓕 f)] with lam h1 h2 h3 h5
  rw [h1, h2, h3]
  by_cases hneg : lam < 0
  · have hpos : 0 < -lam := neg_pos.mpr hneg
    rw [indicator_of_mem (mem_Ioi.mpr hpos), indicator_of_mem (mem_Iio.mpr hneg), h5]
  · have hnot_neg : lam ∉ Iio (0 : ℝ) := hneg
    have hnot_pos : -lam ∉ Ioi (0 : ℝ) := fun hm ↦ hneg (neg_pos.mp hm)
    rw [indicator_of_notMem hnot_pos, indicator_of_notMem hnot_neg]

private lemma reflectionL2_paleyWienerProj_Iio (f : Lp ℂ 2 (volume : Measure ℝ)) :
    reflectionL2 (Lp.paleyWienerProj (Iio (0 : ℝ)) f) =
      Lp.paleyWienerProj (Ioi (0 : ℝ)) (reflectionL2 f) := by
  have h := reflectionL2_paleyWienerProj_Ioi (reflectionL2 f)
  rw [reflectionL2_reflectionL2] at h
  have h2 := congrArg reflectionL2 h
  rw [reflectionL2_reflectionL2] at h2
  exact h2.symm

/-- Anticommutation $\mathcal{H} J = -J \mathcal{H}$ between `MeasureTheory.hilbertTransform` and
spatial reflection `reflectionL2` (`epal-real-complex-tech.tex:2191`). -/
theorem hilbertTransform_anticommutes_reflectionL2 :
    MeasureTheory.hilbertTransform.comp reflectionL2.toLinearIsometry.toContinuousLinearMap =
      -reflectionL2.toLinearIsometry.toContinuousLinearMap.comp MeasureTheory.hilbertTransform := by
  ext f : 1
  change MeasureTheory.hilbertTransform (reflectionL2 f) =
    -reflectionL2 (MeasureTheory.hilbertTransform f)
  rw [hilbertTransform_eq_hardy_sub_antiHardy]
  simp only [add_apply, smul_apply, map_add, map_smul,
    reflectionL2_paleyWienerProj_Ioi, reflectionL2_paleyWienerProj_Iio]
  rw [neg_smul, neg_smul]
  abel

/-- **Proposition 7.8 (`pr:Hilbert-transf-charact`, `epal-real-complex-tech.tex:2199-2206`)**: A
bounded linear operator $T : L^2(\mathbb{R}) \to_L L^2(\mathbb{R})$ commutes with
`affQuasiRegL2` and anticommutes with `reflectionL2` if and only if $T = c \mathcal{H}$ for a
unique constant $c \in \mathbb{C}$. -/
theorem eq_smul_hilbertTransform_iff
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    ((∀ g : AffGroup, T.comp (affQuasiRegL2 g) = (affQuasiRegL2 g).comp T) ∧
      T.comp reflectionL2.toLinearIsometry.toContinuousLinearMap =
        -reflectionL2.toLinearIsometry.toContinuousLinearMap.comp T) ↔
      ∃! c : ℂ, T = c • MeasureTheory.hilbertTransform := by
  constructor
  · rintro ⟨hcomm, hanti⟩
    obtain ⟨⟨k₁, k₂⟩, hT, hk_uniq⟩ :=
      (intertwining_affQuasiRegL2_eq_hardy_antiHardy_smul T).mp hcomm
    have := nontrivial_hardySpaceL2
    obtain ⟨u1, hu1_ne⟩ := exists_ne (0 : hardySpaceL2)
    have hJu1_mem : reflectionL2 u1.1 ∈ antiHardySpaceL2 := by
      rw [mem_antiHardySpaceL2_iff_fourier_mem_negFreqL2, fourier_reflectionL2,
        reflectionL2_mem_negFreqL2_iff]
      exact mem_hardySpaceL2_iff_fourier_mem_posFreqL2.mp u1.2
    have hPpos_Ju : Lp.paleyWienerProj (Ioi (0 : ℝ)) (reflectionL2 u1.1) = 0 := by
      have horth : reflectionL2 u1.1 ∈ hardySpaceL2ᗮ := by
        rw [← antiHardySpaceL2_eq_hardySpaceL2_orthogonal]
        exact hJu1_mem
      rw [Lp.paleyWienerProj_def]
      exact hardySpaceL2.starProjection_apply_eq_zero_iff.mpr horth
    have hPneg_u : Lp.paleyWienerProj (Iio (0 : ℝ)) u1.1 = 0 := by
      have horth : u1.1 ∈ antiHardySpaceL2ᗮ := by
        rw [antiHardySpaceL2_eq_hardySpaceL2_orthogonal, Submodule.orthogonal_orthogonal]
        exact u1.2
      rw [Lp.paleyWienerProj_def]
      exact antiHardySpaceL2.starProjection_apply_eq_zero_iff.mpr horth
    have heq_anti := DFunLike.congr_fun hanti u1.1
    change T (reflectionL2 u1.1) = -reflectionL2 (T u1.1) at heq_anti
    rw [hT] at heq_anti
    simp only [add_apply, smul_apply,
      hPpos_Ju, Lp.paleyWienerProj_eq_self_iff.mpr (Lp.mem_paleyWienerSubmodule.mp hJu1_mem),
      Lp.paleyWienerProj_eq_self_iff.mpr (Lp.mem_paleyWienerSubmodule.mp u1.2),
      hPneg_u, smul_zero, zero_add, add_zero, map_smul, ← neg_smul] at heq_anti
    have hJu_ne : reflectionL2 u1.1 ≠ 0 := fun h0 ↦
      hu1_ne (Subtype.ext (reflectionL2.injective (by simpa using h0)))
    have hk₂ : k₂ = -k₁ := smul_left_injective ℂ hJu_ne heq_anti
    refine ⟨Complex.I * k₁, ?_, ?_⟩
    · dsimp only
      rw [hT, hk₂, hilbertTransform_eq_hardy_sub_antiHardy, smul_add, smul_smul, smul_smul]
      have hc₁ : Complex.I * k₁ * -Complex.I = k₁ := by
        calc
          Complex.I * k₁ * -Complex.I = -(Complex.I ^ 2) * k₁ := by ring
          _ = k₁ := by rw [Complex.I_sq]; ring
      have hc₂ : Complex.I * k₁ * Complex.I = -k₁ := by
        calc
          Complex.I * k₁ * Complex.I = Complex.I ^ 2 * k₁ := by ring
          _ = -k₁ := by rw [Complex.I_sq]; ring
      rw [hc₁, hc₂]
    · intro c hc
      rw [hilbertTransform_eq_hardy_sub_antiHardy, smul_add, smul_smul, smul_smul] at hc
      have hpair := hk_uniq (c * -Complex.I, c * Complex.I) hc
      have hc₁ : c * -Complex.I = k₁ := congrArg Prod.fst hpair
      calc
        c = -(Complex.I ^ 2) * c := by rw [Complex.I_sq]; ring
        _ = Complex.I * (c * -Complex.I) := by ring
        _ = Complex.I * k₁ := by rw [hc₁]
  · rintro ⟨c, rfl, _⟩
    refine ⟨fun g ↦ ?_, ?_⟩
    · simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        hilbertTransform_commutes_affQuasiRegL2]
    · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        hilbertTransform_anticommutes_reflectionL2, smul_neg]

/-- **Example 7.7 (`eq:hilbert-transform`, `epal-real-complex-tech.tex:2157-2174`)**: Point
evaluation fiducial functional $F_\delta(f) = f(0)$ and truncated Hilbert reconstructing vector
$w_0(t) = (1 - \mathbf{1}_{[-1, 1]}(t)) / (\pi t)$. -/
def diracFiducial (f : ℝ → ℂ) : ℂ :=
  f 0

theorem diracFiducial_def (f : ℝ → ℂ) : diracFiducial f = f 0 := by rfl

/-- Truncated Hilbert reconstructing vector $w_0(t) = (1 - \mathbf{1}_{[-1, 1]}(t)) / (\pi t)$
(`eq:hilbert-transform`). -/
def hilbertReconVec (t : ℝ) : ℂ :=
  if |t| ≤ 1 then (0 : ℂ) else (((Real.pi * t)⁻¹ : ℝ) : ℂ)

theorem hilbertReconVec_def (t : ℝ) :
    hilbertReconVec t = if |t| ≤ 1 then (0 : ℂ) else (((Real.pi * t)⁻¹ : ℝ) : ℂ) := by
  rfl

theorem covariantTransform_diracFiducial_eq (f : ℝ → ℂ) (g : AffGroup) :
    covariantTransform affQuasiRegInftyFun diracFiducial f g = f g.shift := by
  rw [covariantTransform_apply, diracFiducial_def, affQuasiRegInftyFun_apply,
    AffGroup.inv_scale, AffGroup.inv_shift]
  congr 1
  field_simp [g.scale_ne_zero]; ring

/-- **Equation (7.3) (`eq:hilbert-transform`)**: Each scale-$a$ Hardy-pairing slice of
`covariantTransform affQuasiRegInftyFun diracFiducial f` against `hilbertReconVec` equals the
truncated principal-value Hilbert integral
$\frac{1}{\pi} \int_{|t - b| > a} \frac{f(b)}{t - b}\,db$, and its limit as $a \to 0^+$ coincides
on compactly supported $C^1$ functions with `Complex.hilbertTransformPV f t`. -/
theorem hardyPairingAff_slice_dirac_hilbertReconVec (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ b : ℝ,
        (covariantTransform affQuasiRegInftyFun diracFiducial f ⟨a, ha, b⟩ *
          affQuasiRegInftyFun ⟨a, ha, b⟩ hilbertReconVec t) / (a : ℂ)) =
      (Real.pi : ℂ)⁻¹ * ∫ b in {b : ℝ | a < |t - b|}, f b / ((t - b : ℝ) : ℂ) := by
  have hm_set : MeasurableSet {b : ℝ | a < |t - b|} :=
    (isOpen_lt continuous_const (continuous_const.sub continuous_id).abs).measurableSet
  rw [← integral_indicator hm_set, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
  dsimp only
  rw [covariantTransform_diracFiducial_eq, affQuasiRegInftyFun_apply, hilbertReconVec_def]
  have hcond : |(t - b) / a| ≤ 1 ↔ |t - b| ≤ a := by
    rw [abs_div, abs_of_pos ha, div_le_one ha]
  by_cases hle : |t - b| ≤ a
  · have hnot : b ∉ {b : ℝ | a < |t - b|} := not_lt.mpr hle
    have hc_true : |(t - b) / a| ≤ 1 := hcond.mpr hle
    simp only [hc_true, ↓reduceIte, indicator_of_notMem hnot, mul_zero, zero_div]
  · have hgt : b ∈ {b : ℝ | a < |t - b|} := not_le.mp hle
    have hc_false : ¬ |(t - b) / a| ≤ 1 := mt hcond.mp hle
    simp only [hc_false, ↓reduceIte, indicator_of_mem hgt]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hanc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have htb : ((t - b : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_pos.mp (ha.trans hgt))
    push_cast
    field_simp [hpi, hanc, htb]

/-- $L^2(\mathbb{R})$ Poisson kernel $p(x) = \frac{1}{\pi(1 + x^2)}$ and conjugate Poisson kernel
$q(x) = -\frac{x}{\pi(1 + x^2)}$ (`eq:poisson-kernel`, `eq:conj-poisson-kernel`). -/
def poissonWaveletL2 : Lp ℂ 2 (volume : Measure ℝ) :=
  (-(2⁻¹ : ℂ)) • (reflectionL2 cauchyWaveletL2 + cauchyWaveletL2)

/-- $L^2(\mathbb{R})$ conjugate Poisson mother wavelet $q(x) = -\frac{x}{\pi(1 + x^2)}$
(`eq:conj-poisson-kernel`). -/
def conjPoissonWaveletL2 : Lp ℂ 2 (volume : Measure ℝ) :=
  (Complex.I / 2) • (reflectionL2 cauchyWaveletL2 - cauchyWaveletL2)

theorem coeFn_poissonWaveletL2 : ⇑poissonWaveletL2 =ᵐ[volume] poissonKernelFun := by
  rw [poissonWaveletL2]
  filter_upwards [Lp.coeFn_smul (-(2⁻¹ : ℂ)) (reflectionL2 cauchyWaveletL2 + cauchyWaveletL2),
    Lp.coeFn_add (reflectionL2 cauchyWaveletL2) cauchyWaveletL2,
    coeFn_reflectionL2 cauchyWaveletL2,
    ae_eq_comp_qmp quasiMeasurePreserving_neg_real coeFn_cauchyWaveletL2,
    coeFn_cauchyWaveletL2] with x hsmul hadd hrefl hneg hpos
  rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, hrefl, hneg, hpos, smul_eq_mul,
    (poissonKernelFun_eq_cauchyDiff x).1, cauchyWaveletFun_def, cauchyWaveletFun_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [show Complex.I + -(x : ℂ) = Complex.I - (x : ℂ) by ring]
  field_simp [hpi, Complex.I_ne_zero]

theorem coeFn_conjPoissonWaveletL2 : ⇑conjPoissonWaveletL2 =ᵐ[volume] conjPoissonKernelFun := by
  rw [conjPoissonWaveletL2]
  filter_upwards [Lp.coeFn_smul (Complex.I / 2) (reflectionL2 cauchyWaveletL2 - cauchyWaveletL2),
    Lp.coeFn_sub (reflectionL2 cauchyWaveletL2) cauchyWaveletL2,
    coeFn_reflectionL2 cauchyWaveletL2,
    ae_eq_comp_qmp quasiMeasurePreserving_neg_real coeFn_cauchyWaveletL2,
    coeFn_cauchyWaveletL2] with x hsmul hsub hrefl hneg hpos
  rw [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, hrefl, hneg, hpos, smul_eq_mul,
    (poissonKernelFun_eq_cauchyDiff x).2, cauchyWaveletFun_def, cauchyWaveletFun_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [show Complex.I + -(x : ℂ) = Complex.I - (x : ℂ) by ring]
  field_simp [hpi, Complex.I_ne_zero]

theorem fourier_poissonWaveletL2 :
    ⇑(𝓕 poissonWaveletL2 : Lp ℂ 2 volume) =ᵐ[volume]
      fun lam : ℝ ↦ Complex.exp (-2 * Real.pi * |lam|) := by
  rw [poissonWaveletL2, FourierTransform.fourier_smul,
    FourierTransform.fourier_add, fourier_reflectionL2]
  have hne0 : ∀ᵐ lam : ℝ ∂volume, lam ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [Lp.coeFn_smul (-(2⁻¹ : ℂ))
      (reflectionL2 (𝓕 cauchyWaveletL2) + (𝓕 cauchyWaveletL2 : Lp ℂ 2 volume)),
    Lp.coeFn_add (reflectionL2 (𝓕 cauchyWaveletL2)) (𝓕 cauchyWaveletL2 : Lp ℂ 2 volume),
    coeFn_reflectionL2 (𝓕 cauchyWaveletL2),
    ae_eq_comp_qmp quasiMeasurePreserving_neg_real fourier_cauchyWaveletL2_and_inadmissible.1,
    fourier_cauchyWaveletL2_and_inadmissible.1, hne0]
    with lam hsmul hadd hrefl hneg hpos hne
  rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, hrefl, hneg, hpos, smul_eq_mul]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hn_pos : 0 < -lam := neg_pos.mpr hlt
    rw [indicator_of_mem (mem_Ioi.mpr hn_pos), indicator_of_notMem (not_lt.mpr hlt.le),
      abs_of_neg hlt]
    push_cast; ring
  · have hn_not : -lam ∉ Ioi (0 : ℝ) := fun hm ↦ not_lt.mpr hgt.le (neg_pos.mp hm)
    rw [indicator_of_notMem hn_not, indicator_of_mem (mem_Ioi.mpr hgt), abs_of_pos hgt]
    ring

theorem fourier_conjPoissonWaveletL2 :
    ⇑(𝓕 conjPoissonWaveletL2 : Lp ℂ 2 volume) =ᵐ[volume]
      fun lam : ℝ ↦
        ((Ioi (0 : ℝ)).indicator (fun _ ↦ Complex.I) lam +
          (Iio (0 : ℝ)).indicator (fun _ ↦ -Complex.I) lam) *
          Complex.exp (-2 * Real.pi * |lam|) := by
  rw [conjPoissonWaveletL2, FourierTransform.fourier_smul, sub_eq_add_neg,
    FourierTransform.fourier_add, FourierTransform.fourier_neg, ← sub_eq_add_neg,
    fourier_reflectionL2]
  have hne0 : ∀ᵐ lam : ℝ ∂volume, lam ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [Lp.coeFn_smul (Complex.I / 2)
      (reflectionL2 (𝓕 cauchyWaveletL2) - (𝓕 cauchyWaveletL2 : Lp ℂ 2 volume)),
    Lp.coeFn_sub (reflectionL2 (𝓕 cauchyWaveletL2)) (𝓕 cauchyWaveletL2 : Lp ℂ 2 volume),
    coeFn_reflectionL2 (𝓕 cauchyWaveletL2),
    ae_eq_comp_qmp quasiMeasurePreserving_neg_real fourier_cauchyWaveletL2_and_inadmissible.1,
    fourier_cauchyWaveletL2_and_inadmissible.1, hne0]
    with lam hsmul hsub hrefl hneg hpos hne
  rw [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, hrefl, hneg, hpos, smul_eq_mul]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hn_pos : 0 < -lam := neg_pos.mpr hlt
    rw [indicator_of_mem (mem_Ioi.mpr hn_pos), indicator_of_notMem (not_lt.mpr hlt.le),
      indicator_of_notMem (not_lt.mpr hlt.le), indicator_of_mem (mem_Iio.mpr hlt),
      abs_of_neg hlt]
    push_cast; ring
  · have hn_not : -lam ∉ Ioi (0 : ℝ) := fun hm ↦ not_lt.mpr hgt.le (neg_pos.mp hm)
    rw [indicator_of_notMem hn_not, indicator_of_mem (mem_Ioi.mpr hgt),
      indicator_of_mem (mem_Ioi.mpr hgt), indicator_of_notMem (not_lt.mpr hgt.le),
      abs_of_pos hgt]
    ring

theorem memLp_exp_damping_mul {a : ℝ} (ha : 0 < a) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun lam : ℝ ↦ ((Real.exp (-2 * Real.pi * a * |lam|) : ℝ) : ℂ) * g lam) 2 volume := by
  have hm : AEStronglyMeasurable
      (fun lam : ℝ ↦ ((Real.exp (-2 * Real.pi * a * |lam|) : ℝ) : ℂ) * g lam) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable g)
  refine (Lp.memLp g).norm.mono' hm (Eventually.of_forall fun lam ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hexp : Real.exp (-2 * Real.pi * a * |lam|) ≤ 1 := by
    have hprod : 0 ≤ 2 * Real.pi * a * |lam| := by positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq (one_mul _)

/-- Scale-$a$ Poisson and conjugate-Poisson slice operators on $L^2(\mathbb{R})$ corresponding to
$b \mapsto a^{-1/2} (\mathcal{W}_p f)(a, b)$ and $b \mapsto a^{-1/2} (\mathcal{W}_q f)(a, b)$
(`ex:hilbert-trans-analytic`, `eq:hilbert-trans-analytic`). -/
def poissonSliceL2 {a : ℝ} (ha : 0 < a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  𝓕⁻ ((memLp_exp_damping_mul ha (𝓕 f)).toLp
    fun lam : ℝ ↦ ((Real.exp (-2 * Real.pi * a * |lam|) : ℝ) : ℂ) * (𝓕 f : Lp ℂ 2 volume) lam)

theorem poissonSliceL2_def {a : ℝ} (ha : 0 < a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    poissonSliceL2 ha f =
      𝓕⁻ ((memLp_exp_damping_mul ha (𝓕 f)).toLp fun lam : ℝ ↦
        ((Real.exp (-2 * Real.pi * a * |lam|) : ℝ) : ℂ) * (𝓕 f : Lp ℂ 2 volume) lam) := by
  rfl

/-- Scale-$a$ conjugate-Poisson slice operator on $L^2(\mathbb{R})$
(`ex:hilbert-trans-analytic`). -/
def conjPoissonSliceL2 {a : ℝ} (ha : 0 < a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  poissonSliceL2 ha (MeasureTheory.hilbertTransform f)

theorem conjPoissonSliceL2_def {a : ℝ} (ha : 0 < a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    conjPoissonSliceL2 ha f = poissonSliceL2 ha (MeasureTheory.hilbertTransform f) := by
  rfl

theorem coeFn_poissonSliceL2 {a : ℝ} (ha : 0 < a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(poissonSliceL2 ha f) =ᵐ[volume]
      fun b : ℝ ↦ ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        waveletTransform affQuasiRegL2 poissonWaveletL2 f ⟨a, ha, b⟩ := by
  let h_fun : ℝ → ℂ := fun lam ↦
    ((Real.exp (-2 * Real.pi * a * |lam|) : ℝ) : ℂ) * (𝓕 f : Lp ℂ 2 volume) lam
  have hh_l2 : MemLp h_fun 2 volume := memLp_exp_damping_mul ha (𝓕 f)
  have hdamp_l2 : MemLp (fun lam : ℝ ↦ ((Real.exp (-2 * Real.pi * a * |lam|) : ℝ) : ℂ)) 2 volume :=
    by
      have heq_p : (fun lam : ℝ ↦ ((Real.exp (-2 * Real.pi * a * |lam|) : ℝ) : ℂ)) =ᵐ[volume]
          fun lam : ℝ ↦ (((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            affCoadjointL2 ⟨a, ha, 0⟩ (𝓕 poissonWaveletL2) lam) := by
        filter_upwards [coeFn_affCoadjointL2 ⟨a, ha, 0⟩ (𝓕 poissonWaveletL2),
          ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul a ha.ne') fourier_poissonWaveletL2]
          with lam h1 h2
        rw [h1, h2]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
          abs_mul, abs_of_pos ha, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add ha]
        norm_num
        congr 1; ring
      exact ((Lp.memLp (affCoadjointL2 ⟨a, ha, 0⟩ (𝓕 poissonWaveletL2))).const_smul
        ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)).ae_eq heq_p.symm
  have hh_l1 : Integrable h_fun volume := hdamp_l2.integrable_mul (Lp.memLp (𝓕 f))
  have hh_neg_l1 : Integrable (fun y : ℝ ↦ h_fun (-y)) volume := hh_l1.comp_neg
  have hh_neg_l2 : MemLp (fun y : ℝ ↦ h_fun (-y)) 2 volume :=
    hh_l2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hinv_eq : (𝓕⁻ (hh_l2.toLp h_fun) : Lp ℂ 2 volume) = 𝓕 (hh_neg_l2.toLp fun y ↦ h_fun (-y)) :=
    by
      have hrefl : reflectionL2 (hh_l2.toLp h_fun) = hh_neg_l2.toLp fun y ↦ h_fun (-y) := by
        refine Lp.ext ?_
        filter_upwards [coeFn_reflectionL2 (hh_l2.toLp h_fun),
          ae_eq_comp_qmp quasiMeasurePreserving_neg_real hh_l2.coeFn_toLp,
          hh_neg_l2.coeFn_toLp] with y h1 h2 h3
        rw [h1, h2, h3]
      have hff : ∀ u : Lp ℂ 2 (volume : Measure ℝ),
          (𝓕⁻ u : Lp ℂ 2 (volume : Measure ℝ)) =
            reflectionL2 (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) := fun u ↦ by
        refine DenseRange.induction_on
          (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
            ENNReal.ofNat_ne_top) u
          (isClosed_eq (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous
            (reflectionL2.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous))
          fun φ ↦ Lp.ext ?_
        change ⇑(𝓕⁻ (φ.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
          ⇑(reflectionL2 (𝓕 (φ.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)))
        rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
        filter_upwards [(𝓕⁻ φ).coeFn_toLp 2 volume,
          coeFn_reflectionL2 ((𝓕 φ).toLp 2),
          ae_eq_comp_qmp quasiMeasurePreserving_neg_real ((𝓕 φ).coeFn_toLp 2 volume)]
          with x h1 h2 h3
        rw [h1, h2, h3, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
          Real.fourierInv_eq_fourier_neg]
      rw [hff (hh_l2.toLp h_fun), ← fourier_reflectionL2, hrefl]
  change ⇑(𝓕⁻ (hh_l2.toLp h_fun) : Lp ℂ 2 volume) =ᵐ[volume] _
  rw [hinv_eq]
  filter_upwards [hh_neg_l1.coeFn_fourier_toLp hh_neg_l2] with b hb
  rw [hb, ← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq,
    waveletTransform_eq_inner_of_isUnitary isUnitary_affQuasiRegL2,
    ← Lp.inner_fourier_eq, fourier_affQuasiRegL2, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_affCoadjointL2 ⟨a, ha, b⟩ (𝓕 poissonWaveletL2),
    ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul a ha.ne') fourier_poissonWaveletL2]
    with lam h1 h2
  have hsmul_char : (Real.fourierChar (inner ℝ lam b)) • h_fun lam =
      Complex.exp (↑(2 * Real.pi * (b * lam)) * Complex.I) * h_fun lam := by
    have hin : inner ℝ lam b = b * lam := by rw [RCLike.inner_apply, conj_trivial]
    rw [hin]
    change (Real.fourierChar (b * lam) : ℂ) * h_fun lam = _
    rw [Real.fourierChar_apply]
  rw [hsmul_char, RCLike.inner_apply, h1, h2]
  have hexp_abs : Complex.exp (-2 * ↑Real.pi * ↑|a * lam|) =
      ((Real.exp (-2 * Real.pi * a * |lam|) : ℝ) : ℂ) := by
    rw [abs_mul, abs_of_pos ha, Complex.ofReal_exp]
    push_cast; ring_nf
  rw [hexp_abs, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj_e : starRingEnd ℂ (-2 * ↑Real.pi * Complex.I * ↑b * ↑lam) =
      ↑(2 * Real.pi * (b * lam)) * Complex.I := by
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hrpow : ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add ha]
    norm_num
  rw [hconj_e]
  dsimp only [h_fun]
  calc
    Complex.exp (↑(2 * Real.pi * (b * lam)) * Complex.I) *
        (↑(Real.exp (-2 * Real.pi * a * |lam|)) * (𝓕 f : Lp ℂ 2 volume) lam)
      = (((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (↑(2 * Real.pi * (b * lam)) * Complex.I) *
            ↑(Real.exp (-2 * Real.pi * a * |lam|)) * (𝓕 f : Lp ℂ 2 volume) lam) := by
          rw [hrpow, one_mul]; ring
    _ = _ := by ring

theorem coeFn_conjPoissonSliceL2 {a : ℝ} (ha : 0 < a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(conjPoissonSliceL2 ha f) =ᵐ[volume]
      fun b : ℝ ↦ ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        waveletTransform affQuasiRegL2 conjPoissonWaveletL2 f ⟨a, ha, b⟩ := by
  have hp := coeFn_poissonSliceL2 ha (MeasureTheory.hilbertTransform f)
  refine hp.trans (Eventually.of_forall fun b ↦ ?_)
  dsimp only
  congr 1
  rw [waveletTransform_eq_inner_of_isUnitary isUnitary_affQuasiRegL2,
    waveletTransform_eq_inner_of_isUnitary isUnitary_affQuasiRegL2,
    ← Lp.inner_fourier_eq (affQuasiRegL2 ⟨a, ha, b⟩ poissonWaveletL2),
    ← Lp.inner_fourier_eq (affQuasiRegL2 ⟨a, ha, b⟩ conjPoissonWaveletL2),
    fourier_affQuasiRegL2, fourier_affQuasiRegL2,
    MeasureTheory.hilbertTransform_def, TauCeti.fourier_rieszTransform,
    L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  have hne0 : ∀ᵐ lam : ℝ ∂volume, lam ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [coeFn_affCoadjointL2 ⟨a, ha, b⟩ (𝓕 poissonWaveletL2),
    coeFn_affCoadjointL2 ⟨a, ha, b⟩ (𝓕 conjPoissonWaveletL2),
    ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul a ha.ne') fourier_poissonWaveletL2,
    ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul a ha.ne') fourier_conjPoissonWaveletL2,
    Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) (𝓕 f : Lp ℂ 2 volume),
    TauCeti.coeFn_rieszSymbolLp (1 : ℝ), hne0]
    with lam h1 h2 h3 h4 h5 h6 hne
  rw [RCLike.inner_apply, RCLike.inner_apply, h1, h2, h3, h4, h5, Pi.smul_apply', h6,
    smul_eq_mul, TauCeti.rieszSymbol_apply]
  simp only [RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ha_lt : a * lam < 0 := mul_neg_of_pos_of_neg ha hlt
    rw [abs_of_neg hlt, indicator_of_notMem (not_lt.mpr ha_lt.le),
      indicator_of_mem (mem_Iio.mpr ha_lt), div_neg, div_self hne]
    simp only [zero_add, map_mul, map_neg, Complex.conj_I]
    push_cast; ring
  · have ha_gt : 0 < a * lam := mul_pos ha hgt
    rw [abs_of_pos hgt, indicator_of_mem (mem_Ioi.mpr ha_gt),
      indicator_of_notMem (not_lt.mpr ha_gt.le), div_self hne]
    simp only [add_zero, map_mul, Complex.conj_I]
    push_cast; ring

/-- **Example 7.9 (`ex:hilbert-trans-analytic`, `eq:hilbert-trans-analytic`)**: As $a \to 0^+$,
the conjugate-Poisson slice `conjPoissonSliceL2` converges in $L^2(\mathbb{R})$ to
`MeasureTheory.hilbertTransform f` with constant factor $1$. -/
theorem tendsto_conjPoissonSliceL2_hilbertTransform (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun a : ℝ ↦ if ha : 0 < a then conjPoissonSliceL2 ha f else 0)
      (𝓝[>] 0) (𝓝 (MeasureTheory.hilbertTransform f)) := by
  let g : Lp ℂ 2 (volume : Measure ℝ) := MeasureTheory.hilbertTransform f
  change Tendsto (fun a : ℝ ↦ if ha : 0 < a then poissonSliceL2 ha g else 0) (𝓝[>] 0) (𝓝 g)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let hg_hat : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 g
  have hnorm_diff : ∀ {a : ℝ} (ha : 0 < a),
      ‖poissonSliceL2 ha g - g‖ ^ 2 =
        ∫ lam : ℝ, (Real.exp (-2 * Real.pi * a * |lam|) - 1) ^ 2 * ‖hg_hat lam‖ ^ 2 := by
    intro a ha
    have hiso : ‖poissonSliceL2 ha g - g‖ = ‖(𝓕 (poissonSliceL2 ha g - g) : Lp ℂ 2 volume)‖ :=
      (Lp.norm_fourier_eq _).symm
    rw [hiso, sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
      ← sub_eq_add_neg, poissonSliceL2, FourierTransform.fourier_fourierInv_eq]
    have hmem_sub : MemLp (fun lam : ℝ ↦
        (((Real.exp (-2 * Real.pi * a * |lam|) : ℝ) : ℂ) - 1) * hg_hat lam) 2 volume := by
      have hae_sub : (fun lam : ℝ ↦
          (((Real.exp (-2 * Real.pi * a * |lam|) : ℝ) : ℂ) - 1) * hg_hat lam) =ᵐ[volume]
          ⇑((memLp_exp_damping_mul ha hg_hat).toLp _ - hg_hat) := by
        filter_upwards [Lp.coeFn_sub ((memLp_exp_damping_mul ha hg_hat).toLp _) hg_hat,
          (memLp_exp_damping_mul ha hg_hat).coeFn_toLp] with lam hsub hd
        rw [hsub, Pi.sub_apply, hd]; ring
      exact (Lp.memLp _).ae_eq hae_sub.symm
    have htoLp_eq : (memLp_exp_damping_mul ha hg_hat).toLp _ - hg_hat =
        hmem_sub.toLp (fun lam ↦
          (((Real.exp (-2 * Real.pi * a * |lam|) : ℝ) : ℂ) - 1) * hg_hat lam) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub ((memLp_exp_damping_mul ha hg_hat).toLp _) hg_hat,
        (memLp_exp_damping_mul ha hg_hat).coeFn_toLp, hmem_sub.coeFn_toLp] with lam h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; ring
    rw [htoLp_eq, norm_toLp_two_sq]
    refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    rw [norm_mul, mul_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hlim_int : Tendsto (fun a : ℝ ↦
      ∫ lam : ℝ, (if 0 < a then (Real.exp (-2 * Real.pi * a * |lam|) - 1) ^ 2 else 0) *
        ‖hg_hat lam‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hdct :=
      tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ)) (F := fun a lam ↦
        (if 0 < a then (Real.exp (-2 * Real.pi * a * |lam|) - 1) ^ 2 else 0) *
          ‖hg_hat lam‖ ^ 2) (f := fun _ : ℝ ↦ (0 : ℝ)) (fun lam ↦ ‖hg_hat lam‖ ^ 2)
        (by
          filter_upwards [self_mem_nhdsWithin] with a ha
          have ha_pos : 0 < a := ha
          simp only [ha_pos, ↓reduceIte]
          exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
            ((Lp.memLp hg_hat).integrable_norm_pow two_ne_zero).aestronglyMeasurable)
        (by
          filter_upwards [self_mem_nhdsWithin] with a ha
          have ha_pos : 0 < a := ha
          refine Eventually.of_forall fun lam ↦ ?_
          simp only [ha_pos, ↓reduceIte,
            Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          have hprod : 0 ≤ 2 * Real.pi * a * |lam| := by positivity
          have h01 : 0 < Real.exp (-2 * Real.pi * a * |lam|) ∧
              Real.exp (-2 * Real.pi * a * |lam|) ≤ 1 :=
            ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
          have hsq1 : (Real.exp (-2 * Real.pi * a * |lam|) - 1) ^ 2 ≤ 1 := by
            nlinarith [h01.1, h01.2]
          exact (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)).trans_eq (one_mul _))
        ((Lp.memLp hg_hat).integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun lam ↦ by
          have hc : Continuous fun a : ℝ ↦
              (Real.exp (-2 * Real.pi * a * |lam|) - 1) ^ 2 * ‖hg_hat lam‖ ^ 2 := by fun_prop
          have ht0 : Tendsto (fun a : ℝ ↦
              (Real.exp (-2 * Real.pi * a * |lam|) - 1) ^ 2 * ‖hg_hat lam‖ ^ 2)
              (𝓝[>] 0) (𝓝 0) := by
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          refine ht0.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with a ha
          have ha_pos : 0 < a := ha
          simp [ha_pos])
    rwa [MeasureTheory.integral_zero] at hdct
  have hev := (Metric.tendsto_nhds.mp hlim_int) (ε ^ 2) (sq_pos_of_pos hε)
  filter_upwards [self_mem_nhdsWithin, hev] with a ha hlt
  have ha_pos : 0 < a := ha
  simp only [ha_pos, ↓reduceDIte]
  rw [dist_eq_norm]
  simp only [ha_pos, ↓reduceIte, Real.dist_eq, sub_zero] at hlt
  have hnn : 0 ≤ ∫ lam : ℝ, (Real.exp (-2 * Real.pi * a * |lam|) - 1) ^ 2 * ‖hg_hat lam‖ ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [abs_of_nonneg hnn, ← hnorm_diff ha_pos] at hlt
  nlinarith [norm_nonneg (poissonSliceL2 ha_pos g - g), hε]

/-! ### Section 7.6: Proposition 7.11 (`pr:nt-limit`), Lemma 7.12, and Remark 7.13 -/

/-- The Banach space $\mathcal{B}(\mathbb{R})$ of bounded uniformly continuous real-valued
functions on $\mathbb{R}$ (`pr:nt-limit`, `epal-real-complex-tech.tex:2278-2280`), realized as a
closed submodule of `ℝ →ᵇ ℝ`. -/
def BUCReal : Submodule ℝ (ℝ →ᵇ ℝ) where
  carrier := {f : ℝ →ᵇ ℝ | UniformContinuous f}
  zero_mem' := uniformContinuous_const
  add_mem' hf hg := hf.add hg
  smul_mem' c {_} hf := hf.const_smul c

theorem mem_BUCReal_iff {f : ℝ →ᵇ ℝ} : f ∈ BUCReal ↔ UniformContinuous f :=
  Iff.rfl

theorem isClosed_BUCReal : IsClosed (BUCReal : Set (ℝ →ᵇ ℝ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu_mem hu_lim
  rw [SetLike.mem_coe, mem_BUCReal_iff, Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_lim (ε / 3) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp (hu_mem N) (ε / 3) (by positivity)
  refine ⟨δ, hδ_pos, fun {x y} hxy ↦ ?_⟩
  have h1 : dist (f x) (u N x) < ε / 3 := by
    have hn := (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hN N le_rfl)
    rwa [dist_comm] at hn
  have h2 : dist (u N x) (u N y) < ε / 3 := hδ hxy
  have h3 : dist (u N y) (f y) < ε / 3 :=
    (BoundedContinuousFunction.dist_coe_le_dist y).trans_lt (hN N le_rfl)
  calc
    dist (f x) (f y) ≤ dist (f x) (u N x) + dist (u N x) (u N y) + dist (u N y) (f y) :=
      dist_triangle4 (f x) (u N x) (u N y) (f y)
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
    _ = ε := by ring

instance instCompleteSpaceBUCReal : CompleteSpace BUCReal :=
  isClosed_BUCReal.completeSpace_coe

/-- Constant unit function $1 \in \mathcal{B}(\mathbb{R})$. -/
def oneBUC : BUCReal :=
  ⟨BoundedContinuousFunction.const ℝ (1 : ℝ), uniformContinuous_const⟩

@[simp]
theorem oneBUC_apply (x : ℝ) : (oneBUC.1 : ℝ → ℝ) x = 1 := by rfl

private def affQuasiRegBCF (g : AffGroup) (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  f.compContinuous
    { toFun := fun x : ℝ ↦ (x - g.shift) / g.scale
      continuous_toFun := (continuous_id.sub continuous_const).div_const g.scale }

private lemma uniformContinuous_affQuasiRegBCF (g : AffGroup) {f : ℝ →ᵇ ℝ}
    (hf : UniformContinuous f) : UniformContinuous (affQuasiRegBCF g f) := by
  have haff : UniformContinuous fun x : ℝ ↦ (x - g.shift) / g.scale := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε * g.scale, mul_pos hε g.scale_pos, fun {x y} hxy ↦ ?_⟩
    rw [Real.dist_eq, div_sub_div_same, sub_sub_sub_cancel_right, abs_div,
      abs_of_pos g.scale_pos, div_lt_iff₀ g.scale_pos]
    simpa [Real.dist_eq] using hxy
  exact hf.comp haff

/-- Isometric quasi-regular representation $\rho_\infty$ of `AffGroup` on `BUCReal`
(`pr:nt-limit`). -/
def affQuasiRegBUC (g : AffGroup) : BUCReal →L[ℝ] BUCReal :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨affQuasiRegBCF g f.1, uniformContinuous_affQuasiRegBCF g f.2⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (by ext x; rfl)
      map_smul' := fun c f ↦ Subtype.ext (by ext x; rfl) }
    1 fun f ↦ by
      rw [one_mul]
      change ‖affQuasiRegBCF g f.1‖ ≤ ‖f.1‖
      exact BoundedContinuousFunction.norm_compContinuous_le _ _

@[simp]
theorem affQuasiRegBUC_apply (g : AffGroup) (f : BUCReal) (x : ℝ) :
    ((affQuasiRegBUC g f).1 : ℝ → ℝ) x = f.1 ((x - g.shift) / g.scale) := by
  rfl

theorem norm_affQuasiRegBUC_le (g : AffGroup) (f : BUCReal) :
    ‖affQuasiRegBUC g f‖ ≤ ‖f‖ := by
  change ‖affQuasiRegBCF g f.1‖ ≤ ‖f.1‖
  exact BoundedContinuousFunction.norm_compContinuous_le _ _

theorem affQuasiRegBUC_mul (g₁ g₂ : AffGroup) (f : BUCReal) :
    affQuasiRegBUC (g₁ * g₂) f = affQuasiRegBUC g₁ (affQuasiRegBUC g₂ f) := by
  refine Subtype.ext (BoundedContinuousFunction.ext fun x ↦ ?_)
  change f.1 ((x - (g₁.scale * g₂.shift + g₁.shift)) / (g₁.scale * g₂.scale)) =
    f.1 (((x - g₁.shift) / g₁.scale - g₂.shift) / g₂.scale)
  congr 1
  field_simp [g₁.scale_ne_zero, g₂.scale_ne_zero]
  ring

@[simp]
theorem affQuasiRegBUC_oneBUC (g : AffGroup) : affQuasiRegBUC g oneBUC = oneBUC := by
  refine Subtype.ext (BoundedContinuousFunction.ext fun _ ↦ ?_)
  rfl

/-- **Proposition 7.11 (`pr:nt-limit`, `eq:zero-limit-fiducial`,
`epal-real-complex-tech.tex:2276-2339`)**: Let $F : \mathcal{B}(\mathbb{R}) \to_L \mathbb{R}$ be a
continuous linear fiducial functional such that $\lim_{a \to 0^+} F(\rho_\infty(a^{-1}, 0) f) = 0$
whenever $f \in \mathcal{B}(\mathbb{R})$ satisfies $f(0) = 0$. Then for $c = F(1)$ and every
$f \in \mathcal{B}(\mathbb{R})$ and $t \in \mathbb{R}$, the covariant transform
$(\mathcal{W}_F f)(a, b)$ converges along the non-tangential cone `nontangentialConeFilter t` to
$c \cdot f(t)$. -/
theorem tendsto_nontangential_covariantTransform_BUC (F : BUCReal →L[ℝ] ℝ)
    (hzero : ∀ f : BUCReal, f.1 0 = 0 →
      Tendsto (fun a : ℝ ↦ if ha : 0 < a then F (affQuasiRegBUC ⟨a⁻¹, inv_pos.mpr ha, 0⟩ f) else 0)
        (𝓝[>] 0) (𝓝 0)) :
    let c : ℝ := F oneBUC
    (∀ f : BUCReal, Continuous fun b : ℝ ↦ F (affQuasiRegBUC ⟨1, one_pos, b⟩ f)) ∧
      ∀ (f : BUCReal) (t : ℝ),
        Tendsto (covariantTransform (fun g ↦ ⇑(affQuasiRegBUC g)) F f)
          (nontangentialConeFilter t) (𝓝 (c * f.1 t)) := by
  intro c
  have hshift_cont : ∀ f : BUCReal, Continuous fun b : ℝ ↦ affQuasiRegBUC ⟨1, one_pos, b⟩ f := by
    intro f
    rw [Metric.continuous_iff]
    intro b₀ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp f.2 (ε / 2) (by positivity)
    refine ⟨δ, hδ_pos, fun b hb ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    change ‖affQuasiRegBCF ⟨1, one_pos, b⟩ f.1 - affQuasiRegBCF ⟨1, one_pos, b₀⟩ f.1‖ ≤ ε / 2
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro x
    have hxy : dist (x - b) (x - b₀) < δ := by
      rw [Real.dist_eq, show (x - b) - (x - b₀) = -(b - b₀) by ring, abs_neg, ← Real.dist_eq]
      exact hb
    simpa [affQuasiRegBCF, BoundedContinuousFunction.compContinuous_apply, div_one,
      Real.dist_eq] using (hδ hxy).le
  refine ⟨fun f ↦ F.continuous.comp (hshift_cont f), fun f t ↦ ?_⟩
  let ft : BUCReal := affQuasiRegBUC ⟨1, one_pos, -t⟩ f
  let f₀ : BUCReal := ft - (f.1 t) • oneBUC
  have hf₀_zero : f₀.1 0 = 0 := by
    change ft.1 0 - f.1 t * 1 = 0
    simp [ft, affQuasiRegBUC_apply]
  have hlim₀ := hzero f₀ hf₀_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim₀ (ε / 2) (by positivity)
  have hshift_0 := Metric.continuousAt_iff.mp ((hshift_cont f).continuousAt (x := 0))
    (ε / (2 * (‖F‖ + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hshift_0
  let δ : ℝ := min δ₁ (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hδ₂_pos)
  filter_upwards [mem_nontangentialConeFilter_of_lt t hδ_pos] with g ⟨hcone, hsc_lt⟩
  change |g.shift - t| < g.scale at hcone
  change g.scale < δ at hsc_lt
  rw [covariantTransform_apply, Real.dist_eq]
  have hg_decomp : g⁻¹ = ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩ * ⟨1, one_pos, -g.shift⟩ := by
    ext
    · simp
    · simp [div_eq_inv_mul]
  have hft_eq : affQuasiRegBUC ⟨1, one_pos, -t⟩ f = f₀ + (f.1 t) • oneBUC := by
    dsimp only [f₀, ft]; abel
  have hval_t : F (affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩ ft) =
      F (affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩ f₀) + c * f.1 t := by
    change F (affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩
      (affQuasiRegBUC ⟨1, one_pos, -t⟩ f)) = _
    rw [hft_eq, map_add, map_smul, affQuasiRegBUC_oneBUC, map_add, map_smul, smul_eq_mul, mul_comm]
  rw [hg_decomp, affQuasiRegBUC_mul]
  have hdiff_F : |F (affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩
      (affQuasiRegBUC ⟨1, one_pos, -g.shift⟩ f)) -
      F (affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩ ft)| < ε / 2 := by
    rw [← map_sub, ← map_sub]
    have hle1 : |F (affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩
        (affQuasiRegBUC ⟨1, one_pos, -g.shift⟩ f - ft))| ≤
        ‖F‖ * ‖affQuasiRegBUC ⟨1, one_pos, -g.shift⟩ f - ft‖ := by
      calc
        |F (affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩
            (affQuasiRegBUC ⟨1, one_pos, -g.shift⟩ f - ft))|
          ≤ ‖F‖ * ‖affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩
              (affQuasiRegBUC ⟨1, one_pos, -g.shift⟩ f - ft)‖ :=
            F.le_opNorm _
        _ ≤ ‖F‖ * ‖affQuasiRegBUC ⟨1, one_pos, -g.shift⟩ f - ft‖ :=
            mul_le_mul_of_nonneg_left (norm_affQuasiRegBUC_le _ _) (norm_nonneg F)
    have hsh_mul : affQuasiRegBUC ⟨1, one_pos, -g.shift⟩ f - ft =
        affQuasiRegBUC ⟨1, one_pos, -t⟩
          (affQuasiRegBUC ⟨1, one_pos, t - g.shift⟩ f - affQuasiRegBUC ⟨1, one_pos, 0⟩ f) := by
      rw [map_sub, ← affQuasiRegBUC_mul, ← affQuasiRegBUC_mul]
      have hm1 : (⟨1, one_pos, -t⟩ : AffGroup) * ⟨1, one_pos, t - g.shift⟩ =
          ⟨1, one_pos, -g.shift⟩ := by
        ext
        · simp
        · simp; ring
      have hm2 : (⟨1, one_pos, -t⟩ : AffGroup) * ⟨1, one_pos, 0⟩ = ⟨1, one_pos, -t⟩ := by
        ext <;> simp
      rw [hm1, hm2]
    have hdist_sh : dist (t - g.shift) 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_sub_comm]
      have hd2 : δ ≤ δ₂ / 2 := min_le_right _ _
      linarith [hcone, hsc_lt, hδ₂_pos]
    have hn_lt : ‖affQuasiRegBUC ⟨1, one_pos, -g.shift⟩ f - ft‖ < ε / (2 * (‖F‖ + 1)) := by
      rw [hsh_mul]
      exact (norm_affQuasiRegBUC_le _ _).trans_lt (by simpa [dist_eq_norm] using hδ₂ hdist_sh)
    have hF1 : ‖F‖ + 1 ≠ 0 := by positivity
    calc
      |F (affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩
          (affQuasiRegBUC ⟨1, one_pos, -g.shift⟩ f - ft))|
        ≤ ‖F‖ * ‖affQuasiRegBUC ⟨1, one_pos, -g.shift⟩ f - ft‖ := hle1
      _ ≤ (‖F‖ + 1) * ‖affQuasiRegBUC ⟨1, one_pos, -g.shift⟩ f - ft‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖F‖ + 1) * (ε / (2 * (‖F‖ + 1))) :=
          mul_lt_mul_of_pos_left hn_lt (by positivity)
      _ = ε / 2 := by field_simp [hF1]
  have hd_f0 : |F (affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩ f₀)| < ε / 2 := by
    have hd1 : dist g.scale 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos g.scale_pos]
      exact hsc_lt.trans_le (min_le_left _ _)
    have h := hδ₁ g.scale_pos hd1
    simpa [g.scale_pos, Real.dist_eq] using h
  have hsub_eq : F (affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩
        (affQuasiRegBUC ⟨1, one_pos, -g.shift⟩ f)) - c * f.1 t =
      (F (affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩
          (affQuasiRegBUC ⟨1, one_pos, -g.shift⟩ f)) -
        F (affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩ ft)) +
      F (affQuasiRegBUC ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, 0⟩ f₀) := by
    linarith [hval_t]
  rw [hsub_eq]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hdiff_F hd_f0).trans_eq (add_halves ε))

/-- **Lemma 7.12 (`eq:fiducial-from-wavelet`, `epal-real-complex-tech.tex:2342-2351`)**: Continuous
linear functional $F_w(f) = \int_{\mathbb{R}} f(x) w(x)\,dx$ on `BUCReal` associated to an
integrable real profile $w \in L^1(\mathbb{R})$. -/
def l1FiducialBUC (w : ℝ → ℝ) (hw : Integrable w volume) : BUCReal →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x : ℝ, f.1 x * w x
      map_add' := fun f₁ f₂ ↦ by
        have h1 : Integrable (fun x : ℝ ↦ f₁.1 x * w x) volume := hw.bdd_mul
          f₁.1.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ f₁.1.norm_coe_le_norm x)
        have h2 : Integrable (fun x : ℝ ↦ f₂.1 x * w x) volume := hw.bdd_mul
          f₂.1.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ f₂.1.norm_coe_le_norm x)
        change (∫ x : ℝ, (f₁.1 x + f₂.1 x) * w x) = _
        simp_rw [add_mul]
        exact integral_add h1 h2
      map_smul' := fun c f ↦ by
        change (∫ x : ℝ, (c * f.1 x) * w x) = c * ∫ x : ℝ, f.1 x * w x
        simp_rw [mul_assoc]
        exact integral_const_mul c _ }
    (∫ x : ℝ, ‖w x‖) fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (Real.norm_eq_abs _ ▸ abs_integral_le_integral_abs).trans ?_
      rw [mul_comm (∫ x : ℝ, ‖w x‖) ‖f‖, ← integral_const_mul]
      refine integral_mono ?_ (hw.norm.const_mul ‖f‖) fun x ↦ ?_
      · simp_rw [← Real.norm_eq_abs]
        exact (hw.bdd_mul f.1.continuous.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ f.1.norm_coe_le_norm y)).norm
      · rw [abs_mul, ← Real.norm_eq_abs (f.1 x), ← Real.norm_eq_abs (w x)]
        exact mul_le_mul_of_nonneg_right (f.1.norm_coe_le_norm x) (norm_nonneg _)

@[simp]
theorem l1FiducialBUC_apply (w : ℝ → ℝ) (hw : Integrable w volume) (f : BUCReal) :
    l1FiducialBUC w hw f = ∫ x : ℝ, f.1 x * w x := by
  rfl

theorem l1FiducialBUC_oneBUC (w : ℝ → ℝ) (hw : Integrable w volume) :
    l1FiducialBUC w hw oneBUC = ∫ x : ℝ, w x := by
  simp [l1FiducialBUC_apply]

/-- Lemma 7.12 verification (`epal-real-complex-tech.tex:2352-2379`): `l1FiducialBUC w hw`
satisfies hypothesis `eq:zero-limit-fiducial` of Proposition 7.11. -/
theorem tendsto_zero_l1FiducialBUC (w : ℝ → ℝ) (hw : Integrable w volume) (f : BUCReal)
    (hf0 : f.1 0 = 0) :
    Tendsto (fun a : ℝ ↦
        if ha : 0 < a then l1FiducialBUC w hw (affQuasiRegBUC ⟨a⁻¹, inv_pos.mpr ha, 0⟩ f) else 0)
      (𝓝[>] 0) (𝓝 0) := by
  have hdct : Tendsto (fun a : ℝ ↦ ∫ x : ℝ, f.1 (a * x) * w x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [MeasureTheory.integral_zero] using
      tendsto_integral_filter_of_dominated_convergence
        (F := fun a x ↦ f.1 (a * x) * w x) (f := fun _ ↦ 0) (fun x : ℝ ↦ ‖f‖ * ‖w x‖)
        (Eventually.of_forall fun a ↦
          (Continuous.aestronglyMeasurable
            (f.1.continuous.comp (continuous_const.mul continuous_id))).mul
            hw.aestronglyMeasurable)
        (Eventually.of_forall fun a ↦ Eventually.of_forall fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (f.1.norm_coe_le_norm (a * x)) (norm_nonneg _))
        (hw.norm.const_mul ‖f‖)
        (Eventually.of_forall fun x ↦ by
          have hc : Continuous fun a : ℝ ↦ f.1 (a * x) * w x :=
            (f.1.continuous.comp (continuous_id.mul continuous_const)).mul continuous_const
          simpa [hf0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha_pos : 0 < a := ha
  simp only [ha_pos, ↓reduceDIte]
  rw [l1FiducialBUC_apply]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [affQuasiRegBUC_apply]
  simp [div_inv_eq_mul, mul_comm]

/-- **Lemma 7.12 & Remark 7.13 (`epal-real-complex-tech.tex:2342-2396`)**: For any integrable
profile $w \in L^1(\mathbb{R})$, the covariant transform of $f \in \mathcal{B}(\mathbb{R})$ under
`l1FiducialBUC w hw` converges non-tangentially to $(\int_{\mathbb{R}} w(x)\,dx) \cdot f(t)$
(vanishing identically at the boundary when $w$ has zero integral as in wavelet admissibility). -/
theorem tendsto_nontangential_l1FiducialBUC (w : ℝ → ℝ) (hw : Integrable w volume)
    (f : BUCReal) (t : ℝ) :
    Tendsto (covariantTransform (fun g ↦ ⇑(affQuasiRegBUC g)) (l1FiducialBUC w hw) f)
      (nontangentialConeFilter t) (𝓝 ((∫ x : ℝ, w x) * f.1 t)) := by
  have hp := (tendsto_nontangential_covariantTransform_BUC (l1FiducialBUC w hw)
    (tendsto_zero_l1FiducialBUC w hw)).2 f t
  rwa [l1FiducialBUC_oneBUC] at hp

/-- **Classical Poisson non-tangential Fatou theorem on $\mathcal{B}(\mathbb{R})$
(`epal-real-complex-tech.tex:2398-2410`)**: Since $\int_{\mathbb{R}} (\pi(1 + x^2))^{-1}\,dx = 1$,
the Poisson covariant transform of any $f \in \mathcal{B}(\mathbb{R})$ converges along
`nontangentialConeFilter t` to $f(t)$. -/
theorem tendsto_nontangential_poissonKernel_BUC (f : BUCReal) (t : ℝ) :
    Tendsto
      (covariantTransform (fun g ↦ ⇑(affQuasiRegBUC g))
        (l1FiducialBUC (fun x : ℝ ↦ Real.pi⁻¹ * (1 + x ^ 2)⁻¹)
          (integrable_inv_one_add_sq.const_mul Real.pi⁻¹)) f)
      (nontangentialConeFilter t) (𝓝 (f.1 t)) := by
  have hp := tendsto_nontangential_l1FiducialBUC
    (fun x : ℝ ↦ Real.pi⁻¹ * (1 + x ^ 2)⁻¹)
    (integrable_inv_one_add_sq.const_mul Real.pi⁻¹) f t
  have hint : ∫ x : ℝ, Real.pi⁻¹ * (1 + x ^ 2)⁻¹ = 1 := by
    rw [integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]
  rwa [hint, one_mul] at hp

end Papers.arxiv_1209_5072
