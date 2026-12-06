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

public import Papers.arxiv_1209_5072.CovariantTransform

/-!
# Covariant Transforms Beyond Admissibility: Cauchy, Poisson, Averaging, and Envelopes

This module formalizes the second half of Section 4 (`sec:covariant-transform`:
`ex:cauchy-integral`, `ex:maximal-function`, Example 4.8, `re:grand-maximal-funct`) of
Vladimir V. Kisil, *The Real and Complex Techniques in Harmonic Analysis from the Point of View
of Covariant Transform* (`arXiv:1209.5072`).

## Main declarations

* `Papers.arxiv_1209_5072.cauchyFiducialPos`, `Papers.arxiv_1209_5072.cauchyFiducialNeg`,
  `Papers.arxiv_1209_5072.cauchyWaveletFun`, `Papers.arxiv_1209_5072.poissonKernelFun`,
  `Papers.arxiv_1209_5072.conjPoissonKernelFun`, `Papers.arxiv_1209_5072.cauchyWaveletL2`,
  `Papers.arxiv_1209_5072.fourier_cauchyWaveletL2_and_inadmissible`,
  `Papers.arxiv_1209_5072.gaussianWaveletL2`,
  `Papers.arxiv_1209_5072.not_isAdmissible_gaussianWaveletL2`: Cauchy, Poisson, conjugate
  Poisson, and Gaussian fiducial functionals and inadmissible wavelets (`ex:cauchy-integral`).
* `Papers.arxiv_1209_5072.modulusAvgFiducial`,
  `Papers.arxiv_1209_5072.covariantTransform_modulusAvgFiducial_eq`,
  `Papers.arxiv_1209_5072.hyperbolicFiducial`,
  `Papers.arxiv_1209_5072.iSup_hyperbolicFiducial_eq_modulusAvgFiducial`,
  `Papers.arxiv_1209_5072.covariantTransform_modulusAvg_eq_iSup_hyperbolic`: homogeneous
  modulus-averaging covariant transform (`ex:maximal-function`) and supremum linearization over
  the unit ball of $L^\infty[-1, 1]$ (`eq:nl-through-sup`).
* `Papers.arxiv_1209_5072.grandIsometrySubgroup`,
  `Papers.arxiv_1209_5072.grandMaximal_le_iSup_covariantTransform`: grand-maximal group
  realization (`re:grand-maximal-funct`).

## Source correspondence

* `sec:covariant-transform` (`epal-real-complex-tech.tex:1216-1398`): `ex:cauchy-integral`,
  `eq:cauchy-pm`, `eq:poisson-kernel`, `eq:conj-poisson-kernel`, `ex:maximal-function`,
  `eq:F-modulus-def`, `eq:hardy-max`, `eq:hyperbolic-functional`, `eq:nl-through-sup`,
  `re:grand-maximal-funct`.

See `Papers/arxiv_1209_5072/README.md` (Formalization Notes) for discussion of the Fourier
convention in Example 4.6 and the group inverse / $L^p$ scaling exponent in Example 4.7.
-/

public section

noncomputable section

namespace Papers.arxiv_1209_5072

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real FourierTransform ComplexConjugate InnerProductSpace

/-! ### Section 4.4: Example 4.6 (`ex:cauchy-integral`) — Cauchy, Poisson, and Gaussian Wavelets -/

/-- Positive/negative Cauchy fiducial functionals $F_\pm(f) = \frac{1}{\pi i} \int_{\mathbb{R}}
\frac{f(x)}{i \mp x}\,dx$ (`eq:cauchy-pm`). -/
def cauchyFiducialPos (f : ℝ → ℂ) : ℂ :=
  ((Real.pi : ℂ) * Complex.I)⁻¹ * ∫ x : ℝ, f x / (Complex.I - (x : ℂ))

theorem cauchyFiducialPos_def (f : ℝ → ℂ) :
    cauchyFiducialPos f =
      ((Real.pi : ℂ) * Complex.I)⁻¹ * ∫ x : ℝ, f x / (Complex.I - (x : ℂ)) := by
  rfl

/-- Negative Cauchy fiducial functional $F_-(f) = \frac{1}{\pi i} \int_{\mathbb{R}}
\frac{f(x)}{i + x}\,dx$ (`eq:cauchy-pm`). -/
def cauchyFiducialNeg (f : ℝ → ℂ) : ℂ :=
  ((Real.pi : ℂ) * Complex.I)⁻¹ * ∫ x : ℝ, f x / (Complex.I + (x : ℂ))

theorem cauchyFiducialNeg_def (f : ℝ → ℂ) :
    cauchyFiducialNeg f =
      ((Real.pi : ℂ) * Complex.I)⁻¹ * ∫ x : ℝ, f x / (Complex.I + (x : ℂ)) := by
  rfl

/-- Pointwise Cauchy mother wavelet $c(x) = \frac{1}{\pi i (i + x)}$, Poisson kernel
$p(x) = \frac{1}{\pi (1 + x^2)}$, and conjugate Poisson kernel
$q(x) = -\frac{x}{\pi (1 + x^2)}$ (`eq:poisson-kernel`, `eq:conj-poisson-kernel`). -/
def cauchyWaveletFun (x : ℝ) : ℂ :=
  ((Real.pi : ℂ) * Complex.I)⁻¹ * (Complex.I + (x : ℂ))⁻¹

theorem cauchyWaveletFun_def (x : ℝ) :
    cauchyWaveletFun x = ((Real.pi : ℂ) * Complex.I)⁻¹ * (Complex.I + (x : ℂ))⁻¹ := by
  rfl

/-- Pointwise Poisson kernel $p(x) = \frac{1}{\pi (1 + x^2)}$ (`eq:poisson-kernel`). -/
def poissonKernelFun (x : ℝ) : ℂ :=
  ((Real.pi⁻¹ * (1 + x ^ 2)⁻¹ : ℝ) : ℂ)

theorem poissonKernelFun_def (x : ℝ) :
    poissonKernelFun x = ((Real.pi⁻¹ * (1 + x ^ 2)⁻¹ : ℝ) : ℂ) := by
  rfl

/-- Pointwise conjugate Poisson kernel $q(x) = -\frac{x}{\pi (1 + x^2)}$
(`eq:conj-poisson-kernel`). -/
def conjPoissonKernelFun (x : ℝ) : ℂ :=
  ((-Real.pi⁻¹ * (x / (1 + x ^ 2)) : ℝ) : ℂ)

theorem conjPoissonKernelFun_def (x : ℝ) :
    conjPoissonKernelFun x = ((-Real.pi⁻¹ * (x / (1 + x ^ 2)) : ℝ) : ℂ) := by
  rfl

/-- Algebraic identities `eq:poisson-kernel` and `eq:conj-poisson-kernel` expressing the Poisson
and conjugate Poisson kernels in terms of $\frac{1}{i - x}$ and $\frac{1}{i + x}$. -/
theorem poissonKernelFun_eq_cauchyDiff (x : ℝ) :
    poissonKernelFun x =
      -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((Complex.I - (x : ℂ))⁻¹ + (Complex.I + (x : ℂ))⁻¹) ∧
    conjPoissonKernelFun x =
      (2 * (Real.pi : ℂ))⁻¹ * ((Complex.I - (x : ℂ))⁻¹ - (Complex.I + (x : ℂ))⁻¹) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm : Complex.I - (x : ℂ) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him
  have hp : Complex.I + (x : ℂ) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him
  have hprod : (Complex.I - (x : ℂ)) * (Complex.I + (x : ℂ)) = -(1 + (x : ℂ) ^ 2) := by
    calc
      (Complex.I - (x : ℂ)) * (Complex.I + (x : ℂ)) = Complex.I ^ 2 - (x : ℂ) ^ 2 := by ring
      _ = -(1 + (x : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  have hden : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
    have hpos : 0 < 1 + x ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  constructor
  · unfold poissonKernelFun
    push_cast
    rw [inv_eq_one_div (Complex.I - _), inv_eq_one_div (Complex.I + _),
      div_add_div _ _ hm hp, hprod]
    field_simp [hpi, Complex.I_ne_zero, hden]
    ring
  · unfold conjPoissonKernelFun
    push_cast
    rw [inv_eq_one_div (Complex.I - _), inv_eq_one_div (Complex.I + _),
      div_sub_div _ _ hm hp, hprod]
    field_simp [hpi, hden]
    ring

/-- The covariant transform of $F_+$ under `affQuasiRegFun p` recovers the Cauchy integral
$-2 a^{1/p} [\mathcal{C} f](b + i a)$ on the upper half-plane, so $a^{-1/p} (\mathcal{W}_{F_+} f)
(a, b) = -2 [\mathcal{C} f](b + i a)$ (`ex:cauchy-integral`). -/
theorem covariantTransform_cauchyFiducialPos_eq (p : ℝ) (f : ℝ → ℂ) (g : AffGroup) :
    covariantTransform (affQuasiRegFun p) cauchyFiducialPos f g =
      -2 * ((g.scale ^ (1 / p) : ℝ) : ℂ) *
        cauchyIntegral f ((g.shift : ℂ) + (g.scale : ℂ) * Complex.I) := by
  rw [covariantTransform_apply, cauchyFiducialPos, cauchyIntegral_def]
  have hinv_act : ∀ x : ℝ, affQuasiRegFun p g⁻¹ f x =
      ((g.scale ^ (1 / p) : ℝ) : ℂ) * f (g.scale * x + g.shift) := fun x ↦ by
    simp only [affQuasiRegFun_def, AffGroup.inv_scale, AffGroup.inv_shift,
      Real.inv_rpow g.scale_pos.le, Real.rpow_neg g.scale_pos.le, inv_inv]
    congr 2
    field_simp [g.scale_ne_zero]
    ring
  simp_rw [hinv_act]
  have hsub := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun y : ℝ ↦ ((g.scale ^ (1 / p) : ℝ) : ℂ) * f (y + g.shift) /
      (Complex.I - ((y / g.scale : ℝ) : ℂ))) g.shift
  have hdil := Measure.integral_comp_div
    (fun x : ℝ ↦ ((g.scale ^ (1 / p) : ℝ) : ℂ) * f (g.scale * x + g.shift) /
      (Complex.I - (x : ℂ))) g.scale
  simp only [abs_of_pos g.scale_pos, Complex.real_smul] at hdil
  have hdiv_eq : (∫ y : ℝ, ((g.scale ^ (1 / p) : ℝ) : ℂ) * f (g.scale * (y / g.scale) + g.shift) /
      (Complex.I - ((y / g.scale : ℝ) : ℂ))) =
      ∫ t : ℝ, ((g.scale ^ (1 / p) : ℝ) : ℂ) * f t /
        (Complex.I - (((t - g.shift) / g.scale : ℝ) : ℂ)) := by
    have hcongr : (fun y : ℝ ↦
        ((g.scale ^ (1 / p) : ℝ) : ℂ) * f (g.scale * (y / g.scale) + g.shift) /
          (Complex.I - ((y / g.scale : ℝ) : ℂ))) =
        fun y : ℝ ↦ ((g.scale ^ (1 / p) : ℝ) : ℂ) * f (y + g.shift) /
          (Complex.I - ((y / g.scale : ℝ) : ℂ)) := by
      ext y; rw [mul_div_cancel₀ _ g.scale_ne_zero]
    rw [hcongr, ← hsub]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [sub_add_cancel]
  have h1 := congrArg (((g.scale : ℂ)⁻¹) * ·) hdil
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr g.scale_ne_zero), one_mul,
    hdiv_eq] at h1
  rw [← h1]
  have hpull : (∫ t : ℝ, ((g.scale ^ (1 / p) : ℝ) : ℂ) * f t /
      (Complex.I - (((t - g.shift) / g.scale : ℝ) : ℂ))) =
      (-(g.scale : ℂ) * ((g.scale ^ (1 / p) : ℝ) : ℂ)) *
        ∫ t : ℝ, f t / ((t : ℂ) - ((g.shift : ℂ) + (g.scale : ℂ) * Complex.I)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hsc : (g.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr g.scale_ne_zero
    have hden₁ : Complex.I - (((t - g.shift) / g.scale : ℝ) : ℂ) ≠ 0 := by
      intro h0; have him := congrArg Complex.im h0; simp at him
    have hden₂ : (t : ℂ) - ((g.shift : ℂ) + (g.scale : ℂ) * Complex.I) ≠ 0 := by
      intro h0; have him := congrArg Complex.im h0; simp [g.scale_ne_zero] at him
    rw [div_eq_iff hden₁]
    push_cast
    field_simp [hsc, hden₂]
    ring
  rw [hpull]
  have hsc : (g.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr g.scale_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hsc, hpi, Complex.I_ne_zero]

private lemma memLp_cauchyWaveletFun : MemLp cauchyWaveletFun 2 volume := by
  have hm : Continuous cauchyWaveletFun := by
    unfold cauchyWaveletFun
    refine continuous_const.mul (Continuous.inv₀ (continuous_const.add Complex.continuous_ofReal)
      fun x h0 ↦ ?_)
    have him := congrArg Complex.im h0
    simp at him
  have hint_sq : Integrable (fun x : ℝ ↦ ‖cauchyWaveletFun x‖ ^ 2) volume := by
    have heq : (fun x : ℝ ↦ ‖cauchyWaveletFun x‖ ^ 2) =
        fun x : ℝ ↦ (Real.pi ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ := by
      ext x
      have hnorm_ix : ‖Complex.I + (x : ℂ)‖ ^ 2 = 1 + x ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [sq]; ring
      unfold cauchyWaveletFun
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, norm_inv, mul_pow, inv_pow, inv_pow, hnorm_ix]
    rw [heq]
    exact integrable_inv_one_add_sq.const_mul _
  exact memLp_two_of_integrable_norm_sq hm.aestronglyMeasurable hint_sq

/-- $L^2(\mathbb{R})$ Cauchy mother wavelet $c(x) = \frac{1}{\pi i (i + x)}$
(`ex:cauchy-integral`). -/
def cauchyWaveletL2 : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_cauchyWaveletFun.toLp cauchyWaveletFun

theorem coeFn_cauchyWaveletL2 : ⇑cauchyWaveletL2 =ᵐ[volume] cauchyWaveletFun :=
  memLp_cauchyWaveletFun.coeFn_toLp

/-- Inner product representation $F_+(f) = \⟪c, f\⟫_{\mathbb{C}}$ on $L^2(\mathbb{R})$
(`epal-real-complex-tech.tex:1227`). -/
theorem inner_cauchyWaveletL2_eq_cauchyFiducialPos (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪cauchyWaveletL2, f⟫_ℂ = cauchyFiducialPos f := by
  have hcoe : ⇑cauchyWaveletL2 =ᵐ[volume] cauchyWaveletFun := memLp_cauchyWaveletFun.coeFn_toLp
  rw [L2.inner_def, cauchyFiducialPos, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hcoe] with x hx
  rw [RCLike.inner_apply, hx, cauchyWaveletFun, map_mul, map_inv₀, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_inv₀, map_add, Complex.conj_I, Complex.conj_ofReal]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm : Complex.I - (x : ℂ) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him
  have hm' : -Complex.I + (x : ℂ) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him
  field_simp [hpi, Complex.I_ne_zero, hm, hm']
  ring

/-- Explicit Laplace/Fourier integral $\int_0^\infty e^{-2\pi (a - i x) \lambda}\,d\lambda =
\frac{1}{2\pi (a - i x)}$ for $a > 0$ and $x \in \mathbb{R}$. -/
theorem integral_Ioi_exp_neg_two_pi_mul {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ lam in Ioi (0 : ℝ),
        Complex.exp (-2 * (Real.pi : ℂ) * ((a : ℂ) - Complex.I * (x : ℂ)) * (lam : ℂ)) =
      (2 * (Real.pi : ℂ) * ((a : ℂ) - Complex.I * (x : ℂ)))⁻¹ := by
  let z : ℂ := -2 * (Real.pi : ℂ) * ((a : ℂ) - Complex.I * (x : ℂ))
  have hz_ne : z ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) ?_
    intro h0
    have hre := congrArg Complex.re h0
    simp [ha.ne'] at hre
  let F : ℝ → ℂ := fun lam ↦ z⁻¹ * Complex.exp (z * (lam : ℂ))
  have hderiv : ∀ lam ∈ Ici (0 : ℝ), HasDerivAt F (Complex.exp (z * (lam : ℂ))) lam := by
    intro lam _
    refine (((Complex.ofRealCLM.hasDerivAt (x := lam)).const_mul z).cexp.const_mul z⁻¹).congr_deriv
      ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, ← mul_assoc]
    rw [mul_right_comm, inv_mul_cancel₀ hz_ne, one_mul]
  have hnorm_exp : ∀ lam : ℝ, ‖Complex.exp (z * (lam : ℂ))‖ = Real.exp (-2 * Real.pi * a * lam) :=
    fun lam ↦ by
      rw [Complex.norm_exp]
      congr 1
      dsimp only [z]
      simp [Complex.mul_re]
  have hint : IntegrableOn (fun lam : ℝ ↦ Complex.exp (z * (lam : ℂ))) (Ioi 0) volume := by
    have hreal : IntegrableOn (fun lam : ℝ ↦ Real.exp (-(2 * Real.pi * a) * lam)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0
    refine hreal.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun lam ↦ ?_)
    rw [hnorm_exp lam]
    ring_nf; exact le_rfl
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hlim_exp : Tendsto (fun lam : ℝ ↦ Real.exp (-2 * Real.pi * a * lam)) atTop (𝓝 0) := by
      have hc : -2 * Real.pi * a < 0 := by nlinarith [Real.pi_pos, ha]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)
    have hlim_z : Tendsto (fun lam : ℝ ↦ ‖z⁻¹‖ * Real.exp (-2 * Real.pi * a * lam)) atTop (𝓝 0) :=
      by rw [← mul_zero ‖z⁻¹‖]; exact hlim_exp.const_mul ‖z⁻¹‖
    refine squeeze_zero_norm (fun lam ↦ ?_) hlim_z
    dsimp only [F]
    rw [norm_mul, hnorm_exp lam]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  dsimp only [F] at hftc
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub] at hftc
  rw [hftc]
  dsimp only [z]
  have hd : 2 * (Real.pi : ℂ) * ((a : ℂ) - Complex.I * (x : ℂ)) ≠ 0 := by
    intro h0; exact hz_ne (by linear_combination -h0)
  field_simp [hd]

private lemma fourier_fourier_eq_reflectionL2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (𝓕 (𝓕 f : Lp ℂ 2 volume) : Lp ℂ 2 volume) = reflectionL2 f := by
  let L₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap.comp
      (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap
  let L₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    reflectionL2.toLinearIsometry.toContinuousLinearMap
  change L₁ f = L₂ f
  suffices hL : L₁ = L₂ from congrFun (congrArg DFunLike.coe hL) f
  have hd := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top
  have hsub : range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) ⊆
      {u | L₁ u = L₂ u} := by
    rintro _ ⟨φ, rfl⟩
    change (𝓕 (𝓕 (φ.toLp 2)) : Lp ℂ 2 volume) = reflectionL2 (φ.toLp 2)
    have hφ₁ : Integrable (φ : ℝ → ℂ) volume := φ.integrable
    have hφ₂ : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2
    have htoLp : φ.toLp 2 = hφ₂.toLp φ :=
      Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
    have hfour_φ : (𝓕 φ : SchwartzMap ℝ ℂ).toLp 2 = 𝓕 (φ.toLp 2) := by
      refine Lp.ext ?_
      rw [htoLp]
      filter_upwards [(𝓕 φ : SchwartzMap ℝ ℂ).coeFn_toLp 2 volume,
        hφ₁.coeFn_fourier_toLp hφ₂] with y h1 h2
      rw [h1, h2]; rfl
    rw [← hfour_φ]
    have hψ₁ : Integrable (𝓕 φ : SchwartzMap ℝ ℂ) volume := (𝓕 φ : SchwartzMap ℝ ℂ).integrable
    have hψ₂ : MemLp (𝓕 φ : SchwartzMap ℝ ℂ) 2 volume := (𝓕 φ : SchwartzMap ℝ ℂ).memLp 2
    have htoLp_ψ : (𝓕 φ : SchwartzMap ℝ ℂ).toLp 2 = hψ₂.toLp (𝓕 φ : SchwartzMap ℝ ℂ) :=
      Lp.ext (((𝓕 φ : SchwartzMap ℝ ℂ).coeFn_toLp 2 volume).trans hψ₂.coeFn_toLp.symm)
    rw [htoLp_ψ]
    refine Lp.ext ?_
    filter_upwards [hψ₁.coeFn_fourier_toLp hψ₂, coeFn_reflectionL2 (φ.toLp 2),
      ae_eq_comp_qmp quasiMeasurePreserving_neg_real (φ.coeFn_toLp 2 volume)] with x h1 h2 h3
    rw [h1, h2, h3]
    have hinv_eq : 𝓕 (⇑(𝓕 φ : SchwartzMap ℝ ℂ)) x =
        (𝓕⁻ (𝓕 φ : SchwartzMap ℝ ℂ)) (-x) := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [hinv_eq]
    exact congrArg (fun u : SchwartzMap ℝ ℂ ↦ u (-x)) (FourierTransform.fourierInv_fourier_eq φ)
  have huniv := hd.closure_eq ▸ closure_minimal hsub (isClosed_eq L₁.continuous L₂.continuous)
  exact ContinuousLinearMap.ext fun u ↦ huniv (mem_univ u)

/-- The $L^2$ Fourier transform of `cauchyWaveletL2` is
$-2 \chi_{(0, \infty)}(\lambda) e^{-2\pi \lambda}$, so `cauchyWaveletL2 ∈ hardySpaceL2`, its
Calderón integral diverges (`calderonPosConst cauchyWaveletL2 = ∞`), and `cauchyWaveletL2` is
inadmissible on `AffGroup` (`ex:cauchy-integral`). -/
theorem fourier_cauchyWaveletL2_and_inadmissible :
    (⇑(𝓕 cauchyWaveletL2 : Lp ℂ 2 volume) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator fun lam : ℝ ↦ -2 * Complex.exp (-2 * Real.pi * lam)) ∧
    cauchyWaveletL2 ∈ hardySpaceL2 ∧
    calderonPosConst cauchyWaveletL2 = ∞ ∧
    ¬ IsAdmissibleWavelet affQuasiRegL2 AffGroup.leftHaar cauchyWaveletL2 := by
  let g_fun : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun lam : ℝ ↦
    ((-2 * Real.exp (-2 * Real.pi * lam) : ℝ) : ℂ)
  have hg_int : Integrable g_fun volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    have hr := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos two_pos Real.pi_pos))
      0).const_mul (-2)
    simpa [IntegrableOn, neg_mul] using Complex.ofRealCLM.integrable_comp hr
  have hg_bdd : ∀ lam : ℝ, ‖g_fun lam‖ ≤ 2 := fun lam ↦ by
    unfold g_fun
    by_cases h : 0 < lam
    · rw [indicator_of_mem (mem_Ioi.mpr h), Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-2 * Real.pi * lam) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, h])
      linarith
    · rw [indicator_of_notMem (show lam ∉ Ioi (0 : ℝ) from h), norm_zero]; norm_num
  have hg_l2 : MemLp g_fun 2 volume := memLp_two_of_bdd_integrable hg_int 2 hg_bdd
  have hinv_four : ∀ x : ℝ, 𝓕⁻ g_fun x = cauchyWaveletFun x := by
    intro x
    rw [Real.fourierInv_eq]
    simp_rw [Circle.smul_def, smul_eq_mul]
    have hind : (fun lam : ℝ ↦ (Real.fourierChar (inner ℝ lam x) : ℂ) * g_fun lam) =
        (Ioi (0 : ℝ)).indicator fun lam : ℝ ↦
          (-2 : ℂ) * Complex.exp
            (-2 * (Real.pi : ℂ) * (((1 : ℝ) : ℂ) - Complex.I * (x : ℂ)) * ↑lam) := by
      ext lam
      by_cases h : 0 < lam
      · have hin : inner ℝ lam x = x * lam := by rw [RCLike.inner_apply, conj_trivial]
        simp only [g_fun, indicator_of_mem (mem_Ioi.mpr h), hin, Real.fourierChar_apply]
        push_cast
        rw [← mul_left_comm (-2 : ℂ), ← Complex.exp_add]
        congr 2; ring
      · have hnot : lam ∉ Ioi (0 : ℝ) := h
        simp [g_fun, indicator_of_notMem hnot]
    rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_exp_neg_two_pi_mul one_pos x, Complex.ofReal_one, cauchyWaveletFun]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hden₁ : (1 : ℂ) - Complex.I * (x : ℂ) ≠ 0 := by
      intro h0; have hre := congrArg Complex.re h0; simp at hre
    have hden₂ : Complex.I + (x : ℂ) ≠ 0 := by
      intro h0; have him := congrArg Complex.im h0; simp at him
    field_simp [hpi, Complex.I_ne_zero, hden₁, hden₂]
    linear_combination -Complex.I_sq
  have hg_four_eq : (𝓕 cauchyWaveletL2 : Lp ℂ 2 volume) = hg_l2.toLp g_fun := by
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).symm.injective
    change (𝓕⁻ (𝓕 cauchyWaveletL2) : Lp ℂ 2 volume) = 𝓕⁻ (hg_l2.toLp g_fun)
    rw [FourierTransform.fourierInv_fourier_eq]
    have hg_neg_int : Integrable (fun y : ℝ ↦ g_fun (-y)) volume := hg_int.comp_neg
    have hg_neg_l2 : MemLp (fun y : ℝ ↦ g_fun (-y)) 2 volume :=
      hg_l2.comp_measurePreserving (Measure.measurePreserving_neg volume)
    have hrefl_eq : reflectionL2 (hg_l2.toLp g_fun) = hg_neg_l2.toLp (fun y ↦ g_fun (-y)) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_reflectionL2 (hg_l2.toLp g_fun),
        ae_eq_comp_qmp quasiMeasurePreserving_neg_real hg_l2.coeFn_toLp,
        hg_neg_l2.coeFn_toLp] with y h1 h2 h3
      rw [h1, h2, h3]
    have hinv_as_four : (𝓕⁻ (hg_l2.toLp g_fun) : Lp ℂ 2 volume) =
        𝓕 (reflectionL2 (hg_l2.toLp g_fun)) := by
      apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
      change (𝓕 (𝓕⁻ (hg_l2.toLp g_fun)) : Lp ℂ 2 volume) =
        𝓕 (𝓕 (reflectionL2 (hg_l2.toLp g_fun)))
      rw [FourierTransform.fourier_fourierInv_eq, fourier_fourier_eq_reflectionL2,
        reflectionL2_reflectionL2]
    have hinv_ae : ⇑(𝓕⁻ (hg_l2.toLp g_fun) : Lp ℂ 2 volume) =ᵐ[volume] 𝓕⁻ g_fun := by
      rw [hinv_as_four, hrefl_eq]
      filter_upwards [hg_neg_int.coeFn_fourier_toLp hg_neg_l2] with x hx
      rw [hx, ← Real.fourierInv_eq_fourier_comp_neg]
    have hcoe_cw : ⇑cauchyWaveletL2 =ᵐ[volume] cauchyWaveletFun := memLp_cauchyWaveletFun.coeFn_toLp
    refine Lp.ext ?_
    filter_upwards [hcoe_cw, hinv_ae] with x h1 h2
    rw [h1, h2, hinv_four x]
  have hae_four : ⇑(𝓕 cauchyWaveletL2 : Lp ℂ 2 volume) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator fun lam : ℝ ↦ -2 * Complex.exp (-2 * Real.pi * lam) := by
    rw [hg_four_eq]
    filter_upwards [hg_l2.coeFn_toLp] with lam hlam
    rw [hlam]
    unfold g_fun
    by_cases h : 0 < lam
    · simp [indicator_of_mem (mem_Ioi.mpr h), Complex.ofReal_exp]
    · have hnot : lam ∉ Ioi (0 : ℝ) := h
      simp [indicator_of_notMem hnot]
  have hmem_hardy : cauchyWaveletL2 ∈ hardySpaceL2 := by
    rw [mem_hardySpaceL2_iff_fourier_mem_posFreqL2, mem_posFreqL2_iff]
    filter_upwards [ae_of_ae_eq hae_four] with lam hlam hle
    rw [hlam, indicator_of_notMem (not_lt.mpr hle)]
  have hcald_top : calderonPosConst cauchyWaveletL2 = ∞ := by
    rw [calderonPosConst_def]
    have hdyadic : ∀ N : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-4 * Real.pi)) ≤
        ∫⁻ lam in Ioi (0 : ℝ),
          ‖(𝓕 cauchyWaveletL2 : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal lam ∂volume := by
      intro N
      have hblock : ∀ k : ℕ, ENNReal.ofReal (2 * Real.exp (-4 * Real.pi)) ≤
          ∫⁻ lam in Ioc (2 ^ (-(k + 1 : ℤ)) : ℝ) (2 ^ (-(k : ℤ)) : ℝ),
            ‖(𝓕 cauchyWaveletL2 : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal lam ∂volume := by
        intro k
        have hlen : volume (Ioc (2 ^ (-(k + 1 : ℤ)) : ℝ) (2 ^ (-(k : ℤ)) : ℝ)) =
            ENNReal.ofReal (2 ^ (-(k + 1 : ℤ))) := by
          rw [Real.volume_Ioc]
          congr 1
          have hpow : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
            rw [neg_add, zpow_add₀ two_ne_zero, zpow_neg_one]; ring
          linarith
        calc
          ENNReal.ofReal (2 * Real.exp (-4 * Real.pi))
            = ENNReal.ofReal (4 * Real.exp (-4 * Real.pi) * (2 ^ (k : ℤ))) *
                volume (Ioc (2 ^ (-(k + 1 : ℤ)) : ℝ) (2 ^ (-(k : ℤ)) : ℝ)) := by
                rw [hlen, ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have hz : (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-(k + 1 : ℤ)) = 2⁻¹ := by
                  rw [← zpow_add₀ two_ne_zero]
                  have he : (k : ℤ) + -(k + 1 : ℤ) = -1 := by omega
                  rw [he, zpow_neg_one]
                calc
                  2 * Real.exp (-4 * Real.pi)
                    = 4 * Real.exp (-4 * Real.pi) * 2⁻¹ := by ring
                  _ = 4 * Real.exp (-4 * Real.pi) * (2 ^ (k : ℤ) * 2 ^ (-(k + 1 : ℤ))) := by
                      rw [hz]
                  _ = _ := by ring
          _ = ∫⁻ _ in Ioc (2 ^ (-(k + 1 : ℤ)) : ℝ) (2 ^ (-(k : ℤ)) : ℝ),
                ENNReal.ofReal (4 * Real.exp (-4 * Real.pi) * (2 ^ (k : ℤ))) ∂volume := by
                rw [setLIntegral_const]
          _ ≤ ∫⁻ lam in Ioc (2 ^ (-(k + 1 : ℤ)) : ℝ) (2 ^ (-(k : ℤ)) : ℝ),
                ‖(𝓕 cauchyWaveletL2 : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal lam ∂volume := by
                refine setLIntegral_mono_ae' measurableSet_Ioc ?_
                filter_upwards [ae_of_ae_eq hae_four] with lam hlam ⟨hlo, hhi⟩
                have hpos : 0 < lam := (zpow_pos two_pos _).trans hlo
                have h1 : lam ≤ 1 := hhi.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
                rw [hlam, indicator_of_mem (mem_Ioi.mpr hpos), ← ofReal_norm,
                  ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos hpos]
                refine ENNReal.ofReal_le_ofReal ?_
                have hn_exp : ‖(-2 : ℂ) * Complex.exp (-2 * ↑Real.pi * ↑lam)‖ ^ 2 =
                    4 * Real.exp (-4 * Real.pi * lam) := by
                  have hcast : (-2 : ℂ) * Complex.exp (-2 * ↑Real.pi * ↑lam) =
                      ((-2 * Real.exp (-2 * Real.pi * lam) : ℝ) : ℂ) := by
                    push_cast; rfl
                  rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
                    ← Real.exp_nat_mul]
                  ring_nf
                rw [hn_exp, le_div_iff₀ hpos]
                have hexp_ge : Real.exp (-4 * Real.pi) ≤ Real.exp (-4 * Real.pi * lam) :=
                  Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, h1])
                have hlam_inv : lam * (2 : ℝ) ^ (k : ℤ) ≤ 1 := by
                  calc
                    lam * (2 : ℝ) ^ (k : ℤ) ≤ (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (k : ℤ) :=
                      mul_le_mul_of_nonneg_right hhi (zpow_nonneg (by norm_num) _)
                    _ = 1 := by rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ two_ne_zero)]
                calc
                  4 * Real.exp (-4 * Real.pi) * (2 : ℝ) ^ (k : ℤ) * lam
                    = 4 * Real.exp (-4 * Real.pi) * (lam * (2 : ℝ) ^ (k : ℤ)) := by ring
                  _ ≤ 4 * Real.exp (-4 * Real.pi) * 1 :=
                      mul_le_mul_of_nonneg_left hlam_inv (by positivity)
                  _ ≤ 4 * Real.exp (-4 * Real.pi * lam) := by linarith
      have hdisj : Pairwise fun i j : ℕ ↦
          Disjoint (Ioc (2 ^ (-(i + 1 : ℤ)) : ℝ) (2 ^ (-(i : ℤ)) : ℝ))
            (Ioc (2 ^ (-(j + 1 : ℤ)) : ℝ) (2 ^ (-(j : ℤ)) : ℝ)) := by
        intro i j hij
        wlog hlt : i < j generalizing i j
        · exact (this hij.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
        refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
        have hle : (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-(i + 1 : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith [hxi.1, hxj.2]
      calc
        (N : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-4 * Real.pi))
          = ∑ k ∈ Finset.range N, ENNReal.ofReal (2 * Real.exp (-4 * Real.pi)) := by simp
        _ ≤ ∑ k ∈ Finset.range N,
              ∫⁻ lam in Ioc (2 ^ (-(k + 1 : ℤ)) : ℝ) (2 ^ (-(k : ℤ)) : ℝ),
                ‖(𝓕 cauchyWaveletL2 : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal lam ∂volume :=
              Finset.sum_le_sum fun k _ ↦ hblock k
        _ = ∫⁻ lam in ⋃ k ∈ Finset.range N,
              Ioc (2 ^ (-(k + 1 : ℤ)) : ℝ) (2 ^ (-(k : ℤ)) : ℝ),
              ‖(𝓕 cauchyWaveletL2 : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal lam ∂volume :=
              (lintegral_biUnion_finset (fun k _ _ _ hne ↦ hdisj hne)
                (fun _ _ ↦ measurableSet_Ioc) _).symm
        _ ≤ _ := lintegral_mono_set (iUnion₂_subset fun k _ x hx ↦
              (zpow_pos two_pos _).trans hx.1)
    by_contra hne
    have hc : 0 < 2 * Real.exp (-4 * Real.pi) := by positivity
    set M := (∫⁻ lam in Ioi (0 : ℝ),
      ‖(𝓕 cauchyWaveletL2 : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal lam ∂volume).toReal
    obtain ⟨N, hN⟩ := exists_nat_gt (M / (2 * Real.exp (-4 * Real.pi)))
    have hle : ((N : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-4 * Real.pi))).toReal ≤ M :=
      ENNReal.toReal_mono hne (hdyadic N)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ENNReal.toReal_ofReal (by positivity)] at hle
    linarith [(div_lt_iff₀ hc).mp hN]
  have hinadm : ¬ IsAdmissibleWavelet affQuasiRegL2 AffGroup.leftHaar cauchyWaveletL2 := by
    rw [isAdmissibleWavelet_def]
    rintro ⟨_, hmem⟩
    have hwt_explicit : ∀ g : AffGroup,
        waveletTransform affQuasiRegL2 cauchyWaveletL2 cauchyWaveletL2 g =
          (2 * ((g.scale ^ (1 / 2 : ℝ) : ℝ) : ℂ)) /
            ((Real.pi : ℂ) * (((g.scale + 1 : ℝ) : ℂ) - Complex.I * (g.shift : ℂ))) := by
      intro g
      rw [waveletTransform_eq_inner_of_isUnitary isUnitary_affQuasiRegL2,
        ← Lp.inner_fourier_eq, fourier_affQuasiRegL2, L2.inner_def]
      have hcongr : (fun lam : ℝ ↦
          ⟪affCoadjointL2 g (𝓕 cauchyWaveletL2) lam, (𝓕 cauchyWaveletL2 : Lp ℂ 2 volume) lam⟫_ℂ)
            =ᵐ[volume]
          (Ioi (0 : ℝ)).indicator fun lam : ℝ ↦
            (4 * ((g.scale ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-2 * (Real.pi : ℂ) *
                (((g.scale + 1 : ℝ) : ℂ) - Complex.I * (g.shift : ℂ)) * ↑lam) := by
        filter_upwards [coeFn_affCoadjointL2 g (𝓕 cauchyWaveletL2),
          ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero) hae_four,
          hae_four] with lam h1 h2 h3
        rw [RCLike.inner_apply, h1, h2, h3]
        by_cases hpos : 0 < lam
        · have hsc_pos : 0 < g.scale * lam := mul_pos g.scale_pos hpos
          rw [indicator_of_mem (mem_Ioi.mpr hpos), indicator_of_mem (mem_Ioi.mpr hsc_pos),
            indicator_of_mem (mem_Ioi.mpr hpos)]
          have hconj_e1 : starRingEnd ℂ (-2 * ↑Real.pi * Complex.I * ↑g.shift * ↑lam) =
              2 * (Real.pi : ℂ) * Complex.I * (g.shift : ℂ) * (lam : ℂ) := by
            simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
            ring
          have hconj_e2 : starRingEnd ℂ (-2 * ↑Real.pi * ↑(g.scale * lam)) =
              -2 * (Real.pi : ℂ) * (g.scale : ℂ) * (lam : ℂ) := by
            simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal]
            push_cast; ring
          rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, hconj_e1,
            map_mul, map_neg, map_ofNat, ← Complex.exp_conj, hconj_e2]
          calc
            (-2 * Complex.exp (-2 * ↑Real.pi * ↑lam)) *
                (↑(g.scale ^ (1 / 2 : ℝ)) *
                  Complex.exp (2 * ↑Real.pi * Complex.I * ↑g.shift * ↑lam) *
                  (-2 * Complex.exp (-2 * ↑Real.pi * ↑g.scale * ↑lam)))
              = (4 * ((g.scale ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
                  (Complex.exp (2 * ↑Real.pi * Complex.I * ↑g.shift * ↑lam) *
                    Complex.exp (-2 * ↑Real.pi * ↑g.scale * ↑lam) *
                    Complex.exp (-2 * ↑Real.pi * ↑lam)) := by ring
            _ = _ := by
                rw [← Complex.exp_add, ← Complex.exp_add]
                congr 2; push_cast; ring
        · have hnot : lam ∉ Ioi (0 : ℝ) := hpos
          have hsc_not : g.scale * lam ∉ Ioi (0 : ℝ) := fun hm ↦
            hpos ((mul_pos_iff_of_pos_left g.scale_pos).mp hm)
          simp [indicator_of_notMem hnot, indicator_of_notMem hsc_not]
      rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioi, integral_const_mul,
        integral_Ioi_exp_neg_two_pi_mul (by linarith [g.scale_pos] : 0 < g.scale + 1)]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hden : ((g.scale + 1 : ℝ) : ℂ) - Complex.I * (g.shift : ℂ) ≠ 0 := by
        intro h0
        have hsc1 : g.scale + 1 ≠ 0 := by linarith [g.scale_pos]
        have hre := congrArg Complex.re h0
        simp [hsc1] at hre
      field_simp [hpi, hden]; ring
    have hlt_int : ∫⁻ g : AffGroup,
        ‖waveletTransform affQuasiRegL2 cauchyWaveletL2 cauchyWaveletL2 g‖ₑ ^ 2
          ∂AffGroup.leftHaar < ∞ := by
      have hm := hasFiniteIntegral_iff_eNorm.mp
        (hmem.integrable_norm_pow two_ne_zero).hasFiniteIntegral
      have heq : (fun g : AffGroup ↦
          ‖waveletTransform affQuasiRegL2 cauchyWaveletL2 cauchyWaveletL2 g‖ₑ ^ 2) =
          fun g : AffGroup ↦
            ‖‖waveletTransform affQuasiRegL2 cauchyWaveletL2 cauchyWaveletL2 g‖ ^ 2‖ₑ := by
        ext g
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
          ENNReal.ofReal_pow (norm_nonneg _)]
      rwa [heq]
    have hcont_wt :
        Continuous (waveletTransform affQuasiRegL2 cauchyWaveletL2 cauchyWaveletL2) := by
      have heq : waveletTransform affQuasiRegL2 cauchyWaveletL2 cauchyWaveletL2 =
          fun g ↦ ⟪affQuasiRegL2 g cauchyWaveletL2, cauchyWaveletL2⟫_ℂ :=
        funext fun g ↦ waveletTransform_eq_inner_of_isUnitary isUnitary_affQuasiRegL2 _ _ g
      rw [heq]; exact isJointlyContinuous_affQuasiRegL2.continuous_inner_apply _ _
    rw [AffGroup.lintegral_leftHaar_eq_log _ (hcont_wt.measurable.eNorm.pow_const 2)] at hlt_int
    have hlow : ∫⁻ _ in Iio (0 : ℝ), ∫⁻ _ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((4 : ℝ) / (5 * Real.pi ^ 2)) ∂volume ∂volume ≤
        ∫⁻ u : ℝ, ∫⁻ b : ℝ, ENNReal.ofReal (Real.exp (-u)) *
          ‖waveletTransform affQuasiRegL2 cauchyWaveletL2 cauchyWaveletL2
            (AffGroup.logHomeomorph (u, b))‖ₑ ^ 2 ∂volume ∂volume := by
      refine (setLIntegral_mono' measurableSet_Iio fun u hu ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      refine (setLIntegral_mono' measurableSet_Ioo fun b hb ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [hwt_explicit (AffGroup.logHomeomorph (u, b)), AffGroup.logHomeomorph_scale,
        AffGroup.logHomeomorph_shift, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heu_le : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr (mem_Iio.mp hu).le
      have hpos_r : 0 < Real.exp u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (Real.exp_pos u) _
      have hsq_num : ‖(2 : ℂ) * ↑(Real.exp u ^ (1 / 2 : ℝ))‖ ^ 2 = 4 * Real.exp u := by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hpos_r.le,
          mul_pow, sq (Real.exp u ^ _), ← Real.rpow_add (Real.exp_pos u)]
        norm_num
      have hsq_den : ‖(Real.pi : ℂ) * (↑(Real.exp u + 1) - Complex.I * ↑b)‖ ^ 2 =
          Real.pi ^ 2 * ((Real.exp u + 1) ^ 2 + b ^ 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_pow,
          Complex.sq_norm, Complex.normSq_apply]
        have hre : (↑(Real.exp u + 1) - Complex.I * ↑b : ℂ).re = Real.exp u + 1 := by
          simp [-Complex.ofReal_exp]
        have him : (↑(Real.exp u + 1) - Complex.I * ↑b : ℂ).im = -b := by
          simp [-Complex.ofReal_exp]
        rw [hre, him]; ring
      rw [norm_div, div_pow, hsq_num, hsq_den]
      have hden_le : Real.pi ^ 2 * ((Real.exp u + 1) ^ 2 + b ^ 2) ≤ 5 * Real.pi ^ 2 := by
        have hb2 : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
        have he2 : (Real.exp u + 1) ^ 2 ≤ 4 := by nlinarith [Real.exp_pos u, heu_le]
        nlinarith [sq_nonneg Real.pi]
      have hcancel : Real.exp (-u) * (4 * Real.exp u /
          (Real.pi ^ 2 * ((Real.exp u + 1) ^ 2 + b ^ 2))) =
          4 / (Real.pi ^ 2 * ((Real.exp u + 1) ^ 2 + b ^ 2)) := by
        rw [← mul_div_assoc, ← mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          mul_one]
      rw [hcancel]
      exact div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (sq_pos_of_pos Real.pi_pos) (by positivity)) hden_le
    simp only [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
      Real.volume_Iio] at hlow
    have htop : ENNReal.ofReal (4 / (5 * Real.pi ^ 2)) * ∞ = ∞ :=
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    rw [htop] at hlow
    exact not_lt_of_ge hlow hlt_int
  exact ⟨hae_four, hmem_hardy, hcald_top, hinadm⟩

private lemma memLp_gaussianFun :
    MemLp (fun x : ℝ ↦ ((Real.exp (-(x ^ 2)) : ℝ) : ℂ)) 2 volume := by
  have hm : Continuous (fun x : ℝ ↦ ((Real.exp (-(x ^ 2)) : ℝ) : ℂ)) := by fun_prop
  have hint : Integrable (fun x : ℝ ↦ ((Real.exp (-(x ^ 2)) : ℝ) : ℂ)) volume := by
    refine integrable_inv_one_add_sq.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      le_inv_comm₀ (Real.exp_pos _) (by positivity), Real.exp_neg, inv_inv]
    linarith [Real.add_one_le_exp (x ^ 2)]
  exact memLp_two_of_bdd_integrable hint 1 fun x ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])

/-- $L^2(\mathbb{R})$ Gaussian vector $G(x) = e^{-x^2}$, which is NOT an admissible wavelet on
`AffGroup` (`ex:cauchy-integral`, `epal-real-complex-tech.tex:1272`). -/
def gaussianWaveletL2 : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_gaussianFun.toLp fun x : ℝ ↦ ((Real.exp (-(x ^ 2)) : ℝ) : ℂ)

theorem not_isAdmissible_gaussianWaveletL2 :
    ¬ IsAdmissibleWavelet affQuasiRegL2 AffGroup.leftHaar gaussianWaveletL2 := by
  rw [isAdmissibleWavelet_def]
  rintro ⟨_, hmem⟩
  have hlt : ∫⁻ g : AffGroup,
      ‖waveletTransform affQuasiRegL2 gaussianWaveletL2 gaussianWaveletL2 g‖ₑ ^ 2
        ∂AffGroup.leftHaar < ∞ := by
    have hm := hasFiniteIntegral_iff_eNorm.mp
      (hmem.integrable_norm_pow two_ne_zero).hasFiniteIntegral
    have heq : (fun g : AffGroup ↦
        ‖waveletTransform affQuasiRegL2 gaussianWaveletL2 gaussianWaveletL2 g‖ₑ ^ 2) =
        fun g : AffGroup ↦
          ‖‖waveletTransform affQuasiRegL2 gaussianWaveletL2 gaussianWaveletL2 g‖ ^ 2‖ₑ := by
      ext g
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _)]
    rwa [heq]
  have hcont : Continuous
      (waveletTransform affQuasiRegL2 gaussianWaveletL2 gaussianWaveletL2) := by
    have heq : waveletTransform affQuasiRegL2 gaussianWaveletL2 gaussianWaveletL2 =
        fun g ↦ ⟪affQuasiRegL2 g gaussianWaveletL2, gaussianWaveletL2⟫_ℂ :=
      funext fun g ↦ waveletTransform_eq_inner_of_isUnitary isUnitary_affQuasiRegL2 _ _ g
    rw [heq]; exact isJointlyContinuous_affQuasiRegL2.continuous_inner_apply _ _
  rw [AffGroup.lintegral_leftHaar_eq_log _ (hcont.measurable.eNorm.pow_const 2)] at hlt
  have hinner_lb : ∀ u ∈ Iio (0 : ℝ), ∀ b ∈ Ioo (0 : ℝ) 1,
      Real.exp (u / 2) * Real.exp (-5) ≤
        ‖waveletTransform affQuasiRegL2 gaussianWaveletL2 gaussianWaveletL2
          (AffGroup.logHomeomorph (u, b))‖ := by
    intro u hu b hb
    let g := AffGroup.logHomeomorph (u, b)
    have ha : g.scale = Real.exp u := AffGroup.logHomeomorph_scale (u, b)
    have hsh : g.shift = b := AffGroup.logHomeomorph_shift (u, b)
    have ha_le : g.scale ≤ 1 := by rw [ha]; exact Real.exp_le_one_iff.mpr (mem_Iio.mp hu).le
    rw [waveletTransform_eq_inner_of_isUnitary isUnitary_affQuasiRegL2, L2.inner_def]
    let ig : ℝ → ℝ := fun x ↦ g.scale ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(((x - b) / g.scale) ^ 2)) * Real.exp (-(x ^ 2))
    have hcoe_gw : ⇑gaussianWaveletL2 =ᵐ[volume]
        fun x : ℝ ↦ ((Real.exp (-(x ^ 2)) : ℝ) : ℂ) := memLp_gaussianFun.coeFn_toLp
    have hcongr : (fun x : ℝ ↦ ⟪affQuasiRegL2 g gaussianWaveletL2 x, gaussianWaveletL2 x⟫_ℂ)
        =ᵐ[volume] fun x : ℝ ↦ (ig x : ℂ) := by
      filter_upwards [coeFn_affQuasiRegL2 g gaussianWaveletL2,
        ae_eq_comp_qmp (quasiMeasurePreserving_affineMap g) hcoe_gw,
        hcoe_gw] with x h1 h2 h3
      rw [RCLike.inner_apply, h1, h2, hsh, h3, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      dsimp only [ig]; push_cast; ring
    have hig_nn : ∀ x : ℝ, 0 ≤ ig x := fun x ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg g.scale_pos.le _) (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    have hig_int : Integrable ig volume := by
      have hi := L2.integrable_inner (𝕜 := ℂ) (affQuasiRegL2 g gaussianWaveletL2)
        gaussianWaveletL2
      exact Complex.reCLM.integrable_comp (hi.congr hcongr)
    rw [integral_congr_ae hcongr,
      show (fun x : ℝ ↦ (ig x : ℂ)) = fun x ↦ Complex.ofRealCLM (ig x) from rfl,
      Complex.ofRealCLM.integral_comp_comm hig_int, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg hig_nn)]
    have hset : g.scale ^ (1 / 2 : ℝ) * Real.exp (-5) ≤ ∫ x in Icc b (b + g.scale), ig x := by
      calc
        g.scale ^ (1 / 2 : ℝ) * Real.exp (-5)
          = (g.scale ^ (-(1 / 2 : ℝ)) * Real.exp (-5)) * g.scale := by
              rw [mul_right_comm]
              congr 1
              calc
                g.scale ^ (1 / 2 : ℝ)
                  = g.scale ^ (-(1 / 2 : ℝ) + 1) := by norm_num
                _ = g.scale ^ (-(1 / 2 : ℝ)) * g.scale ^ (1 : ℝ) :=
                    Real.rpow_add g.scale_pos _ _
                _ = g.scale ^ (-(1 / 2 : ℝ)) * g.scale := by rw [Real.rpow_one]
        _ = ∫ _ in Icc b (b + g.scale), g.scale ^ (-(1 / 2 : ℝ)) * Real.exp (-5) := by
              rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [g.scale_pos]),
                add_sub_cancel_left, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Icc b (b + g.scale), ig x := by
              refine setIntegral_mono_on
                (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                hig_int.integrableOn measurableSet_Icc fun x hx ↦ ?_
              dsimp only [ig]
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg g.scale_pos.le _)
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have hq : 0 ≤ (x - b) / g.scale ∧ (x - b) / g.scale ≤ 1 :=
                ⟨div_nonneg (by linarith [hx.1]) g.scale_pos.le,
                  (div_le_one g.scale_pos).mpr (by linarith [hx.2])⟩
              have hx_le : 0 ≤ x ∧ x ≤ 2 :=
                ⟨by linarith [hb.1, hx.1], by linarith [hb.2, ha_le, hx.2]⟩
              nlinarith [hq.1, hq.2, hx_le.1, hx_le.2]
    have hge_tot : ∫ x in Icc b (b + g.scale), ig x ≤ ∫ x : ℝ, ig x :=
      setIntegral_le_integral hig_int (Eventually.of_forall hig_nn)
    have hrpow_u : g.scale ^ (1 / 2 : ℝ) = Real.exp (u / 2) := by
      rw [ha, ← Real.exp_mul]; ring_nf
    rw [← hrpow_u]
    exact hset.trans hge_tot
  have hlow : ∫⁻ _ in Iio (0 : ℝ), ∫⁻ _ in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Real.exp (-10)) ∂volume ∂volume ≤
      ∫⁻ u : ℝ, ∫⁻ b : ℝ, ENNReal.ofReal (Real.exp (-u)) *
        ‖waveletTransform affQuasiRegL2 gaussianWaveletL2 gaussianWaveletL2
          (AffGroup.logHomeomorph (u, b))‖ₑ ^ 2 ∂volume ∂volume := by
    refine (setLIntegral_mono' measurableSet_Iio fun u hu ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    refine (setLIntegral_mono' measurableSet_Ioo fun b hb ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlb := pow_le_pow_left₀ (by positivity) (hinner_lb u hu b hb) 2
    calc
      Real.exp (-10) = Real.exp (-u) * (Real.exp (u / 2) * Real.exp (-5)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add,
          ← Real.exp_add]
        congr 1; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlb (Real.exp_nonneg _)
  simp only [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
    Real.volume_Iio] at hlow
  rw [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))] at hlow
  exact not_lt_of_ge hlow hlt

/-! ### Section 4.5: Examples 4.7–4.8 and Remark 4.9 — Modulus Averaging and Linearization -/

/-- **Example 4.7 (`ex:maximal-function`, `eq:F-modulus-def`)**: Homogeneous non-linear fiducial
functional $F_m(f) = \frac{1}{2} \int_{-1}^1 \|f(x)\|\,dx$. -/
def modulusAvgFiducial (f : ℝ → ℂ) : ℝ :=
  2⁻¹ * ∫ x in Icc (-1 : ℝ) 1, ‖f x‖

theorem modulusAvgFiducial_def (f : ℝ → ℂ) :
    modulusAvgFiducial f = 2⁻¹ * ∫ x in Icc (-1 : ℝ) 1, ‖f x‖ := by
  rfl

/-- **Equation (4.10) (`eq:hardy-max`)**: For conjugate exponents $\frac{1}{p} + \frac{1}{q} = 1$,
the covariant transform of `modulusAvgFiducial` under `affQuasiRegFun p` equals
$\frac{a^{-1/q}}{2} \int_{b - a}^{b + a} \|f(x)\|\,dx$ (at $p = 1, 1/q = 0$, the interval average
$\frac{1}{2a} \int_{b - a}^{b + a} \|f(x)\|\,dx$). -/
theorem covariantTransform_modulusAvgFiducial_eq {p q : ℝ} (hpq : 1 / p + 1 / q = 1)
    (f : ℝ → ℂ) (g : AffGroup) :
    covariantTransform (affQuasiRegFun p) modulusAvgFiducial f g =
      (g.scale ^ (-(1 / q)) / 2) * ∫ x in Icc (g.shift - g.scale) (g.shift + g.scale), ‖f x‖ := by
  rw [covariantTransform_apply, modulusAvgFiducial]
  have hnorm_act : (fun x : ℝ ↦ ‖affQuasiRegFun p g⁻¹ f x‖) =
      fun x : ℝ ↦ g.scale ^ (1 / p) * ‖f (g.scale * x + g.shift)‖ := by
    ext x
    simp only [affQuasiRegFun_def, AffGroup.inv_scale, AffGroup.inv_shift,
      Real.inv_rpow g.scale_pos.le, Real.rpow_neg g.scale_pos.le, inv_inv, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg g.scale_pos.le _)]
    congr 3
    field_simp [g.scale_ne_zero]
    ring
  rw [hnorm_act, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_add (fun x : ℝ ↦ ‖f x‖) g.scale_ne_zero g.shift]
  have hlo : g.scale * (-1) + g.shift = g.shift - g.scale := by ring
  have hhi : g.scale * 1 + g.shift = g.shift + g.scale := by ring
  rw [hlo, hhi, intervalIntegral.integral_of_le (by linarith [g.scale_pos]),
    ← integral_Icc_eq_integral_Ioc, smul_eq_mul]
  have hexp : g.scale ^ (1 / p) * g.scale⁻¹ = g.scale ^ (-(1 / q)) := by
    rw [← Real.rpow_neg_one g.scale, ← Real.rpow_add g.scale_pos]
    congr 1; linarith
  calc
    2⁻¹ * (g.scale ^ (1 / p) * (g.scale⁻¹ *
        ∫ x in Icc (g.shift - g.scale) (g.shift + g.scale), ‖f x‖))
      = ((g.scale ^ (1 / p) * g.scale⁻¹) / 2) *
          ∫ x in Icc (g.shift - g.scale) (g.shift + g.scale), ‖f x‖ := by ring
    _ = _ := by rw [hexp]

/-- **Example 4.8 (`eq:hyperbolic-functional`)**: Linear fiducial functional
$F_\omega(f) = \frac{1}{2} \int_{-1}^1 \mathrm{Re}(f(x) \omega(x))\,dx$ indexed by $\omega$ in
the unit ball of $L^\infty[-1, 1]$. -/
def hyperbolicFiducial (ω f : ℝ → ℂ) : ℝ :=
  2⁻¹ * ∫ x in Icc (-1 : ℝ) 1, (f x * ω x).re

theorem hyperbolicFiducial_def (ω f : ℝ → ℂ) :
    hyperbolicFiducial ω f = 2⁻¹ * ∫ x in Icc (-1 : ℝ) 1, (f x * ω x).re := by
  rfl

/-- **Equation (4.12) (`eq:nl-through-sup`)**: For any locally integrable $f : \mathbb{R} \to
\mathbb{C}$, `modulusAvgFiducial f` equals the supremum of `hyperbolicFiducial ω f` over
measurable weights $\omega$ with $\|\omega\|_\infty \le 1$. -/
theorem iSup_hyperbolicFiducial_eq_modulusAvgFiducial {f : ℝ → ℂ}
    (hf : IntegrableOn f (Icc (-1 : ℝ) 1) volume) :
    (⨆ ω : {ω : ℝ → ℂ // Measurable ω ∧ ∀ x, ‖ω x‖ ≤ 1},
        ENNReal.ofReal (hyperbolicFiducial ω.1 f)) =
      ENNReal.ofReal (modulusAvgFiducial f) := by
  refine le_antisymm (iSup_le fun ω ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · unfold hyperbolicFiducial modulusAvgFiducial
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine setIntegral_mono_on ?_ hf.norm measurableSet_Icc fun x _ ↦ ?_
    · refine hf.norm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact Complex.continuous_re.comp_aestronglyMeasurable
          (hf.aestronglyMeasurable.mul ω.2.1.aestronglyMeasurable.restrict)
      · rw [Real.norm_eq_abs]
        calc
          |(f x * ω.1 x).re| ≤ ‖f x * ω.1 x‖ := Complex.abs_re_le_norm _
          _ = ‖f x‖ * ‖ω.1 x‖ := norm_mul _ _
          _ ≤ ‖f x‖ * 1 := mul_le_mul_of_nonneg_left (ω.2.2 x) (norm_nonneg _)
          _ = ‖f x‖ := mul_one _
    · calc
        (f x * ω.1 x).re ≤ ‖f x * ω.1 x‖ := Complex.re_le_norm _
        _ = ‖f x‖ * ‖ω.1 x‖ := norm_mul _ _
        _ ≤ ‖f x‖ * 1 := mul_le_mul_of_nonneg_left (ω.2.2 x) (norm_nonneg _)
        _ = ‖f x‖ := mul_one _
  · let u : ℝ → ℂ := hf.aestronglyMeasurable.mk f
    have hu_mk : f =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] u := hf.aestronglyMeasurable.ae_eq_mk
    have hu_meas : Measurable u := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    let ω₀ : ℝ → ℂ := fun x ↦ star (u x) / (‖u x‖ : ℂ)
    have hω₀_meas : Measurable ω₀ :=
      (continuous_star.measurable.comp hu_meas).div
        (Complex.continuous_ofReal.measurable.comp hu_meas.norm)
    have hω₀_norm : ∀ x : ℝ, ‖ω₀ x‖ ≤ 1 := fun x ↦ by
      dsimp only [ω₀]
      by_cases h0 : u x = 0
      · simp [h0]
      · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    have heq_int : hyperbolicFiducial ω₀ f = modulusAvgFiducial f := by
      unfold hyperbolicFiducial modulusAvgFiducial
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_of_ae_eq hu_mk] with x hx
      rw [hx]
      dsimp only [ω₀]
      by_cases h0 : u x = 0
      · simp [h0]
      · have hprod : u x * (star (u x) / (‖u x‖ : ℂ)) = (‖u x‖ : ℂ) := by
          have hn : (‖u x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          have hconj : u x * star (u x) = (‖u x‖ : ℂ) ^ 2 := by
            change u x * starRingEnd ℂ (u x) = _
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; rfl
          rw [← mul_div_assoc, hconj, sq, mul_div_cancel_right₀ _ hn]
        rw [hprod, Complex.ofReal_re]
    rw [← heq_int]
    exact le_iSup (fun ω : {ω : ℝ → ℂ // Measurable ω ∧ ∀ x, ‖ω x‖ ≤ 1} ↦
      ENNReal.ofReal (hyperbolicFiducial ω.1 f)) ⟨ω₀, hω₀_meas, hω₀_norm⟩

/-- Exact linearization identity `eq:nl-through-sup` for $f \in L^1(\mathbb{R})$ at $p = 1$. -/
theorem covariantTransform_modulusAvg_eq_iSup_hyperbolic (f : Lp ℂ 1 (volume : Measure ℝ))
    (g : AffGroup) :
    (⨆ ω : {ω : ℝ → ℂ // Measurable ω ∧ ∀ x, ‖ω x‖ ≤ 1},
        ENNReal.ofReal (covariantTransform (affQuasiRegFun 1) (hyperbolicFiducial ω.1) f g)) =
      ENNReal.ofReal (covariantTransform (affQuasiRegFun 1) modulusAvgFiducial f g) := by
  have hint : Integrable (affQuasiRegFun 1 g⁻¹ f) volume := by
    have hm := Lp.memLp (affQuasiRegLp 1 g⁻¹ f)
    rw [memLp_one_iff_integrable] at hm
    exact hm.congr (coeFn_affQuasiRegLp g⁻¹ f)
  simp_rw [covariantTransform_apply]
  exact iSup_hyperbolicFiducial_eq_modulusAvgFiducial hint.integrableOn

/-- **Remark 4.9 (`re:grand-maximal-funct`)**: Given a subgroup $M$ of invertible isometries of a
metric space $V$ and an isometric group representation $\rho : G \to^* (V \simeq_i V)$, the
generated subgroup $\tilde{G} = M \sqcup \rho(G)$ realizes any grand-maximal envelope over $M$ and
$G$ within the supremum of a single covariant transform on $\tilde{G}$. -/
def grandIsometrySubgroup {V G : Type*} [PseudoMetricSpace V] [Group G]
    (M : Subgroup (V ≃ᵢ V)) (ρ : G →* (V ≃ᵢ V)) : Subgroup (V ≃ᵢ V) :=
  M ⊔ ρ.range

theorem grandMaximal_le_iSup_covariantTransform {V G : Type*} [PseudoMetricSpace V] [Group G]
    (M : Subgroup (V ≃ᵢ V)) (ρ : G →* (V ≃ᵢ V)) (F : V → ℝ≥0∞) (v : V) :
    (⨆ (m : M) (g : G), F ((ρ g)⁻¹ (m.1⁻¹ v))) ≤
      ⨆ γ : grandIsometrySubgroup M ρ,
        covariantTransform (fun h : grandIsometrySubgroup M ρ ↦ fun x ↦ h.1 x) F v γ := by
  refine iSup₂_le fun m g ↦ ?_
  let γ : grandIsometrySubgroup M ρ :=
    ⟨m.1 * ρ g, Subgroup.mul_mem _ (Subgroup.mem_sup_left m.2) (Subgroup.mem_sup_right ⟨g, rfl⟩)⟩
  have heq : F ((ρ g)⁻¹ (m.1⁻¹ v)) =
      covariantTransform (fun h : grandIsometrySubgroup M ρ ↦ fun x ↦ h.1 x) F v γ := by
    rw [covariantTransform_apply]
    change F ((ρ g)⁻¹ (m.1⁻¹ v)) = F ((m.1 * ρ g)⁻¹ v)
    rw [mul_inv_rev]
    rfl
  rw [heq]
  exact le_iSup (fun h : grandIsometrySubgroup M ρ ↦
    covariantTransform (fun k : grandIsometrySubgroup M ρ ↦ fun x ↦ k.1 x) F v h) γ

end Papers.arxiv_1209_5072
