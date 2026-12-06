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

public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreLaplace
public import PaperLib.Analysis.UnboundedOperator.BorelCalculus
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import Papers.arxiv_1210_7734.EuclideanLaguerreId
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Fourier.L2Multiplier

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import PaperLib.Analysis.UnboundedOperator.RealMultiplication
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Self-Adjoint Euclidean Laplacian on $\mathbb{C}^n$ and Spectral Formula for $B_m$ (Eq. (1.7))

This module constructs the unbounded self-adjoint Euclidean Laplacian $\Delta_{\mathbb{C}^n}$ on
$L^2(\mathbb{C}^n, d\nu)$ via Fourier-Plancherel conjugation, verifies its compatibility with the
classical Laplacian on Schwartz space, defines its Borel functional calculus, computes the exact
Fourier transform of `magneticBerezinConvKernel n m`, and proves the operator identity eq. (1.7)
representing `magneticBerezinCLM n m` as `euclideanBorelCalculus` of `euclideanBerezinSymbol n m`
(plus the operator sign counterexample on $L^2(\mathbb{C}^1)$ at $n = m = 1$), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1210_7734.euclideanLaplacian`,
  `Papers.arxiv_1210_7734.isSelfAdjoint_euclideanLaplacian`,
  `Papers.arxiv_1210_7734.euclideanLaplacian_schwartz_toLp`: unbounded self-adjoint Euclidean
  Laplacian on $L^2(\mathbb{C}^n)$ and Schwartz-space compatibility.
* `Papers.arxiv_1210_7734.euclideanBorelCalculus`,
  `Papers.arxiv_1210_7734.euclideanBerezinBorelSymbol`: Borel functional calculus of
  $\Delta_{\mathbb{C}^n}$ and the $(-\infty, 0]$-cutoff symbol of $B_m$.
* `Papers.arxiv_1210_7734.fourier_magneticBerezinConvKernel`,
  `Papers.arxiv_1210_7734.euclideanBorelCalculus_euclideanBerezinSymbol_domain`,
  `Papers.arxiv_1210_7734.euclideanBorelCalculus_euclideanBerezinSymbol_eq`,
  `Papers.arxiv_1210_7734.euclideanBorelCalculus_euclideanBerezinBorelSymbol_eq`: exact Fourier
  transform of $k_{n,m}$ and the full operator identity eq. (1.7) on $L^2(\mathbb{C}^n)$.
* `Papers.arxiv_1210_7734.euclideanBorelCalculus_euclideanBerezinSymbolLiteral_ne`: operator
  sign counterexample on $L^2(\mathbb{C}^1)$ at $n = m = 1$.

## Source correspondence

* `arXiv:1210.7734v1`, Section 1, eq. (1.7) (`main.tex` lines 74–80, `\label{eq:energyfunction0}`):
  `euclideanLaplacian`, `euclideanBorelCalculus`, `fourier_magneticBerezinConvKernel`,
  `euclideanBorelCalculus_euclideanBerezinSymbol_eq`,
  `euclideanBorelCalculus_euclideanBerezinBorelSymbol_eq`.

## Formalization notes

* Eq. (1.7) (`main.tex` line 76) writes $\Delta_{\mathbb{C}^n} / 4$ in place of
  $-\Delta_{\mathbb{C}^n} / 4$ inside the Laguerre sum; `main.tex` line 76 disagrees with
  `magneticBerezinCLM 1 1` on $L^2(\mathbb{C}^1)$ (`...SymbolLiteral_ne`).
-/

namespace Papers.arxiv_1210_7734

open MeasureTheory Complex Polynomial FourierTransform SchwartzMap Filter InnerProductSpace
open scoped ENNReal NNReal ContDiff RealInnerProductSpace ComplexInnerProductSpace SchwartzMap
  Topology LinearPMap Laplacian Convolution

public section

/-! ### 1. Self-Adjoint Euclidean Laplacian $\Delta_{\mathbb{C}^n}$ and Borel Functional Calculus -/

section EuclideanLaplacian

/-- Negative-quadratic Fourier multiplier $\xi \mapsto -(2\pi)^2 \|\xi\|^2$ of the Euclidean
Laplacian $\Delta_{\mathbb{C}^n}$ on $\mathbb{C}^n$. -/
noncomputable def euclideanLaplacianMultiplier (n : ℕ) (ξ : EuclideanSpace ℂ (Fin n)) : ℝ :=
  -(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2

theorem euclideanLaplacianMultiplier_def (n : ℕ) :
    euclideanLaplacianMultiplier n =
      fun ξ : EuclideanSpace ℂ (Fin n) ↦ -(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by rfl

@[simp, grind =]
theorem euclideanLaplacianMultiplier_apply (n : ℕ) (ξ : EuclideanSpace ℂ (Fin n)) :
    euclideanLaplacianMultiplier n ξ = -(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by rfl

theorem measurable_euclideanLaplacianMultiplier (n : ℕ) :
    Measurable (euclideanLaplacianMultiplier n) :=
  (continuous_const.mul (continuous_norm.pow 2)).measurable

theorem euclideanLaplacianMultiplier_nonpos (n : ℕ) (ξ : EuclideanSpace ℂ (Fin n)) :
    euclideanLaplacianMultiplier n ξ ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)

/-- Self-adjoint Euclidean Laplacian $\Delta_{\mathbb{C}^n}$ on $L^2(\mathbb{C}^n, d\nu)$, defined
via Plancherel unitary conjugation of multiplication by $\xi \mapsto -(2\pi)^2 \|\xi\|^2$. -/
noncomputable def euclideanLaplacian (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) :=
  LinearPMap.unitaryConj
    (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℂ (Fin n)) ℂ).symm
    (MeasureTheory.l2MultOp volume
      (fun ξ : EuclideanSpace ℂ (Fin n) ↦ ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)))

theorem euclideanLaplacian_def (n : ℕ) :
    euclideanLaplacian n = LinearPMap.unitaryConj
      (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℂ (Fin n)) ℂ).symm
      (MeasureTheory.l2MultOp volume
        (fun ξ : EuclideanSpace ℂ (Fin n) ↦ ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))) := by rfl

/-- The unbounded Euclidean Laplacian $\Delta_{\mathbb{C}^n}$ is self-adjoint on
$L^2(\mathbb{C}^n, d\nu)$. -/
theorem isSelfAdjoint_euclideanLaplacian (n : ℕ) : IsSelfAdjoint (euclideanLaplacian n) :=
  MeasureTheory.isSelfAdjoint_unitaryConj_l2MultOp_ofReal
    (measurable_euclideanLaplacianMultiplier n).aemeasurable
    (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℂ (Fin n)) ℂ).symm

/-- Every Schwartz function $u \in \mathcal{S}(\mathbb{C}^n, \mathbb{C})$ belongs to the domain of
`euclideanLaplacian n`. -/
theorem schwartz_toLp_mem_euclideanLaplacian_domain {n : ℕ}
    (u : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    u.toLp 2 volume ∈ (euclideanLaplacian n).domain := by
  rw [euclideanLaplacian_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm]
  change 𝓕 (u.toLp 2 volume) ∈ (MeasureTheory.l2MultOp volume (fun ξ : EuclideanSpace ℂ (Fin n) ↦
    ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))).domain
  rw [SchwartzMap.toLp_fourier_eq, MeasureTheory.l2MultOp_domain,
    MeasureTheory.mem_l2MultOpDomain_iff]
  refine ((𝓕 (Δ u)).memLp 2 volume).ae_eq ?_
  filter_upwards [(𝓕 u).coeFn_toLp 2 volume] with ξ h2
  rw [SchwartzMap.fourier_laplacian_apply, Complex.real_smul, h2]

/-- On Schwartz functions, `euclideanLaplacian n` agrees with the classical Euclidean Laplacian
$\Delta u$. -/
theorem euclideanLaplacian_schwartz_toLp {n : ℕ} (u : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    euclideanLaplacian n ⟨u.toLp 2 volume, schwartz_toLp_mem_euclideanLaplacian_domain u⟩ =
      (Δ u).toLp 2 volume := by
  let U := (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℂ (Fin n)) ℂ).symm
  let M := MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℂ (Fin n)))
    (fun ξ : EuclideanSpace ℂ (Fin n) ↦ ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))
  have hm : U.symm (u.toLp 2 volume) ∈ M.domain :=
    (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := M)).mp
      (schwartz_toLp_mem_euclideanLaplacian_domain u)
  change LinearPMap.unitaryConj U M
    ⟨u.toLp 2 volume, schwartz_toLp_mem_euclideanLaplacian_domain u⟩ = (Δ u).toLp 2 volume
  rw [LinearPMap.unitaryConj_apply]
  suffices h : M ⟨U.symm (u.toLp 2 volume), hm⟩ = (𝓕 (Δ u)).toLp 2 volume by
    change 𝓕⁻ (M ⟨U.symm (u.toLp 2 volume), hm⟩) = (Δ u).toLp 2 volume
    rw [h, ← SchwartzMap.toLp_fourier_eq, fourierInv_fourier_eq]
  refine Lp.ext ?_
  have hv : (U.symm (u.toLp 2 volume) : Lp ℂ 2 volume) = (𝓕 u).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq u
  filter_upwards [MeasureTheory.l2MultOp_apply_ae volume _ ⟨U.symm (u.toLp 2 volume), hm⟩,
    (𝓕 (Δ u)).coeFn_toLp 2 volume, hv ▸ (𝓕 u).coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.fourier_laplacian_apply, Complex.real_smul]

/-- Unbounded Borel functional calculus $f(\Delta_{\mathbb{C}^n})$ of the self-adjoint Euclidean
Laplacian on $L^2(\mathbb{C}^n, d\nu)$. -/
noncomputable def euclideanBorelCalculus (n : ℕ) (f : ℝ → ℂ) (hf : Measurable f) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) :=
  ((euclideanLaplacian n).realSpectralPVM (isSelfAdjoint_euclideanLaplacian n)).borelCalculus f hf

theorem euclideanBorelCalculus_def (n : ℕ) (f : ℝ → ℂ) (hf : Measurable f) :
    euclideanBorelCalculus n f hf = ((euclideanLaplacian n).realSpectralPVM
      (isSelfAdjoint_euclideanLaplacian n)).borelCalculus f hf := by rfl

private lemma borelCalculus_congr_of_proj_compl_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : TauCeti.ProjValMeasure ℝ H) {S : Set ℝ} (hS : MeasurableSet S)
    (hproj : P.proj Sᶜ hS.compl = 0) {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ x ∈ S, f x = g x) : P.borelCalculus f hf = P.borelCalculus g hg := by
  have hae (u : H) : ∀ᵐ x ∂P.diag u, x ∈ S := by
    rw [ae_iff]; exact (P.proj_eq_zero_iff_forall_diag_apply_eq_zero Sᶜ hS.compl).mp hproj u
  have hdom : (P.borelCalculus f hf).domain = (P.borelCalculus g hg).domain := by
    ext u; simp only [TauCeti.ProjValMeasure.mem_borelCalculus_domain_iff]
    exact integrable_congr ((hae u).mono fun x hx ↦ by dsimp only; rw [hfg x hx])
  refine LinearPMap.ext hdom fun u hu₁ hu₂ ↦ ext_inner_left ℂ fun ψ ↦ ?_
  rw [P.inner_borelCalculus_eq_integral hf ψ ⟨u, hu₁⟩,
    P.inner_borelCalculus_eq_integral hg ψ ⟨u, hu₂⟩]
  refine MeasureTheory.VectorMeasure.integral_congr_ae ?_
  change ∀ᵐ x ∂(P.polarizedComplexMeasure ψ u).variation, f x = g x
  rw [ae_iff]
  refine measure_mono_null (show {x : ℝ | ¬ f x = g x} ⊆ Sᶜ from fun x hx hxS ↦ hx (hfg x hxS)) ?_
  rw [MeasureTheory.VectorMeasure.variation_apply_eq_zero hS.compl]
  intro t ht ht_meas
  rw [P.polarizedComplexMeasure_apply ψ u t ht_meas,
    P.proj_eq_zero_of_subset ht ht_meas hS.compl hproj, zero_apply, inner_zero_right]

private lemma l2MultOp_eq_mulRealLp (n : ℕ) :
    MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℂ (Fin n)))
      (fun ξ : EuclideanSpace ℂ (Fin n) ↦ ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) =
    MeasureTheory.mulRealLp volume (euclideanLaplacianMultiplier n) := by
  have hdom : (MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℂ (Fin n)))
      (fun ξ : EuclideanSpace ℂ (Fin n) ↦ ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))).domain =
      (MeasureTheory.mulRealLp volume (euclideanLaplacianMultiplier n)).domain := by
    ext f; simp [MeasureTheory.l2MultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff,
      MeasureTheory.mem_mulRealLp_domain_iff, euclideanLaplacianMultiplier_apply]
  refine LinearPMap.ext hdom fun f hf₁ hf₂ ↦ Lp.ext ?_
  filter_upwards [MeasureTheory.l2MultOp_apply_ae volume _ ⟨f, hf₁⟩,
    MeasureTheory.coeFn_mulRealLp_apply volume (euclideanLaplacianMultiplier n) ⟨f, hf₂⟩]
    with ξ h1 h2
  rw [h1, h2, euclideanLaplacianMultiplier_apply]

private lemma realSpectralPVM_euclideanLaplacian (n : ℕ) :
    (euclideanLaplacian n).realSpectralPVM (isSelfAdjoint_euclideanLaplacian n) =
      (MeasureTheory.mulRealLpPVM volume (euclideanLaplacianMultiplier n)
        (measurable_euclideanLaplacianMultiplier n)).unitaryConj
        (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℂ (Fin n)) ℂ).symm := by
  let U := (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℂ (Fin n)) ℂ).symm
  have hM : IsSelfAdjoint (MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℂ (Fin n)))
      (fun ξ : EuclideanSpace ℂ (Fin n) ↦ ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))) :=
    MeasureTheory.isSelfAdjoint_l2MultOp_ofReal
      (measurable_euclideanLaplacianMultiplier n).aemeasurable
  have hPVM : (MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℂ (Fin n)))
      (fun ξ : EuclideanSpace ℂ (Fin n) ↦ ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))).realSpectralPVM
      hM = MeasureTheory.mulRealLpPVM volume (euclideanLaplacianMultiplier n)
        (measurable_euclideanLaplacianMultiplier n) := by
    symm
    refine LinearPMap.eq_realSpectralPVM_of_integral_resolvent hM (hz := by simp) ?_
    rw [l2MultOp_eq_mulRealLp]
    exact (MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM volume
      (euclideanLaplacianMultiplier n) (measurable_euclideanLaplacianMultiplier n)
      (by simp : (-Complex.I).im ≠ 0)).symm
  simpa only [euclideanLaplacian_def, hPVM] using LinearPMap.realSpectralPVM_unitaryConj U hM

/-- The spectral projection of `euclideanLaplacian n` on `(0, ∞)` is zero. -/
theorem realSpectralPVM_euclideanLaplacian_Ioi_zero (n : ℕ) :
    ((euclideanLaplacian n).realSpectralPVM (isSelfAdjoint_euclideanLaplacian n)).proj
      (Set.Ioi 0) measurableSet_Ioi = 0 := by
  rw [realSpectralPVM_euclideanLaplacian, TauCeti.ProjValMeasure.unitaryConj_proj_eq_zero_iff]
  ext1 g; refine Lp.ext ?_
  have hpre : euclideanLaplacianMultiplier n ⁻¹' Set.Ioi (0 : ℝ) = ∅ := by
    ext ξ; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
    exact euclideanLaplacianMultiplier_nonpos n ξ
  filter_upwards [MeasureTheory.mulRealLpPVM_proj_apply_ae volume (euclideanLaplacianMultiplier n)
    (measurable_euclideanLaplacianMultiplier n) measurableSet_Ioi g, Lp.coeFn_zero ℂ 2 volume]
    with ξ h1 h2
  rw [h1, hpre, Set.indicator_empty, zero_apply, h2, Pi.zero_apply]

/-- Two Borel functions agreeing on $(-\infty, 0]$ yield identical `euclideanBorelCalculus n`. -/
theorem euclideanBorelCalculus_congr_Iic {n : ℕ} {f g : ℝ → ℂ} (hf : Measurable f)
    (hg : Measurable g) (hfg : ∀ lam ≤ (0 : ℝ), f lam = g lam) :
    euclideanBorelCalculus n f hf = euclideanBorelCalculus n g hg := by
  rw [euclideanBorelCalculus_def, euclideanBorelCalculus_def]
  refine borelCalculus_congr_of_proj_compl_eq_zero _ measurableSet_Iic ?_ hf hg fun l h ↦ hfg l h
  exact (((euclideanLaplacian n).realSpectralPVM (isSelfAdjoint_euclideanLaplacian n)).proj_congr
    Set.compl_Iic measurableSet_Iic.compl measurableSet_Ioi).trans
    (realSpectralPVM_euclideanLaplacian_Ioi_zero n)

/-- If $f : \mathbb{R} \to \mathbb{C}$ is bounded on $(-\infty, 0]$, then
`euclideanBorelCalculus n f hf` is everywhere-defined and equals the $L^2$ Fourier multiplier with
symbol $\xi \mapsto f(-(2\pi)^2 \|\xi\|^2)$. -/
theorem euclideanBorelCalculus_eq_fourierMultiplier_of_boundedOn_Iic {n : ℕ} {f : ℝ → ℂ}
    (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ lam ≤ (0 : ℝ), ‖f lam‖ ≤ M) :
    (euclideanBorelCalculus n f hf).domain = ⊤ ∧
      euclideanBorelCalculus n f hf =
        (MeasureTheory.Lp.fourierMultiplierCLM ℂ ((memLp_top_of_bound
          (hf.comp (measurable_euclideanLaplacianMultiplier n)).aestronglyMeasurable M
          (Eventually.of_forall fun ξ ↦ hbound _ (euclideanLaplacianMultiplier_nonpos n ξ))).toLp
          _) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) →ₗ[ℂ]
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))).toPMap ⊤ := by
  let fb : TauCeti.BoundedBorelFunction ℝ := TauCeti.BoundedBorelFunction.ofFunction
    ((Set.Iic (0 : ℝ)).indicator f) (hf.indicator measurableSet_Iic)
    ⟨M, hM, fun x ↦ by
      by_cases hx : x ≤ 0
      · rw [Set.indicator_of_mem hx]; exact hbound x hx
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact hM⟩
  have hcongr : euclideanBorelCalculus n f hf = euclideanBorelCalculus n fb fb.measurable :=
    euclideanBorelCalculus_congr_Iic hf fb.measurable fun lam hlam ↦ by
      rw [TauCeti.BoundedBorelFunction.ofFunction_apply, Set.indicator_of_mem hlam]
  have hb : euclideanBorelCalculus n fb fb.measurable =
      (((euclideanLaplacian n).realSpectralPVM (isSelfAdjoint_euclideanLaplacian n)).integral fb :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) →ₗ[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))).toPMap ⊤ :=
    TauCeti.ProjValMeasure.borelCalculus_ofBoundedBorel _ fb
  set hm := memLp_top_of_bound
    (hf.comp (measurable_euclideanLaplacianMultiplier n)).aestronglyMeasurable M
    (Eventually.of_forall fun ξ ↦ hbound _ (euclideanLaplacianMultiplier_nonpos n ξ))
  have heq_clm : ((euclideanLaplacian n).realSpectralPVM
      (isSelfAdjoint_euclideanLaplacian n)).integral fb =
      MeasureTheory.Lp.fourierMultiplierCLM ℂ (hm.toLp _) := by
    rw [MeasureTheory.Lp.eq_fourierMultiplierCLM_iff]
    intro g
    rw [realSpectralPVM_euclideanLaplacian, TauCeti.ProjValMeasure.integral_unitaryConj]
    change 𝓕 (𝓕⁻ ((MeasureTheory.mulRealLpPVM volume (euclideanLaplacianMultiplier n)
      (measurable_euclideanLaplacianMultiplier n)).integral fb (𝓕 g))) = _
    rw [fourier_fourierInv_eq]
    refine Lp.ext ?_
    filter_upwards [MeasureTheory.coeFn_mulRealLpPVM_integral volume
        (euclideanLaplacianMultiplier n) (measurable_euclideanLaplacianMultiplier n) fb (𝓕 g),
      Lp.coeFn_lpSMul (r := 2) (hm.toLp _) (𝓕 g), hm.coeFn_toLp] with ξ h1 h2 h3
    rw [h1, h2, Pi.smul_apply', smul_eq_mul, h3, TauCeti.BoundedBorelFunction.ofFunction_apply,
      Set.indicator_of_mem (euclideanLaplacianMultiplier_nonpos n ξ), Function.comp_apply]
  rw [hcongr, hb, heq_clm]; exact ⟨rfl, rfl⟩

end EuclideanLaplacian

/-! ### 2. Laguerre-Fourier Transform and Polynomial Reduction for Eq. (1.7) -/

section LaguerrePolynomialIdentity

private lemma finrank_complexEuclidean' (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
    Complex.finrank_real_complex, finrank_euclideanSpace_fin]

private lemma integrable_exp_neg_half_mul_pow {n : ℕ} [NeZero n] (l : ℕ) :
    Integrable (fun w : EuclideanSpace ℂ (Fin n) ↦
      Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) * (‖w‖ ^ 2) ^ l) volume := by
  rw [integrable_radial_norm_sq_iff (h := fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s) * s ^ l)]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  refine (Polynomial.integrableOn_exp_neg_mul_rpow_mul_genLaguerre 0 (β := (n : ℝ) - 1 + (l : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by norm_num : (0 : ℝ) < 1 / 2) 0).congr_fun
    (fun s hs ↦ ?_) measurableSet_Ioi
  simp only [Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one]
  rw [Real.rpow_add hs, Real.rpow_natCast]; ring

private lemma fourier_radial_monomial_eq_re {n : ℕ} (k : ℕ) (ξ : EuclideanSpace ℂ (Fin n)) :
    𝓕 (fun w : EuclideanSpace ℂ (Fin n) ↦
        (((Real.pi ^ n)⁻¹ * Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) ξ =
      ((𝓕 (fun w : EuclideanSpace ℂ (Fin n) ↦
        (((Real.pi ^ n)⁻¹ * Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k /
          (k.factorial : ℝ) : ℝ) : ℂ)) ξ).re : ℂ) := by
  let fk : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦
    (((Real.pi ^ n)⁻¹ * Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)
  have heven : fk = fk ∘ (LinearIsometryEquiv.neg ℝ) := by ext w; simp [fk]
  have hconj : starRingEnd ℂ (𝓕 fk ξ) = 𝓕 fk ξ := by
    conv_rhs => rw [heven, Real.fourier_comp_linearIsometry]
    change starRingEnd ℂ (𝓕 fk ξ) = 𝓕 fk (-ξ)
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [fk, smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, inner_neg_right]
    congr 2; push_cast [Complex.conj_I]; ring
  exact (Complex.conj_eq_iff_re.mp hconj).symm

private lemma integral_exp_neg_half_mul_pow {n : ℕ} [NeZero n] (k : ℕ) :
    (∫ w : EuclideanSpace ℂ (Fin n),
        Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) * ((1 / 2 : ℝ) * ‖w‖ ^ 2) ^ k / (k.factorial : ℝ)) =
      Real.pi ^ n * (2 : ℝ) ^ n * Ring.multichoose (n : ℝ) k := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hG : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn).ne'
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + (k : ℝ)) (r := 1 / 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
  rw [show (fun w : EuclideanSpace ℂ (Fin n) ↦
      Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) * ((1 / 2 : ℝ) * ‖w‖ ^ 2) ^ k / (k.factorial : ℝ)) =
      fun w ↦ ((1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) *
        (Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k) by ext w; rw [mul_pow]; ring,
    integral_const_mul,
    integral_radial_norm_sq (fun s ↦ Real.exp (-(1 / 2 : ℝ) * s) * s ^ k)]
  have hc : (∫ s in Set.Ioi (0 : ℝ), s ^ ((n : ℝ) - 1) * (Real.exp (-(1 / 2 : ℝ) * s) * s ^ k)) =
      ∫ s in Set.Ioi (0 : ℝ), s ^ ((n : ℝ) + (k : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * s)) :=
    setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      rw [show (n : ℝ) + (k : ℝ) - 1 = ((n : ℝ) - 1) + (k : ℝ) by ring,
        Real.rpow_add hs, Real.rpow_natCast, neg_mul]; ring
  have hmc : Real.Gamma ((n : ℝ) + (k : ℝ)) =
      Real.Gamma (n : ℝ) * (k.factorial : ℝ) * Ring.multichoose (n : ℝ) k := by
    have hp := pochhammerNat_eq_Gamma_div_Gamma (n := n) k
    rw [eq_div_iff hG] at hp
    have hch := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (n : ℝ) k
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval, ← pochhammerNat_def] at hch
    rw [← hp, ← hch]; ring
  have hrpow : (1 / (1 / 2 : ℝ)) ^ ((n : ℝ) + (k : ℝ)) = (2 : ℝ) ^ n * (2 : ℝ) ^ k := by
    rw [show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_add two_pos,
      Real.rpow_natCast, Real.rpow_natCast]
  rw [hc, h1, hrpow, hmc]; field_simp [hG, hkf]; rw [← mul_pow]; norm_num

private lemma fourier_gaussian_scaled_eq {n : ℕ} (ξ : EuclideanSpace ℂ (Fin n)) {t : ℝ}
    (ht1 : 0 < 1 - t) :
    (((Real.pi ^ n)⁻¹ : ℝ) : ℂ) * 𝓕 (fun w : EuclideanSpace ℂ (Fin n) ↦
        Complex.exp (-((1 - t : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ))) ξ =
      (((1 - t) ^ (-(n : ℝ)) * Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) * t / (1 - t)) *
        Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
  have hf := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℂ (Fin n))
    (b := ((1 - t : ℝ) : ℂ)) (by simpa using ht1) ξ
  rw [finrank_complexEuclidean' n, show (2 * n : ℕ) / (2 : ℂ) = (n : ℂ) by push_cast; ring,
    Complex.cpow_natCast] at hf
  have hf' : 𝓕 (fun w : EuclideanSpace ℂ (Fin n) ↦
      Complex.exp (-((1 - t : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ))) ξ =
      (↑Real.pi / ↑(1 - t)) ^ n * Complex.exp (-↑Real.pi ^ 2 * (↑‖ξ‖) ^ 2 / ↑(1 - t)) := by
    simpa only [Complex.ofReal_pow] using hf
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ht1c : (1 - (t : ℂ)) ≠ 0 := by simpa using Complex.ofReal_ne_zero.mpr ht1.ne'
  have hexp : -(Real.pi ^ 2 * ‖ξ‖ ^ 2) * t / (1 - t) + -(Real.pi ^ 2 * ‖ξ‖ ^ 2) =
      -(Real.pi ^ 2 * ‖ξ‖ ^ 2) / (1 - t) := by field_simp [ht1.ne']; ring
  rw [hf', Real.rpow_neg ht1.le, Real.rpow_natCast, mul_assoc, ← Real.exp_add, hexp]
  push_cast; rw [div_pow]; field_simp [hpi, ht1c]

/-- Exact Fourier transform of $w \mapsto \pi^{-n} e^{-\|w\|^2} \|w\|^{2l} / l!$ on
$\mathbb{C}^n$. -/
theorem fourier_exp_neg_norm_sq_mul_pow {n : ℕ} [NeZero n] (l : ℕ)
    (ξ : EuclideanSpace ℂ (Fin n)) :
    𝓕 (fun w : EuclideanSpace ℂ (Fin n) ↦
        (((Real.pi ^ n)⁻¹ * Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ l / (l.factorial : ℝ) : ℝ) : ℂ)) ξ =
      ((Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
        (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) l).eval (Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  let u : ℝ := Real.pi ^ 2 * ‖ξ‖ ^ 2
  let a : ℕ → ℝ := fun k ↦ (𝓕 (fun w : EuclideanSpace ℂ (Fin n) ↦
    (((Real.pi ^ n)⁻¹ * Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) ξ).re
  let b : ℕ → ℝ := fun k ↦ Real.exp (-u) * (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval u
  rw [fourier_radial_monomial_eq_re l ξ]; congr 1
  have hp1 : HasFPowerSeriesAt
      (fun t : ℝ ↦ (1 - t) ^ (-(n : ℝ)) * Real.exp (-u * t / (1 - t)) * Real.exp (-u))
      (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Metric.eventually_nhds_iff.mpr ⟨1 / 3, by norm_num, fun t ht ↦ ?_⟩
    rw [dist_zero_right] at ht
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    have ht1 : 0 < 1 - t := by linarith [(abs_lt.mp (Real.norm_eq_abs t ▸ ht)).2]
    let ub : ℕ → ℝ := fun k ↦ (Real.pi ^ n)⁻¹ *
      ((2 / 3 : ℝ) ^ k * (Real.pi ^ n * (2 : ℝ) ^ n * Ring.multichoose (n : ℝ) k))
    have hdom : Summable (fun k : ℕ ↦ ∫ w : EuclideanSpace ℂ (Fin n),
        ‖Real.fourierChar (-inner ℝ w ξ) • ((t : ℂ) ^ k * (((Real.pi ^ n)⁻¹ *
          Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k / (k.factorial : ℝ) : ℝ) : ℂ))‖) := by
      refine Summable.of_nonneg_of_le (f := ub)
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · dsimp only [ub]
        rw [← integral_exp_neg_half_mul_pow (n := n) k, ← integral_const_mul,
          ← integral_const_mul]
        have hrhs : Integrable (fun w : EuclideanSpace ℂ (Fin n) ↦ (Real.pi ^ n)⁻¹ *
            ((2 / 3 : ℝ) ^ k * (Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) *
              ((1 / 2 : ℝ) * ‖w‖ ^ 2) ^ k / (k.factorial : ℝ)))) volume :=
          (((((integrable_exp_neg_half_mul_pow k).const_mul ((1 / 2 : ℝ) ^ k)).div_const
            (k.factorial : ℝ)).const_mul ((2 / 3 : ℝ) ^ k)).const_mul (Real.pi ^ n)⁻¹).congr
            (Eventually.of_forall fun w ↦ by dsimp only; rw [mul_pow]; ring)
        refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hrhs
          (Eventually.of_forall fun w ↦ ?_)).trans_eq ?_
        · dsimp only
          have hpos : 0 ≤ (Real.pi ^ n)⁻¹ * Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k /
              (k.factorial : ℝ) := by positivity
          rw [Circle.norm_smul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hpos]
          have hexp : Real.exp (-‖w‖ ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖])
          have htk : ‖t‖ ^ k ≤ ((2 / 3 : ℝ) * (1 / 2 : ℝ)) ^ k :=
            pow_le_pow_left₀ (norm_nonneg t) (by linarith [ht.le]) k
          have : 0 ≤ (Real.pi ^ n)⁻¹ := by positivity
          calc ‖t‖ ^ k * ((Real.pi ^ n)⁻¹ * Real.exp (-‖w‖ ^ 2) *
                (‖w‖ ^ 2) ^ k / (k.factorial : ℝ))
              ≤ ((2 / 3 : ℝ) * (1 / 2 : ℝ)) ^ k * ((Real.pi ^ n)⁻¹ *
                  Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k /
                    (k.factorial : ℝ)) := by gcongr
            _ = _ := by rw [mul_pow (2 / 3 : ℝ), mul_pow (1 / 2 : ℝ)]; ring
        · rw [integral_const_mul, integral_const_mul, integral_exp_neg_half_mul_pow]
      · exact (((TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (n : ℝ))
          (x := (2 / 3 : ℝ)) (by norm_num)).summable).mul_left
          ((Real.pi ^ n)⁻¹ * (Real.pi ^ n * (2 : ℝ) ^ n))).congr fun k ↦ by dsimp [ub]; ring
    have hint : ∀ k : ℕ, Integrable (fun w : EuclideanSpace ℂ (Fin n) ↦
        Real.fourierChar (-inner ℝ w ξ) • ((t : ℂ) ^ k * (((Real.pi ^ n)⁻¹ *
          Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k / (k.factorial : ℝ) : ℝ) : ℂ))) volume := fun k ↦ by
      rw [Real.fourierIntegral_convergent_iff ξ]
      have h1 : Integrable (fun w : EuclideanSpace ℂ (Fin n) ↦
          Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k) volume :=
        (integrable_exp_neg_half_mul_pow k).mono' (by fun_prop) (Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; gcongr; linarith [sq_nonneg ‖w‖])
      exact ((Complex.ofRealCLM.integrable_comp
        ((h1.const_mul (Real.pi ^ n)⁻¹).div_const (k.factorial : ℝ))).const_mul
        ((t : ℂ) ^ k)).congr (Eventually.of_forall fun w ↦ by
          dsimp only [Complex.ofRealCLM_apply]; rw [mul_assoc (Real.pi ^ n)⁻¹])
    have htsum : ∀ w : EuclideanSpace ℂ (Fin n),
        (∑' k : ℕ, Real.fourierChar (-inner ℝ w ξ) • ((t : ℂ) ^ k * (((Real.pi ^ n)⁻¹ *
          Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k / (k.factorial : ℝ) : ℝ) : ℂ))) =
        (((Real.pi ^ n)⁻¹ : ℝ) : ℂ) * (Real.fourierChar (-inner ℝ w ξ) •
          Complex.exp (-((1 - t : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ))) := fun w ↦ by
      have hexp := (NormedSpace.expSeries_div_hasSum_exp ((t : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ))).mul_left
        ((Real.fourierChar (-inner ℝ w ξ) : ℂ) * (((Real.pi ^ n)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-((‖w‖ ^ 2 : ℝ) : ℂ)))
      have hterm : ∀ k : ℕ, Real.fourierChar (-inner ℝ w ξ) • ((t : ℂ) ^ k * (((Real.pi ^ n)⁻¹ *
          Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) =
          ((Real.fourierChar (-inner ℝ w ξ) : ℂ) * (((Real.pi ^ n)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-((‖w‖ ^ 2 : ℝ) : ℂ))) *
            (((t : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) := fun k ↦ by
        simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast]
        rw [mul_pow]; ring
      rw [tsum_congr hterm, hexp.tsum_eq]
      simp only [← Complex.exp_eq_exp_ℂ, Circle.smul_def, smul_eq_mul]
      rw [mul_assoc (_ * _), ← Complex.exp_add,
        show -((‖w‖ ^ 2 : ℝ) : ℂ) + (t : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) =
          -((1 - t : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
      ring
    have hval : (∫ w : EuclideanSpace ℂ (Fin n), ∑' k : ℕ, Real.fourierChar (-inner ℝ w ξ) •
        ((t : ℂ) ^ k * (((Real.pi ^ n)⁻¹ * Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k /
          (k.factorial : ℝ) : ℝ) : ℂ))) =
        (((1 - t) ^ (-(n : ℝ)) * Real.exp (-u * t / (1 - t)) * Real.exp (-u) : ℝ) : ℂ) := by
      simp_rw [htsum, integral_const_mul, ← Real.fourier_eq]; exact fourier_gaussian_scaled_eq ξ ht1
    refine Complex.hasSum_ofReal.mp
      (hval ▸ (MeasureTheory.hasSum_integral_of_summable_integral_norm hint hdom).congr_fun
        fun k ↦ ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← fourier_radial_monomial_eq_re k ξ,
      Real.fourier_eq, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by
      simp only [Circle.smul_def, smul_eq_mul]; ring)
  have hp2 : HasFPowerSeriesAt
      (fun t : ℝ ↦ (1 - t) ^ (-(n : ℝ)) * Real.exp (-u * t / (1 - t)) * Real.exp (-u))
      (FormalMultilinearSeries.ofScalars ℝ b) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Metric.eventually_nhds_iff.mpr ⟨1 / 2, by norm_num, fun t ht ↦ ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at ht
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    have hlag := Polynomial.hasSum_eval_genLaguerre_mul_pow ((n : ℝ) - 1) u
      (lt_trans ht (by norm_num : (1 / 2 : ℝ) < 1))
    rw [sub_add_cancel] at hlag
    exact (hlag.mul_right (Real.exp (-u))).congr_fun fun k ↦ by dsimp only [b]; ring
  simpa only [FormalMultilinearSeries.coeff_ofScalars, a, b] using
    congrArg (fun p ↦ p.coeff l) (hp1.eq_formalMultilinearSeries hp2)

end LaguerrePolynomialIdentity

/-! ### 3. Fourier Transform of $k_{n,m}$, Operator Formula Eq. (1.7), and Counterexample -/

section EuclideanBerezinFormula

/-- Exact Fourier transform of the normalized Berezin convolution kernel $k_{n,m}$ on
$\mathbb{C}^n$ (`main.tex` eq. (1.7)):
$\widehat{k_{n,m}}(\xi) = \mathrm{euclideanBerezinSymbol}\,n\,m\,(-(2\pi)^2 \|\xi\|^2)$. -/
theorem fourier_magneticBerezinConvKernel {n : ℕ} [NeZero n] (m : ℕ)
    (ξ : EuclideanSpace ℂ (Fin n)) :
    𝓕 (fun w : EuclideanSpace ℂ (Fin n) ↦ (magneticBerezinConvKernel n m w : ℂ)) ξ =
      ((euclideanBerezinSymbol n m (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have hn1 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]
  let c : ℕ → ℕ → ℂ := fun a b ↦
    ((((m.factorial : ℝ) / pochhammerNat n m) * ((-1 : ℝ) ^ (a + b) *
      ((n - 1 + m).choose (m - a) : ℝ) * ((n - 1 + m).choose (m - b) : ℝ) *
      ((a + b).choose a : ℝ)) : ℝ) : ℂ)
  let fk : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun k w ↦
    (((Real.pi ^ n)⁻¹ * Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)
  have hk_int : ∀ k : ℕ, Integrable (fun w : EuclideanSpace ℂ (Fin n) ↦
      Real.fourierChar (-inner ℝ w ξ) • fk k w) volume := fun k ↦ by
    have hfk : Integrable (fk k) volume := by
      refine (((integrable_exp_neg_half_mul_pow (n := n) k).const_mul (Real.pi ^ n)⁻¹).div_const
        (k.factorial : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun w ↦ ?_)
      dsimp only [fk]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-‖w‖ ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖])
      calc (Real.pi ^ n)⁻¹ * Real.exp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ k / (k.factorial : ℝ)
          ≤ (Real.pi ^ n)⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) *
              (‖w‖ ^ 2) ^ k / (k.factorial : ℝ) := by gcongr
        _ = _ := by ring
    refine hfk.mono (by fun_prop) (Eventually.of_forall fun w ↦ ?_)
    rw [Circle.norm_smul]
  have hker : (fun w : EuclideanSpace ℂ (Fin n) ↦ (magneticBerezinConvKernel n m w : ℂ)) =
      fun w ↦ ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), c a b * fk (a + b) w := by
    ext w
    have hL : (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖w‖ ^ 2) =
        ∑ a ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ a * ((n - 1 + m).choose (m - a) : ℝ) *
            ((‖w‖ ^ 2) ^ a / (a.factorial : ℝ)) := by
      rw [hn1, Polynomial.genLaguerre_def, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ← Nat.cast_add, Ring.choose_natCast]
      ring
    rw [magneticBerezinConvKernel_apply, pow_two ((Polynomial.genLaguerre _ _ _).eval _), hL,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [c, fk]
    have hch : (a + b).factorial = a.factorial * b.factorial * (a + b).choose a := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
      rw [Nat.add_sub_cancel_left] at h
      linarith [h]
    have hchR : ((a + b).factorial : ℝ) =
        (a.factorial : ℝ) * (b.factorial : ℝ) * ((a + b).choose a : ℝ) := by exact_mod_cast hch
    have haf : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
    have hbf : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.factorial_ne_zero
    have habf : ((a + b).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (a + b).factorial_ne_zero
    have hcho : (((a + b).choose a : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right a b)).ne'
    have hpi : (Real.pi ^ n : ℝ) ≠ 0 := pow_ne_zero n Real.pi_pos.ne'
    have hpoch : pochhammerNat n m ≠ 0 := (pochhammerNat_pos m).ne'
    rw [← Complex.ofReal_mul]; congr 1
    rw [pow_add, hchR, pow_add (‖w‖ ^ 2)]
    field_simp [haf, hbf, hpi, hpoch, hcho]
  rw [hker, Real.fourier_eq]
  simp_rw [Finset.smul_sum, ← mul_smul_comm]
  have hint_sum : ∀ (s : Finset ℕ) {g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ},
      (∀ i ∈ s, Integrable (g i) volume) →
      (∫ w : EuclideanSpace ℂ (Fin n), ∑ i ∈ s, g i w) = ∑ i ∈ s, ∫ w, g i w ∧
        Integrable (fun w : EuclideanSpace ℂ (Fin n) ↦ ∑ i ∈ s, g i w) volume := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨h1, h2⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hfa := hg a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨(integral_add hfa h2).trans (by rw [h1]), hfa.add h2⟩
  rw [(hint_sum (Finset.range (m + 1)) fun a _ ↦
    (hint_sum (Finset.range (m + 1)) fun b _ ↦ (hk_int (a + b)).const_mul (c a b)).2).1]
  have hsum : (∑ a ∈ Finset.range (m + 1),
      ∫ w : EuclideanSpace ℂ (Fin n), ∑ b ∈ Finset.range (m + 1),
        c a b * (Real.fourierChar (-inner ℝ w ξ) • fk (a + b) w)) =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
        c a b * 𝓕 (fk (a + b)) ξ := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [(hint_sum (Finset.range (m + 1)) fun b _ ↦ (hk_int (a + b)).const_mul (c a b)).1]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, Real.fourier_eq]
  rw [hsum]
  dsimp only [fk]
  simp_rw [fourier_exp_neg_norm_sq_mul_pow]
  have hid := laguerre_berezin_symbol_identity (n := n) m (Real.pi ^ 2 * ‖ξ‖ ^ 2)
  rw [euclideanBerezinSymbol_apply]
  have hu : -(-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) / 4 = Real.pi ^ 2 * ‖ξ‖ ^ 2 := by ring
  have hexp : (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) / 4 = -(Real.pi ^ 2 * ‖ξ‖ ^ 2) := by ring
  rw [hu, hexp]
  calc ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
        c a b * ((Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
          (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) (a + b)).eval (Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ)
      = ((Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2)) * (((m.factorial : ℝ) / pochhammerNat n m) *
          ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (a + b) * ((n - 1 + m).choose (m - a) : ℝ) *
              ((n - 1 + m).choose (m - b) : ℝ) * ((a + b).choose a : ℝ) *
              (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) (a + b)).eval
                (Real.pi ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
          simp_rw [c, ← Complex.ofReal_mul, ← Complex.ofReal_sum]; congr 1
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ((Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2)) * ((1 / pochhammerNat n m) *
          ∑ k ∈ Finset.range (m + 1),
            ((ascPochhammer ℝ k).eval ((n : ℝ) - 1) * ((m - k).factorial : ℝ) /
              (k.factorial : ℝ)) * (Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
              (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval (Real.pi ^ 2 * ‖ξ‖ ^ 2) *
              (Polynomial.genLaguerre ℝ ((n : ℝ) - 1 + (k : ℝ)) (m - k)).eval
                (Real.pi ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by rw [hid]
    _ = _ := by congr 1; ring

/-- Borel symbol of eq. (1.7) supported on the nonpositive spectrum $(-\infty, 0]$ of
$\Delta_{\mathbb{C}^n}$. -/
noncomputable def euclideanBerezinBorelSymbol (n m : ℕ) (lam : ℝ) : ℂ :=
  if lam ≤ 0 then ((euclideanBerezinSymbol n m lam : ℝ) : ℂ) else 0

theorem euclideanBerezinBorelSymbol_def (n m : ℕ) :
    euclideanBerezinBorelSymbol n m = fun lam ↦
      if lam ≤ 0 then ((euclideanBerezinSymbol n m lam : ℝ) : ℂ) else 0 := by rfl

@[simp, grind =]
theorem euclideanBerezinBorelSymbol_apply (n m : ℕ) (lam : ℝ) :
    euclideanBerezinBorelSymbol n m lam =
      if lam ≤ 0 then ((euclideanBerezinSymbol n m lam : ℝ) : ℂ) else 0 := by rfl

private lemma continuous_euclideanBerezinSymbol (n m : ℕ) :
    Continuous (euclideanBerezinSymbol n m) := by
  rw [euclideanBerezinSymbol_def]
  refine (Real.continuous_exp.comp (continuous_id.div_const 4)).div_const _ |>.mul
    (continuous_finsetSum _ fun k _ ↦ ?_)
  have harg : Continuous (fun lam : ℝ ↦ -lam / 4) := continuous_id.neg.div_const 4
  exact (((continuous_const.mul (harg.pow k)).mul
    ((Polynomial.continuous _).comp harg)).mul ((Polynomial.continuous _).comp harg))

/-- Measurability of `euclideanBerezinSymbol n m`. -/
theorem measurable_euclideanBerezinSymbol (n m : ℕ) :
    Measurable (euclideanBerezinSymbol n m) :=
  (continuous_euclideanBerezinSymbol n m).measurable

/-- Measurability of the complexified symbol `fun lam ↦ (euclideanBerezinSymbol n m lam : ℂ)`. -/
theorem measurable_ofReal_euclideanBerezinSymbol (n m : ℕ) :
    Measurable (fun lam : ℝ ↦ (euclideanBerezinSymbol n m lam : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp (measurable_euclideanBerezinSymbol n m)

/-- Measurability of `euclideanBerezinBorelSymbol n m`. -/
theorem measurable_euclideanBerezinBorelSymbol (n m : ℕ) :
    Measurable (euclideanBerezinBorelSymbol n m) :=
  Measurable.ite measurableSet_Iic (measurable_ofReal_euclideanBerezinSymbol n m) measurable_const

/-- Uniform $L^\infty$ bound $\|(euclideanBerezinSymbol\,n\,m\,\lambda)\| \le 1$ on $(-\infty, 0]$
for $n \ge 1$, deduced from $\widehat{k_{n,m}}$ and $\|k_{n,m}\|_{L^1} = 1$. -/
theorem norm_euclideanBerezinSymbol_le_one {n : ℕ} [NeZero n] (m : ℕ) {lam : ℝ}
    (hlam : lam ≤ 0) :
    ‖(euclideanBerezinSymbol n m lam : ℂ)‖ ≤ 1 := by
  let r : ℝ := Real.sqrt (-lam) / (2 * Real.pi)
  have hr : 0 ≤ r := by positivity
  let ξ : EuclideanSpace ℂ (Fin n) := r • EuclideanSpace.single ⟨0, NeZero.pos n⟩ (1 : ℂ)
  have hnorm : ‖ξ‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr, PiLp.norm_single, norm_one, mul_one]
  have hsq : -(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 = lam := by
    rw [hnorm]; dsimp [r]; rw [div_pow, Real.sq_sqrt (neg_nonneg.mpr hlam)]
    have : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  rw [← hsq, ← fourier_magneticBerezinConvKernel m ξ, Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  have hnorm_eq : (fun w : EuclideanSpace ℂ (Fin n) ↦
      ‖Real.fourierChar (-inner ℝ w ξ) • (magneticBerezinConvKernel n m w : ℂ)‖) =
      magneticBerezinConvKernel n m := by
    ext w; rw [Circle.norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (magneticBerezinConvKernel_nonneg m w)]
  rw [hnorm_eq, integral_magneticBerezinConvKernel]

/-- **Equation (1.7) Domain**: `euclideanBorelCalculus` of `euclideanBerezinSymbol` is
everywhere-defined on $L^2(\mathbb{C}^n, d\nu)$ for $n \ge 1$. -/
theorem euclideanBorelCalculus_euclideanBerezinSymbol_domain {n : ℕ} [NeZero n] (m : ℕ) :
    (euclideanBorelCalculus n (fun lam : ℝ ↦ (euclideanBerezinSymbol n m lam : ℂ))
      (measurable_ofReal_euclideanBerezinSymbol n m)).domain = ⊤ :=
  (euclideanBorelCalculus_eq_fourierMultiplier_of_boundedOn_Iic
    (measurable_ofReal_euclideanBerezinSymbol n m) zero_le_one
    fun _ h ↦ norm_euclideanBerezinSymbol_le_one m h).1

/-- **Equation (1.7) (`main.tex` lines 74–80, repaired)**: $B_m$ equals the unbounded Borel
functional calculus of `euclideanBerezinSymbol n m` applied to $\Delta_{\mathbb{C}^n}$ on
$L^2(\mathbb{C}^n, d\nu)$. -/
theorem euclideanBorelCalculus_euclideanBerezinSymbol_eq {n : ℕ} [NeZero n] (m : ℕ) :
    euclideanBorelCalculus n (fun lam : ℝ ↦ (euclideanBerezinSymbol n m lam : ℂ))
        (measurable_ofReal_euclideanBerezinSymbol n m) =
      (magneticBerezinCLM n m : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) →ₗ[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))).toPMap ⊤ := by
  have hm : MemLp ((fun lam : ℝ ↦ (euclideanBerezinSymbol n m lam : ℂ)) ∘
      euclideanLaplacianMultiplier n) ⊤ (volume : Measure (EuclideanSpace ℂ (Fin n))) :=
    memLp_top_of_bound
      ((measurable_ofReal_euclideanBerezinSymbol n m).comp
        (measurable_euclideanLaplacianMultiplier n)).aestronglyMeasurable 1
      (Eventually.of_forall fun ξ ↦
        norm_euclideanBerezinSymbol_le_one m (euclideanLaplacianMultiplier_nonpos n ξ))
  have hbc := (euclideanBorelCalculus_eq_fourierMultiplier_of_boundedOn_Iic (n := n)
    (measurable_ofReal_euclideanBerezinSymbol n m) zero_le_one
    fun _ h ↦ norm_euclideanBerezinSymbol_le_one m h).2
  have hclm : MeasureTheory.Lp.fourierMultiplierCLM ℂ (hm.toLp _) = magneticBerezinCLM n m := by
    refine DFunLike.coe_injective (Continuous.ext_on
      (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℂ (Fin n)) (F := ℂ) (p := 2)
        (μ := volume) ENNReal.ofNat_ne_top)
      (MeasureTheory.Lp.fourierMultiplierCLM ℂ (hm.toLp _)).continuous
      (magneticBerezinCLM n m).continuous ?_)
    rintro _ ⟨u, rfl⟩
    rw [SchwartzMap.toLpCLM_apply]
    refine (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℂ (Fin n)) ℂ).injective ?_
    change 𝓕 ((MeasureTheory.Lp.fourierMultiplierCLM ℂ (hm.toLp _)) (u.toLp 2 volume)) =
      𝓕 (magneticBerezinCLM n m (u.toLp 2 volume))
    rw [MeasureTheory.Lp.fourier_fourierMultiplierCLM]
    let k : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ (magneticBerezinConvKernel n m w : ℂ)
    have hk1 : Integrable k volume :=
      Complex.ofRealCLM.integrable_comp (integrable_magneticBerezinConvKernel m)
    have hconv_mem : MemLp (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) 2 volume := by
      dsimp only [k]
      rw [← magneticBerezinTransform_eq_convolution]
      exact memLp_magneticBerezinTransform m (u.memLp 2 volume)
    have hconv_int : Integrable (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) volume := by
      have h1 : eLpNorm (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) 1 volume ≤
          ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm k 1 volume * eLpNorm (u : _ → ℂ) 1 volume :=
        eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℂ ℂ) hk1.aestronglyMeasurable
          (u.integrable : Integrable (u : _ → ℂ) volume).aestronglyMeasurable (by norm_num)
      rw [← memLp_one_iff_integrable, memLp_iff]
      exact h1.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top eNorm_lt_top (memLp_one_iff_integrable.mpr hk1).eLpNorm_lt_top)
        ((u.memLp 1 volume).eLpNorm_lt_top))
    have hB_toLp : magneticBerezinCLM n m (u.toLp 2 volume) =
        hconv_mem.toLp (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_magneticBerezinCLM m (u.toLp 2 volume),
        hconv_mem.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, ← magneticBerezinTransform_eq_convolution,
        magneticBerezinTransform_eq_convolution, magneticBerezinTransform_eq_convolution]
      exact congrFun (convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ) .rfl
        (u.coeFn_toLp 2 volume)) z
    rw [hB_toLp]
    refine Lp.ext ?_
    filter_upwards [hconv_int.coeFn_fourier_toLp hconv_mem,
      Lp.coeFn_lpSMul (r := 2) (hm.toLp _) (𝓕 (u.toLp 2 volume)), hm.coeFn_toLp,
      (SchwartzMap.toLp_fourier_eq u).symm ▸ (𝓕 u).coeFn_toLp 2 volume] with ξ h1 h2 h3 h4
    rw [h1, Real.fourier_mul_convolution_eq hk1 u.integrable,
      fourier_magneticBerezinConvKernel, h2, Pi.smul_apply', smul_eq_mul, h3, h4]
    rfl
  rw [hbc, hclm]

/-- **Equation (1.7) (`main.tex` lines 74–80, `Iic 0` cutoff symbol)**: $B_m$ equals the unbounded
Borel functional calculus of `euclideanBerezinBorelSymbol n m` on $\Delta_{\mathbb{C}^n}$. -/
theorem euclideanBorelCalculus_euclideanBerezinBorelSymbol_eq {n : ℕ} [NeZero n] (m : ℕ) :
    euclideanBorelCalculus n (euclideanBerezinBorelSymbol n m)
        (measurable_euclideanBerezinBorelSymbol n m) =
      (magneticBerezinCLM n m : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) →ₗ[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))).toPMap ⊤ := by
  have hcongr := euclideanBorelCalculus_congr_Iic (n := n)
    (measurable_euclideanBerezinBorelSymbol n m) (measurable_ofReal_euclideanBerezinSymbol n m)
    fun lam hlam ↦ by simp only [euclideanBerezinBorelSymbol_apply, hlam, ↓reduceIte]
  exact hcongr.trans (euclideanBorelCalculus_euclideanBerezinSymbol_eq m)

/-- Domain-evaluation form of eq. (1.7) for every $L^2(\mathbb{C}^n, d\nu)$ vector. -/
theorem euclideanBorelCalculus_euclideanBerezinBorelSymbol_apply {n : ℕ} [NeZero n] (m : ℕ)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))))
    (hψ : ψ ∈ (euclideanBorelCalculus n (euclideanBerezinBorelSymbol n m)
      (measurable_euclideanBerezinBorelSymbol n m)).domain) :
    euclideanBorelCalculus n (euclideanBerezinBorelSymbol n m)
        (measurable_euclideanBerezinBorelSymbol n m) ⟨ψ, hψ⟩ =
      magneticBerezinCLM n m ψ := by
  simpa using (LinearPMap.ext_iff.mp
    (euclideanBorelCalculus_euclideanBerezinBorelSymbol_eq (n := n) m)).2
      (hf := hψ) (hg := trivial)

/-- Measurability of the literal unnegated symbol
`fun lam ↦ (euclideanBerezinSymbolLiteral n m lam : ℂ)`. -/
theorem measurable_ofReal_euclideanBerezinSymbolLiteral (n m : ℕ) :
    Measurable (fun lam : ℝ ↦ (euclideanBerezinSymbolLiteral n m lam : ℂ)) := by
  refine Complex.continuous_ofReal.measurable.comp ?_
  rw [euclideanBerezinSymbolLiteral_def]
  have harg : Continuous (fun lam : ℝ ↦ lam / 4) := continuous_id.div_const 4
  exact (((Real.continuous_exp.comp harg).div_const _).mul
    (continuous_finsetSum _ fun k _ ↦
      ((continuous_const.mul (harg.pow k)).mul
        ((Polynomial.continuous _).comp harg)).mul
          ((Polynomial.continuous _).comp harg))).measurable

/-- **Operator-level counterexample for literal eq. (1.7) (`main.tex` line 76)**: at $n = m = 1$,
using `euclideanBerezinSymbolLiteral` (without negating $\Delta_{\mathbb{C}^n}/4$) produces a
strictly different operator on $L^2(\mathbb{C}^1)$ from `magneticBerezinCLM 1 1`. -/
theorem euclideanBorelCalculus_euclideanBerezinSymbolLiteral_ne :
    euclideanBorelCalculus 1 (fun lam : ℝ ↦ (euclideanBerezinSymbolLiteral 1 1 lam : ℂ))
        (measurable_ofReal_euclideanBerezinSymbolLiteral 1 1) ≠
      (magneticBerezinCLM 1 1 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin 1))) →ₗ[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin 1)))).toPMap ⊤ := by
  intro heq
  let ψ₀ : EuclideanSpace ℂ (Fin 1) → ℂ := fun w ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)
  have hψ_aem : AEStronglyMeasurable ψ₀ volume := by dsimp only [ψ₀]; fun_prop
  have hψ_mem : MemLp ψ₀ 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hψ_aem).mpr ?_
    refine (integrable_exp_neg_mul_norm_sq (n := 1) (by norm_num : (0 : ℝ) < 2)).congr
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only [ψ₀]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1; ring
  have hψ_int : Integrable ψ₀ volume :=
    Complex.ofRealCLM.integrable_comp (integrable_exp_neg_norm_sq 1)
  let ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin 1))) := hψ_mem.toLp ψ₀
  have hdom_lit : ψ ∈ (euclideanBorelCalculus 1
      (fun lam : ℝ ↦ (euclideanBerezinSymbolLiteral 1 1 lam : ℂ))
      (measurable_ofReal_euclideanBerezinSymbolLiteral 1 1)).domain := by
    rw [(LinearPMap.ext_iff.mp heq).1]; trivial
  have hdom_true : ψ ∈ (euclideanBorelCalculus 1
      (fun lam : ℝ ↦ (euclideanBerezinSymbol 1 1 lam : ℂ))
      (measurable_ofReal_euclideanBerezinSymbol 1 1)).domain := by
    rw [euclideanBorelCalculus_euclideanBerezinSymbol_domain]; trivial
  have happly_eq :
      euclideanBorelCalculus 1 (fun lam : ℝ ↦ (euclideanBerezinSymbolLiteral 1 1 lam : ℂ))
        (measurable_ofReal_euclideanBerezinSymbolLiteral 1 1) ⟨ψ, hdom_lit⟩ =
      euclideanBorelCalculus 1 (fun lam : ℝ ↦ (euclideanBerezinSymbol 1 1 lam : ℂ))
        (measurable_ofReal_euclideanBerezinSymbol 1 1) ⟨ψ, hdom_true⟩ := by
    have h1 :
        euclideanBorelCalculus 1 (fun lam : ℝ ↦ (euclideanBerezinSymbolLiteral 1 1 lam : ℂ))
          (measurable_ofReal_euclideanBerezinSymbolLiteral 1 1) ⟨ψ, hdom_lit⟩ =
        ((magneticBerezinCLM 1 1 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin 1))) →ₗ[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin 1)))).toPMap ⊤) ⟨ψ, trivial⟩ :=
      (LinearPMap.ext_iff.mp heq).2 (x := ψ) (hf := hdom_lit) (hg := trivial)
    have h2 :
        euclideanBorelCalculus 1 (fun lam : ℝ ↦ (euclideanBerezinSymbol 1 1 lam : ℂ))
          (measurable_ofReal_euclideanBerezinSymbol 1 1) ⟨ψ, hdom_true⟩ =
        ((magneticBerezinCLM 1 1 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin 1))) →ₗ[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin 1)))).toPMap ⊤) ⟨ψ, trivial⟩ :=
      (LinearPMap.ext_iff.mp (euclideanBorelCalculus_euclideanBerezinSymbol_eq (n := 1) 1)).2
        (x := ψ) (hf := hdom_true) (hg := trivial)
    exact h1.trans h2.symm
  let P := (euclideanLaplacian 1).realSpectralPVM (isSelfAdjoint_euclideanLaplacian 1)
  have hnsq : ‖P.borelCalculus (fun lam : ℝ ↦ (euclideanBerezinSymbolLiteral 1 1 lam : ℂ))
        (measurable_ofReal_euclideanBerezinSymbolLiteral 1 1) ⟨ψ, hdom_lit⟩‖ ^ 2 =
      ‖P.borelCalculus (fun lam : ℝ ↦ (euclideanBerezinSymbol 1 1 lam : ℂ))
        (measurable_ofReal_euclideanBerezinSymbol 1 1) ⟨ψ, hdom_true⟩‖ ^ 2 :=
    congrArg (‖·‖ ^ 2) happly_eq
  rw [P.norm_sq_borelCalculus_apply _ ⟨ψ, hdom_lit⟩,
    P.norm_sq_borelCalculus_apply _ ⟨ψ, hdom_true⟩] at hnsq
  have hdiag : P.diag ψ = (volume.withDensity fun ξ : EuclideanSpace ℂ (Fin 1) ↦
      ENNReal.ofReal (‖((𝓕 ψ : Lp ℂ 2 volume) : _ → ℂ) ξ‖ ^ 2)).map
      (euclideanLaplacianMultiplier 1) := by
    dsimp [P]
    rw [realSpectralPVM_euclideanLaplacian 1, TauCeti.ProjValMeasure.unitaryConj_diag,
      MeasureTheory.mulRealLpPVM_diag]
    rfl
  have hint_fn : ∀ (f : ℝ → ℝ) (hf_meas : Measurable (fun lam : ℝ ↦ (f lam : ℂ)))
      (hf_int : Integrable (fun lam ↦ ‖(f lam : ℂ)‖ ^ 2) (P.diag ψ)),
      Integrable (fun ξ : EuclideanSpace ℂ (Fin 1) ↦
        (Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2 *
          f (euclideanLaplacianMultiplier 1 ξ) ^ 2) volume ∧
      (∫ lam, ‖(f lam : ℂ)‖ ^ 2 ∂(P.diag ψ)) =
        ∫ ξ : EuclideanSpace ℂ (Fin 1),
          (Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2 *
            f (euclideanLaplacianMultiplier 1 ξ) ^ 2 := by
    intro f hf_meas hf_int
    have hf_map : Integrable (fun ξ : EuclideanSpace ℂ (Fin 1) ↦
        ‖(f (euclideanLaplacianMultiplier 1 ξ) : ℂ)‖ ^ 2)
        (volume.withDensity fun ξ ↦ ENNReal.ofReal (‖((𝓕 ψ : Lp ℂ 2 volume) : _ → ℂ) ξ‖ ^ 2)) :=
      (integrable_map_measure (hf_meas.norm.pow_const 2).aestronglyMeasurable
        (measurable_euclideanLaplacianMultiplier 1).aemeasurable).mp (hdiag ▸ hf_int)
    have hw_meas : Measurable fun ξ : EuclideanSpace ℂ (Fin 1) ↦
        ENNReal.ofReal (‖((𝓕 ψ : Lp ℂ 2 volume) : _ → ℂ) ξ‖ ^ 2) :=
      ((Lp.stronglyMeasurable (𝓕 ψ)).measurable.norm.pow_const 2).ennreal_ofReal
    have hf_wd : Integrable (fun ξ ↦ ‖((𝓕 ψ : Lp ℂ 2 volume) : _ → ℂ) ξ‖ ^ 2 *
        f (euclideanLaplacianMultiplier 1 ξ) ^ 2) volume := by
      have h1 := (integrable_withDensity_iff_integrable_smul' hw_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hf_map
      refine h1.congr (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
    have hfψ : ((𝓕 ψ : Lp ℂ 2 volume) : EuclideanSpace ℂ (Fin 1) → ℂ) =ᵐ[volume] 𝓕 ψ₀ :=
      hψ_int.coeFn_fourier_toLp hψ_mem
    have hfour : ∀ ξ : EuclideanSpace ℂ (Fin 1), ‖𝓕 ψ₀ ξ‖ ^ 2 =
        (Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2 := fun ξ ↦ by
      have hg := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℂ (Fin 1))
        (b := (1 : ℂ)) zero_lt_one ξ
      rw [finrank_complexEuclidean' 1] at hg; norm_num at hg
      have heq : 𝓕 ψ₀ ξ = ((Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
        convert hg using 2
        · ext w; simp [ψ₀, Complex.ofReal_exp]
        · push_cast [Complex.ofReal_exp]; ring_nf
      rw [heq, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (Real.exp_pos _).le)]
    have hae_eq : (fun ξ ↦ ‖((𝓕 ψ : Lp ℂ 2 volume) : _ → ℂ) ξ‖ ^ 2 *
          f (euclideanLaplacianMultiplier 1 ξ) ^ 2) =ᵐ[volume]
        fun ξ ↦ (Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2 *
          f (euclideanLaplacianMultiplier 1 ξ) ^ 2 :=
      hfψ.mono fun ξ hξ ↦ by dsimp only; rw [hξ, hfour ξ]
    refine ⟨hf_wd.congr hae_eq, ?_⟩
    rw [hdiag, integral_map (measurable_euclideanLaplacianMultiplier 1).aemeasurable
      (hf_meas.norm.pow_const 2).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)).trans (integral_congr_ae hae_eq)
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  obtain ⟨hint_lit, heq_lit⟩ :=
    hint_fn (euclideanBerezinSymbolLiteral 1 1)
      (measurable_ofReal_euclideanBerezinSymbolLiteral 1 1)
      ((TauCeti.ProjValMeasure.mem_borelCalculus_domain_iff P _ ψ).mp hdom_lit)
  obtain ⟨hint_true, heq_true⟩ :=
    hint_fn (euclideanBerezinSymbol 1 1) (measurable_ofReal_euclideanBerezinSymbol 1 1)
      ((TauCeti.ProjValMeasure.mem_borelCalculus_domain_iff P _ ψ).mp hdom_true)
  rw [heq_lit, heq_true] at hnsq
  have hsub : (∫ ξ : EuclideanSpace ℂ (Fin 1),
      ((Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2 *
          euclideanBerezinSymbolLiteral 1 1 (euclideanLaplacianMultiplier 1 ξ) ^ 2 -
        (Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2 *
          euclideanBerezinSymbol 1 1 (euclideanLaplacianMultiplier 1 ξ) ^ 2)) = 0 := by
    rw [integral_sub hint_lit hint_true, hnsq, sub_self]
  have hval_eval : ∀ (sgn : ℝ) (sym : ℝ → ℝ),
      (∀ ξ : EuclideanSpace ℂ (Fin 1), sym (euclideanLaplacianMultiplier 1 ξ) =
        Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2)) * (1 + sgn * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2) →
      ∀ ξ : EuclideanSpace ℂ (Fin 1),
        (Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2 *
          sym (euclideanLaplacianMultiplier 1 ξ) ^ 2 =
        Real.pi ^ 2 * Real.exp (-4 * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
          (1 + sgn * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 4 := fun sgn sym hsym ξ ↦ by
    have hexp : Real.exp (↑2 * (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
        Real.exp (↑2 * -(Real.pi ^ 2 * ‖ξ‖ ^ 2)) = Real.exp (-4 * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsym ξ, mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat]
    rw [show Real.pi ^ 2 * Real.exp (2 * (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
          (Real.exp (2 * -(Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
            (1 + sgn * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ (2 * 2)) =
        Real.pi ^ 2 * (Real.exp (2 * (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
          Real.exp (2 * -(Real.pi ^ 2 * ‖ξ‖ ^ 2))) *
            (1 + sgn * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ (2 * 2) by ring, hexp]
  have hsym_true : ∀ ξ : EuclideanSpace ℂ (Fin 1),
      euclideanBerezinSymbol 1 1 (euclideanLaplacianMultiplier 1 ξ) =
        Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2)) * (1 + (-1 : ℝ) * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2 := by
    intro ξ; rw [euclideanBerezinSymbol_apply, euclideanLaplacianMultiplier_apply,
      pochhammerNat_one_left, Nat.factorial_one, Nat.cast_one, div_one,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_one, sub_self, ascPochhammer_zero, Polynomial.eval_one, tsub_zero,
      Nat.factorial_one, Nat.factorial_zero, div_one, mul_one, pow_zero, zero_add,
      Polynomial.genLaguerre_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      ascPochhammer_one, zero_mul, add_zero]
    rw [show -(-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) / 4 = Real.pi ^ 2 * ‖ξ‖ ^ 2 by ring,
      show (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) / 4 = -(Real.pi ^ 2 * ‖ξ‖ ^ 2) by ring]; ring
  have hsym_lit : ∀ ξ : EuclideanSpace ℂ (Fin 1),
      euclideanBerezinSymbolLiteral 1 1 (euclideanLaplacianMultiplier 1 ξ) =
        Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2)) * (1 + (1 : ℝ) * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2 := by
    intro ξ; rw [euclideanBerezinSymbolLiteral_apply, euclideanLaplacianMultiplier_apply,
      pochhammerNat_one_left, Nat.factorial_one, Nat.cast_one, div_one,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_one, sub_self, ascPochhammer_zero, Polynomial.eval_one, tsub_zero,
      Nat.factorial_one, Nat.factorial_zero, div_one, mul_one, pow_zero, zero_add,
      Polynomial.genLaguerre_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      ascPochhammer_one, zero_mul, add_zero]
    rw [show (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) / 4 = -(Real.pi ^ 2 * ‖ξ‖ ^ 2) by ring]; ring
  have hdiff_eq : (fun ξ : EuclideanSpace ℂ (Fin 1) ↦
      (Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2 *
          euclideanBerezinSymbolLiteral 1 1 (euclideanLaplacianMultiplier 1 ξ) ^ 2 -
        (Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2 *
          euclideanBerezinSymbol 1 1 (euclideanLaplacianMultiplier 1 ξ) ^ 2) =
      fun ξ ↦ 8 * Real.pi ^ 2 * Real.exp (-4 * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
        (Real.pi ^ 2 * ‖ξ‖ ^ 2) * (1 + (Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2) := by
    ext ξ; rw [hval_eval 1 _ hsym_lit ξ, hval_eval (-1) _ hsym_true ξ]; ring
  rw [hdiff_eq] at hsub
  have hdiff_cont : Continuous (fun ξ : EuclideanSpace ℂ (Fin 1) ↦
      8 * Real.pi ^ 2 * Real.exp (-4 * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
        (Real.pi ^ 2 * ‖ξ‖ ^ 2) * (1 + (Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2)) := by fun_prop
  have hdiff_nn : 0 ≤ᵐ[volume] fun ξ : EuclideanSpace ℂ (Fin 1) ↦
      8 * Real.pi ^ 2 * Real.exp (-4 * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
        (Real.pi ^ 2 * ‖ξ‖ ^ 2) * (1 + (Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2) :=
    Eventually.of_forall fun ξ ↦ by positivity
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn
    ((hint_lit.sub hint_true).congr (Eventually.of_forall (congrFun hdiff_eq)))).mp hsub
  have hzero := (hdiff_cont.ae_eq_iff_eq volume continuous_zero).mp hae0
  have hpos : 0 < (fun ξ : EuclideanSpace ℂ (Fin 1) ↦
      8 * Real.pi ^ 2 * Real.exp (-4 * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
        (Real.pi ^ 2 * ‖ξ‖ ^ 2) * (1 + (Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2))
      (EuclideanSpace.single 0 (1 : ℂ)) := by
    have hn1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℂ)‖ = 1 := by simp
    dsimp only; rw [hn1]; positivity
  have h0 := congrFun hzero (EuclideanSpace.single 0 (1 : ℂ))
  rw [Pi.zero_apply] at h0; linarith

end EuclideanBerezinFormula

end

end Papers.arxiv_1210_7734


