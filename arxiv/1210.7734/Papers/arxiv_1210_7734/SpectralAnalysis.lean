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
public import Mathlib.Analysis.Distribution.Distribution
public import Papers.arxiv_1210_7734.BargmannEigenspace

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# Spectral Family, Distributional Spectral Function, Borel Calculus, and Landau Gauge

Formalizes Section 2 (Propositions 2.1–2.2 and Remarks 2.1–2.2) of N. Askour, *A formula
representing phase deformed magnetic Berezin transforms as functions of the magnetic Laplacian on
$\mathbb{C}^n$* (`arXiv:1210.7734v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1210.7734».magneticSpectralFamily`,
  `Papers.«arxiv-1210.7734».magneticSpectralStepKernel`,
  `Papers.«arxiv-1210.7734».magneticSpectralFamily_coeFn_ae`: Proposition 2.1 (eq. (2.6)),
  identifying the spectral family $E_\lambda$ of $\widetilde{\Delta}$ with zero for $\lambda < 0$,
  with $\sum_{m \le \lfloor\lambda\rfloor} P_m$ for $\lambda \ge 0$, and with the Laguerre
  integral operator $\pi^{-n} \int e^{\langle z, w \rangle} L_{\lfloor\lambda\rfloor}^{(n)}
  (\|z - w\|^2) f(w) \, d\gamma_n(w)$.
* `Papers.«arxiv-1210.7734».magneticSpectralStepDist`,
  `Papers.«arxiv-1210.7734».magneticSpectralFunctionDist`,
  `Papers.«arxiv-1210.7734».magneticSpectralFunctionDist_apply_jump`,
  `Papers.«arxiv-1210.7734».magneticSpectralFunctionDist_apply`: Proposition 2.2 (eqs.
  (2.7)–(2.9)), computing the distributional derivative $\partial_\lambda E_\lambda(z, w)$ via
  Vladimirov's jump formula and the Laguerre recurrence into $\sum_{m=0}^\infty K_m(z, w)
  \delta(\lambda - m)$.
* `Papers.«arxiv-1210.7734».magneticBorelCalculus`,
  `Papers.«arxiv-1210.7734».magneticBorelCalculus_eq_toPMap_of_eigenbasis`,
  `Papers.«arxiv-1210.7734».magneticSchwartzKernel`,
  `Papers.«arxiv-1210.7734».coeFn_magneticBorelCalculus_toLp_eq_integral_magneticSchwartzKernel`:
  Remark 2.1 (eqs. (2.10)–(2.11)), establishing the unbounded Borel functional calculus
  $g(\widetilde{\Delta})$, bounded-operator characterization, eigenspace expansion, and Schwartz
  kernel representation.
* `Papers.«arxiv-1210.7734».gaussianGaugeUnitary`,
  `Papers.«arxiv-1210.7734».landauSchrodingerDiff`,
  `Papers.«arxiv-1210.7734».gaussianGaugeTransform_landauSchrodingerDiff`: Remark 2.2 (eqs.
  (2.12)–(2.13)), establishing the unitary gauge equivalence
  $Q \circ (\widetilde{H} - \frac{n}{2}) \circ Q^{-1} = \widetilde{\Delta}$.

## Source correspondence

* `arXiv:1210.7734v1`, Section 2, Proposition 2.1 (`main.tex` lines 180–187, eq. (2.6)
  `\label{eq:spectralfamily}`): `magneticSpectralFamily`, `magneticSpectralFamily_of_lt_zero`,
  `magneticSpectralFamily_eq_sum_starProjection`, `magneticSpectralStepKernel`,
  `magneticSpectralFamily_coeFn_ae_of_nonneg`, `magneticSpectralFamily_coeFn_ae`.
* `arXiv:1210.7734v1`, Section 2, Proposition 2.2 (`main.tex` lines 190–215, eqs. (2.7)–(2.9)):
  `magneticSpectralStepDist`, `magneticSpectralFunctionDist`,
  `magneticSpectralFunctionDist_apply_jump`, `magneticSpectralFunctionDist_apply`.
* `arXiv:1210.7734v1`, Section 2, Remark 2.1 (`main.tex` lines 217–229, eqs. (2.10)–(2.11)):
  `magneticBorelCalculus`, `mem_magneticBorelCalculus_domain_iff`,
  `magneticBorelCalculus_eq_toPMap_of_eigenbasis`, `magneticSchwartzKernel`,
  `hasSum_starProjection_magneticBorelCalculus`,
  `coeFn_magneticBorelCalculus_toLp_eq_integral_magneticSchwartzKernel`.
* `arXiv:1210.7734v1`, Section 2, Remark 2.2 (`main.tex` lines 231–250, eqs. (2.12)–(2.13)):
  `gaussianGaugeTransform`, `gaussianGaugeUnitary`, `landauCovariantX`, `landauCovariantY`,
  `landauSchrodingerDiff`, `gaussianGaugeTransform_landauSchrodingerDiff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1210_7734

open MeasureTheory Complex Polynomial InnerProductSpace Filter TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions LineDeriv RealInnerProductSpace
  ComplexInnerProductSpace Topology LinearPMap Laplacian

private lemma pi_zpow_neg_eq_pow_inv (n : ℕ) :
    (Real.pi : ℂ) ^ (-(n : ℤ)) = ((Real.pi : ℂ) ^ n)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

private lemma lp_finset_sum_apply {ι κ : Type*} (s : Finset κ)
    (f : κ → lp (fun _ : ι ↦ ℂ) 2) (p : ι) :
    ((∑ i ∈ s, f i : lp (fun _ : ι ↦ ℂ) 2) : ι → ℂ) p = ∑ i ∈ s, (f i : ι → ℂ) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private lemma integral_finset_sum' {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ ∧
      Integrable (fun x ↦ ∑ i ∈ s, f i x) μ from h.1
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨(integral_add hfa h2).trans (by rw [h1]), hfa.add h2⟩

/-! ### 1. Proposition 2.1: Spectral Family of the Magnetic Laplacian -/

section SpectralFamily

/-- The right-continuous spectral family $E_\lambda = \mathbf{1}_{(-\infty, \lambda]}
(\widetilde{\Delta})$ of `magneticLaplacian n`. -/
noncomputable def magneticSpectralFamily (n : ℕ) (lam : ℝ) :
    Lp ℂ 2 (complexGaussianMeasure n) →L[ℂ] Lp ℂ 2 (complexGaussianMeasure n) :=
  ((magneticLaplacian n).realSpectralPVM (isSelfAdjoint_magneticLaplacian n)).proj
    (Set.Iic lam) measurableSet_Iic

theorem magneticSpectralFamily_def (n : ℕ) (lam : ℝ) :
    magneticSpectralFamily n lam =
      ((magneticLaplacian n).realSpectralPVM (isSelfAdjoint_magneticLaplacian n)).proj
        (Set.Iic lam) measurableSet_Iic := by rfl

@[simp, grind =]
theorem magneticSpectralFamily_apply (n : ℕ) (lam : ℝ)
    (f : Lp ℂ 2 (complexGaussianMeasure n)) :
    magneticSpectralFamily n lam f =
      ((magneticLaplacian n).realSpectralPVM (isSelfAdjoint_magneticLaplacian n)).proj
        (Set.Iic lam) measurableSet_Iic f := by rfl

/-- Proposition 2.1 (negative spectral parameter): $E_\lambda = 0$ for $\lambda < 0$. -/
theorem magneticSpectralFamily_of_lt_zero {n : ℕ} {lam : ℝ} (hlam : lam < 0) :
    magneticSpectralFamily n lam = 0 := by
  ext1 f
  apply (complexHermiteHilbertBasis n).repr.injective
  ext p
  rw [zero_apply, map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
    magneticSpectralFamily_apply, realSpectralPVM_magneticLaplacian,
    TauCeti.ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj]
  split_ifs with h
  · exact absurd (Set.mem_Iic.mp h) (not_le.mpr (lt_of_lt_of_le hlam (Nat.cast_nonneg _)))
  · rfl

/-- Decomposition of $E_\lambda$ for $\lambda \ge 0$ as the finite sum of eigenspace projections
$\sum_{m=0}^{\lfloor\lambda\rfloor} P_m$. -/
theorem magneticSpectralFamily_eq_sum_starProjection {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (f : Lp ℂ 2 (complexGaussianMeasure n)) :
    magneticSpectralFamily n lam f =
      ∑ m ∈ Finset.range (Nat.floor lam + 1),
        (generalizedBargmannSubmodule n (m : ℂ)).starProjection f := by
  classical
  apply (complexHermiteHilbertBasis n).repr.injective
  ext p
  rw [HilbertBasis.repr_apply_apply, magneticSpectralFamily_apply,
    realSpectralPVM_magneticLaplacian,
    TauCeti.ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj, map_sum,
    lp_finset_sum_apply]
  simp only [HilbertBasis.repr_apply_apply, ← realSpectralPVM_magneticLaplacian_proj_singleton,
    realSpectralPVM_magneticLaplacian,
    TauCeti.ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj, Set.mem_singleton_iff,
    Nat.cast_inj]
  symm
  rw [Finset.sum_ite_eq (Finset.range (Nat.floor lam + 1)) (∑ j : Fin n, p.2 j)
    fun _ ↦ ⟪complexHermiteHilbertBasis n p, f⟫_ℂ]
  have hiff : ((∑ j : Fin n, p.2 j : ℕ) : ℝ) ∈ Set.Iic lam ↔
      ∑ j : Fin n, p.2 j ∈ Finset.range (Nat.floor lam + 1) := by
    rw [Set.mem_Iic, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hlam]
  by_cases hp : ∑ j : Fin n, p.2 j ∈ Finset.range (Nat.floor lam + 1)
  · rw [ite_eq_left hp, ite_eq_left (hiff.mpr hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt hiff.mp hp)]

/-- The integral kernel of the spectral family $E_\lambda$:
$\pi^{-n} e^{\langle z, w \rangle} L_{\lfloor\lambda\rfloor}^{(n)}(\|z - w\|^2)$ for
$\lambda \ge 0$, and $0$ for $\lambda < 0$. -/
noncomputable def magneticSpectralStepKernel (n : ℕ) (lam : ℝ)
    (z w : EuclideanSpace ℂ (Fin n)) : ℂ :=
  if 0 ≤ lam then
    (Real.pi : ℂ) ^ (-(n : ℤ)) * Complex.exp (askourInner z w) *
      (((Polynomial.genLaguerre ℝ (n : ℝ) (Nat.floor lam)).eval (‖z - w‖ ^ 2) : ℝ) : ℂ)
  else 0

theorem magneticSpectralStepKernel_def (n : ℕ) (lam : ℝ) :
    magneticSpectralStepKernel n lam = fun z w ↦
      if 0 ≤ lam then
        (Real.pi : ℂ) ^ (-(n : ℤ)) * Complex.exp (askourInner z w) *
          (((Polynomial.genLaguerre ℝ (n : ℝ) (Nat.floor lam)).eval (‖z - w‖ ^ 2) : ℝ) : ℂ)
      else 0 := by rfl

theorem magneticSpectralStepKernel_apply (n : ℕ) (lam : ℝ)
    (z w : EuclideanSpace ℂ (Fin n)) :
    magneticSpectralStepKernel n lam z w =
      if 0 ≤ lam then
        (Real.pi : ℂ) ^ (-(n : ℤ)) * Complex.exp (askourInner z w) *
          (((Polynomial.genLaguerre ℝ (n : ℝ) (Nat.floor lam)).eval (‖z - w‖ ^ 2) : ℝ) : ℂ)
      else 0 := by rfl

@[simp, grind =]
theorem magneticSpectralStepKernel_of_lt_zero {n : ℕ} {lam : ℝ} (hlam : lam < 0)
    (z w : EuclideanSpace ℂ (Fin n)) :
    magneticSpectralStepKernel n lam z w = 0 := by
  rw [magneticSpectralStepKernel_apply, ite_eq_right (not_le.mpr hlam)]

theorem magneticSpectralStepKernel_of_nonneg {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (z w : EuclideanSpace ℂ (Fin n)) :
    magneticSpectralStepKernel n lam z w =
      (Real.pi : ℂ) ^ (-(n : ℤ)) * Complex.exp (askourInner z w) *
        (((Polynomial.genLaguerre ℝ (n : ℝ) (Nat.floor lam)).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) := by
  rw [magneticSpectralStepKernel_apply, ite_eq_left hlam]

private lemma integrable_generalizedBargmannKernel_mul {n : ℕ} [NeZero n] (m : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) (f : Lp ℂ 2 (complexGaussianMeasure n)) :
    Integrable (fun w ↦ generalizedBargmannKernel n m z w *
      (f : EuclideanSpace ℂ (Fin n) → ℂ) w) (complexGaussianMeasure n) := by
  have hk_conj :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp (bargmannKernelFunLp n m z)
  refine (hk_conj.integrable_mul (Lp.memLp f)).congr ?_
  filter_upwards [coeFn_bargmannKernelFunLp m z] with w hw
  change starRingEnd ℂ ((bargmannKernelFunLp n m z : _ → ℂ) w) * (f : _ → ℂ) w = _
  rw [hw, generalizedBargmannKernel_conj_symm]

/-- Proposition 2.1 (`main.tex` eq. (2.6)) for $\lambda \ge 0$ and $n \ge 1$:
$(E_\lambda f)(z) = \pi^{-n} \int_{\mathbb{C}^n} e^{\langle z, w \rangle}
L_{\lfloor\lambda\rfloor}^{(n)}(\|z - w\|^2) f(w) \, d\gamma_n(w)$ for a.e. $z$. -/
theorem magneticSpectralFamily_coeFn_ae_of_nonneg {n : ℕ} [NeZero n] {lam : ℝ}
    (hlam : 0 ≤ lam) (f : Lp ℂ 2 (complexGaussianMeasure n)) :
    ((magneticSpectralFamily n lam f : Lp ℂ 2 (complexGaussianMeasure n)) :
        EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n]
      fun z ↦ (Real.pi : ℂ) ^ (-(n : ℤ)) *
        ∫ w, Complex.exp (askourInner z w) *
          (((Polynomial.genLaguerre ℝ (n : ℝ) (Nat.floor lam)).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) *
          (f : EuclideanSpace ℂ (Fin n) → ℂ) w ∂complexGaussianMeasure n := by
  rw [magneticSpectralFamily_eq_sum_starProjection hlam f]
  have hae_sum := Lp.coeFn_fun_finsetSum (Finset.range (Nat.floor lam + 1)) fun m ↦
    (generalizedBargmannSubmodule n (m : ℂ)).starProjection f
  have hae_proj : ∀ᵐ z ∂complexGaussianMeasure n,
      ∀ m ∈ Finset.range (Nat.floor lam + 1),
        (((generalizedBargmannSubmodule n (m : ℂ)).starProjection f :
          Lp ℂ 2 (complexGaussianMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ) z =
        ∫ w, generalizedBargmannKernel n m z w *
          (f : EuclideanSpace ℂ (Fin n) → ℂ) w ∂complexGaussianMeasure n :=
    (Finset.eventually_all _).mpr fun m _ ↦ starProjection_generalizedBargmannSubmodule_ae m f
  filter_upwards [hae_sum, hae_proj] with z hzs hzp
  rw [hzs, Finset.sum_congr rfl fun m hm ↦ hzp m hm,
    ← integral_finset_sum' (Finset.range (Nat.floor lam + 1))
      fun m _ ↦ integrable_generalizedBargmannKernel_mul m z f,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  have hlag := congrArg (fun p : ℝ[X] ↦ ((p.eval (‖z - w‖ ^ 2) : ℝ) : ℂ))
    (Polynomial.sum_genLaguerre_eq_genLaguerre_add_one ((n : ℝ) - 1) (Nat.floor lam))
  rw [Polynomial.eval_finsetSum, sub_add_cancel] at hlag
  simp only [generalizedBargmannKernel_apply, ← pi_zpow_neg_eq_pow_inv, mul_assoc,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [hlag]

/-- Unified Proposition 2.1 (`main.tex` eq. (2.6)) for all $\lambda \in \mathbb{R}$ and
$n \ge 1$. -/
theorem magneticSpectralFamily_coeFn_ae {n : ℕ} [NeZero n] (lam : ℝ)
    (f : Lp ℂ 2 (complexGaussianMeasure n)) :
    ((magneticSpectralFamily n lam f : Lp ℂ 2 (complexGaussianMeasure n)) :
        EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n]
      fun z ↦ ∫ w, magneticSpectralStepKernel n lam z w *
        (f : EuclideanSpace ℂ (Fin n) → ℂ) w ∂complexGaussianMeasure n := by
  by_cases hlam : 0 ≤ lam
  · filter_upwards [magneticSpectralFamily_coeFn_ae_of_nonneg hlam f] with z hz
    rw [hz, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [magneticSpectralStepKernel_of_nonneg hlam]
    ring
  · have hlt : lam < 0 := lt_of_not_ge hlam
    rw [magneticSpectralFamily_of_lt_zero hlt, zero_apply]
    filter_upwards [Lp.coeFn_zero ℂ 2 (complexGaussianMeasure n)] with z hz
    rw [hz]
    simp [hlt]

end SpectralFamily

/-! ### 2. Proposition 2.2: Distributional Spectral Function -/

section SpectralFunction

/-- The spectral step kernel $\lambda \mapsto E_\lambda(z, w)$ is locally integrable on
$\mathbb{R}$. -/
theorem locallyIntegrableOn_magneticSpectralStepKernel (n : ℕ)
    (z w : EuclideanSpace ℂ (Fin n)) :
    LocallyIntegrableOn (fun lam : ℝ ↦ magneticSpectralStepKernel n lam z w)
      (⊤ : Opens ℝ) volume := by
  rw [Opens.coe_top, locallyIntegrableOn_univ, locallyIntegrable_iff]
  intro K hK
  let c : ℕ → ℂ := fun k ↦ (Real.pi : ℂ) ^ (-(n : ℤ)) * Complex.exp (askourInner z w) *
    (((Polynomial.genLaguerre ℝ (n : ℝ) k).eval (‖z - w‖ ^ 2) : ℝ) : ℂ)
  have hmeas : Measurable fun lam : ℝ ↦ magneticSpectralStepKernel n lam z w :=
    Measurable.ite measurableSet_Ici ((measurable_of_countable c).comp Nat.measurable_floor)
      measurable_const
  obtain ⟨b, hb⟩ := hK.bddAbove
  refine (integrableOn_const (hs := hK.measure_lt_top.ne)
    (C := ∑ k ∈ Finset.range (Nat.floor (max b 0) + 1), ‖c k‖)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with lam hlam
  rw [magneticSpectralStepKernel_apply]
  split_ifs with h0
  · exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (c k)) (Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr (Nat.floor_mono ((hb hlam).trans (le_max_left b 0)))))
  · rw [norm_zero]
    exact Finset.sum_nonneg fun k _ ↦ norm_nonneg (c k)

/-- The spectral step kernel as a Schwartz distribution on $\mathbb{R}$. -/
noncomputable def magneticSpectralStepDist (n : ℕ) (z w : EuclideanSpace ℂ (Fin n)) :
    𝓓'((⊤ : Opens ℝ), ℂ) :=
  Distribution.ofFun (⊤ : Opens ℝ) (fun lam : ℝ ↦ magneticSpectralStepKernel n lam z w) volume ⊤

theorem magneticSpectralStepDist_def (n : ℕ) (z w : EuclideanSpace ℂ (Fin n)) :
    magneticSpectralStepDist n z w =
      Distribution.ofFun (⊤ : Opens ℝ)
        (fun lam : ℝ ↦ magneticSpectralStepKernel n lam z w) volume ⊤ := by rfl

/-- The distributional spectral function $e(\lambda, z, w) = \partial_\lambda E_\lambda(z, w)$
in $\mathcal{D}'(\mathbb{R}, \mathbb{C})$. -/
noncomputable def magneticSpectralFunctionDist (n : ℕ) (z w : EuclideanSpace ℂ (Fin n)) :
    𝓓'((⊤ : Opens ℝ), ℂ) :=
  ∂_{(1 : ℝ)} (magneticSpectralStepDist n z w)

theorem magneticSpectralFunctionDist_def (n : ℕ) (z w : EuclideanSpace ℂ (Fin n)) :
    magneticSpectralFunctionDist n z w = ∂_{(1 : ℝ)} (magneticSpectralStepDist n z w) := by rfl

private lemma telescoping_step_sum (ψ : ℝ → ℝ) (c : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((ψ ((k : ℝ) + 1) - ψ (k : ℝ) : ℝ) : ℂ) * c k =
      (if N = 0 then (0 : ℂ) else ((ψ (N : ℝ) : ℝ) : ℂ) * c (N - 1)) -
        ∑ k ∈ Finset.range N,
          ((ψ (k : ℝ) : ℝ) : ℂ) * (c k - if k = 0 then 0 else c (k - 1)) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rcases m with _ | r
    · simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_ne_zero, ↓reduceIte,
        Finset.range_zero, Finset.sum_empty, sub_zero, Complex.ofReal_sub]; ring
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Complex.ofReal_sub]; ring

/-- Askour's Vladimirov jump expansion (`main.tex` eq. (2.7)): for every test function
$\psi \in \mathcal{D}(\mathbb{R}, \mathbb{R})$,
$\langle \partial_\lambda E_\lambda(z, w), \psi \rangle = \pi^{-n} e^{\langle z, w \rangle}
\sum_{k=0}^\infty (L_k^{(n)}(\|z - w\|^2) - L_{k-1}^{(n)}(\|z - w\|^2)) \delta_k(\psi)$. -/
theorem magneticSpectralFunctionDist_apply_jump (n : ℕ) (z w : EuclideanSpace ℂ (Fin n))
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    magneticSpectralFunctionDist n z w ψ =
      ∑' k : ℕ, (Real.pi : ℂ) ^ (-(n : ℤ)) * Complex.exp (askourInner z w) *
        ((((Polynomial.genLaguerre ℝ (n : ℝ) k).eval (‖z - w‖ ^ 2) -
          if k = 0 then 0 else
            (Polynomial.genLaguerre ℝ (n : ℝ) (k - 1)).eval (‖z - w‖ ^ 2)) : ℝ) : ℂ) *
        ((Distribution.delta (k : ℝ) ψ : ℝ) : ℂ) := by
  let c : ℕ → ℂ := fun k ↦ (Real.pi : ℂ) ^ (-(n : ℤ)) * Complex.exp (askourInner z w) *
    (((Polynomial.genLaguerre ℝ (n : ℝ) k).eval (‖z - w‖ ^ 2) : ℝ) : ℂ)
  rw [magneticSpectralFunctionDist_def, Distribution.lineDerivOp_apply_apply,
    magneticSpectralStepDist_def,
    Distribution.ofFun_apply (locallyIntegrableOn_magneticSpectralStepKernel n z w)]
  have hneg : ∀ lam : ℝ, ((- ∂_{(1 : ℝ)} ψ : 𝓓((⊤ : Opens ℝ), ℝ)) lam) •
      magneticSpectralStepKernel n lam z w =
      -(((deriv (ψ : ℝ → ℝ) lam : ℝ) : ℂ) * magneticSpectralStepKernel n lam z w) := fun lam ↦ by
    change (-((∂_{(1 : ℝ)} ψ : 𝓓((⊤ : Opens ℝ), ℝ)) lam)) •
        magneticSpectralStepKernel n lam z w = _
    rw [TestFunction.lineDerivOp_one_apply_eq_deriv, Complex.real_smul, Complex.ofReal_neg,
      neg_mul]
  simp_rw [hneg, integral_neg]
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isCompact.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max R 0)
  have hψ_vanish : ∀ x : ℝ, (N : ℝ) ≤ x → ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      not_lt.mpr hx (lt_of_le_of_lt ((hR hmem).trans (le_max_left R 0)) hN)
  have hderiv_vanish : ∀ x : ℝ, (N : ℝ) ≤ x → deriv (ψ : ℝ → ℝ) x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport ψ := fun hmem ↦
      not_lt.mpr hx (lt_of_le_of_lt ((hR hmem).trans (le_max_left R 0)) hN)
    simpa using (notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq
  have hsupp_ico :
      (∫ lam : ℝ, ((deriv (ψ : ℝ → ℝ) lam : ℝ) : ℂ) *
          magneticSpectralStepKernel n lam z w) =
        ∫ lam in Set.Ico (0 : ℝ) (N : ℝ),
          ((deriv (ψ : ℝ → ℝ) lam : ℝ) : ℂ) * magneticSpectralStepKernel n lam z w := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun lam hlam ↦ ?_
    rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hlam
    rcases hlam with hlt | hge
    · rw [magneticSpectralStepKernel_of_lt_zero hlt, mul_zero]
    · rw [hderiv_vanish lam hge, Complex.ofReal_zero, zero_mul]
  have hderiv_cont : Continuous (deriv (ψ : ℝ → ℝ)) :=
    ψ.contDiff.continuous_deriv (by simp)
  have hint_deriv : ∀ a b : ℝ,
      IntervalIntegrable (fun lam ↦ ((deriv (ψ : ℝ → ℝ) lam : ℝ) : ℂ)) volume a b :=
    fun a b ↦ (Complex.continuous_ofReal.comp hderiv_cont).intervalIntegrable a b
  have hk_congr : ∀ k : ℕ, Set.EqOn
      (fun lam ↦ ((deriv (ψ : ℝ → ℝ) lam : ℝ) : ℂ) * magneticSpectralStepKernel n lam z w)
      (fun lam ↦ ((deriv (ψ : ℝ → ℝ) lam : ℝ) : ℂ) * c k)
      (Set.Ico (k : ℝ) ((k : ℝ) + 1)) := fun k lam hl ↦ by
    have h0 : 0 ≤ lam := (Nat.cast_nonneg k).trans hl.1
    dsimp only
    rw [magneticSpectralStepKernel_of_nonneg h0, (Nat.floor_eq_iff h0).mpr ⟨hl.1, hl.2⟩]
  have hk_step : ∀ k : ℕ,
      (∫ lam in Set.Ico (k : ℝ) ((k : ℝ) + 1),
          ((deriv (ψ : ℝ → ℝ) lam : ℝ) : ℂ) * magneticSpectralStepKernel n lam z w) =
        ((ψ ((k : ℝ) + 1) - ψ (k : ℝ) : ℝ) : ℂ) * c k := fun k ↦ by
    rw [setIntegral_congr_fun measurableSet_Ico (hk_congr k), integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_mul_const]
    have hcomp : (∫ x in (k : ℝ)..((k : ℝ) + 1), ((deriv (ψ : ℝ → ℝ) x : ℝ) : ℂ)) =
        ((∫ x in (k : ℝ)..((k : ℝ) + 1), deriv (ψ : ℝ → ℝ) x : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm (hderiv_cont.intervalIntegrable _ _)
    rw [hcomp]
    congr 2
    exact intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (ψ.contDiff.differentiable (by simp)).differentiableAt)
      (hderiv_cont.intervalIntegrable _ _)
  have hsum_ico :
      (∫ lam in Set.Ico (0 : ℝ) (N : ℝ),
          ((deriv (ψ : ℝ → ℝ) lam : ℝ) : ℂ) * magneticSpectralStepKernel n lam z w) =
        ∑ k ∈ Finset.range N,
          ∫ lam in Set.Ico (k : ℝ) ((k : ℝ) + 1),
            ((deriv (ψ : ℝ → ℝ) lam : ℝ) : ℂ) * magneticSpectralStepKernel n lam z w := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ))
      (f := fun lam ↦ ((deriv (ψ : ℝ → ℝ) lam : ℝ) : ℂ) * magneticSpectralStepKernel n lam z w)
      (n := N) fun k _ ↦ by
        have hi := (hint_deriv (k : ℝ) ((k : ℝ) + 1)).mul_const (c k)
        rw [intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith)] at hi
        rw [Nat.cast_add, Nat.cast_one,
          intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith)]
        exact hi.congr_fun (hk_congr k).symm measurableSet_Ico
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hsplit ⊢
    rw [← hsplit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Ico_eq_integral_Ioc]
  rw [hsupp_ico, hsum_ico]
  simp_rw [hk_step]
  rw [telescoping_step_sum, hψ_vanish (N : ℝ) le_rfl]
  simp only [Complex.ofReal_zero, zero_mul, ite_self, zero_sub, neg_neg]
  symm
  rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [Distribution.delta_apply, hψ_vanish (k : ℝ) (by exact_mod_cast hk),
      Complex.ofReal_zero, mul_zero]]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Distribution.delta_apply, mul_comm ((ψ (k : ℝ) : ℂ))]
  congr 1
  dsimp only [c]
  split_ifs with hk
  · simp [hk]
  · simp [Complex.ofReal_sub]; ring

/-- Proposition 2.2 (`main.tex` eq. (2.9)): explicit Laguerre-Dirac series representation of the
spectral function distribution $e(\lambda, z, w) = \partial_\lambda E_\lambda(z, w)$ on
$\mathcal{D}(\mathbb{R}, \mathbb{R})$. -/
theorem magneticSpectralFunctionDist_apply_eq_tsum_genLaguerre (n : ℕ)
    (z w : EuclideanSpace ℂ (Fin n)) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    magneticSpectralFunctionDist n z w ψ =
      ∑' m : ℕ, (Real.pi : ℂ) ^ (-(n : ℤ)) * Complex.exp (askourInner z w) *
        (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) *
        ((Distribution.delta (m : ℝ) ψ : ℝ) : ℂ) := by
  rw [magneticSpectralFunctionDist_apply_jump]
  refine tsum_congr fun m ↦ ?_
  congr 2
  rcases m with _ | k
  · simp
  · have hlag := congrArg (fun p : ℝ[X] ↦ p.eval (‖z - w‖ ^ 2))
      (Polynomial.genLaguerre_succ_eq_sub ℝ ((n : ℝ) - 1) k)
    rw [sub_add_cancel, Polynomial.eval_sub] at hlag
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [← hlag]

/-- Proposition 2.2 (`main.tex` eq. (2.9)) in terms of `generalizedBargmannKernel`:
$\langle e(\lambda, z, w), \psi \rangle = \sum_{m=0}^\infty K_m(z, w) \psi(m)$. -/
theorem magneticSpectralFunctionDist_apply (n : ℕ) (z w : EuclideanSpace ℂ (Fin n))
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    magneticSpectralFunctionDist n z w ψ =
      ∑' m : ℕ, generalizedBargmannKernel n m z w *
        ((Distribution.delta (m : ℝ) ψ : ℝ) : ℂ) := by
  rw [magneticSpectralFunctionDist_apply_eq_tsum_genLaguerre]
  refine tsum_congr fun m ↦ ?_
  rw [generalizedBargmannKernel_apply, pi_zpow_neg_eq_pow_inv]

end SpectralFunction

/-! ### 3. Remark 2.1: Borel Functional Calculus and Schwartz Kernel -/

section BorelCalculusAndSchwartzKernel

/-- The unbounded Borel functional calculus $g(\widetilde{\Delta})$ of `magneticLaplacian n`. -/
noncomputable def magneticBorelCalculus (n : ℕ) (g : ℝ → ℂ) (hg : Measurable g) :
    Lp ℂ 2 (complexGaussianMeasure n) →ₗ.[ℂ] Lp ℂ 2 (complexGaussianMeasure n) :=
  ((magneticLaplacian n).realSpectralPVM (isSelfAdjoint_magneticLaplacian n)).borelCalculus g hg

theorem magneticBorelCalculus_def (n : ℕ) (g : ℝ → ℂ) (hg : Measurable g) :
    magneticBorelCalculus n g hg =
      ((magneticLaplacian n).realSpectralPVM (isSelfAdjoint_magneticLaplacian n)).borelCalculus
        g hg := by rfl

/-- The spectral projection-valued measure of `magneticLaplacian n` vanishes on
$\mathbb{R} \setminus \mathbb{N}$. -/
theorem realSpectralPVM_magneticLaplacian_proj_compl_range_nat (n : ℕ) :
    ((magneticLaplacian n).realSpectralPVM (isSelfAdjoint_magneticLaplacian n)).proj
      (Set.range (Nat.cast : ℕ → ℝ))ᶜ
      (Set.countable_range (Nat.cast : ℕ → ℝ)).measurableSet.compl = 0 := by
  ext1 f
  apply (complexHermiteHilbertBasis n).repr.injective
  ext p
  rw [zero_apply, map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
    realSpectralPVM_magneticLaplacian, TauCeti.ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj]
  split_ifs with h
  · exfalso; exact h ⟨∑ j : Fin n, p.2 j, rfl⟩
  · rfl

private lemma lintegral_eigenbasis_diag_sq_norm (n : ℕ) {g : ℝ → ℂ} (hg : Measurable g)
    (f : Lp ℂ 2 (complexGaussianMeasure n)) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂(((magneticLaplacian n).realSpectralPVM
        (isSelfAdjoint_magneticLaplacian n)).diag f) =
      ∑' p : (Fin n → ℕ) × (Fin n → ℕ),
        ENNReal.ofReal (‖g ((∑ j : Fin n, p.2 j : ℕ) : ℝ)‖ ^ 2 *
          ‖⟪complexHermiteHilbertBasis n p, f⟫_ℂ‖ ^ 2) := by
  rw [realSpectralPVM_magneticLaplacian, TauCeti.ProjValMeasure.eigenbasisPVM_diag,
    lintegral_sum_measure]
  refine tsum_congr fun p ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (hg.eNorm.pow_const 2), smul_eq_mul,
    ENNReal.ofReal_mul (sq_nonneg _), mul_comm,
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ofReal_norm]

/-- Hermite-basis domain characterization for `magneticBorelCalculus n g hg`. -/
theorem mem_magneticBorelCalculus_domain_iff (n : ℕ) {g : ℝ → ℂ} (hg : Measurable g)
    (f : Lp ℂ 2 (complexGaussianMeasure n)) :
    f ∈ (magneticBorelCalculus n g hg).domain ↔
      Summable fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
        ‖g ((∑ j : Fin n, p.2 j : ℕ) : ℝ)‖ ^ 2 *
          ‖⟪complexHermiteHilbertBasis n p, f⟫_ℂ‖ ^ 2 := by
  change f ∈ (((magneticLaplacian n).realSpectralPVM
      (isSelfAdjoint_magneticLaplacian n)).borelCalculus g hg).domain ↔ _
  rw [TauCeti.ProjValMeasure.mem_borelCalculus_domain_iff_lintegral_lt_top,
    lintegral_eigenbasis_diag_sq_norm n hg f]
  exact ⟨fun hlt ↦ (ENNReal.summable_toReal hlt.ne).congr fun _ ↦
      ENNReal.toReal_ofReal (by positivity),
    fun hsum ↦ by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
      exact ENNReal.ofReal_lt_top⟩

/-- Hermite-basis matrix element of `magneticBorelCalculus n g hg`:
$\langle h_{\alpha,\beta}, g(\widetilde{\Delta}) \varphi \rangle =
g(|\beta|) \langle h_{\alpha,\beta}, \varphi \rangle$. -/
theorem inner_complexHermiteHilbertBasis_magneticBorelCalculus {n : ℕ} {g : ℝ → ℂ}
    (hg : Measurable g) (φ : (magneticBorelCalculus n g hg).domain)
    (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    ⟪complexHermiteHilbertBasis n p, magneticBorelCalculus n g hg φ⟫_ℂ =
      g ((∑ j : Fin n, p.2 j : ℕ) : ℝ) * ⟪complexHermiteHilbertBasis n p, (φ : Lp _ 2 _)⟫_ℂ := by
  let P := (magneticLaplacian n).realSpectralPVM (isSelfAdjoint_magneticLaplacian n)
  let lam : ℝ := ((∑ j : Fin n, p.2 j : ℕ) : ℝ)
  let μ := P.polarizedComplexMeasure (complexHermiteHilbertBasis n p)
    (φ : Lp ℂ 2 (complexGaussianMeasure n))
  have hvar : μ.variation {lam}ᶜ = 0 := by
    rw [VectorMeasure.variation_apply_eq_zero (measurableSet_singleton lam).compl]
    intro t hts ht
    rw [TauCeti.ProjValMeasure.polarizedComplexMeasure_apply]
    change ⟪complexHermiteHilbertBasis n p,
      ((magneticLaplacian n).realSpectralPVM (isSelfAdjoint_magneticLaplacian n)).proj
        t ht (φ : Lp ℂ 2 (complexGaussianMeasure n))⟫_ℂ = 0
    rw [realSpectralPVM_magneticLaplacian,
      TauCeti.ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj]
    split_ifs with hl
    · exfalso; exact hts hl (Set.mem_singleton lam)
    · rfl
  have hae : ∀ᵐ x ∂μ.variation, x ∉ ({lam} : Set ℝ) → g x = 0 :=
    ae_iff.mpr (measure_mono_null (t := ({lam} : Set ℝ)ᶜ)
      (fun x hx hmem ↦ hx fun hnot ↦ absurd hmem hnot) hvar)
  have hinner := P.inner_borelCalculus_eq_integral hg (complexHermiteHilbertBasis n p) φ
  change ⟪complexHermiteHilbertBasis n p, magneticBorelCalculus n g hg φ⟫_ℂ = _ at hinner
  rw [hinner,
    ← VectorMeasure.setIntegral_eq_integral_of_ae_compl_eq_zero (measurableSet_singleton lam) hae,
    VectorMeasure.integral_singleton]
  simp only [ContinuousLinearMap.mul_apply']
  dsimp only [μ]
  rw [P.polarizedComplexMeasure_apply _ _ {lam} (measurableSet_singleton lam)]
  have hproj : ⟪complexHermiteHilbertBasis n p,
      P.proj {lam} (measurableSet_singleton lam)
        (φ : Lp ℂ 2 (complexGaussianMeasure n))⟫_ℂ =
      ⟪complexHermiteHilbertBasis n p, (φ : Lp ℂ 2 (complexGaussianMeasure n))⟫_ℂ := by
    change ⟪complexHermiteHilbertBasis n p,
      ((magneticLaplacian n).realSpectralPVM (isSelfAdjoint_magneticLaplacian n)).proj
        {lam} (measurableSet_singleton lam) (φ : Lp ℂ 2 (complexGaussianMeasure n))⟫_ℂ = _
    rw [realSpectralPVM_magneticLaplacian,
      TauCeti.ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj]
    split_ifs with hl
    · rfl
    · exfalso; exact hl (Set.mem_singleton lam)
  rw [hproj, mul_comm]

/-- Every Hermite basis element lies in `(magneticBorelCalculus n g hg).domain`. -/
theorem complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain (n : ℕ) {g : ℝ → ℂ}
    (hg : Measurable g) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    complexHermiteHilbertBasis n p ∈ (magneticBorelCalculus n g hg).domain := by
  classical
  rw [mem_magneticBorelCalculus_domain_iff]
  refine summable_of_ne_finset_zero (s := {p}) fun q hq ↦ ?_
  rw [Finset.mem_singleton] at hq
  rw [(complexHermiteHilbertBasis n).orthonormal.2 hq, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- Eigenvalue action of `magneticBorelCalculus n g hg` on `complexHermiteHilbertBasis n p`. -/
theorem magneticBorelCalculus_complexHermiteHilbertBasis (n : ℕ) {g : ℝ → ℂ}
    (hg : Measurable g) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    magneticBorelCalculus n g hg ⟨complexHermiteHilbertBasis n p,
        complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain n hg p⟩ =
      g ((∑ j : Fin n, p.2 j : ℕ) : ℝ) • complexHermiteHilbertBasis n p := by
  classical
  apply (complexHermiteHilbertBasis n).repr.injective
  ext q
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    inner_complexHermiteHilbertBasis_magneticBorelCalculus, inner_smul_right]
  change g ((∑ j : Fin n, q.2 j : ℕ) : ℝ) *
      ⟪complexHermiteHilbertBasis n q, complexHermiteHilbertBasis n p⟫_ℂ =
    g ((∑ j : Fin n, p.2 j : ℕ) : ℝ) *
      ⟪complexHermiteHilbertBasis n q, complexHermiteHilbertBasis n p⟫_ℂ
  by_cases hqp : q = p
  · subst hqp; rfl
  · rw [(complexHermiteHilbertBasis n).orthonormal.2 hqp, mul_zero, mul_zero]

/-- When `g` is bounded on `ℕ`, `(magneticBorelCalculus n g hg).domain = ⊤`. -/
theorem magneticBorelCalculus_domain_eq_top_of_bdd (n : ℕ) {g : ℝ → ℂ} (hg : Measurable g)
    (hbdd : ∃ M : ℝ, ∀ k : ℕ, ‖g (k : ℝ)‖ ≤ M) :
    (magneticBorelCalculus n g hg).domain = ⊤ := by
  obtain ⟨M, hM⟩ := hbdd
  refine eq_top_iff.mpr fun f _ ↦ ?_
  rw [mem_magneticBorelCalculus_domain_iff]
  have hf_sum := (complexHermiteHilbertBasis n).summable_norm_sq_inner f
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
    (hf_sum.mul_left (max M 0 ^ 2))
  have hle : ‖g ((∑ j : Fin n, p.2 j : ℕ) : ℝ)‖ ≤ max M 0 :=
    (hM _).trans (le_max_left _ _)
  gcongr

/-- Bounded-operator characterization of `magneticBorelCalculus n g hg` via action on the complex
Hermite basis. -/
theorem magneticBorelCalculus_eq_toPMap_of_eigenbasis (n : ℕ) {g : ℝ → ℂ} (hg : Measurable g)
    (hbdd : ∃ M : ℝ, ∀ k : ℕ, ‖g (k : ℝ)‖ ≤ M)
    (T : Lp ℂ 2 (complexGaussianMeasure n) →L[ℂ] Lp ℂ 2 (complexGaussianMeasure n))
    (hT : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      T (complexHermiteHilbertBasis n p) =
        g ((∑ j : Fin n, p.2 j : ℕ) : ℝ) • complexHermiteHilbertBasis n p) :
    magneticBorelCalculus n g hg =
      (T : Lp ℂ 2 (complexGaussianMeasure n) →ₗ[ℂ]
        Lp ℂ 2 (complexGaussianMeasure n)).toPMap ⊤ := by
  have hdom := magneticBorelCalculus_domain_eq_top_of_bdd n hg hbdd
  refine LinearPMap.ext hdom fun f hf _ ↦ ?_
  apply (complexHermiteHilbertBasis n).repr.injective
  ext p
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    inner_complexHermiteHilbertBasis_magneticBorelCalculus]
  let L : Lp ℂ 2 (complexGaussianMeasure n) →L[ℂ] ℂ :=
    (innerSL ℂ (complexHermiteHilbertBasis n p)).comp T
  have hhas := ((complexHermiteHilbertBasis n).hasSum_repr f).map L.toLinearMap L.continuous
  have htsum : ⟪complexHermiteHilbertBasis n p, T f⟫_ℂ =
      ∑' q : (Fin n → ℕ) × (Fin n → ℕ),
        (complexHermiteHilbertBasis n).repr f q *
          ⟪complexHermiteHilbertBasis n p, T (complexHermiteHilbertBasis n q)⟫_ℂ := by
    have heq := hhas.tsum_eq.symm
    simp only [L, Function.comp_def, map_smul, smul_eq_mul] at heq
    exact heq
  change _ = ⟪complexHermiteHilbertBasis n p, T f⟫_ℂ
  rw [htsum, tsum_eq_single p]
  · rw [HilbertBasis.repr_apply_apply, hT p, inner_smul_right,
      (orthonormal_iff_ite.mp (complexHermiteHilbertBasis n).orthonormal p p),
      ite_eq_left rfl, mul_one, mul_comm]
  · intro q hq
    rw [hT q, inner_smul_right, (complexHermiteHilbertBasis n).orthonormal.2 hq.symm,
      mul_zero, mul_zero]

/-- Bounded-operator characterization of `magneticBorelCalculus n g hg` via agreement on
`smoothCompactDomain n`. -/
theorem magneticBorelCalculus_eq_toPMap_of_eqOn_smoothCompactDomain (n : ℕ) {g : ℝ → ℂ}
    (hg : Measurable g) (hbdd : ∃ M : ℝ, ∀ k : ℕ, ‖g (k : ℝ)‖ ≤ M)
    (T : Lp ℂ 2 (complexGaussianMeasure n) →L[ℂ] Lp ℂ 2 (complexGaussianMeasure n))
    (hT : ∀ φ : smoothCompactDomain n,
      T (φ : Lp ℂ 2 (complexGaussianMeasure n)) =
        magneticBorelCalculus n g hg
          ⟨(φ : Lp ℂ 2 (complexGaussianMeasure n)), by
            rw [magneticBorelCalculus_domain_eq_top_of_bdd n hg hbdd]; trivial⟩) :
    magneticBorelCalculus n g hg =
      (T : Lp ℂ 2 (complexGaussianMeasure n) →ₗ[ℂ]
        Lp ℂ 2 (complexGaussianMeasure n)).toPMap ⊤ := by
  have hdom := magneticBorelCalculus_domain_eq_top_of_bdd n hg hbdd
  let M := Classical.choose hbdd
  have hM := Classical.choose_spec hbdd
  let invDom : Lp ℂ 2 (complexGaussianMeasure n) →ₗ[ℂ]
      (magneticBorelCalculus n g hg).domain :=
    { toFun := fun f ↦ ⟨f, by rw [hdom]; trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let S : Lp ℂ 2 (complexGaussianMeasure n) →L[ℂ] Lp ℂ 2 (complexGaussianMeasure n) :=
    ((magneticBorelCalculus n g hg).toFun.comp invDom).mkContinuous (max M 0) fun f ↦ by
      have hf_dom : f ∈ (magneticBorelCalculus n g hg).domain := by rw [hdom]; trivial
      have hnsq := ((magneticLaplacian n).realSpectralPVM
        (isSelfAdjoint_magneticLaplacian n)).norm_sq_borelCalculus_apply hg ⟨f, hf_dom⟩
      have hsum_f := (complexHermiteHilbertBasis n).summable_norm_sq_inner f
      have hsum_gp := (mem_magneticBorelCalculus_domain_iff n hg f).mp hf_dom
      have hint : Integrable (fun x ↦ ‖g x‖ ^ 2) (((magneticLaplacian n).realSpectralPVM
          (isSelfAdjoint_magneticLaplacian n)).diag f) := by
        rw [← TauCeti.ProjValMeasure.mem_borelCalculus_domain_iff]
        exact hf_dom
      have hlt : ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂(((magneticLaplacian n).realSpectralPVM
            (isSelfAdjoint_magneticLaplacian n)).diag f) =
          ∑' p : (Fin n → ℕ) × (Fin n → ℕ),
            ENNReal.ofReal (‖g ((∑ j : Fin n, p.2 j : ℕ) : ℝ)‖ ^ 2 *
              ‖⟪complexHermiteHilbertBasis n p, f⟫_ℂ‖ ^ 2) :=
        (lintegral_congr fun a ↦ by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]).trans
          (lintegral_eigenbasis_diag_sq_norm n hg f)
      have hlint : ∫ x, ‖g x‖ ^ 2 ∂(((magneticLaplacian n).realSpectralPVM
            (isSelfAdjoint_magneticLaplacian n)).diag f) =
          ∑' p : (Fin n → ℕ) × (Fin n → ℕ),
            ‖g ((∑ j : Fin n, p.2 j : ℕ) : ℝ)‖ ^ 2 *
              ‖⟪complexHermiteHilbertBasis n p, f⟫_ℂ‖ ^ 2 := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hint.aestronglyMeasurable, hlt,
          ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_gp,
          ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]
      change ‖magneticBorelCalculus n g hg ⟨f, hf_dom⟩‖ ≤ max M 0 * ‖f‖
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_right _ _) (norm_nonneg _)), mul_pow]
      change ‖((magneticLaplacian n).realSpectralPVM
        (isSelfAdjoint_magneticLaplacian n)).borelCalculus g hg ⟨f, hf_dom⟩‖ ^ 2 ≤ _
      rw [hnsq, hlint, ((complexHermiteHilbertBasis n).tsum_norm_sq_inner f).symm,
        ← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun p ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ((hM _).trans (le_max_left _ _)) 2) (sq_nonneg _))
        hsum_gp (hsum_f.mul_left _)
  have hST : T = S := DFunLike.coe_injective <| Continuous.ext_on
    (isEssentiallySelfAdjoint_magneticLaplacianCore n).1 T.continuous S.continuous fun φ hφ ↦
      hT ⟨φ, magneticLaplacianCore_domain n ▸ hφ⟩
  refine LinearPMap.ext hdom fun f hf _ ↦ ?_
  change magneticBorelCalculus n g hg ⟨f, hf⟩ = T f
  rw [hST]; rfl

/-- The formal Schwartz kernel (`main.tex` eq. (2.11)) of `g(Δ̃)`:
$\Psi_g(z, w) = \pi^{-n} e^{\langle z, w \rangle} \sum_{m=0}^\infty L_m^{(n-1)}(\|z - w\|^2)
g(m)$. -/
noncomputable def magneticSchwartzKernel (n : ℕ) (g : ℝ → ℂ)
    (z w : EuclideanSpace ℂ (Fin n)) : ℂ :=
  (Real.pi : ℂ) ^ (-(n : ℤ)) * Complex.exp (askourInner z w) *
    ∑' m : ℕ, (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) *
      g (m : ℝ)

theorem magneticSchwartzKernel_def (n : ℕ) (g : ℝ → ℂ) :
    magneticSchwartzKernel n g = fun z w ↦
      (Real.pi : ℂ) ^ (-(n : ℤ)) * Complex.exp (askourInner z w) *
        ∑' m : ℕ, (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) *
          g (m : ℝ) := by rfl

theorem magneticSchwartzKernel_apply (n : ℕ) (g : ℝ → ℂ)
    (z w : EuclideanSpace ℂ (Fin n)) :
    magneticSchwartzKernel n g z w =
      (Real.pi : ℂ) ^ (-(n : ℤ)) * Complex.exp (askourInner z w) *
        ∑' m : ℕ, (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) *
          g (m : ℝ) := by rfl

/-- Absolute summability of the Laguerre series defining `magneticSchwartzKernel n g z w` when
`∑ ‖g(m)‖ * choose (m + (n - 1)) m < ∞`. -/
theorem summable_genLaguerre_mul_of_summable {n : ℕ} [NeZero n] {g : ℝ → ℂ}
    (hg_sum : Summable fun m : ℕ ↦ ‖g (m : ℝ)‖ * ((m + (n - 1)).choose m : ℝ))
    (z w : EuclideanSpace ℂ (Fin n)) :
    Summable fun m : ℕ ↦
      (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) * g (m : ℝ) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (hg_sum.mul_left (Real.exp (‖z - w‖ ^ 2 / 2)))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_one, ← Nat.cast_sub NeZero.one_le]
  have hbd := Polynomial.abs_eval_genLaguerre_nat_le_choose_mul_exp (n - 1) m (sq_nonneg ‖z - w‖)
  calc |(Polynomial.genLaguerre ℝ ((n - 1 : ℕ) : ℝ) m).eval (‖z - w‖ ^ 2)| * ‖g (m : ℝ)‖
      ≤ ((m + (n - 1)).choose m : ℝ) * Real.exp (‖z - w‖ ^ 2 / 2) * ‖g (m : ℝ)‖ :=
        mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
    _ = Real.exp (‖z - w‖ ^ 2 / 2) * (‖g (m : ℝ)‖ * ((m + (n - 1)).choose m : ℝ)) := by ring

/-- Expansion of `magneticSchwartzKernel n g z w` as `∑' m, g (m : ℝ) * K_m(z, w)`. -/
theorem magneticSchwartzKernel_eq_tsum_generalizedBargmannKernel {n : ℕ} [NeZero n]
    {g : ℝ → ℂ} (hg_sum : Summable fun m : ℕ ↦ ‖g (m : ℝ)‖ * ((m + (n - 1)).choose m : ℝ))
    (z w : EuclideanSpace ℂ (Fin n)) :
    magneticSchwartzKernel n g z w =
      ∑' m : ℕ, g (m : ℝ) * generalizedBargmannKernel n m z w := by
  rw [magneticSchwartzKernel_apply,
    ← (summable_genLaguerre_mul_of_summable hg_sum z w).tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [generalizedBargmannKernel_apply, pi_zpow_neg_eq_pow_inv]; ring

private lemma starProjection_magneticBorelCalculus {n : ℕ} {g : ℝ → ℂ} (hg : Measurable g)
    (φ : (magneticBorelCalculus n g hg).domain) (m : ℕ) :
    (generalizedBargmannSubmodule n (m : ℂ)).starProjection (magneticBorelCalculus n g hg φ) =
      g (m : ℝ) • (generalizedBargmannSubmodule n (m : ℂ)).starProjection
        (φ : Lp ℂ 2 (complexGaussianMeasure n)) := by
  classical
  apply (complexHermiteHilbertBasis n).repr.injective
  ext p
  rw [HilbertBasis.repr_apply_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_apply_apply, ← realSpectralPVM_magneticLaplacian_proj_singleton,
    realSpectralPVM_magneticLaplacian,
    TauCeti.ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj,
    TauCeti.ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj,
    Set.mem_singleton_iff, Nat.cast_inj]
  by_cases hp : ∑ j : Fin n, p.2 j = m
  · rw [ite_eq_left hp, ite_eq_left hp,
      inner_complexHermiteHilbertBasis_magneticBorelCalculus, hp]
  · rw [ite_eq_right hp, ite_eq_right hp, mul_zero]

/-- Completeness of the Bargmann eigenspace projections:
$\sum_{m=0}^\infty P_m u = u$ unconditionally in $L^2(\mathbb{C}^n, d\gamma_n)$. -/
theorem hasSum_starProjection_generalizedBargmannSubmodule {n : ℕ}
    (u : Lp ℂ 2 (complexGaussianMeasure n)) :
    HasSum (fun m : ℕ ↦ (generalizedBargmannSubmodule n (m : ℂ)).starProjection u) u := by
  classical
  let e := complexHermiteHilbertBasis n
  change Tendsto (fun s : Finset ℕ ↦
      ∑ m ∈ s, (generalizedBargmannSubmodule n (m : ℂ)).starProjection u) atTop (𝓝 u)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhas : HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ ‖⟪e p, u⟫_ℂ‖ ^ 2) (‖u‖ ^ 2) :=
    e.hasSum_norm_sq_inner u
  have hhas_t : Tendsto (fun F : Finset ((Fin n → ℕ) × (Fin n → ℕ)) ↦
      ∑ p ∈ F, ‖⟪e p, u⟫_ℂ‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := hhas
  rw [Metric.tendsto_atTop] at hhas_t
  obtain ⟨F₀, hF₀⟩ := hhas_t (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨F₀.image (fun p ↦ ∑ j : Fin n, p.2 j), fun s hs ↦ ?_⟩
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
  let rem := (∑ m ∈ s, (generalizedBargmannSubmodule n (m : ℂ)).starProjection u) - u
  have hcoeff : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      ⟪e p, rem⟫_ℂ = if ∑ j : Fin n, p.2 j ∈ s then 0 else -⟪e p, u⟫_ℂ := fun p ↦ by
    change ⟪complexHermiteHilbertBasis n p,
      (∑ m ∈ s, (generalizedBargmannSubmodule n (m : ℂ)).starProjection u) - u⟫_ℂ = _
    rw [inner_sub_right, inner_sum]
    simp only [← realSpectralPVM_magneticLaplacian_proj_singleton,
      realSpectralPVM_magneticLaplacian,
      TauCeti.ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj, Set.mem_singleton_iff,
      Nat.cast_inj]
    rw [Finset.sum_ite_eq s (∑ j : Fin n, p.2 j) fun _ ↦ ⟪complexHermiteHilbertBasis n p, u⟫_ℂ]
    change (if ∑ j : Fin n, p.2 j ∈ s then ⟪e p, u⟫_ℂ else 0) - ⟪e p, u⟫_ℂ = _
    split_ifs <;> simp
  have hle_sum : ∀ G : Finset ((Fin n → ℕ) × (Fin n → ℕ)),
      ∑ p ∈ G, ‖⟪e p, rem⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 - ∑ p ∈ F₀, ‖⟪e p, u⟫_ℂ‖ ^ 2 := fun G ↦ by
    have h1 : ∑ p ∈ G, ‖⟪e p, rem⟫_ℂ‖ ^ 2 ≤ ∑ p ∈ (G \ F₀), ‖⟪e p, u⟫_ℂ‖ ^ 2 := by
      have hterm : ∀ p ∈ G, ‖⟪e p, rem⟫_ℂ‖ ^ 2 ≤
          if p ∈ G \ F₀ then ‖⟪e p, u⟫_ℂ‖ ^ 2 else 0 := fun p hp ↦ by
        rw [hcoeff p]
        by_cases hpF : p ∈ F₀
        · rw [ite_eq_left (hs (Finset.mem_image_of_mem _ hpF)), norm_zero, zero_pow two_ne_zero]
          split_ifs <;> positivity
        · rw [ite_eq_left (Finset.mem_sdiff.mpr ⟨hp, hpF⟩)]
          split_ifs <;> simp
      calc ∑ p ∈ G, ‖⟪e p, rem⟫_ℂ‖ ^ 2
          ≤ ∑ p ∈ G, if p ∈ G \ F₀ then ‖⟪e p, u⟫_ℂ‖ ^ 2 else 0 := Finset.sum_le_sum hterm
        _ = ∑ p ∈ G \ F₀, ‖⟪e p, u⟫_ℂ‖ ^ 2 := by
            rw [← Finset.sum_filter]
            exact Finset.sum_congr (by ext p; simp [Finset.mem_sdiff]) fun _ _ ↦ rfl
    have h2 : ∑ p ∈ G \ F₀, ‖⟪e p, u⟫_ℂ‖ ^ 2 + ∑ p ∈ F₀, ‖⟪e p, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, ← hhas.tsum_eq]
      exact hhas.summable.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    linarith
  have htsum_le : ∑' p : (Fin n → ℕ) × (Fin n → ℕ), ‖⟪e p, rem⟫_ℂ‖ ^ 2 ≤
      ‖u‖ ^ 2 - ∑ p ∈ F₀, ‖⟪e p, u⟫_ℂ‖ ^ 2 :=
    (e.hasSum_norm_sq_inner rem).summable.tsum_le_of_sum_le hle_sum
  have hF₀_lt : ‖u‖ ^ 2 - ∑ p ∈ F₀, ‖⟪e p, u⟫_ℂ‖ ^ 2 < ε ^ 2 := by
    have h := hF₀ F₀ Finset.Subset.rfl
    rw [Real.dist_eq, abs_sub_lt_iff] at h
    exact h.2
  rw [(e.hasSum_norm_sq_inner rem).tsum_eq.symm]
  exact htsum_le.trans_lt hF₀_lt

/-- Unconditional eigenspace series expansion of $g(\widetilde{\Delta}) \varphi$ in $L^2$:
$g(\widetilde{\Delta}) \varphi = \sum_{m=0}^\infty g(m) P_m \varphi$. -/
theorem hasSum_starProjection_magneticBorelCalculus {n : ℕ} {g : ℝ → ℂ} (hg : Measurable g)
    (φ : (magneticBorelCalculus n g hg).domain) :
    HasSum (fun m : ℕ ↦ g (m : ℝ) •
        (generalizedBargmannSubmodule n (m : ℂ)).starProjection
          (φ : Lp ℂ 2 (complexGaussianMeasure n)))
      (magneticBorelCalculus n g hg φ) := by
  refine (hasSum_starProjection_generalizedBargmannSubmodule
    (magneticBorelCalculus n g hg φ)).congr_fun fun m ↦ ?_
  exact (starProjection_magneticBorelCalculus hg φ m).symm

private lemma bdd_of_summable_choose {n : ℕ} {g : ℝ → ℂ}
    (hg_sum : Summable fun m : ℕ ↦ ‖g (m : ℝ)‖ * ((m + (n - 1)).choose m : ℝ)) :
    ∃ M : ℝ, ∀ k : ℕ, ‖g (k : ℝ)‖ ≤ M := by
  have hnorm : Summable fun m : ℕ ↦ ‖g (m : ℝ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ le_mul_of_one_le_right
      (norm_nonneg _) (by exact_mod_cast Nat.choose_pos (Nat.le_add_right m (n - 1)))) hg_sum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hnorm.tendsto_atTop_zero 1 zero_lt_one
  refine ⟨max 1 (∑ k ∈ Finset.range N, ‖g (k : ℝ)‖), fun k ↦ ?_⟩
  by_cases hk : k < N
  · exact le_trans (Finset.single_le_sum (f := fun j : ℕ ↦ ‖g (j : ℝ)‖)
      (fun j _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)) (le_max_right (1 : ℝ) _)
  · have h := hN k (not_lt.mp hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    exact h.le.trans (le_max_left _ _)

/-- Every $L^2$ vector lies in `(magneticBorelCalculus n g hg).domain` whenever
`∑ ‖g(m)‖ * choose (m + (n - 1)) m < ∞`. -/
theorem mem_magneticBorelCalculus_domain_of_summable_choose {n : ℕ} {g : ℝ → ℂ}
    (hg : Measurable g)
    (hg_sum : Summable fun m : ℕ ↦ ‖g (m : ℝ)‖ * ((m + (n - 1)).choose m : ℝ))
    (f : Lp ℂ 2 (complexGaussianMeasure n)) :
    f ∈ (magneticBorelCalculus n g hg).domain := by
  rw [magneticBorelCalculus_domain_eq_top_of_bdd n hg (bdd_of_summable_choose hg_sum)]
  trivial

private lemma continuous_askourInner_right {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    Continuous fun w : EuclideanSpace ℂ (Fin n) ↦ askourInner z w := by
  simp_rw [askourInner_apply]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (continuous_const.mul
      (Complex.conjCLE.continuous.comp (EuclideanSpace.proj j).continuous)).add ih

private lemma continuous_generalizedBargmannKernel_right {n m : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) :
    Continuous fun w : EuclideanSpace ℂ (Fin n) ↦ generalizedBargmannKernel n m z w := by
  simp_rw [generalizedBargmannKernel_apply]
  have h1 : Continuous fun w ↦ Complex.exp (askourInner z w) :=
    Complex.continuous_exp.comp (continuous_askourInner_right z)
  have h2 : Continuous fun w ↦
      (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((Polynomial.continuous_eval₂ _ (RingHom.id ℝ)).comp
      ((continuous_const.sub continuous_id).norm.pow 2))
  exact (continuous_const.mul h1).mul h2

private lemma exists_bound_kernel_mul_of_hasCompactSupport {n : ℕ} [NeZero n]
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : Continuous φ) (hcpt : HasCompactSupport φ)
    (z : EuclideanSpace ℂ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (w : EuclideanSpace ℂ (Fin n)),
      ‖generalizedBargmannKernel n m z w * φ w‖ ≤
        C * ((m + (n - 1)).choose m : ℝ) := by
  let env : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦
    Real.pi ^ (-(n : ℤ)) * Real.exp (askourInner z w).re * Real.exp (‖z - w‖ ^ 2 / 2) * ‖φ w‖
  have henv_cont : Continuous env := by
    have h1 : Continuous fun w ↦ Real.exp (askourInner z w).re :=
      Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_askourInner_right z))
    have h2 : Continuous fun w ↦ Real.exp (‖z - w‖ ^ 2 / 2) :=
      Real.continuous_exp.comp (((continuous_const.sub continuous_id).norm.pow 2).div_const 2)
    exact ((continuous_const.mul h1).mul h2).mul hφ.norm
  obtain ⟨C, hC⟩ := henv_cont.bounded_above_of_compact_support hcpt.norm.mul_left
  refine ⟨max C 0, le_max_right C 0, fun m w ↦ ?_⟩
  have hbd := Polynomial.abs_eval_genLaguerre_nat_le_choose_mul_exp (n - 1) m (sq_nonneg ‖z - w‖)
  rw [norm_mul, generalizedBargmannKernel_apply_natSub, norm_mul, norm_mul, norm_inv, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, ← zpow_natCast, ← zpow_neg]
  calc Real.pi ^ (-(n : ℤ)) * Real.exp (askourInner z w).re *
        |(Polynomial.genLaguerre ℝ ((n - 1 : ℕ) : ℝ) m).eval (‖z - w‖ ^ 2)| * ‖φ w‖
      ≤ Real.pi ^ (-(n : ℤ)) * Real.exp (askourInner z w).re *
          (((m + (n - 1)).choose m : ℝ) * Real.exp (‖z - w‖ ^ 2 / 2)) * ‖φ w‖ := by gcongr
    _ = env w * ((m + (n - 1)).choose m : ℝ) := by dsimp [env]; ring
    _ ≤ max C 0 * ((m + (n - 1)).choose m : ℝ) := by
          gcongr
          exact (le_abs_self (env w)).trans ((Real.norm_eq_abs (env w) ▸ hC w).trans
            (le_max_left C 0))

/-- Remark 2.1 (`main.tex` eq. (2.10), eigenspace integral series form): for smooth compactly
supported $\varphi$ and rapidly decaying $g$,
$(g(\widetilde{\Delta})\varphi)(z) = \sum_{m=0}^\infty g(m) \int K_m(z, w) \varphi(w)
\, d\gamma_n(w)$ for a.e. $z$. -/
theorem coeFn_magneticBorelCalculus_toLp_eq_tsum_integral {n : ℕ} [NeZero n] {g : ℝ → ℂ}
    (hg : Measurable g)
    (hg_sum : Summable fun m : ℕ ↦ ‖g (m : ℝ)‖ * ((m + (n - 1)).choose m : ℝ))
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) (hcpt : HasCompactSupport φ) :
    let hmem := hφ.continuous.memLp_of_hasCompactSupport hcpt (p := 2)
      (μ := complexGaussianMeasure n)
    let hdom := mem_magneticBorelCalculus_domain_of_summable_choose hg hg_sum (hmem.toLp φ)
    ((magneticBorelCalculus n g hg ⟨hmem.toLp φ, hdom⟩ :
        Lp ℂ 2 (complexGaussianMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ)
      =ᵐ[complexGaussianMeasure n]
        fun z ↦ ∑' m : ℕ, g (m : ℝ) * ∫ w, generalizedBargmannKernel n m z w * φ w
          ∂complexGaussianMeasure n := by
  dsimp only
  let hmem := hφ.continuous.memLp_of_hasCompactSupport hcpt (p := 2)
    (μ := complexGaussianMeasure n)
  let hdom := mem_magneticBorelCalculus_domain_of_summable_choose hg hg_sum (hmem.toLp φ)
  have hhas := hasSum_starProjection_magneticBorelCalculus hg ⟨hmem.toLp φ, hdom⟩
  obtain ⟨ns, hns, hns_lim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hhas.tendsto_sum_nat).exists_seq_tendsto_ae
  have hae_sum : ∀ᵐ z ∂complexGaussianMeasure n, ∀ N : ℕ,
      ((∑ m ∈ Finset.range N, g (m : ℝ) •
        (generalizedBargmannSubmodule n (m : ℂ)).starProjection (hmem.toLp φ) :
          Lp ℂ 2 (complexGaussianMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ) z =
        ∑ m ∈ Finset.range N, g (m : ℝ) *
          (((generalizedBargmannSubmodule n (m : ℂ)).starProjection (hmem.toLp φ) :
            Lp ℂ 2 (complexGaussianMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ) z := by
    rw [ae_all_iff]; intro N
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) fun m ↦
        g (m : ℝ) • (generalizedBargmannSubmodule n (m : ℂ)).starProjection (hmem.toLp φ),
      ae_all_iff.mpr fun m : ℕ ↦ Lp.coeFn_smul (g (m : ℝ))
        ((generalizedBargmannSubmodule n (m : ℂ)).starProjection (hmem.toLp φ))] with z hz1 hz2
    rw [hz1]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hz2 m, Pi.smul_apply, smul_eq_mul]
  have hae_proj : ∀ᵐ z ∂complexGaussianMeasure n, ∀ m : ℕ,
      (((generalizedBargmannSubmodule n (m : ℂ)).starProjection (hmem.toLp φ) :
        Lp ℂ 2 (complexGaussianMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ) z =
        ∫ w, generalizedBargmannKernel n m z w * φ w ∂complexGaussianMeasure n := by
    rw [ae_all_iff]; intro m
    filter_upwards [starProjection_generalizedBargmannSubmodule_ae m (hmem.toLp φ)] with z hz
    rw [hz]; exact integral_congr_ae (hmem.coeFn_toLp.mono fun w hw ↦ by dsimp only; rw [hw])
  filter_upwards [hae_sum, hae_proj, hns_lim] with z hzsum hzproj hzlim
  obtain ⟨C, hC_nn, hC_le⟩ := exists_bound_kernel_mul_of_hasCompactSupport hφ.continuous hcpt z
  have hsumm_z : Summable fun m : ℕ ↦
      g (m : ℝ) * ∫ w, generalizedBargmannKernel n m z w * φ w ∂complexGaussianMeasure n := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (hg_sum.mul_left ((complexGaussianMeasure n).real Set.univ * C))
    have hint_norm : Integrable (fun w ↦ ‖generalizedBargmannKernel n m z w * φ w‖)
        (complexGaussianMeasure n) :=
      ((integrable_const (C * ((m + (n - 1)).choose m : ℝ))).mono'
        ((continuous_generalizedBargmannKernel_right z).mul
          hφ.continuous).norm.aestronglyMeasurable
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hC_le m w))
    have hnorm_int : ‖∫ w, generalizedBargmannKernel n m z w * φ w
        ∂complexGaussianMeasure n‖ ≤
        (complexGaussianMeasure n).real Set.univ * (C * ((m + (n - 1)).choose m : ℝ)) :=
      (norm_integral_le_integral_norm _).trans <|
        (integral_mono hint_norm (integrable_const _) (fun w ↦ hC_le m w)).trans_eq
          (by rw [integral_const, smul_eq_mul])
    rw [norm_mul]
    calc ‖g (m : ℝ)‖ * ‖∫ w, generalizedBargmannKernel n m z w * φ w
            ∂complexGaussianMeasure n‖
        ≤ ‖g (m : ℝ)‖ * ((complexGaussianMeasure n).real Set.univ *
            (C * ((m + (n - 1)).choose m : ℝ))) := by gcongr
      _ = (complexGaussianMeasure n).real Set.univ * C *
            (‖g (m : ℝ)‖ * ((m + (n - 1)).choose m : ℝ)) := by ring
  have hz_eq : ∀ r : ℕ,
      ((∑ m ∈ Finset.range (ns r), g (m : ℝ) •
        (generalizedBargmannSubmodule n (m : ℂ)).starProjection (hmem.toLp φ) :
          Lp ℂ 2 (complexGaussianMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ) z =
        ∑ m ∈ Finset.range (ns r),
          g (m : ℝ) * ∫ w, generalizedBargmannKernel n m z w * φ w ∂complexGaussianMeasure n :=
    fun r ↦ by rw [hzsum (ns r)]; exact Finset.sum_congr rfl fun m _ ↦ by rw [hzproj m]
  have hlim1 : Tendsto (fun r ↦ ∑ m ∈ Finset.range (ns r),
      g (m : ℝ) * ∫ w, generalizedBargmannKernel n m z w * φ w ∂complexGaussianMeasure n) atTop
      (𝓝 (((magneticBorelCalculus n g hg ⟨hmem.toLp φ, hdom⟩ :
        Lp ℂ 2 (complexGaussianMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ) z)) :=
    hzlim.congr fun r ↦ hz_eq r
  exact tendsto_nhds_unique hlim1 ((hsumm_z.hasSum.tendsto_sum_nat).comp hns.tendsto_atTop)

/-- Remark 2.1 (`main.tex` eq. (2.10), Schwartz kernel integral representation): for smooth
compactly supported $\varphi$ and rapidly decaying $g$,
$(g(\widetilde{\Delta})\varphi)(z) = \int_{\mathbb{C}^n} \Psi_g(z, w) \varphi(w)
\, d\gamma_n(w)$ for a.e. $z$. -/
theorem coeFn_magneticBorelCalculus_toLp_eq_integral_magneticSchwartzKernel {n : ℕ} [NeZero n]
    {g : ℝ → ℂ} (hg : Measurable g)
    (hg_sum : Summable fun m : ℕ ↦ ‖g (m : ℝ)‖ * ((m + (n - 1)).choose m : ℝ))
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) (hcpt : HasCompactSupport φ) :
    let hmem := hφ.continuous.memLp_of_hasCompactSupport hcpt (p := 2)
      (μ := complexGaussianMeasure n)
    let hdom := mem_magneticBorelCalculus_domain_of_summable_choose hg hg_sum (hmem.toLp φ)
    ((magneticBorelCalculus n g hg ⟨hmem.toLp φ, hdom⟩ :
        Lp ℂ 2 (complexGaussianMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ)
      =ᵐ[complexGaussianMeasure n]
        fun z ↦ ∫ w, magneticSchwartzKernel n g z w * φ w ∂complexGaussianMeasure n := by
  filter_upwards [coeFn_magneticBorelCalculus_toLp_eq_tsum_integral hg hg_sum hφ hcpt] with z hz
  rw [hz]
  obtain ⟨C, hC_nn, hC_le⟩ := exists_bound_kernel_mul_of_hasCompactSupport hφ.continuous hcpt z
  let F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun m w ↦
    g (m : ℝ) * (generalizedBargmannKernel n m z w * φ w)
  have hF_int : ∀ m : ℕ, Integrable (F m) (complexGaussianMeasure n) := fun m ↦
    (integrable_const (‖g (m : ℝ)‖ * (C * ((m + (n - 1)).choose m : ℝ)))).mono'
      ((continuous_const.mul ((continuous_generalizedBargmannKernel_right z).mul
        hφ.continuous)).aestronglyMeasurable)
      (Eventually.of_forall fun w ↦
        (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hC_le m w) (norm_nonneg _)))
  have hF_sum : Summable fun m : ℕ ↦ ∫ w, ‖F m w‖ ∂complexGaussianMeasure n := by
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (hg_sum.mul_left ((complexGaussianMeasure n).real Set.univ * C))
    calc ∫ w, ‖F m w‖ ∂complexGaussianMeasure n
        ≤ ∫ _ : EuclideanSpace ℂ (Fin n),
            ‖g (m : ℝ)‖ * (C * ((m + (n - 1)).choose m : ℝ)) ∂complexGaussianMeasure n :=
          integral_mono (hF_int m).norm (integrable_const _) fun w ↦
            (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hC_le m w) (norm_nonneg _))
      _ = (complexGaussianMeasure n).real Set.univ * C *
            (‖g (m : ℝ)‖ * ((m + (n - 1)).choose m : ℝ)) := by
          rw [integral_const, smul_eq_mul]; ring
  have hcomm : ∑' m : ℕ, g (m : ℝ) * ∫ w, generalizedBargmannKernel n m z w * φ w
      ∂complexGaussianMeasure n = ∑' m : ℕ, ∫ w, F m w ∂complexGaussianMeasure n :=
    tsum_congr fun m ↦ (integral_const_mul _ _).symm
  rw [hcomm, integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only [F]
  rw [magneticSchwartzKernel_eq_tsum_generalizedBargmannKernel hg_sum z w]
  have hsumm_w : Summable fun m : ℕ ↦ g (m : ℝ) * generalizedBargmannKernel n m z w := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (hg_sum.mul_left (Real.pi ^ (-(n : ℤ)) * Real.exp (askourInner z w).re *
        Real.exp (‖z - w‖ ^ 2 / 2)))
    rw [norm_mul, generalizedBargmannKernel_apply_natSub, norm_mul, norm_mul, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp, Complex.norm_real,
      Real.norm_eq_abs, ← zpow_natCast, ← zpow_neg]
    have hbd := Polynomial.abs_eval_genLaguerre_nat_le_choose_mul_exp (n - 1) m (sq_nonneg ‖z - w‖)
    calc ‖g (m : ℝ)‖ * (Real.pi ^ (-(n : ℤ)) * Real.exp (askourInner z w).re *
          |(Polynomial.genLaguerre ℝ ((n - 1 : ℕ) : ℝ) m).eval (‖z - w‖ ^ 2)|)
        ≤ ‖g (m : ℝ)‖ * (Real.pi ^ (-(n : ℤ)) * Real.exp (askourInner z w).re *
            (((m + (n - 1)).choose m : ℝ) * Real.exp (‖z - w‖ ^ 2 / 2))) := by gcongr
      _ = Real.pi ^ (-(n : ℤ)) * Real.exp (askourInner z w).re * Real.exp (‖z - w‖ ^ 2 / 2) *
            (‖g (m : ℝ)‖ * ((m + (n - 1)).choose m : ℝ)) := by ring
  exact (tsum_congr fun m : ℕ ↦
      (mul_assoc (g (m : ℝ)) (generalizedBargmannKernel n m z w) (φ w)).symm).trans
    (hsumm_w.tsum_mul_right (φ w))

end BorelCalculusAndSchwartzKernel

/-! ### 4. Remark 2.2: Unitary Gauge Equivalence with the Landau Schrödinger Operator -/

section LandauGauge

/-- The Gaussian gauge multiplication transform (`main.tex` eq. (2.13)):
$(Qf)(z) = e^{\|z\|^2 / 2} f(z)$. -/
noncomputable def gaussianGaugeTransform (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ((Real.exp (‖z‖ ^ 2 / 2) : ℝ) : ℂ) * f z

theorem gaussianGaugeTransform_def (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    gaussianGaugeTransform n f = fun z ↦ ((Real.exp (‖z‖ ^ 2 / 2) : ℝ) : ℂ) * f z := by rfl

@[simp, grind =]
theorem gaussianGaugeTransform_apply (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    gaussianGaugeTransform n f z = ((Real.exp (‖z‖ ^ 2 / 2) : ℝ) : ℂ) * f z := by rfl

/-- The inverse Gaussian gauge transform: $(Q^{-1} g)(z) = e^{-\|z\|^2 / 2} g(z)$. -/
noncomputable def gaussianGaugeInvTransform (n : ℕ) (g : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * g z

theorem gaussianGaugeInvTransform_def (n : ℕ) (g : EuclideanSpace ℂ (Fin n) → ℂ) :
    gaussianGaugeInvTransform n g =
      fun z ↦ ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * g z := by rfl

@[simp, grind =]
theorem gaussianGaugeInvTransform_apply (n : ℕ) (g : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    gaussianGaugeInvTransform n g z = ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * g z := by rfl

@[simp, grind =]
theorem gaussianGaugeTransform_gaussianGaugeInvTransform (n : ℕ)
    (g : EuclideanSpace ℂ (Fin n) → ℂ) :
    gaussianGaugeTransform n (gaussianGaugeInvTransform n g) = g := by
  ext z
  rw [gaussianGaugeTransform_apply, gaussianGaugeInvTransform_apply, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

@[simp, grind =]
theorem gaussianGaugeInvTransform_gaussianGaugeTransform (n : ℕ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    gaussianGaugeInvTransform n (gaussianGaugeTransform n f) = f := by
  ext z
  rw [gaussianGaugeInvTransform_apply, gaussianGaugeTransform_apply, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

private lemma gaussianWeight_pos (n : ℕ) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℂ (Fin n))), 0 < Real.exp (-‖z‖ ^ 2) :=
  Eventually.of_forall fun _ ↦ Real.exp_pos _

private lemma gaussianWeight_aemeasurable (n : ℕ) :
    AEMeasurable (fun z : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖z‖ ^ 2)) volume :=
  (Real.continuous_exp.comp ((continuous_norm.pow 2).neg)).measurable.aemeasurable

/-- The unitary gauge equivalence $Q : L^2(\mathbb{C}^n, d\nu) \simeq_{\mathrm{isom}}
L^2(\mathbb{C}^n, d\gamma_n)$ given by $(Qf)(z) = e^{\|z\|^2 / 2} f(z)$ (`main.tex` eq.
(2.13)). -/
noncomputable def gaussianGaugeUnitary (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (complexGaussianMeasure n) :=
  (complexGaussianMeasure_def n).symm ▸
    (TauCeti.weightL2Isometry ℂ volume (fun z : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖z‖ ^ 2))
      (gaussianWeight_pos n) (gaussianWeight_aemeasurable n)).symm

private lemma sqrt_exp_neg_norm_sq {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    √(Real.exp (-‖z‖ ^ 2)) = Real.exp (-‖z‖ ^ 2 / 2) := by
  rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 1; ring

private lemma coeFn_gaussianGaugeUnitary_aux {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hμ : μ = volume.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2)))
    (e : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (he : e = hμ.symm ▸ (TauCeti.weightL2Isometry ℂ volume
      (fun z : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖z‖ ^ 2))
      (gaussianWeight_pos n) (gaussianWeight_aemeasurable n)).symm)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))) :
    ((e f : Lp ℂ 2 μ) : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[volume]
      gaussianGaugeTransform n (f : EuclideanSpace ℂ (Fin n) → ℂ) := by
  subst hμ; subst he
  filter_upwards [TauCeti.coeFn_weightL2Isometry_symm ℂ volume
    (fun z : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖z‖ ^ 2))
    (gaussianWeight_pos n) (gaussianWeight_aemeasurable n) f] with z hz
  rw [hz, gaussianGaugeTransform_apply, sqrt_exp_neg_norm_sq, neg_div, Real.exp_neg, inv_inv,
    Complex.real_smul]

private lemma coeFn_gaussianGaugeUnitary_symm_aux {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hμ : μ = volume.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2)))
    (e : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (he : e = hμ.symm ▸ (TauCeti.weightL2Isometry ℂ volume
      (fun z : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖z‖ ^ 2))
      (gaussianWeight_pos n) (gaussianWeight_aemeasurable n)).symm)
    (g : Lp ℂ 2 μ) :
    ((e.symm g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))) :
        EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[volume]
      gaussianGaugeInvTransform n (g : EuclideanSpace ℂ (Fin n) → ℂ) := by
  subst hμ; subst he
  filter_upwards [TauCeti.coeFn_weightL2Isometry ℂ volume
    (fun z : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖z‖ ^ 2))
    (gaussianWeight_pos n) (gaussianWeight_aemeasurable n) g] with z hz
  rw [LinearIsometryEquiv.symm_symm, hz, gaussianGaugeInvTransform_apply,
    sqrt_exp_neg_norm_sq, Complex.real_smul]

/-- Almost-everywhere action of `gaussianGaugeUnitary n` as multiplication by
$e^{\|z\|^2 / 2}$. -/
theorem coeFn_gaussianGaugeUnitary {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))) :
    ((gaussianGaugeUnitary n f : Lp ℂ 2 (complexGaussianMeasure n)) :
        EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n]
      gaussianGaugeTransform n (f : EuclideanSpace ℂ (Fin n) → ℂ) := by
  rw [ae_eq_complexGaussianMeasure_iff]
  exact coeFn_gaussianGaugeUnitary_aux (complexGaussianMeasure_def n) (gaussianGaugeUnitary n) rfl f

/-- Almost-everywhere action of `(gaussianGaugeUnitary n).symm` as multiplication by
$e^{-\|z\|^2 / 2}$. -/
theorem coeFn_gaussianGaugeUnitary_symm {n : ℕ} (g : Lp ℂ 2 (complexGaussianMeasure n)) :
    (((gaussianGaugeUnitary n).symm g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))) :
        EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[volume]
      gaussianGaugeInvTransform n (g : EuclideanSpace ℂ (Fin n) → ℂ) :=
  coeFn_gaussianGaugeUnitary_symm_aux (complexGaussianMeasure_def n) (gaussianGaugeUnitary n) rfl g

/-- The magnetic covariant $x_j$-derivative $(\partial_{x_j} + i y_j) f(z)$. -/
noncomputable def landauCovariantX {n : ℕ} (j : Fin n)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  fderiv ℝ f z (EuclideanSpace.single j (1 : ℂ)) + Complex.I * ((z j).im : ℂ) * f z

theorem landauCovariantX_def {n : ℕ} (j : Fin n) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    landauCovariantX j f = fun z ↦
      fderiv ℝ f z (EuclideanSpace.single j (1 : ℂ)) +
        Complex.I * ((z j).im : ℂ) * f z := by rfl

theorem landauCovariantX_apply {n : ℕ} (j : Fin n) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    landauCovariantX j f z =
      fderiv ℝ f z (EuclideanSpace.single j (1 : ℂ)) +
        Complex.I * ((z j).im : ℂ) * f z := by rfl

/-- The magnetic covariant $y_j$-derivative $(\partial_{y_j} - i x_j) f(z)$. -/
noncomputable def landauCovariantY {n : ℕ} (j : Fin n)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  fderiv ℝ f z (EuclideanSpace.single j Complex.I) - Complex.I * ((z j).re : ℂ) * f z

theorem landauCovariantY_def {n : ℕ} (j : Fin n) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    landauCovariantY j f = fun z ↦
      fderiv ℝ f z (EuclideanSpace.single j Complex.I) -
        Complex.I * ((z j).re : ℂ) * f z := by rfl

theorem landauCovariantY_apply {n : ℕ} (j : Fin n) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    landauCovariantY j f z =
      fderiv ℝ f z (EuclideanSpace.single j Complex.I) -
        Complex.I * ((z j).re : ℂ) * f z := by rfl

/-- The uniform-field Landau Schrödinger differential operator on $\mathbb{C}^n$:
$\widetilde{H} f = -\frac{1}{4} \sum_{j=1}^n \left((\partial_{x_j} + i y_j)^2 +
(\partial_{y_j} - i x_j)^2\right) f$. -/
noncomputable def landauSchrodingerDiff (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  -(1 / 4 : ℂ) * ∑ j : Fin n,
    (landauCovariantX j (landauCovariantX j f) z + landauCovariantY j (landauCovariantY j f) z)

theorem landauSchrodingerDiff_def (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    landauSchrodingerDiff n f = fun z ↦ -(1 / 4 : ℂ) * ∑ j : Fin n,
      (landauCovariantX j (landauCovariantX j f) z +
        landauCovariantY j (landauCovariantY j f) z) := by rfl

theorem landauSchrodingerDiff_apply (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    landauSchrodingerDiff n f z = -(1 / 4 : ℂ) * ∑ j : Fin n,
      (landauCovariantX j (landauCovariantX j f) z +
        landauCovariantY j (landauCovariantY j f) z) := by rfl

private lemma inner_real_single_one {n : ℕ} (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    ⟪z, EuclideanSpace.single j (1 : ℂ)⟫_ℝ = (z j).re := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · simp [Complex.inner]
  · intro i _ hij; simp [hij]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma inner_real_single_I {n : ℕ} (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    ⟪z, EuclideanSpace.single j Complex.I⟫_ℝ = (z j).im := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · simp [Complex.inner]
  · intro i _ hij; simp [hij]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma hasFDerivAt_exp_neg_norm_sq_div_two {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ (Real.exp (-‖y‖ ^ 2 / 2) : ℂ))
      (Complex.ofRealCLM.comp ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) • (-innerSL ℝ z))) z := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ -‖y‖ ^ 2 / 2) (-innerSL ℝ z) z := by
    have h1 := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.neg).const_smul (2 : ℝ)⁻¹
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [div_eq_inv_mul])
    ext v
    simp only [smul_apply, neg_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat]
    ring
  have hexp : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖y‖ ^ 2 / 2))
      ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) • (-innerSL ℝ z)) z := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-‖z‖ ^ 2 / 2)).comp_hasFDerivAt z hsq
  exact Complex.ofRealCLM.hasFDerivAt.comp z hexp

private lemma fderiv_exp_neg_norm_sq_div_two_mul {n : ℕ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hh : DifferentiableAt ℝ h z)
    (v : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (gaussianGaugeInvTransform n h) z v =
      ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) *
        (fderiv ℝ h z v - ((⟪z, v⟫_ℝ : ℝ) : ℂ) * h z) := by
  let E : EuclideanSpace ℂ (Fin n) → ℂ := fun y ↦ (Real.exp (-‖y‖ ^ 2 / 2) : ℂ)
  have hE : HasFDerivAt E
      (Complex.ofRealCLM.comp ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) • (-innerSL ℝ z))) z :=
    hasFDerivAt_exp_neg_norm_sq_div_two z
  have hprod := hE.mul hh.hasFDerivAt
  change fderiv ℝ (E * h) z v = _
  rw [hprod.fderiv, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_apply, neg_apply, innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  dsimp only [E]
  push_cast; ring

private lemma landauCovariantX_gaussianInv {n : ℕ} (j : Fin n)
    {h : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hh : DifferentiableAt ℝ h z) :
    landauCovariantX j (gaussianGaugeInvTransform n h) z =
      ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) *
        (fderiv ℝ h z (EuclideanSpace.single j (1 : ℂ)) - starRingEnd ℂ (z j) * h z) := by
  rw [landauCovariantX_apply, fderiv_exp_neg_norm_sq_div_two_mul hh, inner_real_single_one,
    gaussianGaugeInvTransform_apply]
  have hconj : starRingEnd ℂ (z j) = ((z j).re : ℂ) - Complex.I * ((z j).im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hconj]; ring

private lemma landauCovariantY_gaussianInv {n : ℕ} (j : Fin n)
    {h : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hh : DifferentiableAt ℝ h z) :
    landauCovariantY j (gaussianGaugeInvTransform n h) z =
      ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) *
        (fderiv ℝ h z (EuclideanSpace.single j Complex.I) -
          Complex.I * starRingEnd ℂ (z j) * h z) := by
  rw [landauCovariantY_apply, fderiv_exp_neg_norm_sq_div_two_mul hh, inner_real_single_I,
    gaussianGaugeInvTransform_apply]
  have hconj : starRingEnd ℂ (z j) = ((z j).re : ℂ) - Complex.I * ((z j).im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hconj]
  have hI : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
  linear_combination ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * h z * ((z j).im : ℂ) * hI.symm

private lemma single_I_eq_I_smul_single_one {n : ℕ} (j : Fin n) :
    EuclideanSpace.single j Complex.I = Complex.I • EuclideanSpace.single j (1 : ℂ) := by
  ext k; by_cases hk : k = j <;> simp [hk]

/-- Remark 2.2 (`main.tex` eq. (2.12), line 239): for every $C^2$ function
$g : \mathbb{C}^n \to \mathbb{C}$,
$Q \circ \left(\widetilde{H} - \frac{n}{2}\right) \circ Q^{-1} g = \widetilde{\Delta} g$. -/
theorem gaussianGaugeTransform_landauSchrodingerDiff {n : ℕ}
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : ContDiff ℝ 2 g) :
    gaussianGaugeTransform n (fun z ↦
      landauSchrodingerDiff n (gaussianGaugeInvTransform n g) z -
        ((n : ℂ) / 2) * gaussianGaugeInvTransform n g z) = magneticLaplacianDiff g := by
  ext z
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hD_diff : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  let πj : Fin n → (EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ) := fun j ↦
    Complex.conjCLE.toContinuousLinearMap.comp ((EuclideanSpace.proj j).restrictScalars ℝ)
  have hcoord : ∀ j : Fin n,
      landauCovariantX j (landauCovariantX j (gaussianGaugeInvTransform n g)) z +
        landauCovariantY j (landauCovariantY j (gaussianGaugeInvTransform n g)) z =
        ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) *
          (fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single j (1 : ℂ))
              (EuclideanSpace.single j (1 : ℂ)) +
            fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single j Complex.I)
              (EuclideanSpace.single j Complex.I) -
            2 * g z - 4 * starRingEnd ℂ (z j) * conjWirtingerPartial j g z) := fun j ↦ by
    let hx : EuclideanSpace ℂ (Fin n) → ℂ :=
      ⇑(ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℂ))) ∘ fderiv ℝ g -
        ⇑(πj j) * g
    let hy : EuclideanSpace ℂ (Fin n) → ℂ :=
      ⇑(ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j Complex.I)) ∘ fderiv ℝ g -
        (Complex.I • ⇑(πj j)) * g
    have hπ_apply : ∀ y, πj j y = starRingEnd ℂ (y j) := fun _ ↦ rfl
    have hπ_one : πj j (EuclideanSpace.single j (1 : ℂ)) = 1 := by
      change starRingEnd ℂ (EuclideanSpace.single j (1 : ℂ) j) = 1; simp
    have hπ_I : πj j (EuclideanSpace.single j Complex.I) = -Complex.I := by
      change starRingEnd ℂ (EuclideanSpace.single j Complex.I j) = -Complex.I; simp
    have hx_eq : landauCovariantX j (gaussianGaugeInvTransform n g) =
        gaussianGaugeInvTransform n hx := by
      ext y; exact landauCovariantX_gaussianInv j (hg1 y)
    have hy_eq : landauCovariantY j (gaussianGaugeInvTransform n g) =
        gaussianGaugeInvTransform n hy := by
      ext y
      rw [landauCovariantY_gaussianInv j (hg1 y)]
      simp [hy, hπ_apply, mul_assoc]
    have hfd1 : HasFDerivAt hx _ z :=
      ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℂ))).hasFDerivAt.comp
        z (hD_diff z).hasFDerivAt).sub ((πj j).hasFDerivAt.mul (hg1 z).hasFDerivAt)
    have hfdI : HasFDerivAt hy _ z :=
      ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j Complex.I)).hasFDerivAt.comp
        z (hD_diff z).hasFDerivAt).sub
        (((πj j).hasFDerivAt.const_smul Complex.I).mul (hg1 z).hasFDerivAt)
    have hdx : fderiv ℝ hx z (EuclideanSpace.single j (1 : ℂ)) =
        fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single j (1 : ℂ))
          (EuclideanSpace.single j (1 : ℂ)) -
        (g z + πj j z * fderiv ℝ g z (EuclideanSpace.single j (1 : ℂ))) := by
      rw [hfd1.fderiv]
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        add_apply, smul_apply, smul_eq_mul]
      rw [hπ_one]; ring
    have hdy : fderiv ℝ hy z (EuclideanSpace.single j Complex.I) =
        fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single j Complex.I)
          (EuclideanSpace.single j Complex.I) -
        (g z + Complex.I * πj j z * fderiv ℝ g z (EuclideanSpace.single j Complex.I)) := by
      rw [hfdI.fderiv]
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        add_apply, smul_apply, Pi.smul_apply, smul_eq_mul]
      rw [hπ_I]
      have hI : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
      linear_combination (g z) * hI
    rw [hx_eq, hy_eq, landauCovariantX_gaussianInv j hfd1.differentiableAt,
      landauCovariantY_gaussianInv j hfdI.differentiableAt, hdx, hdy,
      conjWirtingerPartial_apply, TauCeti.conjWirtingerDeriv_apply,
      ← single_I_eq_I_smul_single_one j]
    have hI : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
    simp only [hx, hy, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Function.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, hπ_apply]
    linear_combination ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * (starRingEnd ℂ (z j)) ^ 2 *
      g z * hI
  have hlap : Δ g z = ∑ j : Fin n,
      (fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single j (1 : ℂ))
          (EuclideanSpace.single j (1 : ℂ)) +
        fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single j Complex.I)
          (EuclideanSpace.single j Complex.I)) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (complexEuclideanRealBasis n) (hD_diff z),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, complexEuclideanRealBasis_zero, complexEuclideanRealBasis_one,
      ← single_I_eq_I_smul_single_one j]
    simp [fderiv_clm_apply (hD_diff z) (differentiableAt_const _)]
  rw [gaussianGaugeTransform_apply, landauSchrodingerDiff_apply, gaussianGaugeInvTransform_apply]
  have hsum : ∑ j : Fin n,
      (landauCovariantX j (landauCovariantX j (gaussianGaugeInvTransform n g)) z +
        landauCovariantY j (landauCovariantY j (gaussianGaugeInvTransform n g)) z) =
      ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) *
        (Δ g z - 2 * (n : ℂ) * g z - 4 * TauCeti.conjWirtingerDeriv g z z) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hcoord j, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hlap]
    rw [← sum_conj_mul_conjWirtingerPartial]
    have h4 : ∑ x : Fin n, 4 * starRingEnd ℂ (z x) * conjWirtingerPartial x g z =
        4 * ∑ x : Fin n, starRingEnd ℂ (z x) * conjWirtingerPartial x g z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h4]; ring
  rw [hsum, magneticLaplacianDiff_eq_laplacian hg z]
  have hexp : ((Real.exp (‖z‖ ^ 2 / 2) : ℝ) : ℂ) * ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one]
  linear_combination (-(1 / 4 : ℂ) * (Δ g z - 2 * (n : ℂ) * g z -
    4 * TauCeti.conjWirtingerDeriv g z z) - ((n : ℂ) / 2) * g z) * hexp

end LandauGauge

end Papers.arxiv_1210_7734
