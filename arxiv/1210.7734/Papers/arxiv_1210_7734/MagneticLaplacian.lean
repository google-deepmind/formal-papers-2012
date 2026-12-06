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

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Papers.arxiv_1210_7734.ComplexHermiteKernel

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_1210_7734.Boundedness
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Self-Adjoint Magnetic Laplacian and Generalized Bargmann Eigenspaces $A_\tau^2(\mathbb{C}^n)$

Proves essential self-adjointness of $\widetilde{\Delta}$ on $C_c^\infty(\mathbb{C}^n)$,
characterizes its self-adjoint closure `magneticLaplacian n` and generalized Bargmann eigenspaces
$A_\tau^2(\mathbb{C}^n)$, and proves the RKHS reproducing-kernel projection formula for $K_m$
(`arXiv:1210.7734v1`, eqs. (1.1)–(1.4), Section 2 lines 133–178) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1210_7734

open MeasureTheory Polynomial InnerProductSpace Filter
open Complex (I)
open scoped ENNReal NNReal ContDiff RealInnerProductSpace ComplexInnerProductSpace Topology
  LinearPMap Laplacian Gradient

/-! ### 3. Essential Self-Adjointness on $C_c^\infty(\mathbb{C}^n)$ and `magneticLaplacian` -/

private lemma memLp_of_contDiff_hasCompactSupport {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hφ : Continuous φ) (hcpt : HasCompactSupport φ) :
    MemLp φ 2 (complexGaussianMeasure n) :=
  hφ.memLp_of_hasCompactSupport hcpt

/-- The natural regular core domain $C_c^\infty(\mathbb{C}^n) \subset L^2(\mathbb{C}^n, d\gamma_n)$
consisting of $L^2$ classes represented by smooth compactly supported functions. -/
noncomputable def smoothCompactDomain (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (complexGaussianMeasure n)) where
  carrier := {f | ∃ φ : EuclideanSpace ℂ (Fin n) → ℂ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (f : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n] φ}
  zero_mem' := ⟨0, contDiff_const, HasCompactSupport.zero, Lp.coeFn_zero ℂ 2 _⟩
  add_mem' := by
    rintro f₁ f₂ ⟨φ₁, h1, hc1, hae1⟩ ⟨φ₂, h2, hc2, hae2⟩
    exact ⟨φ₁ + φ₂, h1.add h2, hc1.add hc2,
      (Lp.coeFn_add f₁ f₂).trans (hae1.add hae2)⟩
  smul_mem' := by
    rintro c f ⟨φ, h, hc, hae⟩
    exact ⟨c • φ, h.const_smul c, hc.smul_left, (Lp.coeFn_smul c f).trans (hae.const_smul c)⟩

@[simp, grind =]
theorem mem_smoothCompactDomain_iff {n : ℕ} (f : Lp ℂ 2 (complexGaussianMeasure n)) :
    f ∈ smoothCompactDomain n ↔
      ∃ φ : EuclideanSpace ℂ (Fin n) → ℂ,
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
          (f : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n] φ := Iff.rfl

private lemma smoothCompact_rep_unique {n : ℕ} {f : Lp ℂ 2 (complexGaussianMeasure n)}
    {φ₁ φ₂ : EuclideanSpace ℂ (Fin n) → ℂ} (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    (hae₁ : (f : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n] φ₁)
    (hae₂ : (f : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n] φ₂) :
    φ₁ = φ₂ :=
  (h₁.ae_eq_iff_eq (complexGaussianMeasure n) h₂).mp (hae₁.symm.trans hae₂)

private lemma contDiff_magneticLaplacianDiff {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (magneticLaplacianDiff φ) := by
  have heq : magneticLaplacianDiff φ = fun z ↦
      -(1 / 4 : ℂ) * (Δ φ z) + ∑ j : Fin n, starRingEnd ℂ (z j) * conjWirtingerPartial j φ z := by
    ext z
    rw [magneticLaplacianDiff_eq_laplacian (hφ.of_le (by simp)),
      sum_conj_mul_conjWirtingerPartial]
  rw [heq]
  refine (contDiff_const.mul (hφ.laplacian (by simp))).add (ContDiff.sum fun j _ ↦ ?_)
  let π : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ := (EuclideanSpace.proj j).restrictScalars ℝ
  have hzj : ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin n) ↦ starRingEnd ℂ (z j)) :=
    Complex.conjCLE.contDiff.comp π.contDiff
  have hcwj : ContDiff ℝ ∞ (conjWirtingerPartial j φ) := by
    rw [conjWirtingerPartial_def]
    exact contDiff_iff_contDiffAt.mpr fun z ↦
      hφ.contDiffAt.conjWirtingerDeriv_apply (m := (⊤ : ℕ∞)) (by simp) (EuclideanSpace.single j 1)
  exact hzj.mul hcwj

private lemma hasCompactSupport_magneticLaplacianDiff {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hcpt : HasCompactSupport φ) : HasCompactSupport (magneticLaplacianDiff φ) :=
  HasCompactSupport.of_support_subset_isCompact hcpt <|
    (subset_tsupport _).trans (tsupport_magneticLaplacianDiff_subset φ)

private noncomputable def magneticLaplacianCoreAux (n : ℕ) (f : smoothCompactDomain n) :
    Lp ℂ 2 (complexGaussianMeasure n) :=
  let φ := (mem_smoothCompactDomain_iff f.1).mp f.2 |>.choose
  have hspec := (mem_smoothCompactDomain_iff f.1).mp f.2 |>.choose_spec
  (memLp_of_contDiff_hasCompactSupport (contDiff_magneticLaplacianDiff hspec.1).continuous
    (hasCompactSupport_magneticLaplacianDiff hspec.2.1)).toLp (magneticLaplacianDiff φ)

private lemma magneticLaplacianCoreAux_eq_toLp {n : ℕ} (f : smoothCompactDomain n)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) (hcpt : HasCompactSupport φ)
    (hae : (f.1 : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n] φ) :
    magneticLaplacianCoreAux n f =
      (memLp_of_contDiff_hasCompactSupport (contDiff_magneticLaplacianDiff hφ).continuous
        (hasCompactSupport_magneticLaplacianDiff hcpt)).toLp (magneticLaplacianDiff φ) := by
  have hspec := (mem_smoothCompactDomain_iff f.1).mp f.2 |>.choose_spec
  have hψφ := smoothCompact_rep_unique hspec.1.continuous hφ.continuous hspec.2.2 hae
  dsimp only [magneticLaplacianCoreAux]
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (memLp_of_contDiff_hasCompactSupport
      (contDiff_magneticLaplacianDiff hspec.1).continuous
      (hasCompactSupport_magneticLaplacianDiff hspec.2.1)),
    MemLp.coeFn_toLp (memLp_of_contDiff_hasCompactSupport
      (contDiff_magneticLaplacianDiff hφ).continuous
      (hasCompactSupport_magneticLaplacianDiff hcpt))] with z hz1 hz2
  rw [hz1, hz2, hψφ]

/-- The magnetic Laplacian $\widetilde{\Delta}$ on its regular core domain
$C_c^\infty(\mathbb{C}^n) \subset L^2(\mathbb{C}^n, d\gamma_n)$. -/
noncomputable def magneticLaplacianCore (n : ℕ) :
    Lp ℂ 2 (complexGaussianMeasure n) →ₗ.[ℂ] Lp ℂ 2 (complexGaussianMeasure n) where
  domain := smoothCompactDomain n
  toFun :=
    { toFun := magneticLaplacianCoreAux n
      map_add' := fun f₁ f₂ ↦ by
        obtain ⟨φ₁, h1, hc1, hae1⟩ := f₁.2
        obtain ⟨φ₂, h2, hc2, hae2⟩ := f₂.2
        rw [magneticLaplacianCoreAux_eq_toLp f₁ h1 hc1 hae1,
          magneticLaplacianCoreAux_eq_toLp f₂ h2 hc2 hae2,
          magneticLaplacianCoreAux_eq_toLp (f₁ + f₂) (h1.add h2) (hc1.add hc2)
            ((Lp.coeFn_add f₁.1 f₂.1).trans (hae1.add hae2)),
          ← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _
          (Eventually.of_forall <| congr_fun <|
            magneticLaplacianDiff_add (h1.of_le (by simp)) (h2.of_le (by simp)))
      map_smul' := fun c f ↦ by
        obtain ⟨φ, h, hc, hae⟩ := f.2
        rw [RingHom.id_apply, magneticLaplacianCoreAux_eq_toLp f h hc hae,
          magneticLaplacianCoreAux_eq_toLp (c • f) (h.const_smul c) (hc.smul_left (f := fun _ ↦ c))
            ((Lp.coeFn_smul c f.1).trans (hae.const_smul c)),
          ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _
          (Eventually.of_forall <| congr_fun <| magneticLaplacianDiff_const_smul c φ) }

theorem magneticLaplacianCore_domain (n : ℕ) :
    (magneticLaplacianCore n).domain = smoothCompactDomain n := by
  change smoothCompactDomain n = smoothCompactDomain n; rfl

/-- Almost-everywhere evaluation of `magneticLaplacianCore n` on a smooth compactly supported
representative `φ`. -/
theorem coeFn_magneticLaplacianCore_of_rep {n : ℕ} (f : (magneticLaplacianCore n).domain)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) (hcpt : HasCompactSupport φ)
    (hae : (f.1 : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n] φ) :
    (magneticLaplacianCore n f : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n]
      magneticLaplacianDiff φ := by
  change (magneticLaplacianCoreAux n f : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[_] _
  rw [magneticLaplacianCoreAux_eq_toLp f hφ hcpt hae]
  exact MemLp.coeFn_toLp _

/-- The self-adjoint magnetic Laplacian $\widetilde{\Delta}$ on
$L^2(\mathbb{C}^n, e^{-\|z\|^2} d\nu(z))$, defined by spectral diagonalization in the complete
complex Hermite basis $\{h_{\alpha,\beta}\}$ with eigenvalues $\sum_{j=1}^n \beta_j$ and proved
equal to `(magneticLaplacianCore n).closure` below (`closure_magneticLaplacianCore_eq`). -/
noncomputable def magneticLaplacian (n : ℕ) :
    Lp ℂ 2 (complexGaussianMeasure n) →ₗ.[ℂ] Lp ℂ 2 (complexGaussianMeasure n) :=
  LinearPMap.unitaryConj (complexHermiteHilbertBasis n).repr.symm
    (MeasureTheory.lpDiagonalOp fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      ((∑ j : Fin n, p.2 j : ℕ) : ℂ))

theorem magneticLaplacian_def (n : ℕ) :
    magneticLaplacian n =
      LinearPMap.unitaryConj (complexHermiteHilbertBasis n).repr.symm
        (MeasureTheory.lpDiagonalOp fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
          ((∑ j : Fin n, p.2 j : ℕ) : ℂ)) := by rfl

/-- `magneticLaplacian n` is self-adjoint on `Lp ℂ 2 (complexGaussianMeasure n)`. -/
theorem isSelfAdjoint_magneticLaplacian (n : ℕ) : IsSelfAdjoint (magneticLaplacian n) := by
  rw [magneticLaplacian_def]
  exact MeasureTheory.isSelfAdjoint_unitaryConj_lpDiagonalOp_ofReal
    (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ ((∑ j : Fin n, p.2 j : ℕ) : ℝ))
    (complexHermiteHilbertBasis n).repr.symm

private lemma isNonnegative_lpDiagonalOp_ofReal {ι : Type*} (Λ : ι → ℝ)
    (hΛ : ∀ i, 0 ≤ Λ i) :
    (MeasureTheory.lpDiagonalOp (fun i ↦ (Λ i : ℂ))).IsNonnegative := by
  intro f
  rw [zero_mul, lp.inner_eq_tsum]
  have hsum : Summable fun i : ι ↦
      ⟪(f : lp (fun _ : ι ↦ ℂ) 2) i,
        ((MeasureTheory.lpDiagonalOp (fun i ↦ (Λ i : ℂ))) f : lp (fun _ : ι ↦ ℂ) 2) i⟫_ℂ :=
    lp.summable_inner (f : lp (fun _ : ι ↦ ℂ) 2)
      ((MeasureTheory.lpDiagonalOp (fun i ↦ (Λ i : ℂ))) f : lp (fun _ : ι ↦ ℂ) 2)
  rw [show (RCLike.re : ℂ → ℝ) = RCLike.reCLM from rfl, RCLike.reCLM.map_tsum hsum]
  refine tsum_nonneg fun i ↦ ?_
  dsimp only [RCLike.reCLM_apply]
  rw [MeasureTheory.lpDiagonalOp_apply, RCLike.inner_apply, RCLike.re_to_complex, mul_assoc,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (hΛ i) (sq_nonneg _)

/-- `magneticLaplacian n` is a nonnegative (`≥ 0`) unbounded operator. -/
theorem isNonnegative_magneticLaplacian (n : ℕ) : (magneticLaplacian n).IsNonnegative := by
  rw [magneticLaplacian_def, LinearPMap.isNonnegative_unitaryConj_iff]
  exact isNonnegative_lpDiagonalOp_ofReal
    (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ ((∑ j : Fin n, p.2 j : ℕ) : ℝ))
    fun p ↦ Nat.cast_nonneg _

/-- Every complex Hermite basis vector lies in `(magneticLaplacian n).domain`. -/
theorem complexHermiteHilbertBasis_mem_magneticLaplacian_domain {n : ℕ}
    (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    complexHermiteHilbertBasis n p ∈ (magneticLaplacian n).domain := by
  classical
  rw [magneticLaplacian_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm, HilbertBasis.repr_self]
  exact MeasureTheory.lpDiagonalOp_single_mem _ p 1

/-- Eigenvalue action of `magneticLaplacian n` on `complexHermiteHilbertBasis n p`. -/
theorem magneticLaplacian_complexHermiteHilbertBasis {n : ℕ}
    (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    magneticLaplacian n ⟨complexHermiteHilbertBasis n p,
        complexHermiteHilbertBasis_mem_magneticLaplacian_domain p⟩ =
      ((∑ j : Fin n, p.2 j : ℕ) : ℂ) • complexHermiteHilbertBasis n p := by
  classical
  have h1 := LinearPMap.unitaryConj_apply_map (complexHermiteHilbertBasis n).repr.symm
    (MeasureTheory.lpDiagonalOp fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
      ((∑ j : Fin n, q.2 j : ℕ) : ℂ))
    ⟨lp.single 2 p 1, MeasureTheory.lpDiagonalOp_single_mem _ p 1⟩
  have hsingle : (complexHermiteHilbertBasis n).repr.symm (lp.single 2 p 1) =
      complexHermiteHilbertBasis n p := by
    apply (complexHermiteHilbertBasis n).repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_self]
  rw [MeasureTheory.lpDiagonalOp_single, LinearIsometryEquiv.map_smul] at h1
  exact (congrArg (magneticLaplacian n) (Subtype.ext hsingle.symm)).trans
    (h1.trans (congrArg _ hsingle))

/-- Atomic eigenbasis identification of `(magneticLaplacian n).realSpectralPVM`. -/
theorem realSpectralPVM_magneticLaplacian (n : ℕ) :
    (magneticLaplacian n).realSpectralPVM (isSelfAdjoint_magneticLaplacian n) =
      TauCeti.ProjValMeasure.eigenbasisPVM (complexHermiteHilbertBasis n)
        (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ ((∑ j : Fin n, p.2 j : ℕ) : ℝ)) :=
  LinearPMap.realSpectralPVM_eq_eigenbasisPVM (isSelfAdjoint_magneticLaplacian n)
    (complexHermiteHilbertBasis n) fun p ↦
      ⟨complexHermiteHilbertBasis_mem_magneticLaplacian_domain p,
        by simpa using magneticLaplacian_complexHermiteHilbertBasis p⟩

/-! #### Integration by Parts on $C_c^\infty(\mathbb{C}^n)$ -/

private lemma integral_wirtingerPartial_eq_zero_of_hasCompactSupport {n : ℕ} (j : Fin n)
    {u : EuclideanSpace ℂ (Fin n) → ℂ} (hu : ContDiff ℝ 1 u) (hcpt : HasCompactSupport u) :
    (∫ z, wirtingerPartial j u z) = 0 ∧ (∫ z, conjWirtingerPartial j u z) = 0 := by
  have h1 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) hu hcpt
    (EuclideanSpace.single j (1 : ℂ))
  have hI := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) hu hcpt
    (I • EuclideanSpace.single j (1 : ℂ))
  have int1 := TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hu hcpt
    (EuclideanSpace.single j (1 : ℂ))
  have intI := TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hu hcpt
    (I • EuclideanSpace.single j (1 : ℂ))
  constructor
  · have heq : (fun z ↦ wirtingerPartial j u z) = fun z ↦
        (2 : ℂ)⁻¹ * (fderiv ℝ u z (EuclideanSpace.single j 1) -
          I * fderiv ℝ u z (I • EuclideanSpace.single j 1)) := by
      ext z; rw [wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply]; simp [smul_eq_mul]
    rw [heq, integral_const_mul, integral_sub int1 (intI.const_mul I), integral_const_mul,
      h1, hI]; simp
  · have heq : (fun z ↦ conjWirtingerPartial j u z) = fun z ↦
        (2 : ℂ)⁻¹ * (fderiv ℝ u z (EuclideanSpace.single j 1) +
          I * fderiv ℝ u z (I • EuclideanSpace.single j 1)) := by
      ext z; rw [conjWirtingerPartial_apply, TauCeti.conjWirtingerDeriv_apply]; simp [smul_eq_mul]
    rw [heq, integral_const_mul, integral_add int1 (intI.const_mul I), integral_const_mul,
      h1, hI]; simp

private lemma wirtingerPartial_exp_neg_norm_sq {n : ℕ} (j : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    wirtingerPartial j (fun y : EuclideanSpace ℂ (Fin n) ↦ (Real.exp (-‖y‖ ^ 2) : ℂ)) z =
      -starRingEnd ℂ (z j) * (Real.exp (-‖z‖ ^ 2) : ℂ) ∧
    conjWirtingerPartial j (fun y : EuclideanSpace ℂ (Fin n) ↦ (Real.exp (-‖y‖ ^ 2) : ℂ)) z =
      -(z j) * (Real.exp (-‖z‖ ^ 2) : ℂ) := by
  have hnsq : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ -‖y‖ ^ 2)
      (-((2 : ℕ) • innerSL ℝ z)) z := by
    simpa [Pi.neg_def] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt.neg
  have hexp : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖y‖ ^ 2))
      ((Real.exp (-‖z‖ ^ 2) : ℝ) • -((2 : ℕ) • innerSL ℝ z)) z := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-‖z‖ ^ 2)).comp_hasFDerivAt z hnsq
  have hc : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ (Real.exp (-‖y‖ ^ 2) : ℂ))
      (Complex.ofRealCLM.comp ((Real.exp (-‖z‖ ^ 2) : ℝ) • -((2 : ℕ) • innerSL ℝ z))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hexp
  have hf1 : fderiv ℝ (fun y : EuclideanSpace ℂ (Fin n) ↦ (Real.exp (-‖y‖ ^ 2) : ℂ)) z
      (EuclideanSpace.single j 1) =
      ((-2 * (z j).re * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [hc.fderiv]
    have hin : ⟪z, EuclideanSpace.single j (1 : ℂ)⟫_ℝ = (z j).re := by
      rw [PiLp.inner_apply, Finset.sum_eq_single j]
      · simp [Complex.inner]
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply, innerSL_apply_apply, hin,
      Complex.ofRealCLM_apply, nsmul_eq_mul, smul_eq_mul]; congr 1; ring
  have hfI : fderiv ℝ (fun y : EuclideanSpace ℂ (Fin n) ↦ (Real.exp (-‖y‖ ^ 2) : ℂ)) z
      (I • EuclideanSpace.single j 1) =
      ((-2 * (z j).im * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [hc.fderiv]
    have hin : ⟪z, I • EuclideanSpace.single j (1 : ℂ)⟫_ℝ = (z j).im := by
      rw [PiLp.inner_apply, Finset.sum_eq_single j]
      · simp [Complex.inner]
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply, innerSL_apply_apply, hin,
      Complex.ofRealCLM_apply, nsmul_eq_mul, smul_eq_mul]; congr 1; ring
  constructor
  · rw [wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply, hf1, hfI]
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    apply Complex.ext <;> simp <;> ring
  · rw [conjWirtingerPartial_apply, TauCeti.conjWirtingerDeriv_apply, hf1, hfI]
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    apply Complex.ext <;> simp <;> ring

private lemma wirtingerPartial_conj_comp {n : ℕ} (j : Fin n) (g : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    wirtingerPartial j (fun y ↦ starRingEnd ℂ (g y)) z =
      starRingEnd ℂ (conjWirtingerPartial j g z) ∧
    conjWirtingerPartial j (fun y ↦ starRingEnd ℂ (g y)) z =
      starRingEnd ℂ (wirtingerPartial j g z) := by
  by_cases hd : DifferentiableAt ℝ g z
  · have hfc : ∀ v, fderiv ℝ (⇑Complex.conjCLE ∘ g) z v = starRingEnd ℂ (fderiv ℝ g z v) :=
      fun v ↦ by rw [fderiv_comp z Complex.conjCLE.differentiableAt hd,
        ContinuousLinearMap.comp_apply, Complex.conjCLE.fderiv]; rfl
    constructor
    · rw [wirtingerPartial_apply, conjWirtingerPartial_apply, TauCeti.wirtingerDeriv_apply,
        TauCeti.conjWirtingerDeriv_apply]
      change (2 : ℂ)⁻¹ • (fderiv ℝ (⇑Complex.conjCLE ∘ g) z (EuclideanSpace.single j 1) -
        I • fderiv ℝ (⇑Complex.conjCLE ∘ g) z (I • EuclideanSpace.single j 1)) = _
      rw [hfc, hfc]; apply Complex.ext <;> simp [smul_eq_mul] <;> ring
    · rw [conjWirtingerPartial_apply, wirtingerPartial_apply, TauCeti.conjWirtingerDeriv_apply,
        TauCeti.wirtingerDeriv_apply]
      change (2 : ℂ)⁻¹ • (fderiv ℝ (⇑Complex.conjCLE ∘ g) z (EuclideanSpace.single j 1) +
        I • fderiv ℝ (⇑Complex.conjCLE ∘ g) z (I • EuclideanSpace.single j 1)) = _
      rw [hfc, hfc]; apply Complex.ext <;> simp [smul_eq_mul]
  · have hd' : ¬ DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (g y)) z := fun h ↦
      hd <| by simpa [Function.comp_def] using Complex.conjCLE.differentiableAt.comp z h
    simp [wirtingerPartial_apply, conjWirtingerPartial_apply, TauCeti.wirtingerDeriv_apply,
      TauCeti.conjWirtingerDeriv_apply, fderiv_zero_of_not_differentiableAt hd,
      fderiv_zero_of_not_differentiableAt hd']

private lemma hasCompactSupport_conjWirtingerPartial {n : ℕ} (j : Fin n)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hcpt : HasCompactSupport φ) :
    HasCompactSupport (conjWirtingerPartial j φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hcpt fun z hz ↦ ?_
  by_contra hnot
  have hf0 : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have h0 : conjWirtingerPartial j φ z = 0 := by
    rw [conjWirtingerPartial_apply, hf0.conjWirtingerDeriv_eq]; simp
  exact hz h0

private lemma contDiff_conjWirtingerPartial {n : ℕ} (j : Fin n)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (conjWirtingerPartial j φ) := by
  rw [conjWirtingerPartial_def]
  exact contDiff_iff_contDiffAt.mpr fun z ↦
    hφ.contDiffAt.conjWirtingerDeriv_apply (m := (⊤ : ℕ∞)) (by simp) (EuclideanSpace.single j 1)

private lemma contDiff_wirtingerPartial {n : ℕ} (j : Fin n)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (wirtingerPartial j φ) := by
  have h : wirtingerPartial j φ = fun z ↦
      (2 : ℂ)⁻¹ * (fderiv ℝ φ z (EuclideanSpace.single j 1) -
        I * fderiv ℝ φ z (I • EuclideanSpace.single j 1)) := by
    ext z; rw [wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply]; simp [smul_eq_mul]
  rw [h]
  exact contDiff_const.mul
    (((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).sub
      (contDiff_const.mul
        ((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)))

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

private lemma integral_conj_mul_magneticLaplacianDiff_symm {n : ℕ}
    {g φ : EuclideanSpace ℂ (Fin n) → ℂ} (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ)
    (hcpt : HasCompactSupport φ) :
    (∫ z, starRingEnd ℂ (g z) * magneticLaplacianDiff φ z ∂complexGaussianMeasure n) =
      ∫ z, starRingEnd ℂ (magneticLaplacianDiff g z) * φ z ∂complexGaussianMeasure n := by
  let w : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ (Real.exp (-‖z‖ ^ 2) : ℂ)
  have hw_smooth : ContDiff ℝ ∞ w :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_norm_sq ℝ).neg)
  have hg_conj : ContDiff ℝ ∞ (fun z ↦ starRingEnd ℂ (g z)) := Complex.conjCLE.contDiff.comp hg
  have hz_cont : ∀ j : Fin n, Continuous fun z : EuclideanSpace ℂ (Fin n) ↦ starRingEnd ℂ (z j) :=
    fun j ↦ Complex.conjCLE.continuous.comp (EuclideanSpace.proj j).continuous
  have hcoord : ∀ j : Fin n,
      (∫ z, starRingEnd ℂ (g z) * (-wirtingerPartial j (conjWirtingerPartial j φ) z +
          starRingEnd ℂ (z j) * conjWirtingerPartial j φ z) * w z) =
      ∫ z, starRingEnd ℂ (-wirtingerPartial j (conjWirtingerPartial j g) z +
          starRingEnd ℂ (z j) * conjWirtingerPartial j g z) * φ z * w z := fun j ↦ by
    let ψφ : EuclideanSpace ℂ (Fin n) → ℂ := conjWirtingerPartial j φ
    let ψg : EuclideanSpace ℂ (Fin n) → ℂ := conjWirtingerPartial j g
    have hψφ_smooth : ContDiff ℝ ∞ ψφ := contDiff_conjWirtingerPartial j hφ
    have hψg_smooth : ContDiff ℝ ∞ ψg := contDiff_conjWirtingerPartial j hg
    have hψg_conj : ContDiff ℝ ∞ (fun z ↦ starRingEnd ℂ (ψg z)) :=
      Complex.conjCLE.contDiff.comp hψg_smooth
    have hψφ_cpt : HasCompactSupport ψφ := hasCompactSupport_conjWirtingerPartial j hcpt
    let u : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ starRingEnd ℂ (g z) * ψφ z * w z
    have hu_smooth : ContDiff ℝ ∞ u := (hg_conj.mul hψφ_smooth).mul hw_smooth
    have hu_cpt : HasCompactSupport u := hψφ_cpt.mul_left.mul_right
    have hu0 : (∫ z, wirtingerPartial j u z) = 0 :=
      (integral_wirtingerPartial_eq_zero_of_hasCompactSupport j (hu_smooth.of_le (by simp))
        hu_cpt).1
    have hdu : ∀ z, wirtingerPartial j u z =
        starRingEnd ℂ (ψg z) * ψφ z * w z +
        starRingEnd ℂ (g z) * wirtingerPartial j ψφ z * w z -
        starRingEnd ℂ (g z) * starRingEnd ℂ (z j) * ψφ z * w z := fun z ↦ by
      have hd1 : DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (g y)) z :=
        (hg_conj.differentiable (by simp)) z
      have hd2 : DifferentiableAt ℝ ψφ z := (hψφ_smooth.differentiable (by simp)) z
      have hdw : DifferentiableAt ℝ w z := (hw_smooth.differentiable (by simp)) z
      have hprod1 : wirtingerPartial j u z =
          (starRingEnd ℂ (g z) * ψφ z) • wirtingerPartial j w z +
            wirtingerPartial j (fun y ↦ starRingEnd ℂ (g y) * ψφ y) z • w z := by
        simpa only [wirtingerPartial_apply, smul_eq_mul, u] using
          TauCeti.wirtingerDeriv_smul_apply (c := fun y ↦ starRingEnd ℂ (g y) * ψφ y)
            (g := w) (hd1.mul hd2) hdw (EuclideanSpace.single j 1)
      have hprod2 : wirtingerPartial j (fun y ↦ starRingEnd ℂ (g y) * ψφ y) z =
          starRingEnd ℂ (g z) • wirtingerPartial j ψφ z +
            wirtingerPartial j (fun y ↦ starRingEnd ℂ (g y)) z • ψφ z := by
        simpa only [wirtingerPartial_apply, smul_eq_mul] using
          TauCeti.wirtingerDeriv_smul_apply (c := fun y ↦ starRingEnd ℂ (g y)) (g := ψφ)
            hd1 hd2 (EuclideanSpace.single j 1)
      rw [hprod1, hprod2, (wirtingerPartial_exp_neg_norm_sq j z).1,
        (wirtingerPartial_conj_comp j g z).1]
      simp only [smul_eq_mul]; ring
    have intA : Integrable (fun z ↦ starRingEnd ℂ (ψg z) * ψφ z * w z) :=
      (((hψg_conj.continuous.mul hψφ_smooth.continuous).mul
        hw_smooth.continuous)).integrable_of_hasCompactSupport hψφ_cpt.mul_left.mul_right
    have hwcwφ_smooth : ContDiff ℝ ∞ (fun z ↦ wirtingerPartial j ψφ z) :=
      contDiff_wirtingerPartial j hψφ_smooth
    have hwcwφ_cpt : HasCompactSupport (fun z ↦ wirtingerPartial j ψφ z) := by
      refine HasCompactSupport.of_support_subset_isCompact hcpt fun z hz ↦ ?_
      by_contra hnot
      have h0 : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hψ0 : ψφ =ᶠ[𝓝 z] 0 := by
        filter_upwards [h0.eventually_nhds] with y (hy : φ =ᶠ[𝓝 y] 0)
        rw [show ψφ y = conjWirtingerPartial j φ y from rfl, conjWirtingerPartial_apply,
          hy.conjWirtingerDeriv_eq]; simp
      have hw0 : wirtingerPartial j ψφ z = 0 := by
        rw [wirtingerPartial_apply, hψ0.wirtingerDeriv_eq]; simp
      exact hz hw0
    have intB : Integrable (fun z ↦ starRingEnd ℂ (g z) *
        (-wirtingerPartial j ψφ z + starRingEnd ℂ (z j) * ψφ z) * w z) :=
      ((hg_conj.continuous.mul ((hwcwφ_smooth.continuous.neg).add
          ((hz_cont j).mul hψφ_smooth.continuous))).mul
        hw_smooth.continuous).integrable_of_hasCompactSupport
          ((hwcwφ_cpt.neg.add hψφ_cpt.mul_left).mul_left.mul_right)
    have hIBP1 : (∫ z, starRingEnd ℂ (g z) * (-wirtingerPartial j ψφ z +
          starRingEnd ℂ (z j) * ψφ z) * w z) =
        ∫ z, starRingEnd ℂ (ψg z) * ψφ z * w z := by
      have heq : (fun z ↦ starRingEnd ℂ (ψg z) * ψφ z * w z -
          starRingEnd ℂ (g z) * (-wirtingerPartial j ψφ z + starRingEnd ℂ (z j) * ψφ z) * w z) =
          fun z ↦ wirtingerPartial j u z := by
        ext z; rw [hdu z]; ring
      have hsub : (∫ z, starRingEnd ℂ (ψg z) * ψφ z * w z) -
          (∫ z, starRingEnd ℂ (g z) * (-wirtingerPartial j ψφ z +
            starRingEnd ℂ (z j) * ψφ z) * w z) = 0 := by
        rw [← integral_sub intA intB]; simp_rw [heq]; exact hu0
      exact (sub_eq_zero.mp hsub).symm
    let v : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ starRingEnd ℂ (ψg z) * φ z * w z
    have hv_smooth : ContDiff ℝ ∞ v := (hψg_conj.mul hφ).mul hw_smooth
    have hv_cpt : HasCompactSupport v := hcpt.mul_left.mul_right
    have hv0 : (∫ z, conjWirtingerPartial j v z) = 0 :=
      (integral_wirtingerPartial_eq_zero_of_hasCompactSupport j (hv_smooth.of_le (by simp))
        hv_cpt).2
    have hdv : ∀ z, conjWirtingerPartial j v z =
        starRingEnd ℂ (wirtingerPartial j ψg z) * φ z * w z +
        starRingEnd ℂ (ψg z) * ψφ z * w z -
        starRingEnd ℂ (ψg z) * z j * φ z * w z := fun z ↦ by
      have hd1 : DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (ψg y)) z :=
        (hψg_conj.differentiable (by simp)) z
      have hd2 : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)) z
      have hdw : DifferentiableAt ℝ w z := (hw_smooth.differentiable (by simp)) z
      have hprod1 : conjWirtingerPartial j v z =
          (starRingEnd ℂ (ψg z) * φ z) • conjWirtingerPartial j w z +
            conjWirtingerPartial j (fun y ↦ starRingEnd ℂ (ψg y) * φ y) z • w z := by
        simpa only [conjWirtingerPartial_apply, smul_eq_mul, v] using
          TauCeti.conjWirtingerDeriv_smul_apply (c := fun y ↦ starRingEnd ℂ (ψg y) * φ y)
            (g := w) (hd1.mul hd2) hdw (EuclideanSpace.single j 1)
      have hprod2 : conjWirtingerPartial j (fun y ↦ starRingEnd ℂ (ψg y) * φ y) z =
          starRingEnd ℂ (ψg z) • ψφ z +
            conjWirtingerPartial j (fun y ↦ starRingEnd ℂ (ψg y)) z • φ z := by
        simpa only [conjWirtingerPartial_apply, smul_eq_mul, ψφ] using
          TauCeti.conjWirtingerDeriv_smul_apply (c := fun y ↦ starRingEnd ℂ (ψg y)) (g := φ)
            hd1 hd2 (EuclideanSpace.single j 1)
      rw [hprod1, hprod2, (wirtingerPartial_exp_neg_norm_sq j z).2,
        (wirtingerPartial_conj_comp j ψg z).2]
      simp only [smul_eq_mul]; ring
    have hwcwg_smooth : ContDiff ℝ ∞ (fun z ↦ wirtingerPartial j ψg z) :=
      contDiff_wirtingerPartial j hψg_smooth
    have intC : Integrable (fun z ↦
        starRingEnd ℂ (-wirtingerPartial j ψg z + starRingEnd ℂ (z j) * ψg z) * φ z * w z) :=
      (((Complex.conjCLE.continuous.comp ((hwcwg_smooth.continuous.neg).add
        ((hz_cont j).mul hψg_smooth.continuous))).mul hφ.continuous)).mul
        hw_smooth.continuous |>.integrable_of_hasCompactSupport (hcpt.mul_left.mul_right)
    have hIBP2 : (∫ z, starRingEnd ℂ (ψg z) * ψφ z * w z) =
        ∫ z, starRingEnd ℂ (-wirtingerPartial j ψg z + starRingEnd ℂ (z j) * ψg z) *
          φ z * w z := by
      have heq : (fun z ↦ starRingEnd ℂ (ψg z) * ψφ z * w z -
          starRingEnd ℂ (-wirtingerPartial j ψg z + starRingEnd ℂ (z j) * ψg z) * φ z * w z) =
          fun z ↦ conjWirtingerPartial j v z := by
        ext z; rw [hdv z]; simp only [map_add, map_neg, map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply]; ring
      have hsub : (∫ z, starRingEnd ℂ (ψg z) * ψφ z * w z) -
          (∫ z, starRingEnd ℂ (-wirtingerPartial j ψg z + starRingEnd ℂ (z j) * ψg z) *
            φ z * w z) = 0 := by
        rw [← integral_sub intA intC]; simp_rw [heq]; exact hv0
      exact sub_eq_zero.mp hsub
    exact hIBP1.trans hIBP2
  have hint_L : ∀ j : Fin n, Integrable (fun z ↦ starRingEnd ℂ (g z) *
      (-wirtingerPartial j (conjWirtingerPartial j φ) z +
        starRingEnd ℂ (z j) * conjWirtingerPartial j φ z) * w z) := fun j ↦ by
    have hψφ_smooth : ContDiff ℝ ∞ (conjWirtingerPartial j φ) := contDiff_conjWirtingerPartial j hφ
    have hwcwφ_cont : Continuous (fun z ↦ wirtingerPartial j (conjWirtingerPartial j φ) z) :=
      (contDiff_wirtingerPartial j hψφ_smooth).continuous
    refine ((hg_conj.continuous.mul ((hwcwφ_cont.neg).add
      ((hz_cont j).mul hψφ_smooth.continuous))).mul
      hw_smooth.continuous).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact hcpt fun z hz ↦ ?_).mul_left.mul_right)
    by_contra hnot
    have h0 : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hψ0 : conjWirtingerPartial j φ =ᶠ[𝓝 z] 0 := by
      filter_upwards [h0.eventually_nhds] with y (hy : φ =ᶠ[𝓝 y] 0)
      rw [conjWirtingerPartial_apply, hy.conjWirtingerDeriv_eq]; simp
    have hw0 : wirtingerPartial j (conjWirtingerPartial j φ) z = 0 := by
      rw [wirtingerPartial_apply, hψ0.wirtingerDeriv_eq]; simp
    have hψz : conjWirtingerPartial j φ z = 0 := hψ0.self_of_nhds
    simp only [Function.mem_support, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, hw0, hψz,
      neg_zero, mul_zero, add_zero, ne_eq, not_true_eq_false] at hz
  have hint_R : ∀ j : Fin n, Integrable (fun z ↦
      starRingEnd ℂ (-wirtingerPartial j (conjWirtingerPartial j g) z +
        starRingEnd ℂ (z j) * conjWirtingerPartial j g z) * φ z * w z) := fun j ↦ by
    have hψg_smooth : ContDiff ℝ ∞ (conjWirtingerPartial j g) := contDiff_conjWirtingerPartial j hg
    have hwcwg_cont : Continuous (fun z ↦ wirtingerPartial j (conjWirtingerPartial j g) z) :=
      (contDiff_wirtingerPartial j hψg_smooth).continuous
    exact (((Complex.conjCLE.continuous.comp ((hwcwg_cont.neg).add
      ((hz_cont j).mul hψg_smooth.continuous))).mul hφ.continuous).mul
      hw_smooth.continuous).integrable_of_hasCompactSupport hcpt.mul_left.mul_right
  simp_rw [integral_complexGaussianMeasure_complex, magneticLaplacianDiff_apply]
  have hsum_L : (fun z ↦ starRingEnd ℂ (g z) *
      (-(∑ j : Fin n, wirtingerPartial j (conjWirtingerPartial j φ) z) +
        ∑ j : Fin n, starRingEnd ℂ (z j) * conjWirtingerPartial j φ z) *
      (Real.exp (-‖z‖ ^ 2) : ℂ)) =
      fun z ↦ ∑ j : Fin n, starRingEnd ℂ (g z) *
        (-wirtingerPartial j (conjWirtingerPartial j φ) z +
          starRingEnd ℂ (z j) * conjWirtingerPartial j φ z) * w z := by
    ext z; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have hsum_R : (fun z ↦ starRingEnd ℂ
      (-(∑ j : Fin n, wirtingerPartial j (conjWirtingerPartial j g) z) +
        ∑ j : Fin n, starRingEnd ℂ (z j) * conjWirtingerPartial j g z) *
      φ z * (Real.exp (-‖z‖ ^ 2) : ℂ)) =
      fun z ↦ ∑ j : Fin n, starRingEnd ℂ
        (-wirtingerPartial j (conjWirtingerPartial j g) z +
          starRingEnd ℂ (z j) * conjWirtingerPartial j g z) * φ z * w z := by
    ext z; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, map_sum, Finset.sum_mul,
      Finset.sum_mul]
  rw [hsum_L, hsum_R, integral_finset_sum' Finset.univ (fun j _ ↦ hint_L j),
    integral_finset_sum' Finset.univ (fun j _ ↦ hint_R j)]
  exact Finset.sum_congr rfl fun j _ ↦ hcoord j

/-! #### Core Extension, Cutoff Approximation, and Essential Self-Adjointness -/

private lemma inner_complexHermiteHilbertBasis_magneticLaplacianCore {n : ℕ}
    (p : (Fin n → ℕ) × (Fin n → ℕ)) (f : (magneticLaplacianCore n).domain) :
    ⟪complexHermiteHilbertBasis n p, magneticLaplacianCore n f⟫_ℂ =
      ((∑ j : Fin n, p.2 j : ℕ) : ℂ) * ⟪complexHermiteHilbertBasis n p, f.1⟫_ℂ := by
  obtain ⟨φ, hφ, hcpt, hae⟩ := f.2
  rw [L2.inner_def]
  have hL : (fun z ↦ inner ℂ ((complexHermiteHilbertBasis n p : _ → ℂ) z)
        ((magneticLaplacianCore n f : _ → ℂ) z)) =ᵐ[complexGaussianMeasure n]
      fun z ↦ starRingEnd ℂ (complexHermiteFun p.1 p.2 z) * magneticLaplacianDiff φ z := by
    filter_upwards [coeFn_complexHermiteHilbertBasis p,
      coeFn_magneticLaplacianCore_of_rep f hφ hcpt hae] with z hz1 hz2
    rw [hz1, hz2, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hL,
    integral_conj_mul_magneticLaplacianDiff_symm (contDiff_complexHermiteFun p.1 p.2) hφ hcpt]
  simp_rw [magneticLaplacianDiff_complexHermiteFun, Pi.smul_apply, smul_eq_mul, map_mul,
    Complex.conj_natCast, mul_assoc]
  rw [integral_const_mul, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_complexHermiteHilbertBasis p, hae] with z hz1 hz2
  rw [hz1, hz2, RCLike.inner_apply, mul_comm]

/-- `magneticLaplacianCore n` is a symmetric restriction of the self-adjoint
`magneticLaplacian n`. -/
theorem magneticLaplacianCore_le_magneticLaplacian (n : ℕ) :
    magneticLaplacianCore n ≤ magneticLaplacian n := by
  have hhe : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      ∃ h : complexHermiteHilbertBasis n p ∈ (magneticLaplacian n).domain,
        magneticLaplacian n ⟨complexHermiteHilbertBasis n p, h⟩ =
          (((∑ j : Fin n, p.2 j : ℕ) : ℝ) : ℂ) • complexHermiteHilbertBasis n p := fun p ↦
    ⟨complexHermiteHilbertBasis_mem_magneticLaplacian_domain p, by
      simpa using magneticLaplacian_complexHermiteHilbertBasis p⟩
  have hdom : (magneticLaplacianCore n).domain ≤ (magneticLaplacian n).domain := fun f hf ↦ by
    rw [LinearPMap.mem_domain_iff_summable_sq_mul_norm_sq_of_hilbertBasis
      (isSelfAdjoint_magneticLaplacian n) (complexHermiteHilbertBasis n) hhe f]
    have hparseval : Summable fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
        ‖⟪complexHermiteHilbertBasis n p, magneticLaplacianCore n ⟨f, hf⟩⟫_ℂ‖ ^ 2 := by
      have hmem := (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by norm_num)).mp
        (lp.memℓp ((complexHermiteHilbertBasis n).repr (magneticLaplacianCore n ⟨f, hf⟩)))
      simpa [HilbertBasis.repr_apply_apply, Real.rpow_two] using hmem
    refine hparseval.congr fun p ↦ ?_
    rw [inner_complexHermiteHilbertBasis_magneticLaplacianCore p ⟨f, hf⟩, norm_mul, mul_pow,
      Complex.norm_natCast]
  refine ⟨hdom, fun f g hfg ↦ ?_⟩
  apply (complexHermiteHilbertBasis n).repr.injective
  ext p
  simp only [HilbertBasis.repr_apply_apply]
  have hsymm : ⟪complexHermiteHilbertBasis n p, magneticLaplacian n g⟫_ℂ =
      ⟪magneticLaplacian n ⟨complexHermiteHilbertBasis n p,
          complexHermiteHilbertBasis_mem_magneticLaplacian_domain p⟩, g.1⟫_ℂ :=
    ((isSelfAdjoint_magneticLaplacian n).isFormalAdjoint
      ⟨complexHermiteHilbertBasis n p, complexHermiteHilbertBasis_mem_magneticLaplacian_domain p⟩
      g).symm
  rw [inner_complexHermiteHilbertBasis_magneticLaplacianCore p f, hsymm,
    magneticLaplacian_complexHermiteHilbertBasis p, inner_smul_left, hfg]
  simp

private lemma memLp_one_add_norm_sq_pow (n D : ℕ) :
    MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ (1 + ‖z‖ ^ 2) ^ D) 2 (complexGaussianMeasure n) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hconst : (fun z : EuclideanSpace ℂ (Fin 0) ↦ (1 + ‖z‖ ^ 2) ^ D) = fun _ ↦ 1 := by
      ext z; simp [Subsingleton.elim z 0]
    rw [hconst]
    exact memLp_const (1 : ℝ)
  have : NeZero n := ⟨hn0⟩
  rw [memLp_two_complexGaussianMeasure_iff]
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  have hbound : ∀ z : EuclideanSpace ℂ (Fin n),
      ‖Real.exp (-‖z‖ ^ 2 / 2) • (1 + ‖z‖ ^ 2) ^ D‖ ^ 2 ≤
        (2 : ℝ) ^ (2 * D) * (Real.exp (-‖z‖ ^ 2) +
          Real.exp (-‖z‖ ^ 2) * (‖z‖ ^ 2) ^ (2 * D)) := fun z ↦ by
    have hexp : (Real.exp (-‖z‖ ^ 2 / 2)) ^ 2 = Real.exp (-‖z‖ ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hpoly : (1 + ‖z‖ ^ 2) ^ (2 * D) ≤ (2 : ℝ) ^ (2 * D) * (1 + (‖z‖ ^ 2) ^ (2 * D)) := by
      rcases le_total (‖z‖ ^ 2) 1 with hz | hz
      · calc (1 + ‖z‖ ^ 2) ^ (2 * D) ≤ (1 + 1) ^ (2 * D) := by gcongr
          _ = (2 : ℝ) ^ (2 * D) * 1 := by ring
          _ ≤ (2 : ℝ) ^ (2 * D) * (1 + (‖z‖ ^ 2) ^ (2 * D)) := by
              gcongr; linarith [pow_nonneg (sq_nonneg ‖z‖) (2 * D)]
      · calc (1 + ‖z‖ ^ 2) ^ (2 * D) ≤ (‖z‖ ^ 2 + ‖z‖ ^ 2) ^ (2 * D) := by gcongr
          _ = (2 : ℝ) ^ (2 * D) * (‖z‖ ^ 2) ^ (2 * D) := by rw [← two_mul, mul_pow]
          _ ≤ (2 : ℝ) ^ (2 * D) * (1 + (‖z‖ ^ 2) ^ (2 * D)) := by gcongr; linarith
    rw [smul_eq_mul, Real.norm_of_nonneg (by positivity), mul_pow, hexp, ← pow_mul, mul_comm D 2]
    calc Real.exp (-‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ (2 * D)
        ≤ Real.exp (-‖z‖ ^ 2) * ((2 : ℝ) ^ (2 * D) * (1 + (‖z‖ ^ 2) ^ (2 * D))) := by gcongr
      _ = _ := by ring
  have hint_maj : Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦
      Real.exp (-‖z‖ ^ 2) + Real.exp (-‖z‖ ^ 2) * (‖z‖ ^ 2) ^ (2 * D)) volume := by
    refine (integrable_exp_neg_norm_sq n).add ?_
    rw [integrable_radial_norm_sq_iff (n := n) (h := fun s ↦ Real.exp (-s) * s ^ (2 * D))]
    have hcongr : Set.EqOn (fun s : ℝ ↦ s ^ ((n : ℝ) - 1) * (Real.exp (-s) * s ^ (2 * D)))
        (fun s : ℝ ↦ s ^ ((n : ℝ) - 1 + (2 * D : ℕ)) * Real.exp (-s)) (Set.Ioi 0) :=
      fun s (hs : 0 < s) ↦ by
        dsimp only
        rw [Real.rpow_add hs, Real.rpow_natCast]; ring
    exact (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := (n : ℝ) - 1 + (2 * D : ℕ))
      (by linarith [(Nat.cast_pos (α := ℝ)).mpr (NeZero.pos n),
        Nat.cast_nonneg (α := ℝ) (2 * D)])
      (zero_lt_one : (0 : ℝ) < 1)).congr_fun
      (fun s hs ↦ by simpa [Real.rpow_one] using (hcongr hs).symm)
      measurableSet_Ioi
  exact (hint_maj.const_mul ((2 : ℝ) ^ (2 * D))).mono' (by fun_prop)
    (Eventually.of_forall fun z ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using hbound z)

private lemma poly_growth_monomial1D (p q : ℕ) :
    ∀ z : ℂ, ‖z ^ p * (starRingEnd ℂ z) ^ q‖ ≤ (1 + ‖z‖ ^ 2) ^ (p + q) ∧
      ‖fderiv ℝ (fun w : ℂ ↦ w ^ p * (starRingEnd ℂ w) ^ q) z‖ ≤
        ((p + q : ℕ) : ℝ) * (1 + ‖z‖ ^ 2) ^ (p + q) := fun z ↦ by
  have h1z : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
  have h1ge : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
  constructor
  · rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add]
    exact pow_le_pow_left₀ (norm_nonneg _) h1z (p + q)
  · have hfd1 : HasFDerivAt (fun w : ℂ ↦ w ^ p)
        (((p : ℕ) * z ^ (p - 1)) • (ContinuousLinearMap.id ℝ ℂ)) z := by
      refine ((hasDerivAt_pow p z).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
      ext v
      simp [mul_comm]
    have hfd2 : HasFDerivAt (fun w : ℂ ↦ (starRingEnd ℂ w) ^ q)
        (((q : ℕ) * (starRingEnd ℂ z) ^ (q - 1)) •
          (Complex.conjCLE.toContinuousLinearMap)) z := by
      have hc := ((hasDerivAt_pow q (starRingEnd ℂ z)).hasFDerivAt.restrictScalars ℝ).comp z
        Complex.conjCLE.hasFDerivAt
      refine hc.congr_fderiv ?_
      ext v
      simp [mul_comm]
    have hmul := hfd1.mul hfd2
    change ‖fderiv ℝ ((fun w : ℂ ↦ w ^ p) * fun w ↦ (starRingEnd ℂ w) ^ q) z‖ ≤ _
    rw [hmul.fderiv]
    refine (ContinuousLinearMap.opNorm_add_le _ _).trans ?_
    have hnorm1 : ‖z ^ p • (((q : ℕ) * (starRingEnd ℂ z) ^ (q - 1)) •
        Complex.conjCLE.toContinuousLinearMap)‖ ≤
        (q : ℝ) * (1 + ‖z‖ ^ 2) ^ (p + q) := by
      refine (norm_smul_le _ _).trans ?_
      refine ((mul_le_mul_of_nonneg_left (norm_smul_le _ _) (norm_nonneg _))).trans ?_
      have hconj_le : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
      rw [norm_pow, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_conj]
      calc ‖z‖ ^ p * ((q : ℝ) * ‖z‖ ^ (q - 1) * ‖Complex.conjCLE.toContinuousLinearMap‖)
          ≤ ‖z‖ ^ p * ((q : ℝ) * ‖z‖ ^ (q - 1) * 1) := by gcongr
        _ = (q : ℝ) * (‖z‖ ^ p * ‖z‖ ^ (q - 1)) := by ring
        _ ≤ (q : ℝ) * ((1 + ‖z‖ ^ 2) ^ p * (1 + ‖z‖ ^ 2) ^ (q - 1)) := by gcongr
        _ = (q : ℝ) * (1 + ‖z‖ ^ 2) ^ (p + (q - 1)) := by rw [← pow_add]
        _ ≤ (q : ℝ) * (1 + ‖z‖ ^ 2) ^ (p + q) := by
            gcongr; exact Nat.sub_le q 1
    have hnorm2 : ‖(starRingEnd ℂ z) ^ q • (((p : ℕ) * z ^ (p - 1)) •
        ContinuousLinearMap.id ℝ ℂ)‖ ≤
        (p : ℝ) * (1 + ‖z‖ ^ 2) ^ (p + q) := by
      refine (norm_smul_le _ _).trans ?_
      refine ((mul_le_mul_of_nonneg_left (norm_smul_le _ _) (norm_nonneg _))).trans ?_
      have hid_le : ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
      rw [norm_pow, Complex.norm_conj, norm_mul, Complex.norm_natCast, norm_pow]
      calc ‖z‖ ^ q * ((p : ℝ) * ‖z‖ ^ (p - 1) * ‖ContinuousLinearMap.id ℝ ℂ‖)
          ≤ ‖z‖ ^ q * ((p : ℝ) * ‖z‖ ^ (p - 1) * 1) := by gcongr
        _ = (p : ℝ) * (‖z‖ ^ (p - 1) * ‖z‖ ^ q) := by ring
        _ ≤ (p : ℝ) * ((1 + ‖z‖ ^ 2) ^ (p - 1) * (1 + ‖z‖ ^ 2) ^ q) := by gcongr
        _ = (p : ℝ) * (1 + ‖z‖ ^ 2) ^ ((p - 1) + q) := by rw [← pow_add]
        _ ≤ (p : ℝ) * (1 + ‖z‖ ^ 2) ^ (p + q) := by
            gcongr; exact Nat.sub_le p 1
    calc ‖z ^ p • (((q : ℕ) * (starRingEnd ℂ z) ^ (q - 1)) •
            Complex.conjCLE.toContinuousLinearMap)‖ +
          ‖(starRingEnd ℂ z) ^ q • (((p : ℕ) * z ^ (p - 1)) •
            ContinuousLinearMap.id ℝ ℂ)‖
        ≤ (q : ℝ) * (1 + ‖z‖ ^ 2) ^ (p + q) + (p : ℝ) * (1 + ‖z‖ ^ 2) ^ (p + q) :=
            add_le_add hnorm1 hnorm2
      _ = ((p + q : ℕ) : ℝ) * (1 + ‖z‖ ^ 2) ^ (p + q) := by push_cast; ring

private lemma poly_growth_complexHermiteFun1D (a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖complexHermiteFun1D a b z‖ ≤ C * (1 + ‖z‖ ^ 2) ^ (a + b) ∧
      ‖fderiv ℝ (complexHermiteFun1D a b) z‖ ≤ C * (1 + ‖z‖ ^ 2) ^ (a + b) := by
  let coeff : ℕ → ℂ := fun r ↦
    ((-1 : ℂ) ^ r * (r.factorial : ℂ) * (a.choose r : ℂ) * (b.choose r : ℂ)) /
      ((Real.sqrt (Real.pi * (a.factorial : ℝ) * (b.factorial : ℝ)) : ℝ) : ℂ)
  let C : ℝ := ∑ r ∈ Finset.range (min a b + 1), ‖coeff r‖ * (1 + ((a + b : ℕ) : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C, hC, fun z ↦ ?_⟩
  have h1ge : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
  have hf_eq : complexHermiteFun1D a b = fun w : ℂ ↦ ∑ r ∈ Finset.range (min a b + 1),
      coeff r * (w ^ (a - r) * (starRingEnd ℂ w) ^ (b - r)) := by
    ext w
    rw [complexHermiteFun1D_apply, complexHermite1D_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [coeff]; ring
  have hfd_eq : fderiv ℝ (complexHermiteFun1D a b) z = ∑ r ∈ Finset.range (min a b + 1),
      coeff r • fderiv ℝ (fun w : ℂ ↦ w ^ (a - r) * (starRingEnd ℂ w) ^ (b - r)) z := by
    rw [hf_eq, fderiv_fun_sum fun r _ ↦ by fun_prop]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change fderiv ℝ (fun w : ℂ ↦ coeff r • (w ^ (a - r) * (starRingEnd ℂ w) ^ (b - r))) z = _
    exact fderiv_const_smul (by fun_prop) (coeff r)
  constructor
  · rw [hf_eq]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [norm_mul]
    have hm := (poly_growth_monomial1D (a - r) (b - r) z).1
    have hpow : (1 + ‖z‖ ^ 2) ^ ((a - r) + (b - r)) ≤ (1 + ‖z‖ ^ 2) ^ (a + b) :=
      pow_le_pow_right₀ h1ge (by omega)
    calc ‖coeff r‖ * ‖z ^ (a - r) * (starRingEnd ℂ z) ^ (b - r)‖
        ≤ ‖coeff r‖ * (1 + ‖z‖ ^ 2) ^ (a + b) :=
          mul_le_mul_of_nonneg_left (hm.trans hpow) (norm_nonneg _)
      _ = ‖coeff r‖ * 1 * (1 + ‖z‖ ^ 2) ^ (a + b) := by ring
      _ ≤ ‖coeff r‖ * (1 + ((a + b : ℕ) : ℝ)) * (1 + ‖z‖ ^ 2) ^ (a + b) := by
          gcongr; linarith [Nat.cast_nonneg (α := ℝ) (a + b)]
  · rw [hfd_eq]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    refine (norm_smul_le _ _).trans ?_
    have hm := (poly_growth_monomial1D (a - r) (b - r) z).2
    have hpow : (1 + ‖z‖ ^ 2) ^ ((a - r) + (b - r)) ≤ (1 + ‖z‖ ^ 2) ^ (a + b) :=
      pow_le_pow_right₀ h1ge (by omega)
    have hdeg : (((a - r) + (b - r) : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (a - r) + (b - r) ≤ a + b)
    calc ‖coeff r‖ * ‖fderiv ℝ (fun w ↦ w ^ (a - r) * (starRingEnd ℂ w) ^ (b - r)) z‖
        ≤ ‖coeff r‖ * ((((a - r) + (b - r) : ℕ) : ℝ) * (1 + ‖z‖ ^ 2) ^ (a + b)) := by
          gcongr; exact hm.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
      _ ≤ ‖coeff r‖ * (1 + ((a + b : ℕ) : ℝ)) * (1 + ‖z‖ ^ 2) ^ (a + b) := by
          have h1 : (((a - r) + (b - r) : ℕ) : ℝ) ≤ 1 + ((a + b : ℕ) : ℝ) := by linarith
          calc ‖coeff r‖ * ((((a - r) + (b - r) : ℕ) : ℝ) * (1 + ‖z‖ ^ 2) ^ (a + b))
              = ‖coeff r‖ * (((a - r) + (b - r) : ℕ) : ℝ) * (1 + ‖z‖ ^ 2) ^ (a + b) := by ring
            _ ≤ ‖coeff r‖ * (1 + ((a + b : ℕ) : ℝ)) * (1 + ‖z‖ ^ 2) ^ (a + b) := by gcongr

private lemma poly_growth_complexHermiteFun {n : ℕ} (α β : Fin n → ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ z : EuclideanSpace ℂ (Fin n),
      ‖complexHermiteFun α β z‖ ≤ C * (1 + ‖z‖ ^ 2) ^ D ∧
        ‖fderiv ℝ (complexHermiteFun α β) z‖ ≤ C * (1 + ‖z‖ ^ 2) ^ D := by
  classical
  have hcoord : ∀ j : Fin n, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∃ Dj : ℕ,
      ∀ z : EuclideanSpace ℂ (Fin n),
        ‖complexHermiteFun1D (α j) (β j) (z j)‖ ≤ Cj * (1 + ‖z‖ ^ 2) ^ Dj ∧
          ‖fderiv ℝ (fun w : EuclideanSpace ℂ (Fin n) ↦
            complexHermiteFun1D (α j) (β j) (w j)) z‖ ≤ Cj * (1 + ‖z‖ ^ 2) ^ Dj := fun j ↦ by
    obtain ⟨Cj, hCj, hbd⟩ := poly_growth_complexHermiteFun1D (α j) (β j)
    refine ⟨Cj, hCj, α j + β j, fun z ↦ ?_⟩
    have h1j : 1 + ‖z j‖ ^ 2 ≤ 1 + ‖z‖ ^ 2 := by
      gcongr; exact PiLp.norm_apply_le z j
    have hpow : (1 + ‖z j‖ ^ 2) ^ (α j + β j) ≤ (1 + ‖z‖ ^ 2) ^ (α j + β j) :=
      pow_le_pow_left₀ (by positivity) h1j _
    let π : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ := (EuclideanSpace.proj j).restrictScalars ℝ
    have hπ_le : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [π] using PiLp.norm_apply_le v j
    have hf : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦
        complexHermiteFun1D (α j) (β j) (w j))
        ((fderiv ℝ (complexHermiteFun1D (α j) (β j)) (z j)).comp π) z :=
      ((contDiff_complexHermiteFun1D (α j) (β j)).differentiable (by simp) (z j)).hasFDerivAt.comp
        z π.hasFDerivAt
    refine ⟨(hbd (z j)).1.trans (mul_le_mul_of_nonneg_left hpow hCj), ?_⟩
    rw [hf.fderiv]
    calc ‖(fderiv ℝ (complexHermiteFun1D (α j) (β j)) (z j)).comp π‖
        ≤ ‖fderiv ℝ (complexHermiteFun1D (α j) (β j)) (z j)‖ * ‖π‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (Cj * (1 + ‖z j‖ ^ 2) ^ (α j + β j)) * 1 := by
          gcongr; exact (hbd (z j)).2
      _ ≤ Cj * (1 + ‖z‖ ^ 2) ^ (α j + β j) := by rw [mul_one]; gcongr
  choose Cj hCj Dj hDj using hcoord
  suffices hfin : ∀ s : Finset (Fin n), ∃ (Cs : ℝ) (Ds : ℕ), 0 ≤ Cs ∧
      ∀ z : EuclideanSpace ℂ (Fin n),
        ‖∏ j ∈ s, complexHermiteFun1D (α j) (β j) (z j)‖ ≤ Cs * (1 + ‖z‖ ^ 2) ^ Ds ∧
          ‖fderiv ℝ (fun w ↦ ∏ j ∈ s, complexHermiteFun1D (α j) (β j) (w j)) z‖ ≤
            Cs * (1 + ‖z‖ ^ 2) ^ Ds by
    obtain ⟨C, D, hC, hbd⟩ := hfin Finset.univ
    exact ⟨C, D, hC, fun z ↦ by simpa only [complexHermiteFun_def] using hbd z⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, 0, zero_le_one, fun z ↦ ?_⟩
    simp
  | insert a s ha ih =>
    obtain ⟨Cs, Ds, hCs, hih⟩ := ih
    have hCja : 0 ≤ Cj a := hCj a
    refine ⟨(Cj a + 1) * (Cs + 1) * 2, Dj a + Ds, by positivity, fun z ↦ ?_⟩
    let fa : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ complexHermiteFun1D (α a) (β a) (w a)
    let gs : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ ∏ j ∈ s, complexHermiteFun1D (α j) (β j) (w j)
    have hfa_diff : DifferentiableAt ℝ fa z := by
      let π : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ := (EuclideanSpace.proj a).restrictScalars ℝ
      exact ((contDiff_complexHermiteFun1D (α a) (β a)).differentiable (by simp) _).comp z
        π.differentiableAt
    have hgs_diff : DifferentiableAt ℝ gs z := by
      have hsub : ∀ t : Finset (Fin n), DifferentiableAt ℝ
          (fun w : EuclideanSpace ℂ (Fin n) ↦
            ∏ j ∈ t, complexHermiteFun1D (α j) (β j) (w j)) z := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
          have h1 : DifferentiableAt ℝ (fun w : EuclideanSpace ℂ (Fin n) ↦
              complexHermiteFun1D (α b) (β b) (w b)) z := by
            let π : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
              (EuclideanSpace.proj b).restrictScalars ℝ
            exact ((contDiff_complexHermiteFun1D (α b) (β b)).differentiable (by simp) _).comp
              z π.differentiableAt
          have hmul : (fun w : EuclideanSpace ℂ (Fin n) ↦
              ∏ j ∈ insert b t, complexHermiteFun1D (α j) (β j) (w j)) =
              (fun w ↦ complexHermiteFun1D (α b) (β b) (w b) *
                ∏ j ∈ t, complexHermiteFun1D (α j) (β j) (w j)) := by
            ext w; exact Finset.prod_insert hb
          rw [hmul]
          exact h1.mul iht
      exact hsub s
    have hfa_bd := hDj a z
    have hgs_bd := hih z
    have hprod_eq : (fun w ↦ ∏ j ∈ insert a s, complexHermiteFun1D (α j) (β j) (w j)) =
        fa * gs := by
      ext w; exact Finset.prod_insert ha
    constructor
    · rw [Finset.prod_insert ha]
      change ‖fa z * gs z‖ ≤ _
      rw [norm_mul]
      have hcoef : Cj a * Cs ≤ (Cj a + 1) * (Cs + 1) * 2 := by nlinarith [hCja, hCs]
      calc ‖fa z‖ * ‖gs z‖
          ≤ (Cj a * (1 + ‖z‖ ^ 2) ^ (Dj a)) * (Cs * (1 + ‖z‖ ^ 2) ^ Ds) :=
            mul_le_mul hfa_bd.1 hgs_bd.1 (norm_nonneg _) (by positivity)
        _ = (Cj a * Cs) * (1 + ‖z‖ ^ 2) ^ (Dj a + Ds) := by rw [pow_add]; ring
        _ ≤ ((Cj a + 1) * (Cs + 1) * 2) * (1 + ‖z‖ ^ 2) ^ (Dj a + Ds) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
    · rw [hprod_eq]
      have hmul := hfa_diff.hasFDerivAt.mul hgs_diff.hasFDerivAt
      rw [hmul.fderiv]
      refine (ContinuousLinearMap.opNorm_add_le _ _).trans ?_
      have hb1 : ‖fa z • fderiv ℝ gs z‖ ≤ Cj a * Cs * (1 + ‖z‖ ^ 2) ^ (Dj a + Ds) := by
        refine (norm_smul_le _ _).trans ?_
        calc ‖fa z‖ * ‖fderiv ℝ gs z‖
            ≤ (Cj a * (1 + ‖z‖ ^ 2) ^ (Dj a)) * (Cs * (1 + ‖z‖ ^ 2) ^ Ds) :=
              mul_le_mul hfa_bd.1 hgs_bd.2 (norm_nonneg _) (by positivity)
          _ = Cj a * Cs * (1 + ‖z‖ ^ 2) ^ (Dj a + Ds) := by rw [pow_add]; ring
      have hb2 : ‖gs z • fderiv ℝ fa z‖ ≤ Cj a * Cs * (1 + ‖z‖ ^ 2) ^ (Dj a + Ds) := by
        refine (norm_smul_le _ _).trans ?_
        calc ‖gs z‖ * ‖fderiv ℝ fa z‖
            ≤ (Cs * (1 + ‖z‖ ^ 2) ^ Ds) * (Cj a * (1 + ‖z‖ ^ 2) ^ (Dj a)) :=
              mul_le_mul hgs_bd.1 hfa_bd.2 (norm_nonneg _) (by positivity)
          _ = Cj a * Cs * (1 + ‖z‖ ^ 2) ^ (Dj a + Ds) := by rw [add_comm (Dj a) Ds, pow_add]; ring
      have hcoef : 2 * (Cj a * Cs) ≤ (Cj a + 1) * (Cs + 1) * 2 := by nlinarith [hCja, hCs]
      calc ‖fa z • fderiv ℝ gs z‖ + ‖gs z • fderiv ℝ fa z‖
          ≤ (2 * (Cj a * Cs)) * (1 + ‖z‖ ^ 2) ^ (Dj a + Ds) := by linarith
        _ ≤ ((Cj a + 1) * (Cs + 1) * 2) * (1 + ‖z‖ ^ 2) ^ (Dj a + Ds) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)

private lemma complexHermiteHilbertBasis_mem_closure_core_with_seq {n : ℕ}
    (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    (complexHermiteHilbertBasis n p ∈
        _root_.closure ((magneticLaplacianCore n).domain : Set _)) ∧
      ∃ h : complexHermiteHilbertBasis n p ∈ (magneticLaplacianCore n).closure.domain,
        (magneticLaplacianCore n).closure ⟨complexHermiteHilbertBasis n p, h⟩ =
          ((∑ j : Fin n, p.2 j : ℕ) : ℂ) • complexHermiteHilbertBasis n p := by
  let h_fun : EuclideanSpace ℂ (Fin n) → ℂ := complexHermiteFun p.1 p.2
  have hh_smooth : ContDiff ℝ ∞ h_fun := contDiff_complexHermiteFun p.1 p.2
  obtain ⟨C, D, hC_nn, hbd⟩ := poly_growth_complexHermiteFun p.1 p.2
  obtain ⟨Cχ, hχ_ex⟩ := TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le
    (E := EuclideanSpace ℂ (Fin n))
  choose χ hχ_smooth hχ_cpt hχ_one hχ_zero hχ_df hχ_lap hχ_icc using
    fun k : ℕ ↦ hχ_ex ((k : ℝ) + 1) (by positivity)
  let φ : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun k z ↦ (χ k z : ℝ) • h_fun z
  have hφ_smooth : ∀ k : ℕ, ContDiff ℝ ∞ (φ k) := fun k ↦
    (Complex.ofRealCLM.contDiff.comp (hχ_smooth k)).smul hh_smooth
  have hφ_cpt : ∀ k : ℕ, HasCompactSupport (φ k) := fun k ↦
    (hχ_cpt k).comp_left (Complex.ofReal_zero) |>.smul_right
  have hφ_mem : ∀ k : ℕ, MemLp (φ k) 2 (complexGaussianMeasure n) := fun k ↦
    memLp_of_contDiff_hasCompactSupport (hφ_smooth k).continuous (hφ_cpt k)
  let u : ℕ → Lp ℂ 2 (complexGaussianMeasure n) := fun k ↦ (hφ_mem k).toLp (φ k)
  have hu_dom : ∀ k : ℕ, u k ∈ (magneticLaplacianCore n).domain := fun k ↦
    ⟨φ k, hφ_smooth k, hφ_cpt k, (hφ_mem k).coeFn_toLp⟩
  let lam : ℂ := ((∑ j : Fin n, p.2 j : ℕ) : ℂ)
  have hmem_dom : ∀ f ∈ (magneticLaplacianCore n).domain,
      f ∈ (magneticLaplacianCore n).closure.domain :=
    fun f hf ↦ (magneticLaplacianCore n).le_closure.1 hf
  have hcl : (magneticLaplacianCore n).IsClosable :=
    (isSelfAdjoint_magneticLaplacian n).isClosed.isClosable.leIsClosable
      (magneticLaplacianCore_le_magneticLaplacian n)
  let b_dom : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ (1 + ‖z‖ ^ 2) ^ (D + 1)
  have hb_mem : MemLp b_dom 2 (complexGaussianMeasure n) := memLp_one_add_norm_sq_pow n (D + 1)
  let Ctot : ℝ := max (C + (1 + ‖lam‖) * C + 4 * (max Cχ 0 + 1) * (C + 1)) 1
  have hCtot_pos : 0 ≤ Ctot := by positivity
  let Cnn : NNReal := ⟨Ctot, hCtot_pos⟩
  have hC_coe : (Cnn : ℝ≥0∞) = ENNReal.ofReal Ctot :=
    (ENNReal.ofReal_eq_coe_nnreal hCtot_pos).symm
  have h1le : ∀ z : EuclideanSpace ℂ (Fin n), (1 + ‖z‖ ^ 2) ^ D ≤ b_dom z := fun z ↦ by
    exact pow_le_pow_right₀ (by linarith [sq_nonneg ‖z‖]) (Nat.le_succ D)
  have hz_le : ∀ z : EuclideanSpace ℂ (Fin n),
      ‖z‖ * (1 + ‖z‖ ^ 2) ^ D ≤ b_dom z := fun z ↦ by
    have h1 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
    calc ‖z‖ * (1 + ‖z‖ ^ 2) ^ D ≤ (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ D := by gcongr
      _ = (1 + ‖z‖ ^ 2) ^ (D + 1) := by ring
  have hu_tend : Tendsto u atTop (𝓝 (complexHermiteHilbertBasis n p)) := by
    rw [complexHermiteHilbertBasis_eq_toLp]
    change Tendsto u atTop (𝓝 ((memLp_complexHermiteFun p.1 p.2).toLp h_fun))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have heLp : Tendsto (fun k ↦ eLpNorm (φ k - h_fun) 2 (complexGaussianMeasure n)) atTop
        (𝓝 0) := by
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := complexGaussianMeasure n)
        (by norm_num) (Eventually.of_forall fun k ↦ (hφ_mem k).aestronglyMeasurable) hb_mem
        (C := Cnn) (Eventually.of_forall fun k ↦ Eventually.of_forall fun z ↦ ?_)
        (Eventually.of_forall fun z ↦ ?_)
      · have hsub : φ k z - h_fun z = ((χ k z - 1 : ℝ) : ℂ) * h_fun z := by
          simp only [φ, Complex.real_smul]; push_cast; ring
        have hχ1 : |χ k z - 1| ≤ 1 := by
          have ⟨h0, h1⟩ := hχ_icc k z
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [hC_coe, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hCtot_pos, hsub, norm_mul,
          Complex.norm_real, Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_of_nonneg (show 0 ≤ b_dom z by positivity)]
        calc |χ k z - 1| * ‖h_fun z‖
            ≤ 1 * (C * (1 + ‖z‖ ^ 2) ^ D) :=
              mul_le_mul hχ1 (hbd z).1 (norm_nonneg _) zero_le_one
          _ = C * (1 + ‖z‖ ^ 2) ^ D := one_mul _
          _ ≤ Ctot * b_dom z :=
              mul_le_mul (le_trans (by nlinarith [hC_nn, norm_nonneg lam, le_max_right Cχ 0])
                (le_max_left _ _))
                (h1le z) (by positivity) hCtot_pos
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
        filter_upwards [Filter.eventually_ge_atTop N] with k hk
        have hzlt : ‖z‖ < (k : ℝ) + 1 := by
          have hkR : (N : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        have h1z : χ k z = 1 := (hχ_one k z hzlt).self_of_nhds
        simp [φ, h1z]
    have hcoe : ∀ k, (u k - (memLp_complexHermiteFun p.1 p.2).toLp h_fun : Lp ℂ 2 _) =
        (hφ_mem k |>.sub (memLp_complexHermiteFun p.1 p.2)).toLp (φ k - h_fun) := fun k ↦ by
      rw [MemLp.toLp_sub]
    have hnorm_eq : ∀ k, ‖u k - (memLp_complexHermiteFun p.1 p.2).toLp h_fun‖ =
        (eLpNorm (φ k - h_fun) 2 (complexGaussianMeasure n)).toReal := fun k ↦ by
      rw [hcoe k, Lp.norm_toLp]
    simp_rw [hnorm_eq]
    have ht := (ENNReal.tendsto_toReal (by norm_num)).comp heLp
    rw [ENNReal.toReal_zero] at ht
    exact ht
  have hAu_tend : Tendsto (fun k ↦ (magneticLaplacianCore n) ⟨u k, hu_dom k⟩) atTop
      (𝓝 (lam • complexHermiteHilbertBasis n p)) := by
    have heig : lam • complexHermiteHilbertBasis n p =
        ((memLp_complexHermiteFun p.1 p.2).const_smul lam).toLp (lam • h_fun) := by
      rw [complexHermiteHilbertBasis_eq_toLp, MemLp.toLp_const_smul]
    rw [heig, tendsto_iff_norm_sub_tendsto_zero]
    have hcore_eq : ∀ k, (magneticLaplacianCore n) ⟨u k, hu_dom k⟩ =
        (memLp_of_contDiff_hasCompactSupport
          (contDiff_magneticLaplacianDiff (hφ_smooth k)).continuous
          (hasCompactSupport_magneticLaplacianDiff (hφ_cpt k))).toLp
            (magneticLaplacianDiff (φ k)) := fun k ↦ by
      apply Lp.ext
      exact (coeFn_magneticLaplacianCore_of_rep ⟨u k, hu_dom k⟩ (hφ_smooth k) (hφ_cpt k)
        (hφ_mem k).coeFn_toLp).trans (MemLp.coeFn_toLp _).symm
    have heLp : Tendsto (fun k ↦ eLpNorm (magneticLaplacianDiff (φ k) - lam • h_fun) 2
        (complexGaussianMeasure n)) atTop (𝓝 0) := by
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := complexGaussianMeasure n)
        (by norm_num) (Eventually.of_forall fun k ↦
          (memLp_of_contDiff_hasCompactSupport (contDiff_magneticLaplacianDiff
            (hφ_smooth k)).continuous (hasCompactSupport_magneticLaplacianDiff
            (hφ_cpt k))).aestronglyMeasurable) hb_mem
        (C := Cnn) (Eventually.of_forall fun k ↦ Eventually.of_forall fun z ↦ ?_)
        (Eventually.of_forall fun z ↦ ?_)
      · have hdiff_id : magneticLaplacianDiff (φ k) z - lam • h_fun z =
            ((χ k z - 1 : ℝ) : ℂ) * (lam * h_fun z) -
              (1 / 4 : ℂ) * ((2 : ℝ) • fderiv ℝ h_fun z (∇ (χ k) z) + Δ (χ k) z • h_fun z) +
              TauCeti.conjWirtingerDeriv (fun y ↦ (χ k y : ℂ)) z z * h_fun z := by
          have hχ2 : ContDiffAt ℝ 2 (χ k) z := (hχ_smooth k).of_le (by simp) |>.contDiffAt
          have hh2 : ContDiffAt ℝ 2 h_fun z := hh_smooth.of_le (by simp) |>.contDiffAt
          have hχ_diff : DifferentiableAt ℝ (fun y ↦ (χ k y : ℂ)) z :=
            Complex.ofRealCLM.differentiableAt.comp z (hχ2.differentiableAt (by norm_num))
          have hh_diff : DifferentiableAt ℝ h_fun z := hh2.differentiableAt (by norm_num)
          have hlap_smul := hχ2.laplacian_fun_smul hh2
          have hcw_smul := TauCeti.conjWirtingerDeriv_smul_apply hχ_diff hh_diff z
          have heig_pt : magneticLaplacianDiff h_fun z = lam * h_fun z := by
            rw [show h_fun = complexHermiteFun p.1 p.2 from rfl,
              magneticLaplacianDiff_complexHermiteFun]; rfl
          have hml1 := magneticLaplacianDiff_eq_laplacian ((hφ_smooth k).of_le (by simp)) z
          have hml2 := magneticLaplacianDiff_eq_laplacian (hh_smooth.of_le (by simp)) z
          change magneticLaplacianDiff (fun y ↦ χ k y • h_fun y) z - lam * h_fun z = _
          rw [hml1, hlap_smul]
          change -(1 / 4 : ℂ) * (χ k z • Δ h_fun z + (2 : ℝ) • fderiv ℝ h_fun z (∇ (χ k) z) +
              Δ (χ k) z • h_fun z) +
            TauCeti.conjWirtingerDeriv (fun y ↦ (χ k y : ℂ) • h_fun y) z z - lam * h_fun z = _
          rw [hcw_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
          rw [← heig_pt, hml2]
          simp only [smul_eq_mul]
          push_cast
          ring
        have hgrad_le : ‖∇ (χ k) z‖ ≤ Cχ / ((k : ℝ) + 1) := by
          rw [gradient, LinearIsometryEquiv.norm_map]
          exact hχ_df k z
        have hCW_le : ‖TauCeti.conjWirtingerDeriv (fun y ↦ (χ k y : ℂ)) z z‖ ≤
            (Cχ / ((k : ℝ) + 1)) * ‖z‖ := by
          refine (TauCeti.norm_conjWirtingerDeriv_apply_le _ _ _).trans ?_
          have hfd : fderiv ℝ (fun y ↦ (χ k y : ℂ)) z =
              Complex.ofRealCLM.comp (fderiv ℝ (χ k) z) :=
            (Complex.ofRealCLM.hasFDerivAt.comp z
              ((hχ_smooth k).differentiable (by simp) z).hasFDerivAt).fderiv
          rw [hfd]
          have hop : ‖Complex.ofRealCLM.comp (fderiv ℝ (χ k) z)‖ ≤ ‖fderiv ℝ (χ k) z‖ := by
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
            simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (hop.trans (hχ_df k z)) (norm_nonneg _)
        have hCχ_bound1 : Cχ / ((k : ℝ) + 1) ≤ max Cχ 0 + 1 :=
          div_le_of_le_mul₀ (by positivity) (by positivity)
            (calc Cχ ≤ max Cχ 0 + 1 := by linarith [le_max_left Cχ 0]
              _ ≤ (max Cχ 0 + 1) * ((k : ℝ) + 1) :=
                le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        have hCχ_bound2 : Cχ / ((k : ℝ) + 1) ^ 2 ≤ max Cχ 0 + 1 :=
          div_le_of_le_mul₀ (by positivity) (by positivity)
            (calc Cχ ≤ max Cχ 0 + 1 := by linarith [le_max_left Cχ 0]
              _ ≤ (max Cχ 0 + 1) * ((k : ℝ) + 1) ^ 2 :=
                le_mul_of_one_le_right (by positivity) (by
                  have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
                  nlinarith))
        have hχ1 : |χ k z - 1| ≤ 1 := by
          have ⟨h0, h1⟩ := hχ_icc k z
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hpt : ‖magneticLaplacianDiff (φ k) z - lam • h_fun z‖ ≤ Ctot * b_dom z := by
          rw [hdiff_id]
          have ht1 : ‖((χ k z - 1 : ℝ) : ℂ) * (lam * h_fun z)‖ ≤ ‖lam‖ * C * b_dom z := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc |χ k z - 1| * (‖lam‖ * ‖h_fun z‖)
                ≤ 1 * (‖lam‖ * (C * (1 + ‖z‖ ^ 2) ^ D)) := by gcongr; exact (hbd z).1
              _ ≤ ‖lam‖ * C * b_dom z := by rw [one_mul, mul_assoc]; gcongr; exact h1le z
          have ht2 : ‖(1 / 4 : ℂ) * ((2 : ℝ) • fderiv ℝ h_fun z (∇ (χ k) z) +
                Δ (χ k) z • h_fun z)‖ ≤ (3 * (max Cχ 0 + 1) * C) * b_dom z := by
            rw [norm_mul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
            have h2sm : ‖(2 : ℝ) • fderiv ℝ h_fun z (∇ (χ k) z) +
                Δ (χ k) z • h_fun z‖ ≤
                (2 * (max Cχ 0 + 1) * C + (max Cχ 0 + 1) * C) * b_dom z := by
              have h2a : ‖(2 : ℝ) • fderiv ℝ h_fun z (∇ (χ k) z)‖ ≤
                  2 * (max Cχ 0 + 1) * C * b_dom z := by
                rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
                calc 2 * ‖fderiv ℝ h_fun z (∇ (χ k) z)‖
                    ≤ 2 * (‖fderiv ℝ h_fun z‖ * ‖∇ (χ k) z‖) := by
                      gcongr; exact (fderiv ℝ h_fun z).le_opNorm _
                  _ ≤ 2 * ((C * (1 + ‖z‖ ^ 2) ^ D) * (Cχ / ((k : ℝ) + 1))) := by
                      exact mul_le_mul_of_nonneg_left
                        (mul_le_mul (hbd z).2 hgrad_le (norm_nonneg _) (by positivity))
                        (by positivity)
                  _ ≤ 2 * ((C * b_dom z) * (max Cχ 0 + 1)) := by
                      have hC1 : 0 ≤ Cχ / ((k : ℝ) + 1) := (norm_nonneg _).trans (hχ_df k z)
                      exact mul_le_mul_of_nonneg_left
                        (mul_le_mul (mul_le_mul_of_nonneg_left (h1le z) hC_nn)
                          hCχ_bound1 hC1 (by positivity))
                        (by positivity)
                  _ = 2 * (max Cχ 0 + 1) * C * b_dom z := by ring
              have h2b : ‖Δ (χ k) z • h_fun z‖ ≤ (max Cχ 0 + 1) * C * b_dom z := by
                rw [Complex.real_smul, norm_mul, Complex.norm_real]
                calc ‖Δ (χ k) z‖ * ‖h_fun z‖
                    ≤ (Cχ / ((k : ℝ) + 1) ^ 2) * (C * (1 + ‖z‖ ^ 2) ^ D) :=
                      mul_le_mul (hχ_lap k z) (hbd z).1 (norm_nonneg _)
                        ((norm_nonneg _).trans (hχ_lap k z))
                  _ ≤ (max Cχ 0 + 1) * (C * b_dom z) := by
                      exact mul_le_mul hCχ_bound2 (mul_le_mul_of_nonneg_left (h1le z) hC_nn)
                        (by positivity) (by positivity)
                  _ = (max Cχ 0 + 1) * C * b_dom z := by ring
              exact (norm_add_le _ _).trans ((add_le_add h2a h2b).trans_eq (by ring))
            calc (1 / 4 : ℝ) * ‖(2 : ℝ) • fderiv ℝ h_fun z (∇ (χ k) z) +
                  Δ (χ k) z • h_fun z‖
                ≤ 1 * ((2 * (max Cχ 0 + 1) * C + (max Cχ 0 + 1) * C) * b_dom z) := by
                  gcongr; norm_num
              _ = (3 * (max Cχ 0 + 1) * C) * b_dom z := by ring
          have ht3 : ‖TauCeti.conjWirtingerDeriv (fun y ↦ (χ k y : ℂ)) z z * h_fun z‖ ≤
              (max Cχ 0 + 1) * C * b_dom z := by
            rw [norm_mul]
            calc ‖TauCeti.conjWirtingerDeriv (fun y ↦ (χ k y : ℂ)) z z‖ * ‖h_fun z‖
                ≤ ((Cχ / ((k : ℝ) + 1)) * ‖z‖) * (C * (1 + ‖z‖ ^ 2) ^ D) :=
                  mul_le_mul hCW_le (hbd z).1 (norm_nonneg _) (le_trans (norm_nonneg _) hCW_le)
              _ ≤ ((max Cχ 0 + 1) * ‖z‖) * (C * (1 + ‖z‖ ^ 2) ^ D) := by gcongr
              _ = (max Cχ 0 + 1) * C * (‖z‖ * (1 + ‖z‖ ^ 2) ^ D) := by ring
              _ ≤ (max Cχ 0 + 1) * C * b_dom z := by gcongr; exact hz_le z
          have hb_nn : 0 ≤ b_dom z := by positivity
          have hC_coef : ‖lam‖ * C + 3 * (max Cχ 0 + 1) * C + (max Cχ 0 + 1) * C ≤ Ctot := by
            refine le_trans ?_ (le_max_left _ _)
            nlinarith [norm_nonneg lam, hC_nn, le_max_right Cχ 0]
          calc ‖((χ k z - 1 : ℝ) : ℂ) * (lam * h_fun z) - (1 / 4 : ℂ) *
                  ((2 : ℝ) • fderiv ℝ h_fun z (∇ (χ k) z) + Δ (χ k) z • h_fun z) +
                TauCeti.conjWirtingerDeriv (fun y ↦ (χ k y : ℂ)) z z * h_fun z‖
              ≤ ‖((χ k z - 1 : ℝ) : ℂ) * (lam * h_fun z) - (1 / 4 : ℂ) *
                    ((2 : ℝ) • fderiv ℝ h_fun z (∇ (χ k) z) + Δ (χ k) z • h_fun z)‖ +
                  ‖TauCeti.conjWirtingerDeriv (fun y ↦ (χ k y : ℂ)) z z * h_fun z‖ :=
                norm_add_le _ _
            _ ≤ (‖((χ k z - 1 : ℝ) : ℂ) * (lam * h_fun z)‖ + ‖(1 / 4 : ℂ) *
                    ((2 : ℝ) • fderiv ℝ h_fun z (∇ (χ k) z) + Δ (χ k) z • h_fun z)‖) +
                  ‖TauCeti.conjWirtingerDeriv (fun y ↦ (χ k y : ℂ)) z z * h_fun z‖ :=
                add_le_add (norm_sub_le _ _) le_rfl
            _ ≤ (‖lam‖ * C * b_dom z + 3 * (max Cχ 0 + 1) * C * b_dom z) +
                  (max Cχ 0 + 1) * C * b_dom z :=
                add_le_add (add_le_add ht1 ht2) ht3
            _ = (‖lam‖ * C + 3 * (max Cχ 0 + 1) * C + (max Cχ 0 + 1) * C) * b_dom z := by ring
            _ ≤ Ctot * b_dom z := mul_le_mul_of_nonneg_right hC_coef hb_nn
        rw [hC_coe, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hCtot_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_of_nonneg (show 0 ≤ b_dom z by positivity)]
        exact hpt
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
        filter_upwards [Filter.eventually_ge_atTop N] with k hk
        have hzlt : ‖z‖ < (k : ℝ) + 1 := by
          have hkR : (N : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        have hloc : φ k =ᶠ[𝓝 z] h_fun := by
          filter_upwards [hχ_one k z hzlt] with y hy
          simp [φ, hy]
        have hdiff_loc : magneticLaplacianDiff (φ k) z = magneticLaplacianDiff h_fun z := by
          have h1 := magneticLaplacianDiff_eq_laplacian ((hφ_smooth k).of_le (by simp)) z
          have h2 := magneticLaplacianDiff_eq_laplacian (hh_smooth.of_le (by simp)) z
          have hlap : Δ (φ k) z = Δ h_fun z := (laplacian_congr_nhds hloc).eq_of_nhds
          have hcw : TauCeti.conjWirtingerDeriv (φ k) z z =
              TauCeti.conjWirtingerDeriv h_fun z z := by
            rw [hloc.conjWirtingerDeriv_eq]
          rw [h1, h2, hlap, hcw]
        rw [hdiff_loc, show h_fun = complexHermiteFun p.1 p.2 from rfl,
          magneticLaplacianDiff_complexHermiteFun]
    have hcoe : ∀ k, ((magneticLaplacianCore n) ⟨u k, hu_dom k⟩ -
          ((memLp_complexHermiteFun p.1 p.2).const_smul lam).toLp (lam • h_fun) : Lp ℂ 2 _) =
        ((memLp_of_contDiff_hasCompactSupport (contDiff_magneticLaplacianDiff
            (hφ_smooth k)).continuous (hasCompactSupport_magneticLaplacianDiff
            (hφ_cpt k))).sub ((memLp_complexHermiteFun p.1 p.2).const_smul lam)).toLp
            (magneticLaplacianDiff (φ k) - lam • h_fun) := fun k ↦ by
      rw [hcore_eq k, MemLp.toLp_sub]
    have hnorm_eq : ∀ k, ‖(magneticLaplacianCore n) ⟨u k, hu_dom k⟩ -
          ((memLp_complexHermiteFun p.1 p.2).const_smul lam).toLp (lam • h_fun)‖ =
        (eLpNorm (magneticLaplacianDiff (φ k) - lam • h_fun) 2
          (complexGaussianMeasure n)).toReal := fun k ↦ by
      rw [hcoe k, Lp.norm_toLp]
    simp_rw [hnorm_eq]
    have ht := (ENNReal.tendsto_toReal (by norm_num)).comp heLp
    rw [ENNReal.toReal_zero] at ht
    exact ht
  have hmem_clos : complexHermiteHilbertBasis n p ∈
      _root_.closure ((magneticLaplacianCore n).domain : Set _) :=
    mem_closure_of_tendsto hu_tend (Eventually.of_forall hu_dom)
  refine ⟨hmem_clos, ?_⟩
  have hAu_clos : ∀ k, (magneticLaplacianCore n).closure ⟨u k, hmem_dom (u k) (hu_dom k)⟩ =
      (magneticLaplacianCore n) ⟨u k, hu_dom k⟩ := fun k ↦
    ((magneticLaplacianCore n).le_closure.2 rfl).symm
  exact LinearPMap.IsClosed.mem_domain_of_tendsto hcl.closure_isClosed
    (fun k ↦ hmem_dom (u k) (hu_dom k)) hu_tend
    (hAu_tend.congr fun k ↦ (hAu_clos k).symm)

/-- The closure of `magneticLaplacianCore n` equals `magneticLaplacian n`. -/
theorem closure_magneticLaplacianCore_eq (n : ℕ) :
    (magneticLaplacianCore n).closure = magneticLaplacian n := by
  have hle : magneticLaplacianCore n ≤ magneticLaplacian n :=
    magneticLaplacianCore_le_magneticLaplacian n
  have hcl_le : (magneticLaplacianCore n).closure ≤ magneticLaplacian n := by
    simpa only [(isSelfAdjoint_magneticLaplacian n).isClosed.closure_eq] using
      (isSelfAdjoint_magneticLaplacian n).isClosed.isClosable.closure_mono hle
  have hclosable : (magneticLaplacianCore n).IsClosable :=
    (isSelfAdjoint_magneticLaplacian n).isClosed.isClosable.leIsClosable hle
  have hcore_cl : (magneticLaplacianCore n).closure.IsClosed := hclosable.closure_isClosed
  refine le_antisymm hcl_le ⟨fun f hf ↦ ?_, fun f g hfg ↦ ?_⟩
  · let e := complexHermiteHilbertBasis n
    let Λ : (Fin n → ℕ) × (Fin n → ℕ) → ℂ := fun p ↦ ((∑ j : Fin n, p.2 j : ℕ) : ℂ)
    have hp_clos : ∀ p, ∃ h : e p ∈ (magneticLaplacianCore n).closure.domain,
        (magneticLaplacianCore n).closure ⟨e p, h⟩ = Λ p • e p := fun p ↦
      (complexHermiteHilbertBasis_mem_closure_core_with_seq p).2
    let u : Finset ((Fin n → ℕ) × (Fin n → ℕ)) → Lp ℂ 2 (complexGaussianMeasure n) :=
      fun s ↦ ∑ p ∈ s, ⟪e p, f⟫_ℂ • e p
    have hu_dom : ∀ s, u s ∈ (magneticLaplacianCore n).closure.domain := fun s ↦
      (magneticLaplacianCore n).closure.domain.sum_mem fun p _ ↦
        (magneticLaplacianCore n).closure.domain.smul_mem _ (hp_clos p).1
    have hu_apply : ∀ s, (magneticLaplacianCore n).closure ⟨u s, hu_dom s⟩ =
        ∑ p ∈ s, (Λ p * ⟪e p, f⟫_ℂ) • e p := fun s ↦ by
      have hs_eq : (⟨u s, hu_dom s⟩ : (magneticLaplacianCore n).closure.domain) =
          ∑ p ∈ s, ⟪e p, f⟫_ℂ • ⟨e p, (hp_clos p).1⟩ := Subtype.ext (by simp [u])
      rw [hs_eq]
      change (magneticLaplacianCore n).closure.toFun
          (∑ p ∈ s, ⟪e p, f⟫_ℂ • ⟨e p, (hp_clos p).1⟩) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul]
      exact (congrArg (⟪e p, f⟫_ℂ • ·) (hp_clos p).2).trans (by rw [smul_smul, mul_comm])
    have hu_has : HasSum (fun p ↦ ⟪e p, f⟫_ℂ • e p) f := by
      simpa only [HilbertBasis.repr_apply_apply] using (e.hasSum_repr f)
    have hu_tend : Tendsto u
        (SummationFilter.unconditional ((Fin n → ℕ) × (Fin n → ℕ))).filter (𝓝 f) := hu_has
    have hAu_tend : Tendsto (fun s ↦ (magneticLaplacianCore n).closure ⟨u s, hu_dom s⟩)
        (SummationFilter.unconditional ((Fin n → ℕ) × (Fin n → ℕ))).filter
        (𝓝 (magneticLaplacian n ⟨f, hf⟩)) := by
      have hhas : HasSum (fun p ↦ (Λ p * ⟪e p, f⟫_ℂ) • e p) (magneticLaplacian n ⟨f, hf⟩) := by
        refine (e.hasSum_repr (magneticLaplacian n ⟨f, hf⟩)).congr_fun fun p ↦ ?_
        rw [HilbertBasis.repr_apply_apply]
        have hsymm : ⟪e p, magneticLaplacian n ⟨f, hf⟩⟫_ℂ =
            ⟪magneticLaplacian n ⟨e p, complexHermiteHilbertBasis_mem_magneticLaplacian_domain p⟩,
              f⟫_ℂ :=
          ((isSelfAdjoint_magneticLaplacian n).isFormalAdjoint
            ⟨e p, complexHermiteHilbertBasis_mem_magneticLaplacian_domain p⟩ ⟨f, hf⟩).symm
        rw [hsymm, magneticLaplacian_complexHermiteHilbertBasis p, inner_smul_left]
        simp [Λ, e]
      exact (hhas : Tendsto _ _ _).congr fun s ↦ (hu_apply s).symm
    exact (LinearPMap.IsClosed.mem_domain_of_tendsto hcore_cl hu_dom hu_tend hAu_tend).1
  · exact (hcl_le.2 hfg.symm).symm

/-- `magneticLaplacianCore n` is essentially self-adjoint on $L^2(\mathbb{C}^n, d\gamma_n)$. -/
theorem isEssentiallySelfAdjoint_magneticLaplacianCore (n : ℕ) :
    (magneticLaplacianCore n).IsEssentiallySelfAdjoint := by
  have hdense : Dense ((magneticLaplacianCore n).domain :
      Set (Lp ℂ 2 (complexGaussianMeasure n))) := by
    let T := (magneticLaplacianCore n).domain.topologicalClosure
    have hle : Submodule.span ℂ (Set.range (complexHermiteHilbertBasis n)) ≤ T := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, rfl⟩
      exact (complexHermiteHilbertBasis_mem_closure_core_with_seq p).1
    have htop : T = ⊤ := eq_top_iff.mpr <| by
      rw [← (complexHermiteHilbertBasis n).dense_span]
      exact Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_topologicalClosure _)
    intro x
    have hx : x ∈ (T : Set _) := by rw [htop]; trivial
    exact hx
  have hclos : (magneticLaplacianCore n).IsClosable :=
    (isSelfAdjoint_magneticLaplacian n).isClosed.isClosable.leIsClosable
      (magneticLaplacianCore_le_magneticLaplacian n)
  exact ⟨hdense, hclos, by
    rw [closure_magneticLaplacianCore_eq]
    exact isSelfAdjoint_magneticLaplacian n⟩

/-- `magneticLaplacian n` is the unique self-adjoint extension of `magneticLaplacianCore n`. -/
theorem hasUniqueSelfAdjointExtension_magneticLaplacianCore (n : ℕ) :
    (magneticLaplacianCore n).HasUniqueSelfAdjointExtension :=
  (isEssentiallySelfAdjoint_magneticLaplacianCore n).hasUniqueSelfAdjointExtension

end Papers.arxiv_1210_7734
