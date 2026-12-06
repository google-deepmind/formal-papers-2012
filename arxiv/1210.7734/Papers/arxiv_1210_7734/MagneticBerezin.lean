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

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_1210_7734.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Magnetic Laplacian Differential Operator, Bargmann Kernels, and Berezin Transforms

This module formalizes the second-order magnetic Laplacian differential operator
$\widetilde{\Delta}$ on $\mathbb{C}^n$ (eq. (1.4)), the generalized Bargmann reproducing kernel
$K_m(z, w)$ (eq. (1.5)), the classical magnetic Berezin transform $B_m$ (eq. (1.6)), and the
phase-deformed magnetic Berezin transform $\mathfrak{B}_m$ in both its reproducing-kernel quotient
form (eq. (1.8)) and explicit Laguerre-Gaussian integral form (eqs. (1.9) and (3.1)), together
with their exact equivalence on $\mathbb{C}^n$ ($n \ge 1$), for N. Askour (`arXiv:1210.7734v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1210.7734».wirtingerPartial`, `Papers.«arxiv-1210.7734».conjWirtingerPartial`,
  `Papers.«arxiv-1210.7734».magneticLaplacianDiff`: Wirtinger coordinate partials and the magnetic
  Laplacian differential operator $\widetilde{\Delta}$, its vanishing on holomorphic functions, and
  its coordinate-free form $-\frac{1}{4}\Delta_{\mathbb{C}^n} + \overline{\partial}_z$.
* `Papers.«arxiv-1210.7734».pochhammerNat`,
  `Papers.«arxiv-1210.7734».generalizedBargmannKernel`,
  `Papers.«arxiv-1210.7734».magneticBerezinTransform`: the rising Pochhammer symbol $(n)_m$,
  generalized Bargmann kernel $K_m$, and classical magnetic Berezin transform $B_m$.
* `Papers.«arxiv-1210.7734».deformedBerezinKernelForm`,
  `Papers.«arxiv-1210.7734».deformedBerezinTransform`,
  `Papers.«arxiv-1210.7734».deformedBerezinKernelForm_eq_deformedBerezinTransform`: the
  phase-deformed magnetic Berezin transform $\mathfrak{B}_m$ and the equivalence of its kernel and
  explicit integral definitions.

## Source correspondence

* `arXiv:1210.7734v1`, Section 1, eq. (1.4) (`main.tex` lines 55–67): `wirtingerPartial`,
  `conjWirtingerPartial`, `magneticLaplacianDiff`,
  `magneticLaplacianDiff_eq_zero_of_differentiable`, `magneticLaplacianDiff_eq_laplacian`.
* `arXiv:1210.7734v1`, Section 1, eqs. (1.5)–(1.6) (`main.tex` lines 60–71,
  `\label{eq:berezin}`): `generalizedBargmannKernel`, `magneticBerezinTransform`,
  `magneticBerezinTransform_eq_kernel_integral`.
* `arXiv:1210.7734v1`, Section 1, eqs. (1.8)–(1.9) and Section 3, eq. (3.1) (`main.tex` lines
  81–90, 258–260, `\label{eq:deformation1}`, `\label{eq:deformation2}`,
  `\label{eq:deformedberezin}`): `deformedBerezinKernelForm`, `deformedBerezinTransform`,
  `deformedBerezinKernelForm_eq_deformedBerezinTransform`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1210_7734

open MeasureTheory Complex Polynomial InnerProductSpace Laplacian
open scoped ENNReal NNReal ContDiff RealInnerProductSpace ComplexInnerProductSpace Topology

/-! ### 1. Magnetic Laplacian Differential Operator $\widetilde{\Delta}$ -/

section MagneticLaplacianDiff

/-- The $j$-th holomorphic Wirtinger partial derivative $\frac{\partial f}{\partial z_j}$ on
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def wirtingerPartial {n : ℕ} (j : Fin n)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  TauCeti.wirtingerDeriv f z (EuclideanSpace.single j 1)

theorem wirtingerPartial_def {n : ℕ} (j : Fin n) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    wirtingerPartial j f = fun z ↦ TauCeti.wirtingerDeriv f z (EuclideanSpace.single j 1) := by
  rfl

@[simp, grind =]
theorem wirtingerPartial_apply {n : ℕ} (j : Fin n) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    wirtingerPartial j f z = TauCeti.wirtingerDeriv f z (EuclideanSpace.single j 1) := by rfl

/-- The $j$-th antiholomorphic Wirtinger partial derivative
$\frac{\partial f}{\partial \overline{z}_j}$ on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def conjWirtingerPartial {n : ℕ} (j : Fin n)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  TauCeti.conjWirtingerDeriv f z (EuclideanSpace.single j 1)

theorem conjWirtingerPartial_def {n : ℕ} (j : Fin n) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    conjWirtingerPartial j f =
      fun z ↦ TauCeti.conjWirtingerDeriv f z (EuclideanSpace.single j 1) := by rfl

@[simp, grind =]
theorem conjWirtingerPartial_apply {n : ℕ} (j : Fin n) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    conjWirtingerPartial j f z = TauCeti.conjWirtingerDeriv f z (EuclideanSpace.single j 1) := by
  rfl

/-- The second-order magnetic Laplacian differential operator on $\mathbb{C}^n$:
$\widetilde{\Delta} f(z) =
  -\sum_{j=1}^n \frac{\partial^2 f}{\partial z_j \partial \overline{z}_j}(z) +
  \sum_{j=1}^n \overline{z}_j \frac{\partial f}{\partial \overline{z}_j}(z)$. -/
noncomputable def magneticLaplacianDiff {n : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  -(∑ j : Fin n, wirtingerPartial j (conjWirtingerPartial j f) z) +
    ∑ j : Fin n, starRingEnd ℂ (z j) * conjWirtingerPartial j f z

theorem magneticLaplacianDiff_def {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    magneticLaplacianDiff f = fun z ↦
      -(∑ j : Fin n, wirtingerPartial j (conjWirtingerPartial j f) z) +
        ∑ j : Fin n, starRingEnd ℂ (z j) * conjWirtingerPartial j f z := by rfl

theorem magneticLaplacianDiff_apply {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    magneticLaplacianDiff f z =
      -(∑ j : Fin n, wirtingerPartial j (conjWirtingerPartial j f) z) +
        ∑ j : Fin n, starRingEnd ℂ (z j) * conjWirtingerPartial j f z := by rfl

/-- Every holomorphic (`Differentiable ℂ`) function on $\mathbb{C}^n$ lies in the kernel of
$\widetilde{\Delta}$. -/
theorem magneticLaplacianDiff_eq_zero_of_differentiable {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : Differentiable ℂ f) :
    magneticLaplacianDiff f = 0 := by
  ext z
  have h0 : ∀ j : Fin n, conjWirtingerPartial j f = 0 := fun j ↦ by
    ext y; rw [conjWirtingerPartial_apply, (hf y).conjWirtingerDeriv_eq_zero]; rfl
  have h1 : ∀ j : Fin n, conjWirtingerPartial j f z = 0 := fun j ↦ congr_fun (h0 j) z
  have hw0 : ∀ j : Fin n, wirtingerPartial j (conjWirtingerPartial j f) z = 0 := fun j ↦ by
    rw [h0 j, wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply]
    simp
  rw [magneticLaplacianDiff_apply]
  simp only [hw0, h1, mul_zero, Finset.sum_const_zero, neg_zero, add_zero, Pi.zero_apply]

@[simp, grind =]
theorem magneticLaplacianDiff_zero (n : ℕ) :
    magneticLaplacianDiff (0 : EuclideanSpace ℂ (Fin n) → ℂ) = 0 :=
  magneticLaplacianDiff_eq_zero_of_differentiable (differentiable_const 0)

@[simp]
theorem magneticLaplacianDiff_const {n : ℕ} (c : ℂ) :
    magneticLaplacianDiff (fun _ : EuclideanSpace ℂ (Fin n) ↦ c) = 0 :=
  magneticLaplacianDiff_eq_zero_of_differentiable (differentiable_const c)

/-- Coordinate-free identity $\sum_{j=1}^n \overline{z}_j
\frac{\partial f}{\partial \overline{z}_j}(z) = \overline{\partial}f(z)(z)$. -/
theorem sum_conj_mul_conjWirtingerPartial {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    ∑ j : Fin n, starRingEnd ℂ (z j) * conjWirtingerPartial j f z =
      TauCeti.conjWirtingerDeriv f z z := by
  have hz : ∑ j : Fin n, z j • EuclideanSpace.single j (1 : ℂ) = z := by
    simpa using (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr z
  have hlin := map_sum (TauCeti.conjWirtingerDeriv f z)
    (fun j : Fin n ↦ z j • EuclideanSpace.single j (1 : ℂ)) Finset.univ
  rw [hz] at hlin
  rw [hlin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.map_smulₛₗ, smul_eq_mul, conjWirtingerPartial_apply]

private lemma wirtingerDeriv_conjWirtingerDeriv_self_eq_quarter {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : ContDiffAt ℝ 2 f z) (u : EuclideanSpace ℂ (Fin n)) :
    TauCeti.wirtingerDeriv (fun y ↦ TauCeti.conjWirtingerDeriv f y u) z u =
      (1 / 4 : ℂ) *
        (fderiv ℝ (fderiv ℝ f) z u u + fderiv ℝ (fderiv ℝ f) z (I • u) (I • u)) := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [TauCeti.wirtingerDeriv_apply, (hf.hasFDerivAt_conjWirtingerDeriv_apply u).fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hsymm u (I • u)]
  have hI : I * I = (-1 : ℂ) := I_mul_I
  linear_combination (-(1 / 4 : ℂ) * fderiv ℝ (fderiv ℝ f) z (I • u) (I • u)) * hI

/-- Coordinate-free representation $\widetilde{\Delta} f(z) =
-\frac{1}{4}\Delta_{\mathbb{C}^n} f(z) + \overline{\partial}f(z)(z)$ at a $C^2$ point. -/
theorem magneticLaplacianDiff_eq_laplacian_of_contDiffAt {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : ContDiffAt ℝ 2 f z) :
    magneticLaplacianDiff f z =
      -(1 / 4 : ℂ) * (Δ f z) + TauCeti.conjWirtingerDeriv f z z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlap : Δ f z = ∑ j : Fin n,
      (fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (fderiv ℝ f) z (I • EuclideanSpace.single j 1)
          (I • EuclideanSpace.single j 1)) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (complexEuclideanRealBasis n) hD,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, complexEuclideanRealBasis_zero, complexEuclideanRealBasis_one]
    simp [fderiv_clm_apply hD (differentiableAt_const _)]
  rw [magneticLaplacianDiff_apply, sum_conj_mul_conjWirtingerPartial, hlap]
  congr 1
  have hsum : ∑ j : Fin n, wirtingerPartial j (conjWirtingerPartial j f) z =
      (1 / 4 : ℂ) * ∑ j : Fin n,
        (fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (fderiv ℝ f) z (I • EuclideanSpace.single j 1)
            (I • EuclideanSpace.single j 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      wirtingerDeriv_conjWirtingerDeriv_self_eq_quarter hf (EuclideanSpace.single j 1)
  rw [hsum]; ring

/-- Coordinate-free representation $\widetilde{\Delta} f(z) =
-\frac{1}{4}\Delta_{\mathbb{C}^n} f(z) + \overline{\partial}f(z)(z)$ on globally $C^2$ functions. -/
theorem magneticLaplacianDiff_eq_laplacian {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : ContDiff ℝ 2 f) (z : EuclideanSpace ℂ (Fin n)) :
    magneticLaplacianDiff f z =
      -(1 / 4 : ℂ) * (Δ f z) + TauCeti.conjWirtingerDeriv f z z :=
  magneticLaplacianDiff_eq_laplacian_of_contDiffAt hf.contDiffAt

/-- Complex homogeneity $\widetilde{\Delta}(c \cdot f) = c \cdot \widetilde{\Delta} f$. -/
theorem magneticLaplacianDiff_const_smul {n : ℕ} (c : ℂ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    magneticLaplacianDiff (c • f) = c • magneticLaplacianDiff f := by
  ext z
  have hconj : ∀ j : Fin n, conjWirtingerPartial j (c • f) = c • conjWirtingerPartial j f :=
    fun j ↦ by ext y; simp [conjWirtingerPartial_apply, TauCeti.conjWirtingerDeriv_const_smul]
  have hwirt : ∀ (j : Fin n) (g : EuclideanSpace ℂ (Fin n) → ℂ),
      wirtingerPartial j (c • g) z = c * wirtingerPartial j g z := fun j g ↦ by
    rw [wirtingerPartial_apply, wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply,
      TauCeti.wirtingerDeriv_apply, fderiv_const_smul_field c]
    simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
    ring
  rw [magneticLaplacianDiff_apply, Pi.smul_apply, smul_eq_mul, magneticLaplacianDiff_apply]
  have h1 : ∑ j : Fin n, wirtingerPartial j (conjWirtingerPartial j (c • f)) z =
      c * ∑ j : Fin n, wirtingerPartial j (conjWirtingerPartial j f) z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hconj j, hwirt]
  have h2 : ∑ j : Fin n, starRingEnd ℂ (z j) * conjWirtingerPartial j (c • f) z =
      c * ∑ j : Fin n, starRingEnd ℂ (z j) * conjWirtingerPartial j f z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [congr_fun (hconj j) z, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2]; ring

/-- Additivity $\widetilde{\Delta}(f + g) = \widetilde{\Delta} f + \widetilde{\Delta} g$ on $C^2$
functions. -/
theorem magneticLaplacianDiff_add {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    magneticLaplacianDiff (f + g) = magneticLaplacianDiff f + magneticLaplacianDiff g := by
  ext z
  have hfg : ContDiff ℝ 2 (f + g) := hf.add hg
  have hdf : DifferentiableAt ℝ f z := hf.contDiffAt.differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ g z := hg.contDiffAt.differentiableAt (by norm_num)
  rw [Pi.add_apply, magneticLaplacianDiff_eq_laplacian hfg,
    magneticLaplacianDiff_eq_laplacian hf, magneticLaplacianDiff_eq_laplacian hg,
    hf.contDiffAt.laplacian_add hg.contDiffAt, TauCeti.conjWirtingerDeriv_add hdf hdg, add_apply]
  ring

/-- Subtraction linearity $\widetilde{\Delta}(f - g) = \widetilde{\Delta} f - \widetilde{\Delta} g$
on $C^2$ functions. -/
theorem magneticLaplacianDiff_sub {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    magneticLaplacianDiff (f - g) = magneticLaplacianDiff f - magneticLaplacianDiff g := by
  have hsub : f - g = f + (-1 : ℂ) • g := by ext z; simp [sub_eq_add_neg]
  have hng : ContDiff ℝ 2 ((-1 : ℂ) • g) := hg.const_smul (-1 : ℂ)
  rw [hsub, magneticLaplacianDiff_add hf hng, magneticLaplacianDiff_const_smul]
  ext z; simp [sub_eq_add_neg]

/-- Locality of $\widetilde{\Delta}$: $\mathrm{tsupport}(\widetilde{\Delta} f) \subseteq
\mathrm{tsupport}(f)$. -/
theorem tsupport_magneticLaplacianDiff_subset {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    tsupport (magneticLaplacianDiff f) ⊆ tsupport f := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport f)
  by_contra hzf
  have hf0 : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hzf
  have h1 : ∀ j : Fin n, conjWirtingerPartial j f =ᶠ[𝓝 z] 0 := fun j ↦ by
    filter_upwards [hf0.eventually_nhds] with y (hy : f =ᶠ[𝓝 y] 0)
    rw [conjWirtingerPartial_apply, hy.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_apply]
    simp
  have h2 : ∀ j : Fin n, wirtingerPartial j (conjWirtingerPartial j f) z = 0 := fun j ↦ by
    rw [wirtingerPartial_apply, (h1 j).wirtingerDeriv_eq, TauCeti.wirtingerDeriv_apply]
    simp
  have h3 : ∀ j : Fin n, conjWirtingerPartial j f z = 0 := fun j ↦ (h1 j).self_of_nhds
  refine hz ?_
  rw [magneticLaplacianDiff_apply]
  simp only [h2, h3, mul_zero, Finset.sum_const_zero, neg_zero, add_zero]

end MagneticLaplacianDiff

/-! ### 2. Generalized Bargmann Kernel and Phase-Deformed Magnetic Berezin Transform -/

section BargmannAndDeformedBerezin

/-- Rising Pochhammer symbol $(n)_m = n(n+1)\cdots(n+m-1)$ evaluated at $n \in \mathbb{N}$ in
$\mathbb{R}$. -/
noncomputable def pochhammerNat (n m : ℕ) : ℝ := (ascPochhammer ℝ m).eval (n : ℝ)

theorem pochhammerNat_def (n m : ℕ) : pochhammerNat n m = (ascPochhammer ℝ m).eval (n : ℝ) := by
  rfl

theorem pochhammerNat_eq_natCast_ascFactorial (n m : ℕ) :
    pochhammerNat n m = (n.ascFactorial m : ℝ) :=
  ascPochhammer_nat_eq_natCast_ascFactorial ℝ n m

@[simp, grind =]
theorem pochhammerNat_zero_right (n : ℕ) : pochhammerNat n 0 = 1 := by simp [pochhammerNat_def]

@[simp, grind =]
theorem pochhammerNat_one_right (n : ℕ) : pochhammerNat n 1 = (n : ℝ) := by simp [pochhammerNat_def]

theorem pochhammerNat_succ_right (n m : ℕ) :
    pochhammerNat n (m + 1) = pochhammerNat n m * ((n : ℝ) + (m : ℝ)) := by
  rw [pochhammerNat_def, pochhammerNat_def, ascPochhammer_succ_eval]

@[simp, grind =]
theorem pochhammerNat_one_left (m : ℕ) : pochhammerNat 1 m = (m.factorial : ℝ) := by
  simp [pochhammerNat_def, ascPochhammer_eval_one]

/-- Strict positivity $(n)_m > 0$ for $n \ge 1$. -/
theorem pochhammerNat_pos {n : ℕ} [NeZero n] (m : ℕ) : 0 < pochhammerNat n m :=
  ascPochhammer_pos m (n : ℝ) (Nat.cast_pos.mpr (NeZero.pos n))

/-- Non-vanishing $(n)_m \neq 0$ for $n \ge 1$. -/
theorem pochhammerNat_ne_zero {n : ℕ} [NeZero n] (m : ℕ) : pochhammerNat n m ≠ 0 :=
  (pochhammerNat_pos m).ne'

/-- Gamma-quotient identity $(n)_m = \Gamma(n + m) / \Gamma(n)$ for $n \ge 1$. -/
theorem pochhammerNat_eq_Gamma_div_Gamma {n : ℕ} [NeZero n] (m : ℕ) :
    pochhammerNat n m = Real.Gamma ((n : ℝ) + (m : ℝ)) / Real.Gamma (n : ℝ) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [pochhammerNat_def, ← Real.Gamma_add_nat_div_Gamma_eq (n := m) (n : ℝ)]
  intro k; linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Generalized binomial identity $(n)_m / m! = \binom{n - 1 + m}{m}$ in $\mathbb{R}$. -/
theorem pochhammerNat_div_factorial_eq_ringChoose (n m : ℕ) :
    pochhammerNat n m / (m.factorial : ℝ) = Ring.choose ((n : ℝ) - 1 + (m : ℝ)) m := by
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [div_eq_iff hm, show (n : ℝ) - 1 + (m : ℝ) = (n : ℝ) + (m : ℝ) - 1 by ring,
    ← Ring.multichoose_eq, mul_comm, ← nsmul_eq_mul,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    ← Polynomial.ascPochhammer_smeval_cast ℝ, ← Polynomial.eval_eq_smeval, pochhammerNat_def]

/-- Combinatorial binomial identity $(n)_m / m! = \binom{n - 1 + m}{m}$ for $n \ge 1$. -/
theorem pochhammerNat_div_factorial_eq_choose {n : ℕ} [NeZero n] (m : ℕ) :
    pochhammerNat n m / (m.factorial : ℝ) = ((n - 1 + m).choose m : ℝ) := by
  have hcast : (n : ℝ) - 1 + (m : ℝ) = ((n - 1 + m : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub NeZero.one_le, Nat.cast_one]
  rw [pochhammerNat_div_factorial_eq_ringChoose, hcast, Ring.choose_natCast]

/-- The generalized Bargmann reproducing kernel
$K_m(z, w) = \pi^{-n} e^{\langle z, w \rangle} L_m^{n-1}(\|z - w\|^2)$ on $\mathbb{C}^n$. -/
noncomputable def generalizedBargmannKernel (n m : ℕ) (z w : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ((Real.pi : ℂ) ^ n)⁻¹ * Complex.exp (askourInner z w) *
    (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2) : ℝ) : ℂ)

theorem generalizedBargmannKernel_def (n m : ℕ) :
    generalizedBargmannKernel n m = fun z w ↦
      ((Real.pi : ℂ) ^ n)⁻¹ * Complex.exp (askourInner z w) *
        (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) := by rfl

theorem generalizedBargmannKernel_apply (n m : ℕ) (z w : EuclideanSpace ℂ (Fin n)) :
    generalizedBargmannKernel n m z w =
      ((Real.pi : ℂ) ^ n)⁻¹ * Complex.exp (askourInner z w) *
        (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) := by rfl

theorem generalizedBargmannKernel_apply_natSub {n : ℕ} [NeZero n] (m : ℕ)
    (z w : EuclideanSpace ℂ (Fin n)) :
    generalizedBargmannKernel n m z w =
      ((Real.pi : ℂ) ^ n)⁻¹ * Complex.exp (askourInner z w) *
        (((Polynomial.genLaguerre ℝ ((n - 1 : ℕ) : ℝ) m).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) := by
  rw [generalizedBargmannKernel_apply, Nat.cast_sub NeZero.one_le, Nat.cast_one]

/-- Diagonal formula $K_m(z, z) = \pi^{-n} \frac{(n)_m}{m!} e^{\|z\|^2}$. -/
@[simp, grind =]
theorem generalizedBargmannKernel_self {n : ℕ} (m : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    generalizedBargmannKernel n m z z =
      (((Real.pi ^ n)⁻¹ * (pochhammerNat n m / (m.factorial : ℝ)) * Real.exp (‖z‖ ^ 2) : ℝ) :
        ℂ) := by
  rw [generalizedBargmannKernel_apply, sub_self, norm_zero, sq, mul_zero,
    Polynomial.eval_zero_genLaguerre, ← pochhammerNat_div_factorial_eq_ringChoose,
    askourInner_self, ← Complex.ofReal_exp, ← Complex.ofReal_pow]
  push_cast; ring

/-- Strict positivity of $\mathrm{Re}\,K_m(z, z)$ for $n \ge 1$. -/
theorem generalizedBargmannKernel_self_re_pos {n : ℕ} [NeZero n] (m : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    0 < (generalizedBargmannKernel n m z z).re := by
  rw [generalizedBargmannKernel_self, Complex.ofReal_re]
  exact mul_pos
    (mul_pos (inv_pos.mpr (pow_pos Real.pi_pos n))
      (div_pos (pochhammerNat_pos m) (Nat.cast_pos.mpr (Nat.factorial_pos m))))
    (Real.exp_pos _)

/-- Non-vanishing $K_m(z, z) \neq 0$ for $n \ge 1$. -/
theorem generalizedBargmannKernel_self_ne_zero {n : ℕ} [NeZero n] (m : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    generalizedBargmannKernel n m z z ≠ 0 := by
  intro h
  have hre := generalizedBargmannKernel_self_re_pos m z
  rw [h, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Hermitian symmetry $\overline{K_m(z, w)} = K_m(w, z)$. -/
@[simp, grind =]
theorem generalizedBargmannKernel_conj_symm {n : ℕ} (m : ℕ)
    (z w : EuclideanSpace ℂ (Fin n)) :
    starRingEnd ℂ (generalizedBargmannKernel n m z w) = generalizedBargmannKernel n m w z := by
  rw [generalizedBargmannKernel_apply, generalizedBargmannKernel_apply, map_mul, map_mul,
    ← Complex.exp_conj, conj_askourInner, norm_sub_rev z w]
  simp

/-- Squared modulus identity
$|K_m(z, w)|^2 = \pi^{-2n} e^{2\mathrm{Re}\langle z, w \rangle} (L_m^{n-1}(\|z - w\|^2))^2$. -/
theorem norm_generalizedBargmannKernel_sq {n : ℕ} (m : ℕ)
    (z w : EuclideanSpace ℂ (Fin n)) :
    ‖generalizedBargmannKernel n m z w‖ ^ 2 =
      Real.pi ^ (-(2 * n : ℤ)) * Real.exp (2 * (askourInner z w).re) *
        ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 := by
  rw [generalizedBargmannKernel_apply, norm_mul, norm_mul, mul_pow, mul_pow, norm_inv, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul, inv_pow, ← pow_mul,
    zpow_neg, show (2 * (n : ℤ)) = ((n * 2 : ℕ) : ℤ) by omega, zpow_natCast]
  congr 2

/-- The classical magnetic Berezin transform $B_m[\varphi](z) = \frac{m!}{\pi^n (n)_m}
\int_{\mathbb{C}^n} e^{-\|z - w\|^2} (L_m^{n-1}(\|z - w\|^2))^2 \varphi(w) \, d\nu(w)$. -/
noncomputable def magneticBerezinTransform (n m : ℕ)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  (((m.factorial : ℝ) / (Real.pi ^ n * pochhammerNat n m) : ℝ) : ℂ) *
    ∫ w : EuclideanSpace ℂ (Fin n),
      (((Real.exp (-‖z - w‖ ^ 2) *
        ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) * φ w)

theorem magneticBerezinTransform_def (n m : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℂ) :
    magneticBerezinTransform n m φ = fun z ↦
      (((m.factorial : ℝ) / (Real.pi ^ n * pochhammerNat n m) : ℝ) : ℂ) *
        ∫ w : EuclideanSpace ℂ (Fin n),
          (((Real.exp (-‖z - w‖ ^ 2) *
            ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) *
              φ w) := by rfl

theorem magneticBerezinTransform_apply (n m : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    magneticBerezinTransform n m φ z =
      (((m.factorial : ℝ) / (Real.pi ^ n * pochhammerNat n m) : ℝ) : ℂ) *
        ∫ w : EuclideanSpace ℂ (Fin n),
          (((Real.exp (-‖z - w‖ ^ 2) *
            ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) *
              φ w) := by rfl

theorem magneticBerezinTransform_apply_natSub {n : ℕ} [NeZero n] (m : ℕ)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    magneticBerezinTransform n m φ z =
      (((m.factorial : ℝ) / (Real.pi ^ n * pochhammerNat n m) : ℝ) : ℂ) *
        ∫ w : EuclideanSpace ℂ (Fin n),
          (((Real.exp (-‖z - w‖ ^ 2) *
            ((Polynomial.genLaguerre ℝ ((n - 1 : ℕ) : ℝ) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) *
              φ w) := by
  rw [magneticBerezinTransform_apply, Nat.cast_sub NeZero.one_le, Nat.cast_one]

@[simp, grind =]
theorem magneticBerezinTransform_zero (n m : ℕ) :
    magneticBerezinTransform n m 0 = 0 := by ext z; simp [magneticBerezinTransform_apply]

/-- Equivalence between the convolution formula for $B_m[\varphi](z)$ and the reproducing-kernel
Berezin transform $\int_{\mathbb{C}^n} \frac{|K_m(z, w)|^2}{K_m(z, z)} \varphi(w) \, d\gamma_n(w)$
for $n \ge 1$. -/
theorem magneticBerezinTransform_eq_kernel_integral {n : ℕ} [NeZero n] (m : ℕ)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    magneticBerezinTransform n m φ z =
      ∫ w : EuclideanSpace ℂ (Fin n),
        (((‖generalizedBargmannKernel n m z w‖ ^ 2 : ℝ) : ℂ) /
          generalizedBargmannKernel n m z z) * φ w ∂complexGaussianMeasure n := by
  have hpi : Real.pi ^ n ≠ 0 := pow_ne_zero n Real.pi_pos.ne'
  have hp : pochhammerNat n m ≠ 0 := pochhammerNat_ne_zero m
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hexp_z : Real.exp (‖z‖ ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [integral_complexGaussianMeasure_complex, magneticBerezinTransform_apply,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  have hzpow : Real.pi ^ (-(2 * n : ℤ)) = (Real.pi ^ n)⁻¹ * (Real.pi ^ n)⁻¹ := by
    rw [zpow_neg, show (2 * n : ℤ) = ((n + n : ℕ) : ℤ) by omega, zpow_natCast, pow_add, mul_inv]
  have hexp : Real.exp (2 * (askourInner z w).re) * Real.exp (-‖w‖ ^ 2) / Real.exp (‖z‖ ^ 2) =
      Real.exp (-‖z - w‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_sub, norm_sub_sq_eq]; congr 1; ring
  have hreal :
      Real.pi ^ (-(2 * n : ℤ)) * Real.exp (2 * (askourInner z w).re) *
          ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 /
        ((Real.pi ^ n)⁻¹ * (pochhammerNat n m / (m.factorial : ℝ)) * Real.exp (‖z‖ ^ 2)) *
          Real.exp (-‖w‖ ^ 2) =
      (m.factorial : ℝ) / (Real.pi ^ n * pochhammerNat n m) *
        (Real.exp (-‖z - w‖ ^ 2) *
          ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2) := by
    rw [hzpow, ← hexp]; field_simp
  rw [norm_generalizedBargmannKernel_sq, generalizedBargmannKernel_self, ← Complex.ofReal_div]
  symm
  calc
    ((Real.pi ^ (-(2 * n : ℤ)) * Real.exp (2 * (askourInner z w).re) *
          ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 /
        ((Real.pi ^ n)⁻¹ * (pochhammerNat n m / (m.factorial : ℝ)) * Real.exp (‖z‖ ^ 2)) : ℝ) :
          ℂ) * φ w * (Real.exp (-‖w‖ ^ 2) : ℂ)
        = ((Real.pi ^ (-(2 * n : ℤ)) * Real.exp (2 * (askourInner z w).re) *
            ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 /
          ((Real.pi ^ n)⁻¹ * (pochhammerNat n m / (m.factorial : ℝ)) * Real.exp (‖z‖ ^ 2)) *
            Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ) * φ w := by
      rw [Complex.ofReal_mul]; ring
    _ = (((m.factorial : ℝ) / (Real.pi ^ n * pochhammerNat n m) : ℝ) : ℂ) *
          (((Real.exp (-‖z - w‖ ^ 2) *
            ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) *
              φ w) := by
      rw [hreal, Complex.ofReal_mul, mul_assoc]

/-- The phase-deformed magnetic Berezin transform $\mathfrak{B}_m[\varphi](z)$ in its
reproducing-kernel quotient form
$\int_{\mathbb{C}^n} e^{\langle z, w \rangle} \frac{|K_m(z, w)|^2}{K_m(z, z) K_m(w, w)}
  \varphi(w) \, d\gamma_n(w)$. -/
noncomputable def deformedBerezinKernelForm (n m : ℕ)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∫ w : EuclideanSpace ℂ (Fin n),
    Complex.exp (askourInner z w) *
      (((‖generalizedBargmannKernel n m z w‖ ^ 2 : ℝ) : ℂ) /
        (generalizedBargmannKernel n m z z * generalizedBargmannKernel n m w w)) *
      φ w ∂complexGaussianMeasure n

theorem deformedBerezinKernelForm_def (n m : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℂ) :
    deformedBerezinKernelForm n m φ = fun z ↦
      ∫ w : EuclideanSpace ℂ (Fin n),
        Complex.exp (askourInner z w) *
          (((‖generalizedBargmannKernel n m z w‖ ^ 2 : ℝ) : ℂ) /
            (generalizedBargmannKernel n m z z * generalizedBargmannKernel n m w w)) *
          φ w ∂complexGaussianMeasure n := by rfl

theorem deformedBerezinKernelForm_apply (n m : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    deformedBerezinKernelForm n m φ z =
      ∫ w : EuclideanSpace ℂ (Fin n),
        Complex.exp (askourInner z w) *
          (((‖generalizedBargmannKernel n m z w‖ ^ 2 : ℝ) : ℂ) /
            (generalizedBargmannKernel n m z z * generalizedBargmannKernel n m w w)) *
          φ w ∂complexGaussianMeasure n := by rfl

@[simp, grind =]
theorem deformedBerezinKernelForm_zero (n m : ℕ) :
    deformedBerezinKernelForm n m 0 = 0 := by ext z; simp [deformedBerezinKernelForm_apply]

/-- The phase-deformed magnetic Berezin transform $\mathfrak{B}_m[\varphi](z)$ in its explicit
Laguerre-Gaussian integral form
$\left(\frac{m!}{(n)_m}\right)^2 \int_{\mathbb{C}^n} e^{\langle z, w \rangle - \|z - w\|^2}
  (L_m^{n-1}(\|z - w\|^2))^2 \varphi(w) \, d\gamma_n(w)$. -/
noncomputable def deformedBerezinTransform (n m : ℕ)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ((((m.factorial : ℝ) / pochhammerNat n m) ^ 2 : ℝ) : ℂ) *
    ∫ w : EuclideanSpace ℂ (Fin n),
      Complex.exp (askourInner z w - ((‖z - w‖ ^ 2 : ℝ) : ℂ)) *
        ((((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) *
        φ w ∂complexGaussianMeasure n

theorem deformedBerezinTransform_def (n m : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℂ) :
    deformedBerezinTransform n m φ = fun z ↦
      ((((m.factorial : ℝ) / pochhammerNat n m) ^ 2 : ℝ) : ℂ) *
        ∫ w : EuclideanSpace ℂ (Fin n),
          Complex.exp (askourInner z w - ((‖z - w‖ ^ 2 : ℝ) : ℂ)) *
            ((((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) *
            φ w ∂complexGaussianMeasure n := by rfl

theorem deformedBerezinTransform_apply (n m : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    deformedBerezinTransform n m φ z =
      ((((m.factorial : ℝ) / pochhammerNat n m) ^ 2 : ℝ) : ℂ) *
        ∫ w : EuclideanSpace ℂ (Fin n),
          Complex.exp (askourInner z w - ((‖z - w‖ ^ 2 : ℝ) : ℂ)) *
            ((((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) *
            φ w ∂complexGaussianMeasure n := by rfl

theorem deformedBerezinTransform_apply_natSub {n : ℕ} [NeZero n] (m : ℕ)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    deformedBerezinTransform n m φ z =
      ((((m.factorial : ℝ) / pochhammerNat n m) ^ 2 : ℝ) : ℂ) *
        ∫ w : EuclideanSpace ℂ (Fin n),
          Complex.exp (askourInner z w - ((‖z - w‖ ^ 2 : ℝ) : ℂ)) *
            ((((Polynomial.genLaguerre ℝ ((n - 1 : ℕ) : ℝ) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) *
            φ w ∂complexGaussianMeasure n := by
  rw [deformedBerezinTransform_apply, Nat.cast_sub NeZero.one_le, Nat.cast_one]

@[simp, grind =]
theorem deformedBerezinTransform_zero (n m : ℕ) :
    deformedBerezinTransform n m 0 = 0 := by ext z; simp [deformedBerezinTransform_apply]

/-- Pointwise equivalence between the reproducing-kernel quotient definition and the explicit
Laguerre-Gaussian integral definition of the phase-deformed magnetic Berezin transform
$\mathfrak{B}_m[\varphi](z)$ on $\mathbb{C}^n$ ($n \ge 1$). -/
theorem deformedBerezinKernelForm_eq_deformedBerezinTransform {n : ℕ} [NeZero n] (m : ℕ)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    deformedBerezinKernelForm n m φ z = deformedBerezinTransform n m φ z := by
  have hpi : Real.pi ^ n ≠ 0 := pow_ne_zero n Real.pi_pos.ne'
  have hp : pochhammerNat n m ≠ 0 := pochhammerNat_ne_zero m
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hexp_z : Real.exp (‖z‖ ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [deformedBerezinKernelForm_apply, deformedBerezinTransform_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  have hexp_w : Real.exp (‖w‖ ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  have hzpow : Real.pi ^ (-(2 * n : ℤ)) = (Real.pi ^ n)⁻¹ * (Real.pi ^ n)⁻¹ := by
    rw [zpow_neg, show (2 * n : ℤ) = ((n + n : ℕ) : ℤ) by omega, zpow_natCast, pow_add, mul_inv]
  have hexp_sub :
      Real.exp (2 * (askourInner z w).re) / (Real.exp (‖z‖ ^ 2) * Real.exp (‖w‖ ^ 2)) =
        Real.exp (-‖z - w‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_sub, norm_sub_sq_eq]; congr 1; ring
  have hreal :
      Real.pi ^ (-(2 * n : ℤ)) * Real.exp (2 * (askourInner z w).re) *
          ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 /
        (((Real.pi ^ n)⁻¹ * (pochhammerNat n m / (m.factorial : ℝ)) * Real.exp (‖z‖ ^ 2)) *
          ((Real.pi ^ n)⁻¹ * (pochhammerNat n m / (m.factorial : ℝ)) * Real.exp (‖w‖ ^ 2))) =
      ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 * Real.exp (-‖z - w‖ ^ 2) *
        ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 := by
    rw [hzpow, ← hexp_sub]; field_simp
  have hquot :
      (((‖generalizedBargmannKernel n m z w‖ ^ 2 : ℝ) : ℂ) /
          (generalizedBargmannKernel n m z z * generalizedBargmannKernel n m w w)) =
        ((((m.factorial : ℝ) / pochhammerNat n m) ^ 2 : ℝ) : ℂ) *
          Complex.exp (-((‖z - w‖ ^ 2 : ℝ) : ℂ)) *
          ((((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) := by
    rw [norm_generalizedBargmannKernel_sq, generalizedBargmannKernel_self,
      generalizedBargmannKernel_self, ← Complex.ofReal_mul, ← Complex.ofReal_div, hreal,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hquot]
  have hexp_add : Complex.exp (askourInner z w - ((‖z - w‖ ^ 2 : ℝ) : ℂ)) =
      Complex.exp (askourInner z w) * Complex.exp (-((‖z - w‖ ^ 2 : ℝ) : ℂ)) := by
    rw [sub_eq_add_neg, Complex.exp_add]
  rw [hexp_add]
  ring

/-- Operator-level equality between the kernel-quotient and explicit integral forms of
$\mathfrak{B}_m$. -/
theorem deformedBerezinKernelForm_eq_deformedBerezinTransform_fun {n : ℕ} [NeZero n] (m : ℕ)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) :
    deformedBerezinKernelForm n m φ = deformedBerezinTransform n m φ :=
  funext (deformedBerezinKernelForm_eq_deformedBerezinTransform m φ)

end BargmannAndDeformedBerezin

end Papers.arxiv_1210_7734
