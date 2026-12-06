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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Foundational RKHS Berezin Symbols and Complex Gaussian Measure on $\mathbb{C}^n$

This module formalizes the general reproducing-kernel Berezin symbol and Toeplitz transform from
Section 1 (eqs. (1.1)–(1.2)), together with the complex Euclidean carrier
`EuclideanSpace ℂ (Fin n)`, Hermitian inner product
$\langle z, w \rangle = \sum_{j=1}^n z_j \overline{w}_j$, real Euclidean isometry
$\mathbb{C}^n \simeq_{\mathbb{R}} \mathbb{R}^{2n}$, Gaussian volume integrals, and unnormalized
Gaussian measure $e^{-\|z\|^2} d\nu(z)$ for N. Askour, *A formula representing phase deformed
magnetic Berezin transforms as functions of the magnetic Laplacian on $\mathbb{C}^n$*
(`arXiv:1210.7734v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1210_7734.rkhsBerezinSymbol`, `Papers.arxiv_1210_7734.rkhsToeplitz`,
  `Papers.arxiv_1210_7734.rkhsBerezinSymbol_rkhsToeplitz`: the Berezin symbol, bounded Toeplitz
  operator, and reproducing-kernel integral formula on a general scalar RKHS.
* `Papers.arxiv_1210_7734.askourInner`: the Hermitian inner product
  $\langle z, w \rangle = \sum_{j=1}^n z_j \overline{w}_j$ on $\mathbb{C}^n$, linear in `z` and
  conjugate-linear in `w`.
* `Papers.arxiv_1210_7734.complexEuclideanRealEquiv`,
  `Papers.arxiv_1210_7734.complexEuclideanRealBasis`: the canonical real linear isometry
  $\mathbb{C}^n \simeq_{\mathbb{R}} \mathbb{R}^{2n}$ and associated real orthonormal basis.
* `Papers.arxiv_1210_7734.integral_exp_neg_mul_norm_sq`,
  `Papers.arxiv_1210_7734.complexGaussianMeasure`: the Gaussian integral
  $\int_{\mathbb{C}^n} e^{-a\|z\|^2} \, d\nu(z) = (\pi / a)^n$ and unnormalized complex Gaussian
  measure $e^{-\|z\|^2} d\nu(z)$ on `EuclideanSpace ℂ (Fin n)`.

## Source correspondence

* `arXiv:1210.7734v1`, Section 1, eqs. (1.1)–(1.2) (`main.tex` lines 35–47): `rkhsBerezinSymbol`,
  `rkhsToeplitz`, `rkhsBerezinSymbol_rkhsToeplitz`, `rkhsBerezinSymbol_rkhsToeplitz_kernel`.
* `arXiv:1210.7734v1`, Section 1, lines 50–66 and Section 3, line 576: `askourInner`,
  `complexGaussianMeasure`, `integrable_exp_neg_mul_norm_sq`, `integrable_exp_neg_norm_sq`,
  `integral_exp_neg_mul_norm_sq`, `integral_exp_neg_norm_sq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1210_7734

open MeasureTheory Complex InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace ComplexInnerProductSpace Topology

/-! ### 1. General RKHS Berezin Symbol, Toeplitz Operator, and Berezin Transform -/

section GeneralRKHS

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Berezin symbol $\widehat{A}(z) = \langle A k_z, k_z \rangle / K(z, z)$ of a bounded linear
operator $A$ on a scalar reproducing kernel Hilbert space `H` over `Ω`, where
$k_z = \mathrm{kerFun}\,H\,z\,1$ and $K(z, z) = \|k_z\|^2$. -/
noncomputable def rkhsBerezinSymbol [RKHS ℂ H Ω ℂ] (A : H →L[ℂ] H) (z : Ω) : ℂ :=
  ⟪RKHS.kerFun H z 1, A (RKHS.kerFun H z 1)⟫_ℂ / ((‖RKHS.kerFun H z 1‖ ^ 2 : ℝ) : ℂ)

theorem rkhsBerezinSymbol_def [RKHS ℂ H Ω ℂ] (A : H →L[ℂ] H) :
    rkhsBerezinSymbol A = fun z ↦
      ⟪RKHS.kerFun H z 1, A (RKHS.kerFun H z 1)⟫_ℂ / ((‖RKHS.kerFun H z 1‖ ^ 2 : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem rkhsBerezinSymbol_apply [RKHS ℂ H Ω ℂ] (A : H →L[ℂ] H) (z : Ω) :
    rkhsBerezinSymbol A z =
      ⟪RKHS.kerFun H z 1, A (RKHS.kerFun H z 1)⟫_ℂ / ((‖RKHS.kerFun H z 1‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- At any point $z \in \Omega$ with $k_z \neq 0$, the Berezin symbol of the identity is $1$. -/
theorem rkhsBerezinSymbol_id [RKHS ℂ H Ω ℂ] {z : Ω} (hz : RKHS.kerFun H z 1 ≠ 0) :
    rkhsBerezinSymbol (ContinuousLinearMap.id ℂ H) z = 1 := by
  have hnorm : (‖RKHS.kerFun H z 1‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  rw [rkhsBerezinSymbol_apply, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  exact div_self hnorm

/-- Additivity of the Berezin symbol in the bounded operator $A$. -/
theorem rkhsBerezinSymbol_add [RKHS ℂ H Ω ℂ] (A B : H →L[ℂ] H) (z : Ω) :
    rkhsBerezinSymbol (A + B) z = rkhsBerezinSymbol A z + rkhsBerezinSymbol B z := by
  rw [rkhsBerezinSymbol_apply, rkhsBerezinSymbol_apply, rkhsBerezinSymbol_apply, add_apply,
    inner_add_right, add_div]

/-- Complex homogeneity of the Berezin symbol in the bounded operator $A$. -/
theorem rkhsBerezinSymbol_smul [RKHS ℂ H Ω ℂ] (c : ℂ) (A : H →L[ℂ] H) (z : Ω) :
    rkhsBerezinSymbol (c • A) z = c * rkhsBerezinSymbol A z := by
  rw [rkhsBerezinSymbol_apply, rkhsBerezinSymbol_apply, smul_apply, inner_smul_right,
    mul_div_assoc]

/-- Pointwise bound $|\widehat{A}(z)| \le \|A\|$ on the Berezin symbol. -/
theorem norm_rkhsBerezinSymbol_le [RKHS ℂ H Ω ℂ] (A : H →L[ℂ] H) (z : Ω) :
    ‖rkhsBerezinSymbol A z‖ ≤ ‖A‖ := by
  rw [rkhsBerezinSymbol_apply, norm_div]
  set k : H := RKHS.kerFun H z 1
  by_cases hk : ‖k‖ = 0
  · rw [norm_eq_zero.mp hk]
    simp [norm_nonneg]
  · have hk2 : 0 < ‖k‖ ^ 2 := sq_pos_of_ne_zero hk
    rw [Complex.norm_real, Real.norm_of_nonneg hk2.le, div_le_iff₀ hk2]
    calc
      ‖⟪k, A k⟫_ℂ‖ ≤ ‖k‖ * ‖A k‖ := norm_inner_le_norm k (A k)
      _ ≤ ‖k‖ * (‖A‖ * ‖k‖) := mul_le_mul_of_nonneg_left (A.le_opNorm k) (norm_nonneg k)
      _ = ‖A‖ * ‖k‖ ^ 2 := by ring

/-- Scalar reproducing kernel identity $k_z(w) = \langle k_z, k_w \rangle_H$. -/
theorem rkhs_kerFun_one_apply [RKHS ℂ H Ω ℂ] (z w : Ω) :
    RKHS.kerFun H z 1 w = ⟪RKHS.kerFun H w 1, RKHS.kerFun H z 1⟫_ℂ := by
  rw [RKHS.kerFun_inner]
  simp

/-- Diagonal evaluation $K(z, z)(1) = \|k_z\|^2$ of the scalar reproducing kernel. -/
theorem rkhs_kernel_diag_one [RKHS ℂ H Ω ℂ] (z : Ω) :
    RKHS.kernel H z z 1 = ((‖RKHS.kerFun H z 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [← RKHS.kerFun_apply, rkhs_kerFun_one_apply, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

/-- Hermitian symmetry $|k_z(w)| = |K(z, w)(1)|$ of the scalar reproducing kernel modulus. -/
theorem rkhs_norm_kerFun_one_apply_eq_norm_kernel [RKHS ℂ H Ω ℂ] (z w : Ω) :
    ‖RKHS.kerFun H z 1 w‖ = ‖RKHS.kernel H z w 1‖ := by
  rw [← RKHS.kerFun_apply, rkhs_kerFun_one_apply, rkhs_kerFun_one_apply,
    ← inner_conj_symm (RKHS.kerFun H z 1) (RKHS.kerFun H w 1), RingHomIsometric.norm_map]

/-- The bounded Toeplitz operator $T_\varphi = \iota^* M_\varphi \iota$ on a Hilbert space `H`
isometrically embedded via $\iota : H \hookrightarrow L^2(\Omega, \mu)$, with symbol
$\varphi \in L^\infty(\Omega, \mu)$. -/
noncomputable def rkhsToeplitz {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ι : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (φ : Lp ℂ ∞ μ) : H →L[ℂ] H :=
  ι.toContinuousLinearMap.adjoint ∘L Lp.multiplicationOperator φ ∘L ι.toContinuousLinearMap

theorem rkhsToeplitz_def {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ι : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (φ : Lp ℂ ∞ μ) :
    rkhsToeplitz ι φ =
      ι.toContinuousLinearMap.adjoint ∘L Lp.multiplicationOperator φ ∘L ι.toContinuousLinearMap :=
  by rfl

@[simp, grind =]
theorem rkhsToeplitz_apply {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ι : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (φ : Lp ℂ ∞ μ) (f : H) :
    rkhsToeplitz ι φ f =
      ι.toContinuousLinearMap.adjoint (Lp.multiplicationOperator φ (ι f)) := by rfl

/-- Matrix elements of the Toeplitz operator $T_\varphi$ in $L^2(\Omega, \mu)$. -/
theorem inner_rkhsToeplitz {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ι : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (φ : Lp ℂ ∞ μ) (f g : H) :
    ⟪f, rkhsToeplitz ι φ g⟫_ℂ = ⟪ι f, Lp.multiplicationOperator φ (ι g)⟫_ℂ := by
  rw [rkhsToeplitz_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- Operator-norm bound $\|T_\varphi\| \le \|\varphi\|_{L^\infty}$ for a Toeplitz operator. -/
theorem norm_rkhsToeplitz_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ι : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (φ : Lp ℂ ∞ μ) :
    ‖rkhsToeplitz ι φ‖ ≤ ‖φ‖ := by
  have hι : ‖ι.toContinuousLinearMap‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le ι
  calc
    ‖rkhsToeplitz ι φ‖
        ≤ ‖ι.toContinuousLinearMap.adjoint‖ *
            ‖Lp.multiplicationOperator φ ∘L ι.toContinuousLinearMap‖ := by
      rw [rkhsToeplitz_def]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖Lp.multiplicationOperator (E := ℂ) φ‖ * 1) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      refine mul_le_mul hι ?_ (norm_nonneg _) zero_le_one
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hι (norm_nonneg _))
    _ ≤ ‖φ‖ := by simpa using Lp.norm_multiplicationOperator_le (E := ℂ) φ

/-- Integral representation of the Berezin symbol of a Toeplitz operator $T_\varphi$: when
$\iota(k_x)$ agrees $\mu$-a.e. with $k_x$,
$\widehat{T_\varphi}(z) = \|k_z\|^{-2} \int_\Omega |k_z(w)|^2 \varphi(w) \, d\mu(w)$. -/
theorem rkhsBerezinSymbol_rkhsToeplitz [RKHS ℂ H Ω ℂ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ι : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (φ : Lp ℂ ∞ μ) (z : Ω)
    (hι : ∀ x, (ι (RKHS.kerFun H x 1) : Ω → ℂ) =ᵐ[μ] RKHS.kerFun H x 1) :
    rkhsBerezinSymbol (rkhsToeplitz ι φ) z =
      (∫ w, ((‖RKHS.kerFun H z 1 w‖ ^ 2 : ℝ) : ℂ) * (φ : Ω → ℂ) w ∂μ) /
        ((‖RKHS.kerFun H z 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [rkhsBerezinSymbol_apply, inner_rkhsToeplitz, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hι z, Lp.multiplicationOperator_ae φ (ι (RKHS.kerFun H z 1))] with w hw hmul
  rw [hmul, hw, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_pow, mul_comm]

/-- Reproducing-kernel form $\widehat{T_\varphi}(z) =
K(z, z)^{-1} \int_\Omega |K(z, w)|^2 \varphi(w) \, d\mu(w)$ of the Berezin transform. -/
theorem rkhsBerezinSymbol_rkhsToeplitz_kernel [RKHS ℂ H Ω ℂ] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (ι : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (φ : Lp ℂ ∞ μ) (z : Ω)
    (hι : ∀ x, (ι (RKHS.kerFun H x 1) : Ω → ℂ) =ᵐ[μ] RKHS.kerFun H x 1) :
    rkhsBerezinSymbol (rkhsToeplitz ι φ) z =
      (∫ w, ((‖RKHS.kernel H z w 1‖ ^ 2 : ℝ) : ℂ) * (φ : Ω → ℂ) w ∂μ) /
        RKHS.kernel H z z 1 := by
  rw [rkhsBerezinSymbol_rkhsToeplitz ι φ z hι, rkhs_kernel_diag_one]
  simp_rw [rkhs_norm_kerFun_one_apply_eq_norm_kernel]

end GeneralRKHS

/-! ### 2. Complex Euclidean Space $\mathbb{C}^n$, Askour Inner Product, and Gaussian Measure -/

section ComplexEuclideanAndGaussian

/-- The Hermitian inner product $\langle z, w \rangle = \sum_{j=1}^n z_j \overline{w}_j$ on
$\mathbb{C}^n$ (`EuclideanSpace ℂ (Fin n)`), complex-linear in `z` and conjugate-linear in `w`. -/
noncomputable def askourInner {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) : ℂ := ⟪w, z⟫_ℂ

theorem askourInner_def {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    askourInner z w = ⟪w, z⟫_ℂ := by rfl

@[simp, grind =]
theorem askourInner_apply {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    askourInner z w = ∑ j : Fin n, z j * starRingEnd ℂ (w j) := by
  rw [askourInner_def, PiLp.inner_apply]
  rfl

/-- Diagonal evaluation $\langle z, z \rangle = \|z\|^2$ of `askourInner`. -/
theorem askourInner_self {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    askourInner z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [askourInner_def, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_pow]

/-- Conjugate symmetry $\overline{\langle z, w \rangle} = \langle w, z \rangle$. -/
theorem conj_askourInner {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    starRingEnd ℂ (askourInner z w) = askourInner w z := by
  rw [askourInner_def, askourInner_def, inner_conj_symm]

theorem askourInner_add_left {n : ℕ} (z₁ z₂ w : EuclideanSpace ℂ (Fin n)) :
    askourInner (z₁ + z₂) w = askourInner z₁ w + askourInner z₂ w := by
  rw [askourInner_def, askourInner_def, askourInner_def, inner_add_right]

theorem askourInner_smul_left {n : ℕ} (c : ℂ) (z w : EuclideanSpace ℂ (Fin n)) :
    askourInner (c • z) w = c * askourInner z w := by
  rw [askourInner_def, askourInner_def, inner_smul_right]

theorem askourInner_add_right {n : ℕ} (z w₁ w₂ : EuclideanSpace ℂ (Fin n)) :
    askourInner z (w₁ + w₂) = askourInner z w₁ + askourInner z w₂ := by
  rw [askourInner_def, askourInner_def, askourInner_def, inner_add_left]

theorem askourInner_smul_right {n : ℕ} (c : ℂ) (z w : EuclideanSpace ℂ (Fin n)) :
    askourInner z (c • w) = starRingEnd ℂ c * askourInner z w := by
  rw [askourInner_def, askourInner_def, inner_smul_left]

theorem askourInner_zero_left {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) :
    askourInner 0 w = 0 := by rw [askourInner_def, inner_zero_right]

theorem askourInner_zero_right {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    askourInner z 0 = 0 := by rw [askourInner_def, inner_zero_left]

/-- Cauchy–Schwarz inequality $|\langle z, w \rangle| \le \|z\| \, \|w\|$. -/
theorem norm_askourInner_le {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    ‖askourInner z w‖ ≤ ‖z‖ * ‖w‖ := by
  rw [askourInner_def, mul_comm]
  exact norm_inner_le_norm w z

/-- Agreement of $\mathrm{Re}\langle z, w \rangle$ with the canonical real inner product on
$\mathbb{C}^n \cong \mathbb{R}^{2n}$. -/
theorem re_askourInner_eq_inner_real {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    (askourInner z w).re = ⟪z, w⟫_ℝ := by
  rw [askourInner_apply, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.inner, mul_comm]

/-- Polarization identity $\|z - w\|^2 = \|z\|^2 - 2\mathrm{Re}\langle z, w \rangle + \|w\|^2$. -/
theorem norm_sub_sq_eq {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (askourInner z w).re + ‖w‖ ^ 2 := by
  rw [norm_sub_sq_real, re_askourInner_eq_inner_real]

/-- Elementary Cauchy inequality $\mathrm{Re}\langle z, w \rangle \le (\|z\|^2 + \|w\|^2) / 2$. -/
theorem re_askourInner_le_half_add_norm_sq {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    (askourInner z w).re ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  have h := sq_nonneg ‖z - w‖
  rw [norm_sub_sq_eq] at h
  linarith

private lemma finrank_real_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
    Complex.finrank_real_complex, finrank_euclideanSpace_fin]

/-- Canonical real linear isometry identifying `EuclideanSpace ℂ (Fin n)` with
`EuclideanSpace ℝ (Fin n × Fin 2)` via real and imaginary coordinate pairs $(x_j, y_j)$. -/
noncomputable def complexEuclideanRealEquiv (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin 2) where
  toFun z := WithLp.toLp 2 fun p : Fin n × Fin 2 ↦
    (Complex.orthonormalBasisOneI.repr (z p.1)) p.2
  invFun x := WithLp.toLp 2 fun j : Fin n ↦
    Complex.orthonormalBasisOneI.repr.symm (WithLp.toLp 2 fun k : Fin 2 ↦ x (j, k))
  left_inv z := by ext j; exact Complex.orthonormalBasisOneI.repr.symm_apply_apply (z j)
  right_inv x := by
    ext ⟨j, k⟩
    exact congr_fun (congr_arg WithLp.ofLp
      (Complex.orthonormalBasisOneI.repr.apply_symm_apply
        (WithLp.toLp 2 fun r : Fin 2 ↦ x (j, r)))) k
  map_add' z w := by
    ext ⟨j, k⟩
    exact congr_fun (congr_arg WithLp.ofLp
      (Complex.orthonormalBasisOneI.repr.map_add (z j) (w j))) k
  map_smul' c z := by
    ext ⟨j, k⟩
    exact congr_fun (congr_arg WithLp.ofLp
      (Complex.orthonormalBasisOneI.repr.map_smul c (z j))) k
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiso := Complex.orthonormalBasisOneI.repr.norm_map (z j)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq] at hiso
    change ∑ x : Fin 2, ‖(Complex.orthonormalBasisOneI.repr (z j)) x‖ ^ 2 = ‖z j‖ ^ 2
    exact hiso

/-- Real coordinate evaluation for `complexEuclideanRealEquiv` at `(j, 0)`. -/
@[simp, grind =]
theorem complexEuclideanRealEquiv_apply_zero {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    complexEuclideanRealEquiv n z (j, 0) = (z j).re := by
  change (Complex.orthonormalBasisOneI.repr (z j)) 0 = (z j).re
  simp

/-- Imaginary coordinate evaluation for `complexEuclideanRealEquiv` at `(j, 1)`. -/
@[simp, grind =]
theorem complexEuclideanRealEquiv_apply_one {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    complexEuclideanRealEquiv n z (j, 1) = (z j).im := by
  change (Complex.orthonormalBasisOneI.repr (z j)) 1 = (z j).im
  simp

/-- Inverse evaluation for `complexEuclideanRealEquiv`. -/
@[simp, grind =]
theorem complexEuclideanRealEquiv_symm_apply {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n × Fin 2)) (j : Fin n) :
    (complexEuclideanRealEquiv n).symm x j = (x (j, 0) : ℂ) + (x (j, 1) : ℂ) * I := by
  change Complex.orthonormalBasisOneI.repr.symm (WithLp.toLp 2 fun k : Fin 2 ↦ x (j, k)) = _
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]

/-- Canonical real orthonormal basis $\{e_j, i e_j\}_{j \in \mathrm{Fin}\,n}$ of
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def complexEuclideanRealBasis (n : ℕ) :
    OrthonormalBasis (Fin n × Fin 2) ℝ (EuclideanSpace ℂ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n × Fin 2) ℝ).map (complexEuclideanRealEquiv n).symm

theorem complexEuclideanRealBasis_def (n : ℕ) :
    complexEuclideanRealBasis n =
      (EuclideanSpace.basisFun (Fin n × Fin 2) ℝ).map (complexEuclideanRealEquiv n).symm := by
  rfl

/-- Real basis vector $(j, 0)$ equals `EuclideanSpace.single j 1`. -/
@[simp, grind =]
theorem complexEuclideanRealBasis_zero {n : ℕ} (j : Fin n) :
    complexEuclideanRealBasis n (j, 0) = EuclideanSpace.single j (1 : ℂ) := by
  ext i
  simp only [complexEuclideanRealBasis, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
  change Complex.orthonormalBasisOneI.repr.symm
    (WithLp.toLp 2 fun k : Fin 2 ↦
      (EuclideanSpace.single (j, (0 : Fin 2)) (1 : ℝ)) (i, k)) =
    (EuclideanSpace.single j (1 : ℂ)) i
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Imaginary basis vector $(j, 1)$ equals $i \cdot \mathrm{single}\,j\,1$. -/
@[simp, grind =]
theorem complexEuclideanRealBasis_one {n : ℕ} (j : Fin n) :
    complexEuclideanRealBasis n (j, 1) = I • EuclideanSpace.single j (1 : ℂ) := by
  ext i
  simp only [complexEuclideanRealBasis, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
  change Complex.orthonormalBasisOneI.repr.symm
    (WithLp.toLp 2 fun k : Fin 2 ↦
      (EuclideanSpace.single (j, (1 : Fin 2)) (1 : ℝ)) (i, k)) =
    I * (EuclideanSpace.single j (1 : ℂ)) i
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The coordinate map `WithLp.ofLp : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ)` preserves Lebesgue
`volume`. -/
theorem measurePreserving_ofLp_complex (n : ℕ) :
    MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℂ)) volume volume := by
  let e₁ := (complexEuclideanRealEquiv n).toMeasurableEquiv
  let e₂ := (MeasurableEquiv.toLp 2 (Fin n × Fin 2 → ℝ)).symm
  let e₃ := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.sigmaEquivProd (Fin n) (Fin 2)).symm
  let e₄ := MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin 2) ↦ ℝ)
  have h₁ : MeasurePreserving e₁ volume volume := LinearIsometryEquiv.measurePreserving _
  have h₂ : MeasurePreserving e₂ volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
  have h₃ : MeasurePreserving e₃ volume volume := volume_measurePreserving_piCongrLeft _ _
  have h₄ : MeasurePreserving e₄ volume volume :=
    TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin 2) ↦ (volume : Measure ℝ))
  have h₅ : MeasurePreserving
      (fun (a : Fin n → Fin 2 → ℝ) (i : Fin n) ↦
        ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm.trans
          Complex.orthonormalBasisOneI.measurableEquiv.symm) (a i))
      volume volume :=
    measurePreserving_pi
      (fun _ : Fin n ↦ (volume : Measure (Fin 2 → ℝ)))
      (fun _ : Fin n ↦ (volume : Measure ℂ)) fun _ ↦
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.trans
          Complex.orthonormalBasisOneI.measurePreserving_measurableEquiv.symm
  have hmp := h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))
  convert hmp using 1
  ext z j
  exact (Complex.orthonormalBasisOneI.repr.symm_apply_apply (z j)).symm

/-- The coordinate map `WithLp.toLp 2 : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n)` preserves Lebesgue
`volume`. -/
theorem measurePreserving_toLp_complex (n : ℕ) :
    MeasurePreserving (@WithLp.toLp 2 (Fin n → ℂ)) volume volume :=
  (show MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm volume volume from
    measurePreserving_ofLp_complex n).symm

/-- Lebesgue integrability of $z \mapsto e^{-a\|z\|^2}$ on $\mathbb{C}^n$ for $a > 0$. -/
theorem integrable_exp_neg_mul_norm_sq {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-a * ‖z‖ ^ 2)) volume := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin n))
  let e := (MeasurableEquiv.toLp 2 _).trans b.repr.symm.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp _).trans b.measurePreserving_repr_symm
  rw [← hmp.integrable_comp_emb e.measurableEmbedding]
  have hprod : ((fun z : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-a * ‖z‖ ^ 2)) ∘ e) =
      fun y ↦ ∏ i, Real.exp (-a * y i ^ 2) := by
    ext y
    change Real.exp (-a * ‖b.repr.symm (WithLp.toLp 2 y)‖ ^ 2) = ∏ i, Real.exp (-a * y i ^ 2)
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq ha

/-- Lebesgue integrability of $z \mapsto e^{-\|z\|^2}$ on $\mathbb{C}^n$. -/
theorem integrable_exp_neg_norm_sq (n : ℕ) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖z‖ ^ 2)) volume := by
  simpa using integrable_exp_neg_mul_norm_sq (n := n) zero_lt_one

/-- Gaussian integral identity $\int_{\mathbb{C}^n} e^{-a\|z\|^2} \, d\nu(z) = (\pi / a)^n$ for
$a > 0$. -/
theorem integral_exp_neg_mul_norm_sq {n : ℕ} {a : ℝ} (ha : 0 < a) :
    (∫ z : EuclideanSpace ℂ (Fin n), Real.exp (-a * ‖z‖ ^ 2)) = (Real.pi / a) ^ n := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin n))
  let e := (MeasurableEquiv.toLp 2 _).trans b.repr.symm.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp _).trans b.measurePreserving_repr_symm
  rw [← hmp.integral_comp' (f := e)]
  have hprod : (fun y : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n))) → ℝ ↦
      Real.exp (-a * ‖e y‖ ^ 2)) = fun y ↦ ∏ i, (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) (y i) := by
    ext y
    change Real.exp (-a * ‖b.repr.symm (WithLp.toLp 2 y)‖ ^ 2) = ∏ i, Real.exp (-a * y i ^ 2)
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
  rw [hprod, integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-a * t ^ 2)),
    Fintype.card_fin, finrank_real_euclideanSpace_complex, integral_gaussian, pow_mul,
    Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)]

/-- Unnormalized Gaussian integral $\int_{\mathbb{C}^n} e^{-\|z\|^2} \, d\nu(z) = \pi^n$. -/
theorem integral_exp_neg_norm_sq (n : ℕ) :
    (∫ z : EuclideanSpace ℂ (Fin n), Real.exp (-‖z‖ ^ 2)) = Real.pi ^ n := by
  simpa using integral_exp_neg_mul_norm_sq (n := n) zero_lt_one

/-- The unnormalized complex Gaussian measure $d\gamma_n(z) = e^{-\|z\|^2} d\nu(z)$ on
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def complexGaussianMeasure (n : ℕ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  volume.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2))

theorem complexGaussianMeasure_def (n : ℕ) :
    complexGaussianMeasure n =
      volume.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2)) := by rfl

private lemma measurable_gaussianDensity (n : ℕ) :
    Measurable fun z : EuclideanSpace ℂ (Fin n) ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2)) :=
  (Real.continuous_exp.comp ((continuous_norm.pow 2).neg)).measurable.ennreal_ofReal

/-- Total mass $\gamma_n(\mathbb{C}^n) = \pi^n$ of `complexGaussianMeasure n`. -/
@[simp, grind =]
theorem complexGaussianMeasure_univ (n : ℕ) :
    complexGaussianMeasure n Set.univ = ENNReal.ofReal (Real.pi ^ n) := by
  rw [complexGaussianMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_norm_sq n)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_norm_sq]

@[simp, grind =]
theorem complexGaussianMeasure_real_univ (n : ℕ) :
    (complexGaussianMeasure n).real Set.univ = Real.pi ^ n := by
  rw [measureReal_def, complexGaussianMeasure_univ,
    ENNReal.toReal_ofReal (pow_nonneg Real.pi_pos.le n)]

/-- `complexGaussianMeasure n` is a finite Borel measure on $\mathbb{C}^n$. -/
instance instIsFiniteMeasureComplexGaussianMeasure (n : ℕ) :
    IsFiniteMeasure (complexGaussianMeasure n) := by
  refine ⟨?_⟩
  rw [complexGaussianMeasure_univ]
  exact ENNReal.ofReal_lt_top

/-- `complexGaussianMeasure n` is absolutely continuous with respect to Lebesgue `volume`. -/
theorem complexGaussianMeasure_absolutelyContinuous (n : ℕ) :
    complexGaussianMeasure n ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- Lebesgue `volume` is absolutely continuous with respect to `complexGaussianMeasure n`. -/
theorem volume_absolutelyContinuous_complexGaussianMeasure (n : ℕ) :
    volume ≪ complexGaussianMeasure n :=
  absolutelyContinuous_withDensity_ofReal
    (Real.continuous_exp.comp ((continuous_norm.pow 2).neg)).measurable.aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)

/-- `complexGaussianMeasure n` assigns strictly positive measure to every nonempty open set. -/
instance instIsOpenPosMeasureComplexGaussianMeasure (n : ℕ) :
    (complexGaussianMeasure n).IsOpenPosMeasure :=
  (volume_absolutelyContinuous_complexGaussianMeasure n).isOpenPosMeasure

/-- Mutual almost-everywhere equivalence between `complexGaussianMeasure n` and `volume`. -/
@[simp, grind =]
theorem ae_complexGaussianMeasure_iff {n : ℕ} {p : EuclideanSpace ℂ (Fin n) → Prop} :
    (∀ᵐ z ∂complexGaussianMeasure n, p z) ↔ ∀ᵐ z ∂volume, p z := by
  rw [complexGaussianMeasure_def, ae_withDensity_iff (measurable_gaussianDensity n)]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun z ↦
    ⟨fun h ↦ h (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', fun h _ ↦ h⟩)

theorem ae_eq_complexGaussianMeasure_iff {n : ℕ} {α : Type*}
    {f g : EuclideanSpace ℂ (Fin n) → α} :
    (f =ᵐ[complexGaussianMeasure n] g) ↔ f =ᵐ[volume] g :=
  ae_complexGaussianMeasure_iff

/-- Bochner integration against `complexGaussianMeasure n` rewrites as Lebesgue integration with
weight $e^{-\|z\|^2}$. -/
theorem integral_complexGaussianMeasure {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : EuclideanSpace ℂ (Fin n) → E) :
    (∫ z, f z ∂complexGaussianMeasure n) = ∫ z, Real.exp (-‖z‖ ^ 2) • f z := by
  rw [complexGaussianMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianDensity n)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem integral_complexGaussianMeasure_complex {n : ℕ}
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) :
    (∫ z, φ z ∂complexGaussianMeasure n) = ∫ z, φ z * (Real.exp (-‖z‖ ^ 2) : ℂ) := by
  rw [integral_complexGaussianMeasure]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [Complex.real_smul, mul_comm]

/-- Integrability against `complexGaussianMeasure n` in terms of Lebesgue `volume`. -/
theorem integrable_complexGaussianMeasure_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℂ (Fin n) → E} :
    Integrable f (complexGaussianMeasure n) ↔
      Integrable (fun z ↦ Real.exp (-‖z‖ ^ 2) • f z) volume := by
  rw [complexGaussianMeasure_def,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianDensity n)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Equality of $L^2$ seminorms between `complexGaussianMeasure n` and unweighted Lebesgue
`volume` via the multiplier $e^{-\|z\|^2 / 2}$. -/
theorem eLpNorm_two_complexGaussianMeasure {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℂ (Fin n) → E}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 (complexGaussianMeasure n) =
      eLpNorm (fun z ↦ Real.exp (-‖z‖ ^ 2 / 2) • f z) 2 volume := by
  have hsqrt : ∀ z : EuclideanSpace ℂ (Fin n),
      √(Real.exp (-‖z‖ ^ 2)) = Real.exp (-‖z‖ ^ 2 / 2) := fun z ↦ by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1; ring
  rw [complexGaussianMeasure_def, ← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity volume
    (fun z : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖z‖ ^ 2))
    (Real.continuous_exp.comp ((continuous_norm.pow 2).neg)).measurable.aemeasurable hf]
  simp_rw [hsqrt]

/-- Square-integrability with respect to `complexGaussianMeasure n` is equivalent to unweighted
Lebesgue square-integrability of $z \mapsto e^{-\|z\|^2 / 2} f(z)$. -/
theorem memLp_two_complexGaussianMeasure_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℂ (Fin n) → E} :
    MemLp f 2 (complexGaussianMeasure n) ↔
      MemLp (fun z ↦ Real.exp (-‖z‖ ^ 2 / 2) • f z) 2 volume := by
  have hmeas_iff : AEStronglyMeasurable f (complexGaussianMeasure n) ↔
      AEStronglyMeasurable (fun z ↦ Real.exp (-‖z‖ ^ 2 / 2) • f z) volume := by
    refine ⟨fun hf ↦ (Real.continuous_exp.comp
      (((continuous_norm.pow 2).neg).div_const 2)).aestronglyMeasurable.smul
      (hf.mono_ac (volume_absolutelyContinuous_complexGaussianMeasure n)), fun hsmul ↦ ?_⟩
    have hf_vol : AEStronglyMeasurable f volume := by
      refine ((Real.continuous_exp.comp
        (((continuous_norm.pow 2)).div_const 2)).aestronglyMeasurable.smul hsmul).congr
        (Filter.Eventually.of_forall fun z ↦ ?_)
      change Real.exp (‖z‖ ^ 2 / 2) • (Real.exp (-‖z‖ ^ 2 / 2) • f z) = f z
      rw [smul_smul, ← Real.exp_add, show ‖z‖ ^ 2 / 2 + -‖z‖ ^ 2 / 2 = 0 by ring,
        Real.exp_zero, one_smul]
    exact hf_vol.mono_ac (complexGaussianMeasure_absolutelyContinuous n)
  refine ⟨fun hf ↦ ?_, fun hsmul ↦ ?_⟩
  · have hf_vol := hf.aestronglyMeasurable.mono_ac
      (volume_absolutelyContinuous_complexGaussianMeasure n)
    rw [memLp_iff] at hf ⊢
    rwa [← eLpNorm_two_complexGaussianMeasure hf_vol]
  · have hf_gauss := hmeas_iff.mpr hsmul.aestronglyMeasurable
    have hf_vol := hf_gauss.mono_ac (volume_absolutelyContinuous_complexGaussianMeasure n)
    rw [memLp_iff] at hsmul ⊢
    rwa [eLpNorm_two_complexGaussianMeasure hf_vol]

end ComplexEuclideanAndGaussian

end Papers.arxiv_1210_7734
