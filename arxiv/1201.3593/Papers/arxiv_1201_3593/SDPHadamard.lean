module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua Zhou, Kenneth Lange, "Path Following in
   the Exact Penalty Method of Convex Programming", arXiv:1201.3593 (v1),
   https://arxiv.org/abs/1201.3593. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_1201_3593.SDPDuplication

import PaperLib.Analysis.Matrix.HadamardVariation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Spectral Moore–Penrose Pseudoinverse and Simple Minimum-Eigenvalue Hadamard Calculus

Real symmetric spectral decomposition, Moore–Penrose uniqueness, Hadamard first and second
variation formulas, and $C^2$ smoothness, gradient, and Hessian formulas for `-ν₁(X)` at a simple
minimum eigenvalue, supporting Example 4.6 (lines 577–600) of Hua Zhou and Kenneth Lange, *Path
Following in the Exact Penalty Method of Convex Programming* (`arXiv:1201.3593`).

## Main declarations

- `spectralDecomp`, `spectralMoorePenrose`, `spectralDecomp_eq_of_isSymm`,
  `spectralMoorePenrose_penrose`, `eq_spectralMoorePenrose_of_penrose`,
  `spectralMoorePenrose_sub_simple_eq_sum_erase`, `dotProduct_spectralMoorePenrose_mulVec`:
  spectral Moore–Penrose pseudoinverse and its uniqueness via the four Penrose equations.
- `real_hadamard_first_variation_linear`, `real_hadamard_second_variation_linear_zero`:
  real symmetric Hadamard first and second eigenvalue variation formulas bridged from complex
  Hermitian perturbation theory.
- `contDiffAt_neg_minEigenvalue_of_simple`, `fderiv_neg_minEigenvalue_of_simple`,
  `hessianMatrix_neg_minEigenvalue_of_simple`, `posSemidef_hessianMatrix_of_convexOn_contDiffAt`:
  $C^2$ smoothness, gradient, Hessian, and positive-semidefiniteness of `-ν₁(X)` at simple
  minimum eigenvalues.

## Source correspondence

Anchored to `path-convprog.tex`, Section 4, Example 4.6
(lines 577–600).

-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped BigOperators ContDiff Gradient InnerProductSpace Matrix

namespace Papers.arxiv_1201_3593

section SpectralMPAndHadamard

/-- Spectral reconstruction `∑ i, μ_i b_i b_iᵀ` from an orthonormal basis `b` and spectrum `μ`. -/
def spectralDecomp {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin n, μ i • Matrix.vecMulVec (b i).ofLp (b i).ofLp

/-- Definitional unfolding of `spectralDecomp`. -/
theorem spectralDecomp_def {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : Fin n → ℝ) :
    spectralDecomp b μ = ∑ i : Fin n, μ i • Matrix.vecMulVec (b i).ofLp (b i).ofLp := rfl

/-- Spectral Moore–Penrose pseudoinverse `∑_{μ_i ≠ 0} μ_i⁻¹ b_i b_iᵀ`. -/
def spectralMoorePenrose {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin n, (if μ i = 0 then 0 else (μ i)⁻¹) • Matrix.vecMulVec (b i).ofLp (b i).ofLp

/-- Definitional unfolding of `spectralMoorePenrose`. -/
theorem spectralMoorePenrose_def {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (μ : Fin n → ℝ) :
    spectralMoorePenrose b μ =
      ∑ i : Fin n, (if μ i = 0 then 0 else (μ i)⁻¹) • Matrix.vecMulVec (b i).ofLp (b i).ofLp :=
  rfl

private lemma dotProduct_mulVec_comm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (u v : Fin n → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

private lemma vecMulVec_ofLp_mulVec_ofLp {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    Matrix.vecMulVec (b i).ofLp (b i).ofLp *ᵥ (b j).ofLp =
      (if i = j then 1 else 0) • (b i).ofLp := by
  have hdot : (b i).ofLp ⬝ᵥ (b j).ofLp = if i = j then 1 else 0 := by
    have hi := orthonormal_iff_ite.mp b.orthonormal i j
    rw [PiLp.inner_apply] at hi
    simpa only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using hi
  ext k; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply]
  have hsum : ∑ l : Fin n, (b i).ofLp k * (b i).ofLp l * (b j).ofLp l =
      (if i = j then 1 else 0) * (b i).ofLp k := by
    calc ∑ l : Fin n, (b i).ofLp k * (b i).ofLp l * (b j).ofLp l
        = (b i).ofLp k * ∑ l : Fin n, (b i).ofLp l * (b j).ofLp l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (if i = j then 1 else 0) * (b i).ofLp k := by rw [← dotProduct, hdot, mul_comm]
  rw [hsum]; by_cases hij : i = j <;> simp [hij]

private lemma matrix_eq_of_mulVec_basis {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ j : Fin n, M₁ *ᵥ (b j).ofLp = M₂ *ᵥ (b j).ofLp) : M₁ = M₂ := by
  have hvec : ∀ v : Fin n → ℝ, M₁ *ᵥ v = M₂ *ᵥ v := fun v ↦ by
    have hrep := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 v))
    rw [WithLp.ofLp_sum] at hrep; simp only [WithLp.ofLp_smul] at hrep
    rw [← hrep, Matrix.mulVec_sum, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h j]
  ext i k; simpa [Matrix.mulVec_single] using congrFun (hvec (Pi.single k 1)) i

private lemma spectralDecomp_mulVec_basis {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (μ : Fin n → ℝ) (j : Fin n) :
    spectralDecomp b μ *ᵥ (b j).ofLp = μ j • (b j).ofLp := by
  rw [spectralDecomp, Matrix.sum_mulVec]
  have hterm : ∀ i : Fin n,
      (μ i • Matrix.vecMulVec (b i).ofLp (b i).ofLp) *ᵥ (b j).ofLp =
        if i = j then μ j • (b j).ofLp else 0 := fun i ↦ by
    rw [Matrix.smul_mulVec, vecMulVec_ofLp_mulVec_ofLp]
    by_cases h : i = j <;> simp [h]
  simp [hterm]

/-- Spectral reconstruction of a real symmetric matrix `X` and of `ν₁ • 1 - X`. -/
theorem spectralDecomp_eq_of_isSymm {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hX
    X = spectralDecomp hH.eigenvectorBasis hH.eigenvalues ∧
      ∀ ν₁ : ℝ, ν₁ • (1 : Matrix (Fin n) (Fin n) ℝ) - X =
        spectralDecomp hH.eigenvectorBasis (fun j ↦ ν₁ - hH.eigenvalues j) := by
  dsimp only
  let hH := Matrix.isHermitian_iff_isSymm.mpr hX
  exact ⟨matrix_eq_of_mulVec_basis hH.eigenvectorBasis fun j ↦ by
      rw [spectralDecomp_mulVec_basis]; exact hH.mulVec_eigenvectorBasis j,
   fun ν₁ ↦ matrix_eq_of_mulVec_basis hH.eigenvectorBasis fun j ↦ by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hH.mulVec_eigenvectorBasis j, spectralDecomp_mulVec_basis, sub_smul]⟩

/-- Four Moore–Penrose equations for `M = spectralDecomp b μ` and `G = spectralMoorePenrose b μ`. -/
theorem spectralMoorePenrose_penrose {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (μ : Fin n → ℝ) :
    let M := spectralDecomp b μ
    let G := spectralMoorePenrose b μ
    M * G * M = M ∧ G * M * G = G ∧ (M * G).IsSymm ∧ (G * M).IsSymm := by
  intro M G
  have hG : G = spectralDecomp b (fun i ↦ if μ i = 0 then 0 else (μ i)⁻¹) := rfl
  have hsymm : ∀ ν : Fin n → ℝ, (spectralDecomp b ν).IsSymm := fun ν ↦ by
    ext p q
    simp only [spectralDecomp, Matrix.transpose_sum, Matrix.transpose_smul,
      Matrix.transpose_vecMulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hMG : M * G = spectralDecomp b (fun i ↦ if μ i = 0 then 0 else 1) :=
    matrix_eq_of_mulVec_basis b fun j ↦ by
      rw [← Matrix.mulVec_mulVec, hG, spectralDecomp_mulVec_basis, Matrix.mulVec_smul,
        spectralDecomp_mulVec_basis, spectralDecomp_mulVec_basis, smul_smul]
      by_cases hj : μ j = 0 <;> simp [hj]
  have hGM : G * M = spectralDecomp b (fun i ↦ if μ i = 0 then 0 else 1) :=
    matrix_eq_of_mulVec_basis b fun j ↦ by
      rw [← Matrix.mulVec_mulVec, hG, spectralDecomp_mulVec_basis, Matrix.mulVec_smul,
        spectralDecomp_mulVec_basis, spectralDecomp_mulVec_basis, smul_smul]
      by_cases hj : μ j = 0 <;> simp [hj]
  refine ⟨matrix_eq_of_mulVec_basis b fun j ↦ ?_, matrix_eq_of_mulVec_basis b fun j ↦ ?_,
      hMG ▸ hsymm _, hGM ▸ hsymm _⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, spectralDecomp_mulVec_basis,
      Matrix.mulVec_smul, hG, spectralDecomp_mulVec_basis, smul_smul, Matrix.mulVec_smul,
      spectralDecomp_mulVec_basis, smul_smul]; by_cases hj : μ j = 0 <;> simp [hj]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hG, spectralDecomp_mulVec_basis,
      Matrix.mulVec_smul, spectralDecomp_mulVec_basis, smul_smul, Matrix.mulVec_smul,
      spectralDecomp_mulVec_basis, smul_smul]; by_cases hj : μ j = 0 <;> simp [hj]

/-- **Uniqueness of the Moore–Penrose pseudoinverse**: any matrix `G` satisfying the four Penrose
equations for `M = spectralDecomp b μ` equals `spectralMoorePenrose b μ`. -/
theorem eq_spectralMoorePenrose_of_penrose {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (μ : Fin n → ℝ)
    {G : Matrix (Fin n) (Fin n) ℝ}
    (h1 : spectralDecomp b μ * G * spectralDecomp b μ = spectralDecomp b μ)
    (h2 : G * spectralDecomp b μ * G = G)
    (h3 : (spectralDecomp b μ * G).IsSymm) (h4 : (G * spectralDecomp b μ).IsSymm) :
    G = spectralMoorePenrose b μ := by
  let M := spectralDecomp b μ; let P := spectralMoorePenrose b μ
  obtain ⟨hP1, hP2, hP3, hP4⟩ := spectralMoorePenrose_penrose b μ
  have hMG : M * P = M * G := calc
    M * P = (M * G) * (M * P) := by rw [← Matrix.mul_assoc, h1]
    _ = (M * G)ᵀ * (M * P)ᵀ := by rw [h3.eq, hP3.eq]
    _ = Gᵀ * (M * P * M)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = M * G := by rw [hP1, ← Matrix.transpose_mul, h3.eq]
  have hGM : P * M = G * M := calc
    P * M = (P * M) * (G * M) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc M G M, h1]
    _ = (P * M)ᵀ * (G * M)ᵀ := by rw [hP4.eq, h4.eq]
    _ = (M * P * M)ᵀ * Gᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = G * M := by rw [hP1, ← Matrix.transpose_mul, h4.eq]
  calc G = (P * M) * G := by rw [hGM, h2]
    _ = P * (M * G) := by rw [Matrix.mul_assoc]
    _ = P * (M * P) := by rw [← hMG]
    _ = (P * M) * P := by rw [← Matrix.mul_assoc]
    _ = P := hP2

/-- Spectral formula for `(X - ν₁ I)⁻` when `ν₁ = μ i₀` is simple:
`(X - ν₁ I)⁻ = ∑_{i ≠ i₀} (μ_i - ν₁)⁻¹ u_i u_iᵀ`. -/
theorem spectralMoorePenrose_sub_simple_eq_sum_erase {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (μ : Fin n → ℝ)
    (i₀ : Fin n) (hsimple : ∀ i ≠ i₀, μ i ≠ μ i₀) :
    spectralMoorePenrose b (fun i ↦ μ i - μ i₀) =
      ∑ i ∈ Finset.univ.erase i₀, (μ i - μ i₀)⁻¹ • Matrix.vecMulVec (b i).ofLp (b i).ofLp := by
  rw [spectralMoorePenrose, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [sub_self, ↓reduceIte, zero_smul, zero_add]
  exact Finset.sum_congr rfl fun i hi ↦ by
    simp [sub_ne_zero.mpr (hsimple i (Finset.ne_of_mem_erase hi))]

/-- Quadratic-form expansion of `vᵀ (ν₁ I - X)⁻ w = ∑_{i ≠ i₀} (b_iᵀ v)(b_iᵀ w) / (ν₁ - μ_i)`. -/
theorem dotProduct_spectralMoorePenrose_mulVec {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (μ : Fin n → ℝ)
    (i₀ : Fin n) (hsimple : ∀ i ≠ i₀, μ i ≠ μ i₀) (v w : Fin n → ℝ) :
    v ⬝ᵥ (spectralMoorePenrose b (fun i ↦ μ i₀ - μ i) *ᵥ w) =
      ∑ i ∈ Finset.univ.erase i₀,
        ((b i).ofLp ⬝ᵥ v) * ((b i).ofLp ⬝ᵥ w) / (μ i₀ - μ i) := by
  have hmp : spectralMoorePenrose b (fun i ↦ μ i₀ - μ i) =
      ∑ i ∈ Finset.univ.erase i₀,
        (μ i₀ - μ i)⁻¹ • Matrix.vecMulVec (b i).ofLp (b i).ofLp := by
    rw [spectralMoorePenrose, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [sub_self, ↓reduceIte, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [sub_ne_zero.mpr (hsimple i (Finset.ne_of_mem_erase hi)).symm]
  rw [hmp, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_mul_inv, mul_comm (μ i₀ - μ i)⁻¹]
  congr 1
  calc v ⬝ᵥ (Matrix.vecMulVec (b i).ofLp (b i).ofLp *ᵥ w)
      = ∑ k : Fin n, v k * ∑ l : Fin n, (b i).ofLp k * (b i).ofLp l * w l := rfl
    _ = ∑ k : Fin n, ∑ l : Fin n, (b i).ofLp k * v k * ((b i).ofLp l * w l) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ k : Fin n, ((b i).ofLp k * v k) * ∑ l : Fin n, (b i).ofLp l * w l :=
        Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ((b i).ofLp ⬝ᵥ v) * ((b i).ofLp ⬝ᵥ w) := by rw [← Finset.sum_mul]; rfl

private noncomputable def realToComplexMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ := M.map Complex.ofReal

private noncomputable def realToComplexVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i ↦ (v.ofLp i : ℂ)

private lemma realToComplexMat_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) : (realToComplexMat M).IsHermitian := by
  ext i j; simpa [realToComplexMat] using congrArg Complex.ofReal (hM.apply i j)

private lemma realToComplexMat_toEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (realToComplexMat M).toEuclideanLin (realToComplexVec v) =
      realToComplexVec (WithLp.toLp 2 (M *ᵥ v.ofLp)) := by
  ext k; change (realToComplexMat M *ᵥ (realToComplexVec v).ofLp) k = (M *ᵥ v.ofLp) k
  simp [realToComplexMat, realToComplexVec, Matrix.mulVec, dotProduct]

private lemma inner_realToComplexVec {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪realToComplexVec u, realToComplexVec v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp [realToComplexVec, RCLike.inner_apply, Complex.ofReal_sum]

private noncomputable def realToComplexBasis {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  OrthonormalBasis.mk (v := fun i ↦ realToComplexVec (b i))
    (by
      rw [orthonormal_iff_ite]; intro i j
      rw [inner_realToComplexVec, orthonormal_iff_ite.mp b.orthonormal i j]
      split_ifs <;> simp)
    (by
      intro z _
      let zRe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ (z.ofLp k).re
      let zIm : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ (z.ofLp k).im
      have hz : z = ∑ i : Fin n, ((⟪b i, zRe⟫_ℝ : ℂ) + Complex.I * (⟪b i, zIm⟫_ℝ : ℂ)) •
          realToComplexVec (b i) := by
        ext k
        have h1 : (z.ofLp k).re = ∑ x : Fin n, ⟪b x, zRe⟫_ℝ * (b x).ofLp k := by
          have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp k) (b.sum_repr' zRe)
          simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, zRe] using this.symm
        have h2 : (z.ofLp k).im = ∑ x : Fin n, ⟪b x, zIm⟫_ℝ * (b x).ofLp k := by
          have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp k) (b.sum_repr' zIm)
          simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, zIm] using this.symm
        apply Complex.ext
        · rw [h1]; simp [realToComplexVec]
        · rw [h2]; simp [realToComplexVec]
      rw [hz]; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

private lemma hasDerivAt_realToComplexVec {n : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {u' : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ realToComplexVec (u s)) (realToComplexVec u') t :=
  (({ toFun := realToComplexVec
      map_add' := fun x y ↦ by ext k; simp [realToComplexVec]
      map_smul' := fun c x ↦ by
        ext k; simp [realToComplexVec, Complex.real_smul] } :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℂ (Fin n)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hu)

/-- **First Hadamard variation for real symmetric linear perturbations** `t ↦ X₀ + t • V`:
for a differentiable real eigenpair `(lam, u)` with `‖u t₀‖ = 1`,
`lam' = u(t₀) ⬝ᵥ (V *ᵥ u(t₀))`. -/
theorem real_hadamard_first_variation_linear {n : ℕ}
    {X₀ V : Matrix (Fin n) (Fin n) ℝ} (hX₀ : X₀.IsSymm) (hV : V.IsSymm)
    {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ lam' : ℝ}
    {u' : EuclideanSpace ℝ (Fin n)}
    (heig : ∀ᶠ t in 𝓝 t₀, (X₀ + t • V) *ᵥ (u t).ofLp = lam t • (u t).ofLp)
    (hlam : HasDerivAt lam lam' t₀) (hu : HasDerivAt u u' t₀) (hnorm : ‖u t₀‖ = 1) :
    lam' = (u t₀).ofLp ⬝ᵥ (V *ᵥ (u t₀).ofLp) := by
  have heigc : ∀ᶠ s : ℝ in 𝓝 t₀,
      (realToComplexMat X₀ + (s : ℂ) • realToComplexMat V).toEuclideanLin
          (realToComplexVec (u s)) = (lam s : ℂ) • (realToComplexVec (u s)) :=
    heig.mono fun s hs ↦ by
      rw [show realToComplexMat X₀ + (s : ℂ) • realToComplexMat V = realToComplexMat (X₀ + s • V)
        by ext i j; simp [realToComplexMat], realToComplexMat_toEuclideanLin]
      ext k; simpa [realToComplexVec] using congrArg Complex.ofReal (congrFun hs k)
  have hnormc : ‖realToComplexVec (u t₀)‖ = 1 := by
    have hsq : ‖realToComplexVec (u t₀)‖ ^ 2 = ‖u t₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [realToComplexVec]
    rw [hnorm, one_pow] at hsq; nlinarith [norm_nonneg (realToComplexVec (u t₀))]
  have hvar := Matrix.hadamard_first_variation_linear (realToComplexMat_isHermitian hX₀)
    (realToComplexMat_isHermitian hV) heigc hlam (hasDerivAt_realToComplexVec hu) hnormc
  rw [realToComplexMat_toEuclideanLin, inner_realToComplexVec, Complex.ofReal_re] at hvar
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hvar

/-- **Second Hadamard variation for real symmetric linear perturbations** `t ↦ X₀ + t • V`:
for a `C²` simple eigenpair `(lam, u)` with `X₀ b_j = μ_j b_j` and `u 0 = b_{i₀}`,
`-lam''(0) = -2 * u₀ᵀ V (μ_{i₀} I - X₀)⁻ V u₀`. -/
theorem real_hadamard_second_variation_linear_zero {n : ℕ}
    {X₀ V : Matrix (Fin n) (Fin n) ℝ} (hX₀ : X₀.IsSymm) (hV : V.IsSymm)
    {lam lam' : ℝ → ℝ} {u u' : ℝ → EuclideanSpace ℝ (Fin n)} {lam'' : ℝ}
    {u'' : EuclideanSpace ℝ (Fin n)}
    (heig : ∀ᶠ t in 𝓝 (0 : ℝ), (X₀ + t • V) *ᵥ (u t).ofLp = lam t • (u t).ofLp)
    (hlam : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt lam (lam' t) t) (hlam' : HasDerivAt lam' lam'' 0)
    (hu : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u'' 0)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (μ : Fin n → ℝ)
    (hb : ∀ j, X₀ *ᵥ (b j).ofLp = μ j • (b j).ofLp)
    (i₀ : Fin n) (hui : u 0 = b i₀) (hlami : lam 0 = μ i₀) (hsimple : ∀ j ≠ i₀, μ j ≠ μ i₀) :
    -lam'' = -2 * ((b i₀).ofLp ⬝ᵥ
      (V *ᵥ (spectralMoorePenrose b (fun j ↦ μ i₀ - μ j) *ᵥ (V *ᵥ (b i₀).ofLp)))) := by
  let bc := realToComplexBasis b
  have heigc : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
      (realToComplexMat X₀ + (s : ℂ) • realToComplexMat V).toEuclideanLin
          (realToComplexVec (u s)) = (lam s : ℂ) • (realToComplexVec (u s)) :=
    heig.mono fun s hs ↦ by
      rw [show realToComplexMat X₀ + (s : ℂ) • realToComplexMat V = realToComplexMat (X₀ + s • V)
        by ext i j; simp [realToComplexMat], realToComplexMat_toEuclideanLin]
      ext k; simpa [realToComplexVec] using congrArg Complex.ofReal (congrFun hs k)
  have hbc : ∀ j, (realToComplexMat X₀).toEuclideanLin (bc j) = (μ j : ℂ) • (bc j) := fun j ↦ by
    have hbj : bc j = realToComplexVec (b j) := by
      simp [bc, realToComplexBasis, OrthonormalBasis.coe_mk]
    rw [hbj, realToComplexMat_toEuclideanLin]; ext k
    simpa [realToComplexVec] using congrArg Complex.ofReal (congrFun (hb j) k)
  have hvar := Matrix.hadamard_second_variation_linear_zero (realToComplexMat_isHermitian hX₀)
    (realToComplexMat_isHermitian hV) heigc hlam hlam'
    (hu.mono fun t ht ↦ hasDerivAt_realToComplexVec ht) (hasDerivAt_realToComplexVec hu')
    bc μ hbc i₀ (by simp [bc, hui, realToComplexBasis, OrthonormalBasis.coe_mk]) hlami hsimple
  have hnorm_eq : ∀ j : Fin n,
      ‖⟪bc j, (realToComplexMat V).toEuclideanLin (bc i₀)⟫_ℂ‖ ^ 2 =
        ((b j).ofLp ⬝ᵥ (V *ᵥ (b i₀).ofLp)) ^ 2 := fun j ↦ by
    have hbj : bc j = realToComplexVec (b j) := by
      simp [bc, realToComplexBasis, OrthonormalBasis.coe_mk]
    have hbi : bc i₀ = realToComplexVec (b i₀) := by
      simp [bc, realToComplexBasis, OrthonormalBasis.coe_mk]
    rw [hbj, hbi, realToComplexMat_toEuclideanLin, inner_realToComplexVec, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
  rw [dotProduct_mulVec_comm hV, dotProduct_comm _ (V *ᵥ (b i₀).ofLp),
    dotProduct_spectralMoorePenrose_mulVec b μ i₀ hsimple]
  have hsum : ∑ j ∈ Finset.univ.erase i₀,
      ((b j).ofLp ⬝ᵥ (V *ᵥ (b i₀).ofLp)) * ((b j).ofLp ⬝ᵥ (V *ᵥ (b i₀).ofLp)) / (μ i₀ - μ j) =
      -∑ j ∈ Finset.univ.erase i₀,
        ‖⟪bc j, (realToComplexMat V).toEuclideanLin (bc i₀)⟫_ℂ‖ ^ 2 / (μ j - μ i₀) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hnorm_eq j, ← sq, ← div_neg, neg_sub]
  rw [hsum]; linarith

section SimpleMinEigenvalueSmoothness

private noncomputable def symmActCLM (n : ℕ) :
    EuclideanSpace ℝ (LowerTriIndex n) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  ({ toFun := fun x ↦ (Matrix.toEuclideanLin (symmOfLowerTriVec x.ofLp)).toContinuousLinearMap
     map_add' := fun x y ↦ by
       apply ContinuousLinearMap.ext; intro v; ext k
       change ((symmOfLowerTriVecLM n) (x + y).ofLp *ᵥ v.ofLp) k =
         (symmOfLowerTriVec x.ofLp *ᵥ v.ofLp) k + (symmOfLowerTriVec y.ofLp *ᵥ v.ofLp) k
       rw [WithLp.ofLp_add, map_add, Matrix.add_mulVec]; rfl
     map_smul' := fun c x ↦ by
       apply ContinuousLinearMap.ext; intro v; ext k
       change ((symmOfLowerTriVecLM n) (c • x).ofLp *ᵥ v.ofLp) k =
         c * (symmOfLowerTriVec x.ofLp *ᵥ v.ofLp) k
       rw [WithLp.ofLp_smul, map_smul, Matrix.smul_mulVec]; rfl } :
    EuclideanSpace ℝ (LowerTriIndex n) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).toContinuousLinearMap

private lemma inner_split_of_orth {n : ℕ} {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n)} (hT : T.IsSymmetric) {u w : EuclideanSpace ℝ (Fin n)} {l : ℝ}
    (hu : T u = l • u) (hunorm : ‖u‖ = 1) (hw : ⟪u, w⟫_ℝ = 0) (c : ℝ) :
    ‖c • u + w‖ ^ 2 = c ^ 2 + ‖w‖ ^ 2 ∧
      ⟪c • u + w, T (c • u + w)⟫_ℝ = c ^ 2 * l + ⟪w, T w⟫_ℝ := by
  have hn1 : ‖c • u + w‖ ^ 2 = c ^ 2 + ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_left, hw, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hunorm, one_pow, mul_one]
  have hTw : ⟪u, T w⟫_ℝ = 0 := by
    rw [← hT u w, hu, inner_smul_left, starRingEnd_apply, star_trivial, hw, mul_zero]
  have hwT : ⟪w, T u⟫_ℝ = 0 := by rw [hu, inner_smul_right, real_inner_comm, hw, mul_zero]
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hunorm, one_pow]
  have hquad : ⟪c • u + w, T (c • u + w)⟫_ℝ = c ^ 2 * l + ⟪w, T w⟫_ℝ := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_left, hTw, hwT, hu, inner_smul_right, huu]
    simp only [starRingEnd_apply, star_trivial]; ring
  exact ⟨hn1, hquad⟩

private lemma exists_local_simple_eigenpair {n : ℕ} [NeZero n]
    {x₀ : EuclideanSpace ℝ (LowerTriIndex n)} {i₀ : Fin n}
    (hsimple : ∀ j ≠ i₀,
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues i₀ <
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues j) :
    ∃ (lam : EuclideanSpace ℝ (LowerTriIndex n) → ℝ)
      (u : EuclideanSpace ℝ (LowerTriIndex n) → EuclideanSpace ℝ (Fin n)),
      ContDiffAt ℝ (ω : ℕ∞ω) lam x₀ ∧ ContDiffAt ℝ (ω : ℕ∞ω) u x₀ ∧
      lam x₀ = (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues i₀ ∧
      u x₀ = (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvectorBasis i₀ ∧
      (∀ᶠ x in 𝓝 x₀,
        symmOfLowerTriVec x.ofLp *ᵥ (u x).ofLp = lam x • (u x).ofLp ∧
          ‖u x‖ = 1 ∧ Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp) = lam x) := by
  let X₀ := symmOfLowerTriVec x₀.ofLp
  have hX₀ : X₀.IsSymm := isSymm_symmOfLowerTriVec x₀.ofLp
  let hH := Matrix.isHermitian_iff_isSymm.mpr hX₀
  let b := hH.eigenvectorBasis; let μ := hH.eigenvalues; let ν₁ : ℝ := μ i₀; let u₀ := b i₀
  let F : EuclideanSpace ℝ (LowerTriIndex n) × (ℝ × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) × ℝ := fun p ↦
    (WithLp.toLp 2 (symmOfLowerTriVec p.1.ofLp *ᵥ p.2.2.ofLp) - p.2.1 • p.2.2,
      ⟪p.2.2, p.2.2⟫_ℝ - 1)
  have hF_cd : ContDiff ℝ (ω : ℕ∞ω) F := by
    have hbil : ContDiff ℝ (ω : ℕ∞ω) (fun p : EuclideanSpace ℝ (LowerTriIndex n) ×
        (ℝ × EuclideanSpace ℝ (Fin n)) ↦ symmActCLM n p.1 p.2.2) :=
      ((symmActCLM n).contDiff.comp contDiff_fst).clm_apply (contDiff_snd.comp contDiff_snd)
    exact (hbil.sub ((contDiff_fst.comp contDiff_snd).smul
      (contDiff_snd.comp contDiff_snd))).prodMk
      (((contDiff_snd.comp contDiff_snd).inner ℝ (contDiff_snd.comp contDiff_snd)).sub
        contDiff_const)
  let D₂LM : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    { toFun := fun d ↦
        (WithLp.toLp 2 (X₀ *ᵥ d.2.ofLp) - ν₁ • d.2 - d.1 • u₀, 2 * ⟪u₀, d.2⟫_ℝ)
      map_add' := fun a b ↦ Prod.ext
        (by ext k; simp [Matrix.mulVec_add, add_smul]; ring)
        (by simp [inner_add_right, mul_add])
      map_smul' := fun c a ↦ Prod.ext
        (by ext k; simp [Matrix.mulVec_smul, smul_smul]; ring)
        (by simp [inner_smul_right]; ring) }
  let D₂ := D₂LM.toContinuousLinearMap
  have hD₂_deriv : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ F (x₀, q)) D₂ (ν₁, u₀) := by
    let L1LM : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun d ↦ WithLp.toLp 2 (X₀ *ᵥ d.2.ofLp)
        map_add' := fun a b ↦ by ext k; simp [Matrix.mulVec_add]
        map_smul' := fun c a ↦ by
          ext k; change (X₀ *ᵥ (c • a.2).ofLp) k = c * (X₀ *ᵥ a.2.ofLp) k
          rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
    have hL1 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (X₀ *ᵥ q.2.ofLp))
        L1LM.toContinuousLinearMap (ν₁, u₀) :=
      L1LM.toContinuousLinearMap.hasFDerivAt
    have hL2 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ q.1 • q.2)
        ((ν₁ • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))) +
          ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).smulRight u₀)) (ν₁, u₀) := by
      convert (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ)
        (F := EuclideanSpace ℝ (Fin n)) (p := (ν₁, u₀))).smul
        (hasFDerivAt_snd (p := (ν₁, u₀))) using 1
    have hL3 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin n))
      (p := (ν₁, u₀))).inner ℝ
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin n))
        (p := (ν₁, u₀)))).sub_const (1 : ℝ)
    convert ((hL1.sub hL2).prodMk hL3) using 1
    ext d <;> simp [D₂, D₂LM, L1LM, fderivInnerCLM_apply, real_inner_comm, sub_eq_add_neg,
      add_assoc, two_mul]
  have hL_eq : fderiv ℝ F (x₀, (ν₁, u₀)) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (LowerTriIndex n))
        (ℝ × EuclideanSpace ℝ (Fin n)) = D₂ := by
    have hcomp : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ F (x₀, q))
        (fderiv ℝ F (x₀, (ν₁, u₀)) ∘L
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (LowerTriIndex n))
            (ℝ × EuclideanSpace ℝ (Fin n))) (ν₁, u₀) :=
      (hF_cd.differentiable (by simp : (ω : ℕ∞ω) ≠ 0) (x₀, (ν₁, u₀))).hasFDerivAt.comp (ν₁, u₀)
        (hasFDerivAt_prodMk_right x₀ (ν₁, u₀))
    exact hcomp.unique hD₂_deriv
  have hD₂_inj : Function.Injective D₂ := by
    rw [injective_iff_map_eq_zero]; rintro ⟨dlam, du⟩ h0
    have h1 : WithLp.toLp 2 (X₀ *ᵥ du.ofLp) - ν₁ • du - dlam • u₀ = 0 := congrArg Prod.fst h0
    have h2 : 2 * ⟪u₀, du⟫_ℝ = 0 := congrArg Prod.snd h0
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    have heig0 : X₀.toEuclideanLin u₀ = ν₁ • u₀ := by
      ext k; exact congrFun (hH.mulVec_eigenvectorBasis i₀) k
    have hsym : ⟪u₀, WithLp.toLp 2 (X₀ *ᵥ du.ofLp)⟫_ℝ = ν₁ * ⟪u₀, du⟫_ℝ := by
      change ⟪u₀, X₀.toEuclideanLin du⟫_ℝ = _
      rw [← hT u₀ du, heig0, inner_smul_left, starRingEnd_apply, star_trivial]
    have hu0n : ⟪u₀, u₀⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, one_pow]
    have hdlam : dlam = 0 := by
      have hin := congrArg (fun z ↦ ⟪u₀, z⟫_ℝ) h1
      simp only [inner_sub_right, inner_smul_right, inner_zero_right, hsym, hu0n, mul_one] at hin
      linarith
    have hdu_eig : X₀.toEuclideanLin du = ν₁ • du := by
      rw [hdlam, zero_smul, sub_zero, sub_eq_zero] at h1; exact h1
    have hcoeff : ∀ j : Fin n, ⟪b j, du⟫_ℝ = 0 := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; linarith
      · have hbj : X₀.toEuclideanLin (b j) = μ j • b j := by
          ext k; exact congrFun (hH.mulVec_eigenvectorBasis j) k
        have hsymj := hT (b j) du
        rw [hbj, hdu_eig, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
          at hsymj
        exact (mul_eq_zero.mp (by linarith : (μ j - ν₁) * ⟪b j, du⟫_ℝ = 0)).resolve_left
          (sub_ne_zero.mpr (hsimple j hj).ne')
    exact Prod.ext hdlam (by rw [← b.sum_repr' du]; simp [hcoeff])
  let e₂ : (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    LinearEquiv.ofBijective D₂.toLinearMap
      ⟨hD₂_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [Module.finrank_prod, add_comm])).mp hD₂_inj⟩
  have hinv : (fderiv ℝ F (x₀, (ν₁, u₀)) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (LowerTriIndex n))
        (ℝ × EuclideanSpace ℝ (Fin n))).IsInvertible := by
    rw [hL_eq]
    exact ⟨{ toLinearEquiv := e₂
             continuous_toFun := D₂.continuous
             continuous_invFun := e₂.symm.toLinearMap.continuous_of_finiteDimensional },
      by ext d <;> rfl⟩
  let cdf := hF_cd.contDiffAt (x := (x₀, (ν₁, u₀)))
  let ψ := cdf.implicitFunction (by simp) hinv
  let lam : EuclideanSpace ℝ (LowerTriIndex n) → ℝ := fun x ↦ (ψ x).1
  let u : EuclideanSpace ℝ (LowerTriIndex n) → EuclideanSpace ℝ (Fin n) := fun x ↦ (ψ x).2
  have hψ_cd := cdf.contDiffAt_implicitFunction (by simp) hinv
  have hlam_cd := contDiffAt_fst.comp x₀ hψ_cd; have hu_cd := contDiffAt_snd.comp x₀ hψ_cd
  have hψ_self := cdf.implicitFunction_apply_self (by simp) hinv
  have hlam0 : lam x₀ = ν₁ := congrArg Prod.fst hψ_self
  have hu0 : u x₀ = u₀ := congrArg Prod.snd hψ_self
  have hF0 : F (x₀, (ν₁, u₀)) = 0 := by
    ext k
    · dsimp [ν₁, μ, u₀, b]
      change (X₀ *ᵥ (hH.eigenvectorBasis i₀).ofLp) k -
        hH.eigenvalues i₀ * (hH.eigenvectorBasis i₀).ofLp k = 0
      rw [congrFun (hH.mulVec_eigenvectorBasis i₀) k]; simp
    · simp [F, u₀, b.orthonormal.1 i₀]
  let δ : ℝ := if h : (Finset.univ.erase i₀).Nonempty then
    ((Finset.univ.erase i₀).inf' h μ - ν₁) / 2 else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with h
    · linarith [(Finset.lt_inf'_iff h).mpr fun j hj ↦ hsimple j (Finset.ne_of_mem_erase hj)]
    · exact one_pos
  have hortho_lb : ∀ w : EuclideanSpace ℝ (Fin n), ⟪u₀, w⟫_ℝ = 0 →
      (ν₁ + 2 * δ) * ‖w‖ ^ 2 ≤ ⟪w, X₀.toEuclideanLin w⟫_ℝ := fun w hw ↦ by
    have hw_rep : w = ∑ j : Fin n, ⟪b j, w⟫_ℝ • b j := (b.sum_repr' w).symm
    have hspec : ⟪w, X₀.toEuclideanLin w⟫_ℝ = ∑ j : Fin n, μ j * ‖⟪b j, w⟫_ℝ‖ ^ 2 := by
      have hAw : X₀.toEuclideanLin w = ∑ j : Fin n, (μ j * ⟪b j, w⟫_ℝ) • b j := by
        conv_lhs => rw [hw_rep, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hbj : X₀.toEuclideanLin (b j) = μ j • b j := by
          ext k; exact congrFun (hH.mulVec_eigenvectorBasis j) k
        rw [map_smul, hbj, smul_smul, mul_comm]
      rw [hAw, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, real_inner_comm w (b j), Real.norm_eq_abs, sq_abs]
      ring
    rw [hspec, ← b.sum_sq_norm_inner_right w, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j = i₀
    · subst hj; have h0 : ⟪b j, w⟫_ℝ = 0 := hw; simp [h0]
    · have hne : (Finset.univ.erase i₀).Nonempty :=
        ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
      rw [show ν₁ + 2 * δ = (Finset.univ.erase i₀).inf' hne μ by simp [δ, hne]; ring]
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le μ
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)) (sq_nonneg _)
  have hev_lam : ∀ᶠ x in 𝓝 x₀, lam x ≤ ν₁ + δ / 2 := by
    have htend : Tendsto lam (𝓝 x₀) (𝓝 ν₁) := by
      change Tendsto (Prod.fst ∘ ψ) (𝓝 x₀) (𝓝 ν₁)
      rw [← hlam0]; exact hlam_cd.continuousAt.tendsto
    exact htend.eventually (Iic_mem_nhds (by linarith))
  have hev_u : ∀ᶠ x in 𝓝 x₀, ‖u₀ - u x‖ ^ 2 ≤ 1 / 2 := by
    have hc : ContinuousAt (fun x ↦ ‖u₀ - u x‖ ^ 2) x₀ :=
      ((continuousAt_const.sub hu_cd.continuousAt).norm).pow 2
    have htend : Tendsto (fun x ↦ ‖u₀ - u x‖ ^ 2) (𝓝 x₀) (𝓝 0) := by
      simpa [hu0] using hc.tendsto
    exact htend.eventually (Iic_mem_nhds (by norm_num))
  have hev_mat : ∀ᶠ x in 𝓝 x₀,
      ‖(Matrix.toEuclideanLin (symmOfLowerTriVec x.ofLp - X₀)).toContinuousLinearMap‖ ≤ δ / 2 := by
    have hc : ContinuousAt (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
        ‖symmActCLM n x - symmActCLM n x₀‖) x₀ :=
      ((symmActCLM n).continuous.sub continuous_const).continuousAt.norm
    have htend : Tendsto (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
        ‖symmActCLM n x - symmActCLM n x₀‖) (𝓝 x₀) (𝓝 0) := by
      simpa using hc.tendsto
    refine (htend.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < δ / 2))).mono fun x hx ↦ ?_
    have heq : (Matrix.toEuclideanLin (symmOfLowerTriVec x.ofLp - X₀)).toContinuousLinearMap =
        symmActCLM n x - symmActCLM n x₀ := by
      apply ContinuousLinearMap.ext; intro v; ext k
      change ((symmOfLowerTriVec x.ofLp - X₀) *ᵥ v.ofLp) k =
        (symmOfLowerTriVec x.ofLp *ᵥ v.ofLp) k - (X₀ *ᵥ v.ofLp) k
      rw [Matrix.sub_mulVec]; rfl
    rwa [heq]
  refine ⟨lam, u, hlam_cd, hu_cd, hlam0, hu0, ?_⟩
  filter_upwards [cdf.eventually_apply_implicitFunction (by simp) hinv, hev_lam, hev_u, hev_mat]
    with x hx_eq hlam_le hu_le hmat_le
  rw [hF0] at hx_eq
  have hx_eig : symmOfLowerTriVec x.ofLp *ᵥ (u x).ofLp = lam x • (u x).ofLp := by
    ext k; have hk := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp k)
      (congrArg Prod.fst hx_eq)
    simp only [F, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hk
    exact sub_eq_zero.mp hk
  have hx_norm : ‖u x‖ = 1 := by
    have h2 : ‖u x‖ ^ 2 - 1 = 0 := by
      simpa [F, u, ψ, real_inner_self_eq_norm_sq] using congrArg Prod.snd hx_eq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  have hu_unit : (u x).ofLp ⬝ᵥ (u x).ofLp = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq (u x)
    rw [hx_norm, one_pow] at hsq
    simpa [dotProduct, sq, Real.norm_eq_abs] using hsq.symm
  have hmin_le : Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp) ≤ lam x := by
    calc Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)
        ≤ (u x).ofLp ⬝ᵥ (symmOfLowerTriVec x.ofLp *ᵥ (u x).ofLp) :=
          Matrix.minEigenvalue_le_dotProduct _ hu_unit
      _ = lam x := by rw [hx_eig, dotProduct_smul, hu_unit, smul_eq_mul, mul_one]
  have hle_min : lam x ≤ Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp) := by
    have : Nonempty {v : Fin n → ℝ // v ⬝ᵥ v = 1} :=
      ⟨⟨Pi.single 0 1, by rw [dotProduct_single, mul_one, Pi.single_eq_same]⟩⟩
    rw [Matrix.minEigenvalue_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨⟨v_raw, hv_unit⟩, rfl⟩
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v_raw
    let c := ⟪u x, v⟫_ℝ; let w := v - c • u x
    have hw_orth : ⟪u x, w⟫_ℝ = 0 := by
      simp [w, c, inner_sub_right, inner_smul_right, hx_norm]
    have hTx := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x.ofLp))
    have hT0 := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    have heig_x : (symmOfLowerTriVec x.ofLp).toEuclideanLin (u x) = lam x • u x := by
      ext k; exact congrFun hx_eig k
    have heig_0 : X₀.toEuclideanLin u₀ = ν₁ • u₀ := by
      ext k; exact congrFun (hH.mulVec_eigenvectorBasis i₀) k
    obtain ⟨hc_sq, hv_quad⟩ := inner_split_of_orth hTx heig_x hx_norm hw_orth c
    have hv_eq : c • u x + w = v := by simp [w]
    have hv_norm : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [v, dotProduct, Real.norm_eq_abs, sq] using hv_unit
    rw [hv_eq] at hc_sq hv_quad
    rw [hv_norm] at hc_sq
    let α := ⟪u₀, w⟫_ℝ; let w₀ := w - α • u₀
    have hu0_norm : ‖u₀‖ = 1 := b.orthonormal.1 i₀
    have hw₀_orth : ⟪u₀, w₀⟫_ℝ = 0 := by
      simp [w₀, α, inner_sub_right, inner_smul_right, hu0_norm]
    obtain ⟨hα_sq, hw_split⟩ := inner_split_of_orth hT0 heig_0 hu0_norm hw₀_orth α
    rw [show α • u₀ + w₀ = w by simp [w₀]] at hα_sq hw_split
    have hα_bd : α ^ 2 ≤ (1 / 2) * ‖w‖ ^ 2 := by
      have hcs : |α| ≤ ‖u₀ - u x‖ * ‖w‖ := by
        rw [show α = ⟪u₀ - u x, w⟫_ℝ by rw [inner_sub_left, hw_orth, sub_zero]]
        exact abs_real_inner_le_norm _ _
      have hcsq : α ^ 2 ≤ ‖u₀ - u x‖ ^ 2 * ‖w‖ ^ 2 := by
        calc α ^ 2 = |α| ^ 2 := (sq_abs α).symm
          _ ≤ (‖u₀ - u x‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
          _ = ‖u₀ - u x‖ ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ 2
      exact hcsq.trans (mul_le_mul_of_nonneg_right hu_le (sq_nonneg _))
    have hw_X₀ : (ν₁ + δ) * ‖w‖ ^ 2 ≤ ⟪w, X₀.toEuclideanLin w⟫_ℝ := by
      have hlb := hortho_lb w₀ hw₀_orth
      have hw0_sq : ‖w₀‖ ^ 2 = ‖w‖ ^ 2 - α ^ 2 := by linarith [hα_sq]
      have hrew : (ν₁ + 2 * δ) * ‖w₀‖ ^ 2 = (ν₁ + 2 * δ) * (‖w‖ ^ 2 - α ^ 2) := by rw [hw0_sq]
      have hdiff : (α ^ 2 * ν₁ + (ν₁ + 2 * δ) * (‖w‖ ^ 2 - α ^ 2)) - (ν₁ + δ) * ‖w‖ ^ 2 =
          δ * (‖w‖ ^ 2 - 2 * α ^ 2) := by ring
      have hnonneg : 0 ≤ δ * (‖w‖ ^ 2 - 2 * α ^ 2) := mul_nonneg hδ_pos.le (by linarith [hα_bd])
      linarith [hw_split]
    have hdiff_bd : |⟪w, (symmOfLowerTriVec x.ofLp - X₀).toEuclideanLin w⟫_ℝ| ≤
        (δ / 2) * ‖w‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm w ((symmOfLowerTriVec x.ofLp - X₀).toEuclideanLin w)
      have h2 : ‖(symmOfLowerTriVec x.ofLp - X₀).toEuclideanLin w‖ ≤
          ‖(Matrix.toEuclideanLin (symmOfLowerTriVec x.ofLp - X₀)).toContinuousLinearMap‖ * ‖w‖ :=
        (Matrix.toEuclideanLin (symmOfLowerTriVec x.ofLp - X₀)).toContinuousLinearMap.le_opNorm w
      have hcs : |⟪w, (symmOfLowerTriVec x.ofLp - X₀).toEuclideanLin w⟫_ℝ| ≤
          ‖w‖ * (‖(Matrix.toEuclideanLin (symmOfLowerTriVec x.ofLp - X₀)).toContinuousLinearMap‖ *
            ‖w‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg w))
      calc |⟪w, (symmOfLowerTriVec x.ofLp - X₀).toEuclideanLin w⟫_ℝ|
          ≤ ‖(Matrix.toEuclideanLin (symmOfLowerTriVec x.ofLp - X₀)).toContinuousLinearMap‖ *
              ‖w‖ ^ 2 := by linarith [show ‖w‖ *
              (‖(Matrix.toEuclideanLin (symmOfLowerTriVec x.ofLp - X₀)).toContinuousLinearMap‖ *
                ‖w‖) = ‖(Matrix.toEuclideanLin
                (symmOfLowerTriVec x.ofLp - X₀)).toContinuousLinearMap‖ * ‖w‖ ^ 2 by ring]
        _ ≤ (δ / 2) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hmat_le (sq_nonneg _)
    have hw_X : lam x * ‖w‖ ^ 2 ≤ ⟪w, (symmOfLowerTriVec x.ofLp).toEuclideanLin w⟫_ℝ := by
      have hlin : ⟪w, (symmOfLowerTriVec x.ofLp).toEuclideanLin w⟫_ℝ =
          ⟪w, X₀.toEuclideanLin w⟫_ℝ +
            ⟪w, (symmOfLowerTriVec x.ofLp - X₀).toEuclideanLin w⟫_ℝ := by
        have hsub : (symmOfLowerTriVec x.ofLp - X₀).toEuclideanLin w =
            (symmOfLowerTriVec x.ofLp).toEuclideanLin w - X₀.toEuclideanLin w := by
          ext k
          change ((symmOfLowerTriVec x.ofLp - X₀) *ᵥ w.ofLp) k =
            (symmOfLowerTriVec x.ofLp *ᵥ w.ofLp) k - (X₀ *ᵥ w.ofLp) k
          rw [Matrix.sub_mulVec]; rfl
        rw [hsub, inner_sub_right]; ring
      have hge := (abs_le.mp hdiff_bd).1
      have hlamw : lam x * ‖w‖ ^ 2 ≤ (ν₁ + δ / 2) * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hlam_le (sq_nonneg _)
      linarith
    have hvin : v_raw ⬝ᵥ (symmOfLowerTriVec x.ofLp *ᵥ v_raw) =
        ⟪v, (symmOfLowerTriVec x.ofLp).toEuclideanLin v⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [v, dotProduct, mul_comm]
    dsimp only; rw [hvin, hv_quad]
    calc lam x = (c ^ 2 + ‖w‖ ^ 2) * lam x := by rw [← hc_sq, one_mul]
      _ ≤ c ^ 2 * lam x + ⟪w, (symmOfLowerTriVec x.ofLp).toEuclideanLin w⟫_ℝ := by
          linarith
  exact ⟨hx_eig, hx_norm, le_antisymm hmin_le hle_min⟩

end SimpleMinEigenvalueSmoothness

/-- **Smoothness of `-ν₁(X)` at a simple minimum eigenvalue**: if `X₀ = symmOfLowerTriVec x₀`
has simple minimum eigenvalue `ν₁ = λ_{i₀}(X₀)`, then `x ↦ -minEigenvalue (symmOfLowerTriVec x)`
is `C²` at `x₀`. -/
theorem contDiffAt_neg_minEigenvalue_of_simple {n : ℕ} [NeZero n]
    {x₀ : EuclideanSpace ℝ (LowerTriIndex n)} {i₀ : Fin n}
    (hsimple : ∀ j ≠ i₀,
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues i₀ <
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues j) :
    ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀ := by
  obtain ⟨lam, _, hlam_cd, _, _, _, hev⟩ := exists_local_simple_eigenpair hsimple
  exact (hlam_cd.of_le (by simp)).neg.congr_of_eventuallyEq
    (hev.mono fun x hx ↦ by dsimp only; rw [hx.2.2])

/-- **First partial derivative of `-ν₁(X)`**:
`∂/∂x_{ij} (-ν₁(X)) = - u₀ᵀ (∂X/∂x_{ij}) u₀ = -(2 - δ_{ij}) (u₀)_i (u₀)_j`. -/
theorem fderiv_neg_minEigenvalue_of_simple {n : ℕ} [NeZero n]
    {x₀ : EuclideanSpace ℝ (LowerTriIndex n)} {i₀ : Fin n}
    (hsimple : ∀ j ≠ i₀,
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues i₀ <
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues j)
    (ij : LowerTriIndex n) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)
    let u₀ := (hH.eigenvectorBasis i₀).ofLp
    fderiv ℝ (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀ (EuclideanSpace.single ij 1) =
      -(u₀ ⬝ᵥ (lowerTriBasisMatrix ij *ᵥ u₀)) ∧
    fderiv ℝ (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀ (EuclideanSpace.single ij 1) =
      -((if ij.1.1 = ij.1.2 then 1 else 2) * u₀ ij.1.1 * u₀ ij.1.2) := by
  intro hH u₀
  obtain ⟨lam, u, hlam_cd, hu_cd, _, hu0, hev⟩ := exists_local_simple_eigenpair hsimple
  let v := EuclideanSpace.single ij (1 : ℝ)
  have hfd_eq : fderiv ℝ (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀ = -fderiv ℝ lam x₀ := by
    have hev_neg : (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) =ᶠ[𝓝 x₀] fun x ↦ -lam x :=
      hev.mono fun x hx ↦ by dsimp only; rw [hx.2.2]
    rw [hev_neg.fderiv_eq]
    exact (hlam_cd.differentiableAt (by simp)).hasFDerivAt.neg.fderiv
  have hline : HasDerivAt (fun t : ℝ ↦ lam (x₀ + t • v)) (fderiv ℝ lam x₀ v) 0 := by
    have hfx := (hlam_cd.differentiableAt (by simp)).hasFDerivAt
    rw [← show x₀ + (0 : ℝ) • v = x₀ by simp] at hfx
    convert hfx.comp_hasDerivAt (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀) using 1
    · rfl
    · simp
  have huline : HasDerivAt (fun t : ℝ ↦ u (x₀ + t • v)) (fderiv ℝ u x₀ v) 0 := by
    have hfx := (hu_cd.differentiableAt (by simp)).hasFDerivAt
    rw [← show x₀ + (0 : ℝ) • v = x₀ by simp] at hfx
    convert hfx.comp_hasDerivAt (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀) using 1
    · rfl
    · simp
  have heig_line : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      (symmOfLowerTriVec x₀.ofLp + t • lowerTriBasisMatrix ij) *ᵥ (u (x₀ + t • v)).ofLp =
        lam (x₀ + t • v) • (u (x₀ + t • v)).ofLp := by
    have hc : ContinuousAt (fun t : ℝ ↦ x₀ + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hev' : ∀ᶠ y in 𝓝 (x₀ + (0 : ℝ) • v),
        symmOfLowerTriVec y.ofLp *ᵥ (u y).ofLp = lam y • (u y).ofLp ∧
          ‖u y‖ = 1 ∧ Matrix.minEigenvalue (symmOfLowerTriVec y.ofLp) = lam y := by
      simpa only [zero_smul, add_zero] using hev
    filter_upwards [hc.eventually hev'] with t ht
    have hmat : symmOfLowerTriVec (x₀ + t • v).ofLp =
        symmOfLowerTriVec x₀.ofLp + t • lowerTriBasisMatrix ij := by
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, ← one_smul ℝ x₀.ofLp, symmOfLowerTriVec_add_smul,
        one_smul, one_smul]
      simp [v, lowerTriBasisMatrix_def]
    rw [← hmat]
    exact ht.1
  have hvar := real_hadamard_first_variation_linear (isSymm_symmOfLowerTriVec x₀.ofLp)
    (isSymm_symmOfLowerTriVec _) heig_line hline huline
    (by rw [zero_smul, add_zero, hu0]; exact hH.eigenvectorBasis.orthonormal.1 i₀)
  rw [zero_smul, add_zero, hu0] at hvar
  have h1 : fderiv ℝ (fun x ↦ -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀ v =
      -(u₀ ⬝ᵥ (lowerTriBasisMatrix ij *ᵥ u₀)) := by
    rw [hfd_eq, neg_apply, hvar]; rfl
  exact ⟨h1, h1.trans (by rw [dotProduct_lowerTriBasisMatrix_mulVec])⟩

/-- **Second partial derivative of `-ν₁(X)`**: at a symmetric matrix
`X₀ = symmOfLowerTriVec x₀` with simple minimum eigenvalue `ν₁ = λ_{i₀}(X₀)` and unit eigenvector
`u₀`, `H(-ν₁)(x₀)_{ij,kl} = -2 u₀ᵀ V_{ij} (ν₁ I - X₀)⁻ V_{kl} u₀`. -/
theorem hessianMatrix_neg_minEigenvalue_of_simple {n : ℕ} [NeZero n]
    {x₀ : EuclideanSpace ℝ (LowerTriIndex n)} {i₀ : Fin n}
    (hsimple : ∀ j ≠ i₀,
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues i₀ <
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)).eigenvalues j)
    (ij kl : LowerTriIndex n) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmOfLowerTriVec x₀.ofLp)
    let u₀ := (hH.eigenvectorBasis i₀).ofLp
    let mp := spectralMoorePenrose hH.eigenvectorBasis
      (fun m ↦ hH.eigenvalues i₀ - hH.eigenvalues m)
    Optimization.hessianMatrix (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
        -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) x₀ ij kl =
      -2 * (u₀ ⬝ᵥ (lowerTriBasisMatrix ij *ᵥ (mp *ᵥ (lowerTriBasisMatrix kl *ᵥ u₀)))) := by
  intro hH u₀ mp
  obtain ⟨lam, u, hlam_cd, hu_cd, hlam0, hu0, hev⟩ := exists_local_simple_eigenpair hsimple
  have hev_neg : (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) =ᶠ[𝓝 x₀] fun x ↦ -lam x :=
    hev.mono fun x hx ↦ by dsimp only; rw [hx.2.2]
  have hev_fd : fderiv ℝ (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) =ᶠ[𝓝 x₀] fun x ↦ -fderiv ℝ lam x := by
    have hdiff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ lam x :=
      ((hlam_cd.of_le (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
        h.differentiableAt one_ne_zero
    filter_upwards [hev_neg.eventuallyEq_nhds, hdiff] with x hx hx_diff
    rw [hx.fderiv_eq]; exact hx_diff.hasFDerivAt.neg.fderiv
  have h2_eq : fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp))) x₀ = -fderiv ℝ (fderiv ℝ lam) x₀ := by
    rw [hev_fd.fderiv_eq]; exact (hlam_cd.hasFDerivAt_fderiv (by simp)).neg.fderiv
  have hdiag : ∀ v : EuclideanSpace ℝ (LowerTriIndex n),
      -fderiv ℝ (fderiv ℝ lam) x₀ v v =
        -2 * (u₀ ⬝ᵥ (symmOfLowerTriVec v.ofLp *ᵥ (mp *ᵥ (symmOfLowerTriVec v.ofLp *ᵥ u₀)))) := by
    intro v
    let γ : ℝ → EuclideanSpace ℝ (LowerTriIndex n) := fun t ↦ x₀ + t • v
    have hγ0 : γ 0 = x₀ := by simp [γ]
    have hγ_c : ContinuousAt γ 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hγ_d : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
      convert ((hasDerivAt_id t).smul_const v).const_add x₀ using 1 <;> simp [γ]
    have hlam_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (lam ∘ γ) (fderiv ℝ lam (γ t) v) t := by
      have hd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ lam x :=
        ((hlam_cd.of_le (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
          h.differentiableAt one_ne_zero
      filter_upwards [hγ_c.eventually (hγ0 ▸ hd)] with t ht
      exact ht.hasFDerivAt.comp_hasDerivAt t (hγ_d t)
    have hu_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) v) t := by
      have hd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ u x :=
        ((hu_cd.of_le (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
          h.differentiableAt one_ne_zero
      filter_upwards [hγ_c.eventually (hγ0 ▸ hd)] with t ht
      exact ht.hasFDerivAt.comp_hasDerivAt t (hγ_d t)
    have hlam'_0 : HasDerivAt (fun t ↦ fderiv ℝ lam (γ t) v)
        (fderiv ℝ (fderiv ℝ lam) x₀ v v) 0 := by
      have hfd := hlam_cd.hasFDerivAt_fderiv_apply (by simp) v
      have hd0 : HasDerivAt γ v (0 : ℝ) := hγ_d 0
      rw [← hγ0] at hfd
      convert hfd.comp_hasDerivAt (0 : ℝ) hd0 using 1
      · rfl
      · simp [hγ0]
    have hu'_0 : HasDerivAt (fun t ↦ fderiv ℝ u (γ t) v) (fderiv ℝ (fderiv ℝ u) x₀ v v) 0 := by
      have hfd := hu_cd.hasFDerivAt_fderiv_apply (by simp) v
      have hd0 : HasDerivAt γ v (0 : ℝ) := hγ_d 0
      rw [← hγ0] at hfd
      convert hfd.comp_hasDerivAt (0 : ℝ) hd0 using 1
      · rfl
      · simp [hγ0]
    have heig_line : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        (symmOfLowerTriVec x₀.ofLp + t • symmOfLowerTriVec v.ofLp) *ᵥ (u (γ t)).ofLp =
          lam (γ t) • (u (γ t)).ofLp := by
      filter_upwards [hγ_c.eventually (hγ0 ▸ hev)] with t ht
      have hmat : symmOfLowerTriVec (γ t).ofLp =
          symmOfLowerTriVec x₀.ofLp + t • symmOfLowerTriVec v.ofLp := by
        simp only [γ, WithLp.ofLp_add, WithLp.ofLp_smul]
        rw [← one_smul ℝ x₀.ofLp, symmOfLowerTriVec_add_smul, one_smul, one_smul]
      rw [← hmat]
      exact ht.1
    simpa [u₀, mp] using real_hadamard_second_variation_linear_zero
      (isSymm_symmOfLowerTriVec x₀.ofLp) (isSymm_symmOfLowerTriVec v.ofLp) heig_line hlam_ev
      hlam'_0 hu_ev hu'_0 hH.eigenvectorBasis hH.eigenvalues hH.mulVec_eigenvectorBasis i₀
      (by simp [γ, hu0]) (by simp [γ, hlam0]) (fun j hj ↦ (hsimple j hj).ne')
  let B₁ : EuclideanSpace ℝ (LowerTriIndex n) → EuclideanSpace ℝ (LowerTriIndex n) → ℝ :=
    fun v w ↦ -fderiv ℝ (fderiv ℝ lam) x₀ v w
  let B₂ : EuclideanSpace ℝ (LowerTriIndex n) → EuclideanSpace ℝ (LowerTriIndex n) → ℝ :=
    fun v w ↦ -2 * (u₀ ⬝ᵥ (symmOfLowerTriVec v.ofLp *ᵥ
      (mp *ᵥ (symmOfLowerTriVec w.ofLp *ᵥ u₀))))
  have hmp_symm : mp.IsSymm := by
    ext p q
    simp only [mp, spectralMoorePenrose, Matrix.transpose_sum, Matrix.transpose_smul,
      Matrix.transpose_vecMulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hB₂_symm : ∀ a b, B₂ a b = B₂ b a := fun a b ↦ by
    dsimp only [B₂]; congr 1
    calc u₀ ⬝ᵥ (symmOfLowerTriVec a.ofLp *ᵥ (mp *ᵥ (symmOfLowerTriVec b.ofLp *ᵥ u₀)))
        = (symmOfLowerTriVec a.ofLp *ᵥ u₀) ⬝ᵥ (mp *ᵥ (symmOfLowerTriVec b.ofLp *ᵥ u₀)) :=
          by rw [dotProduct_mulVec_comm (isSymm_symmOfLowerTriVec _), dotProduct_comm]
      _ = (symmOfLowerTriVec b.ofLp *ᵥ u₀) ⬝ᵥ (mp *ᵥ (symmOfLowerTriVec a.ofLp *ᵥ u₀)) :=
          dotProduct_mulVec_comm hmp_symm _ _
      _ = u₀ ⬝ᵥ (symmOfLowerTriVec b.ofLp *ᵥ (mp *ᵥ (symmOfLowerTriVec a.ofLp *ᵥ u₀))) :=
          by rw [dotProduct_comm, dotProduct_mulVec_comm (isSymm_symmOfLowerTriVec _)]
  have hpol : ∀ v w, B₁ v w = B₂ v w := fun v w ↦ by
    have h1 := hdiag (v + w); have h2 := hdiag v; have h3 := hdiag w
    have hsym1 : B₁ w v = B₁ v w := by
      simp only [B₁]; congr 1
      exact hlam_cd.isSymmSndFDerivAt (by simp) w v
    have hlin : symmOfLowerTriVec (v + w).ofLp =
        symmOfLowerTriVec v.ofLp + symmOfLowerTriVec w.ofLp := by
      rw [WithLp.ofLp_add]; exact (symmOfLowerTriVecLM n).map_add _ _
    have h1' : B₁ (v + w) (v + w) = B₁ v v + 2 * B₁ v w + B₁ w w := by
      simp only [B₁, map_add, add_apply] at *; linarith [hsym1]
    have h2' : B₂ (v + w) (v + w) = B₂ v v + 2 * B₂ v w + B₂ w w := by
      have hB2_wv : B₂ w v = B₂ v w := hB₂_symm w v
      simp only [B₂, hlin, Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add] at *; linarith
    change B₁ (v + w) (v + w) = B₂ (v + w) (v + w) at h1
    change B₁ v v = B₂ v v at h2; change B₁ w w = B₂ w w at h3
    linarith
  have heij : symmOfLowerTriVec (EuclideanSpace.single ij (1 : ℝ)).ofLp =
      lowerTriBasisMatrix ij :=
    congrArg symmOfLowerTriVec (by ext p; simp [PiLp.single_apply, Pi.single_apply])
  have hekl : symmOfLowerTriVec (EuclideanSpace.single kl (1 : ℝ)).ofLp =
      lowerTriBasisMatrix kl :=
    congrArg symmOfLowerTriVec (by ext p; simp [PiLp.single_apply, Pi.single_apply])
  rw [Optimization.hessianMatrix_apply, h2_eq]
  change B₁ (EuclideanSpace.single ij 1) (EuclideanSpace.single kl 1) = _
  rw [hpol]
  simp only [B₂, heij, hekl]

/-- For any `C²` convex function `φ` on `EuclideanSpace ℝ ι`, `Optimization.hessianMatrix φ x₀`
is symmetric positive semidefinite. -/
theorem posSemidef_hessianMatrix_of_convexOn_contDiffAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hconv : ConvexOn ℝ Set.univ φ) (hcd : ContDiffAt ℝ 2 φ x₀) :
    (Optimization.hessianMatrix φ x₀).PosSemidef := by
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).2
    ⟨Optimization.hessianMatrix_isSymm hcd, fun v ↦ ?_⟩
  let u := WithLp.toLp 2 v
  rw [star_trivial, ← Optimization.fderiv_fderiv_eq_dotProduct_mulVec φ x₀ u u]
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ x₀ + t • u
  let ψ : ℝ → ℝ := fun t ↦ φ (γ t) - φ x₀ - t * fderiv ℝ φ x₀ u
  have hγ_d : ∀ t : ℝ, HasDerivAt γ u t := fun t ↦ by
    convert ((hasDerivAt_id t).smul_const u).const_add x₀ using 1 <;> simp [γ]
  have hγ_c : ContinuousAt γ 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hψ_min : IsLocalMin ψ 0 := Filter.Eventually.of_forall fun t ↦ by
    have hsup : t * fderiv ℝ φ x₀ u ≤ φ (γ t) - φ x₀ := by
      have hline_deriv : HasDerivAt (fun s : ℝ ↦ φ (x₀ + s • (t • u)))
          (t * fderiv ℝ φ x₀ u) 0 := by
        have hg : HasDerivAt (fun s : ℝ ↦ x₀ + s • (t • u)) (t • u) 0 := by
          convert ((hasDerivAt_id (0 : ℝ)).smul_const (t • u)).const_add x₀ using 1 <;> simp
        have hfx := (hcd.differentiableAt (by norm_num)).hasFDerivAt
        rw [← show x₀ + (0 : ℝ) • (t • u) = x₀ by simp] at hfx
        convert hfx.comp_hasDerivAt (0 : ℝ) hg using 1
        · rfl
        · simp [map_smul, smul_eq_mul]
      have hsec : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          (φ (x₀ + s • (t • u)) - φ x₀) / s ≤ φ (γ t) - φ x₀ := fun s ⟨hs0, hs1⟩ ↦ by
        have hcv := hconv.2 (mem_univ x₀) (mem_univ (γ t)) (by linarith : 0 ≤ 1 - s)
          hs0.le (by ring)
        have hpt : (1 - s) • x₀ + s • γ t = x₀ + s • (t • u) := by
          simp only [γ]; module
        rw [hpt, smul_eq_mul, smul_eq_mul] at hcv
        rw [div_le_iff₀ hs0]; linarith
      have htend : Tendsto (fun s : ℝ ↦ (φ (x₀ + s • (t • u)) - φ x₀) / s)
          (𝓝[>] (0 : ℝ)) (𝓝 (t * fderiv ℝ φ x₀ u)) := by
        have hslope := hasDerivAt_iff_tendsto_slope.mp hline_deriv
        refine (hslope.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        simp [slope, vsub_eq_sub, sub_zero, smul_eq_mul, div_eq_inv_mul]
      have hev_sec : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          (φ (x₀ + s • (t • u)) - φ x₀) / s ≤ φ (γ t) - φ x₀ := by
        filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
        exact hsec s hs
      exact le_of_tendsto htend hev_sec
    have hψ0 : ψ 0 = 0 := by simp [ψ, γ]
    dsimp only [ψ]; linarith [hψ0]
  have hψ_cd : ContDiffAt ℝ 2 ψ 0 := by
    have hγ_cd : ContDiffAt ℝ 2 γ 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have hcd0 : ContDiffAt ℝ 2 φ (γ 0) := by simpa [γ] using hcd
    exact ((hcd0.comp 0 hγ_cd).sub contDiffAt_const).sub (contDiffAt_id.mul contDiffAt_const)
  have hnn := TauCeti.deriv_deriv_nonneg_of_isLocalMin hψ_cd.continuousAt hψ_min
  have hcd_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 φ (γ t) :=
    hγ_c.eventually (by simpa [γ] using hcd.eventually (by norm_num))
  have hderiv_ev : deriv ψ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ φ (γ t) u - fderiv ℝ φ x₀ u := by
    filter_upwards [hcd_ev] with t ht
    have h1 : HasDerivAt (fun s ↦ φ (γ s)) (fderiv ℝ φ (γ t) u) t :=
      (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ_d t)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ φ x₀ u) (fderiv ℝ φ x₀ u) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ φ x₀ u)
    exact ((h1.sub_const (φ x₀)).sub h2).deriv
  have hd2 : deriv (deriv ψ) 0 = fderiv ℝ (fderiv ℝ φ) x₀ u u := by
    rw [hderiv_ev.deriv_eq]
    have hfd : HasDerivAt (fun t ↦ fderiv ℝ φ (γ t) u - fderiv ℝ φ x₀ u)
        (fderiv ℝ (fderiv ℝ φ) x₀ u u) 0 := by
      have hfd0 := hcd.hasFDerivAt_fderiv_apply le_rfl u
      rw [← show γ 0 = x₀ by simp [γ]] at hfd0
      convert (hfd0.comp_hasDerivAt (0 : ℝ) (hγ_d 0)).sub_const (fderiv ℝ φ x₀ u) using 1
      · rfl
      · simp [γ]
    exact hfd.deriv
  linarith

end SpectralMPAndHadamard

end Papers.arxiv_1201_3593
