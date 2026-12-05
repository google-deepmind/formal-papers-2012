module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingfei Pan, Kun Wang, "About the bound of
   the C* exponential length", arXiv:1212.6809, https://arxiv.org/abs/1212.6809. Public domain
   dedication under CC-PDDC (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.ExponentialLength
public import PaperLib.Topology.Constructions.Sym.Invariants
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_1212_6809.Defs
public import Papers.arxiv_1212_6809.EigenvalueLifting

import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Hom.ContinuousEvalConst
import Papers.arxiv_1212_6809.AvoidRepeatedEigenvalues
import Papers.arxiv_1212_6809.CircleLength
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Unitary Spectral Variation and Path-Length Eigenvalue Bounds (`arXiv:1212.6809`)

Formalizes the global continuous diagonalization remark (`\label{remark}`), the Bhatia--Davis
unitary spectral variation inequality (`Proposition \label{we}`), and the unitary path-length
eigenvalue lower bound (`Lemma \label{ca}`) from Qingfei Pan and Kun Wang,
*About the bound of the $C^*$ exponential length* (`arXiv:1212.6809`).

## Main declarations

- `prop_we_sym` (and `bhatiaDavis_unitary_sym`), `prop_we_inf'_sup`, `prop_we`:
  Bhatia--Davis optimal-matching spectral variation inequality for $n \times n$ complex unitary
  matrices in symmetric-power, `inf' sup'`, and explicit-permutation forms.
- `remark_simple_unitary_diag`: global continuous circle-valued eigenvalue lifting and pointwise
  unitary diagonalization along any 2-parameter unitary family with no repeated eigenvalues.
- `circleHomotopyToUnitaryPath`, `circleHomotopyToUnitaryPath_def`,
  `coe_circleHomotopyToUnitaryPath_apply`:
  canonical embedding `C([0, 1] × [0, 1], Circle) → C([0, 1], unitary C([0, 1], ℂ))`.
- `lemma_ca`, `lemma_ca_circle`, `lemma_ca_sup`:
  unitary path-length lower bound $\mathrm{length}(F_s) \ge \max_j \mathrm{length}(f_s^j)$ under
  pointwise distinctness of continuous eigenvalue paths.

## Source correspondence

`main.tex` (`arXiv:1212.6809`, lines 350--379):
- Section 3, Remark `\label{remark}` (lines 350--352): `remark_simple_unitary_diag`.
- Section 3, Proposition `\label{we}` (lines 354--355): `prop_we_sym`, `bhatiaDavis_unitary_sym`,
  `prop_we_inf'_sup`, `prop_we`.
- Section 3, Lemma 3.9 (lines 358--379): `lemma_ca`, `lemma_ca_circle`, `lemma_ca_sup`.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix NNReal Topology
  WithCStarModule unitInterval
open Filter Metric

namespace Papers.arxiv_1212_6809

/-! ### Section 1: Parseval Identity and Eigenvectors in `C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ)` -/

section Parseval

private def unitaryRowVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ) :=
  (WithCStarModule.equiv ℂ (Fin n → ℂ)).symm fun i ↦ (star W) k i

@[simp]
private lemma unitaryRowVec_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (k i : Fin n) :
    unitaryRowVec W k i = (star W) k i := by rfl

private lemma toCLM_ofMatrix_comp {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ)
    (w : C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ)) :
    CStarMatrix.toCLM (CStarMatrix.ofMatrix M)
        (CStarMatrix.toCLM (CStarMatrix.ofMatrix N) w) =
      CStarMatrix.toCLM (CStarMatrix.ofMatrix (N * M)) w := by
  ext j
  simp only [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply,
    CStarMatrix.ofMatrix_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private lemma norm_toCLM_ofMatrix_unitary {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) (w : C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ)) :
    ‖CStarMatrix.toCLM (CStarMatrix.ofMatrix W) w‖ = ‖w‖ := by
  have h1 : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hinner :
      ⟪CStarMatrix.toCLM (CStarMatrix.ofMatrix W) w,
          CStarMatrix.toCLM (CStarMatrix.ofMatrix W) w⟫_ℂ = ⟪w, w⟫_ℂ := by
    calc
      ⟪CStarMatrix.toCLM (CStarMatrix.ofMatrix W) w,
          CStarMatrix.toCLM (CStarMatrix.ofMatrix W) w⟫_ℂ
        = ⟪w, (CStarMatrix.toCLM (CStarMatrix.ofMatrix W)ᴴ)
              (CStarMatrix.toCLM (CStarMatrix.ofMatrix W) w)⟫_ℂ :=
            (CStarMatrix.inner_toCLM_conjTranspose_right).symm
      _ = ⟪w, CStarMatrix.toCLM (CStarMatrix.ofMatrix (W * Wᴴ)) w⟫_ℂ := by
            congr 1
            exact toCLM_ofMatrix_comp Wᴴ W w
      _ = ⟪w, CStarMatrix.toCLM (CStarMatrix.ofMatrix (1 : Matrix (Fin n) (Fin n) ℂ)) w⟫_ℂ := by
            rw [h1]
      _ = ⟪w, w⟫_ℂ := by
            congr 1
            ext j
            simp only [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply,
              CStarMatrix.ofMatrix_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
            simpa using Finset.sum_ite_eq' Finset.univ j (fun i ↦ w i)
  have hsq : ‖CStarMatrix.toCLM (CStarMatrix.ofMatrix W) w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [CStarModule.norm_sq_eq ℂ, CStarModule.norm_sq_eq ℂ, hinner]
  nlinarith [norm_nonneg (CStarMatrix.toCLM (CStarMatrix.ofMatrix W) w), norm_nonneg w]

private lemma pi_norm_sq_eq_sum_norm_sq {n : ℕ} (z : C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ)) :
    ‖z‖ ^ 2 = ∑ k : Fin n, ‖z k‖ ^ 2 := by
  rw [WithCStarModule.pi_norm_sq]
  have hsum : (∑ k : Fin n, ⟪z k, z k⟫_ℂ) = ((∑ k : Fin n, ‖z k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [WithCStarModule.inner_def, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma inner_unitaryRowVec_eq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (k : Fin n)
    (w : C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ)) :
    ⟪unitaryRowVec W k, w⟫_ℂ = (CStarMatrix.toCLM (CStarMatrix.ofMatrix W) w) k := by
  rw [WithCStarModule.pi_inner, CStarMatrix.toCLM_apply_eq_sum,
    WithCStarModule.equiv_symm_pi_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithCStarModule.inner_def, unitaryRowVec_apply]
  simp [CStarMatrix.ofMatrix_apply]

private lemma sum_norm_inner_unitaryRowVec_sq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) (w : C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ)) :
    ∑ k : Fin n, ‖⟪unitaryRowVec W k, w⟫_ℂ‖ ^ 2 = ‖w‖ ^ 2 := by
  simp_rw [inner_unitaryRowVec_eq]
  rw [← pi_norm_sq_eq_sum_norm_sq, norm_toCLM_ofMatrix_unitary hW]

private lemma norm_unitaryRowVec {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) (k : Fin n) :
    ‖unitaryRowVec W k‖ = 1 := by
  have h1 : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hinner : ∀ r : Fin n,
      ⟪unitaryRowVec W r, unitaryRowVec W k⟫_ℂ = if k = r then (1 : ℂ) else 0 := by
    intro r
    rw [inner_unitaryRowVec_eq, CStarMatrix.toCLM_apply_eq_sum,
      WithCStarModule.equiv_symm_pi_apply]
    have hmul : (∑ i : Fin n, (star W) k i * W i r) = (star W * W) k r := by
      simp [Matrix.mul_apply]
    change (∑ i : Fin n, unitaryRowVec W k i * W i r) = if k = r then 1 else 0
    simp_rw [unitaryRowVec_apply]
    rw [hmul, h1, Matrix.one_apply]
  have hsq : ‖unitaryRowVec W k‖ ^ 2 = 1 := by
    rw [← sum_norm_inner_unitaryRowVec_sq hW (unitaryRowVec W k)]
    simp_rw [hinner]
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hr
      simp [hr.symm]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  nlinarith [norm_nonneg (unitaryRowVec W k)]

private lemma toCLM_diagConj_unitaryRowVec {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) (k : Fin n) :
    CStarMatrix.toCLM (CStarMatrix.ofMatrix (W * Matrix.diagonal d * star W))
        (unitaryRowVec W k) =
      d k • unitaryRowVec W k := by
  have h1 : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  ext j
  rw [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply,
    WithCStarModule.smul_apply, unitaryRowVec_apply]
  have hsum :
      (∑ i : Fin n, (star W) k i * (W * Matrix.diagonal d * star W) i j) =
        (star W * (W * Matrix.diagonal d * star W)) k j := by
    simp [Matrix.mul_apply]
  change (∑ i : Fin n, unitaryRowVec W k i * (W * Matrix.diagonal d * star W) i j) =
    d k • (star W) k j
  simp_rw [unitaryRowVec_apply]
  rw [hsum, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
    Matrix.diagonal_mul, smul_eq_mul]

private lemma toCLM_conjTranspose_diagConj_unitaryRowVec {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) (k : Fin n) :
    CStarMatrix.toCLM (CStarMatrix.ofMatrix (W * Matrix.diagonal d * star W))ᴴ
        (unitaryRowVec W k) =
      star (d k) • unitaryRowVec W k := by
  have hconj :
      (CStarMatrix.ofMatrix (W * Matrix.diagonal d * star W))ᴴ =
        CStarMatrix.ofMatrix (W * Matrix.diagonal (fun i ↦ star (d i)) * star W) := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply]
    change (W * Matrix.diagonal d * star W)ᴴ i j =
      (W * Matrix.diagonal (fun r ↦ star (d r)) * star W) i j
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    rfl
  rw [hconj]
  exact toCLM_diagConj_unitaryRowVec hW (fun i ↦ star (d i)) k

end Parseval

/-! ### Section 2: Circle-to-Unitary Bridge and Permutation Matrix Helpers -/

section Helpers

private lemma circle_dist_eq_two_mul_abs_sin (a b : ℝ) :
    ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ = 2 * |Real.sin ((a - b) / 2)| := by
  have hnorm : ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ =
      ‖(Circle.exp (a - b) : ℂ) - 1‖ := by
    have hmul : (Circle.exp (a - b) : ℂ) * (Circle.exp b : ℂ) = (Circle.exp a : ℂ) := by
      rw [← Circle.coe_mul, ← Circle.exp_add, sub_add_cancel]
    calc
      ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖
        = ‖((Circle.exp (a - b) : ℂ) - 1) * (Circle.exp b : ℂ)‖ := by
            rw [sub_mul, one_mul, hmul]
      _ = ‖(Circle.exp (a - b) : ℂ) - 1‖ * ‖(Circle.exp b : ℂ)‖ := norm_mul _ _
      _ = ‖(Circle.exp (a - b) : ℂ) - 1‖ := by rw [Circle.norm_coe, mul_one]
  rw [hnorm]
  set θ : ℝ := a - b
  have hsq : ‖(Circle.exp θ : ℂ) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    have hre : ((Circle.exp θ : ℂ) - 1).re = Real.cos θ - 1 := by
      rw [Complex.sub_re, Complex.one_re, Circle.coe_exp, Complex.exp_mul_I, Complex.add_re,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, add_zero]
    have him : ((Circle.exp θ : ℂ) - 1).im = Real.sin θ := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, Circle.coe_exp, Complex.exp_mul_I,
        Complex.add_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_im,
        Complex.mul_I_im, Complex.ofReal_re, zero_add]
    have hnsq : ‖(Circle.exp θ : ℂ) - 1‖ ^ 2 =
        ((Circle.exp θ : ℂ) - 1).re ^ 2 + ((Circle.exp θ : ℂ) - 1).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hnsq, hre, him]
    have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (θ / 2)
      have h2 := Real.sin_sq_add_cos_sq (θ / 2)
      have h3 : 2 * (θ / 2) = θ := by ring
      rw [h3] at h1
      linarith
    have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 2 * (1 - Real.cos θ) := by
      have h1 := Real.sin_sq_add_cos_sq θ
      linarith
    rw [htrig, hcos2, mul_pow, sq_abs]
    ring
  nlinarith [norm_nonneg ((Circle.exp θ : ℂ) - 1), abs_nonneg (Real.sin (θ / 2))]

private lemma permMatrix_mem_unitary {n : ℕ} (perm : Equiv.Perm (Fin n)) :
    (Matrix.of fun i j : Fin n ↦ if i = perm j then (1 : ℂ) else 0) ∈
      Matrix.unitaryGroup (Fin n) ℂ := by
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = perm j then 1 else 0
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
  change (∑ r : Fin n, P i r * star (P j r)) = if i = j then 1 else 0
  rw [Finset.sum_eq_single (perm.symm i)]
  · by_cases hij : i = j
    · subst hij
      simp [P]
    · simp [P, hij, Ne.symm hij]
  · intro r _ hr
    have hne : i ≠ perm r := fun h ↦ hr (perm.symm_apply_eq.mpr h).symm
    simp [P, hne]
  · intro hi
    exact (hi (Finset.mem_univ (perm.symm i))).elim

private lemma permMatrix_mul_diagonal_mul_star {n : ℕ} (perm : Equiv.Perm (Fin n))
    (d : Fin n → ℂ) :
    let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = perm j then 1 else 0
    P * Matrix.diagonal (fun j ↦ d (perm j)) * star P = Matrix.diagonal d := by
  intro P
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply]
  rw [Finset.sum_eq_single (perm.symm j)]
  · rw [Finset.sum_eq_single (perm.symm i)]
    · by_cases hij : i = j
      · subst hij
        simp [P]
      · have hne : perm.symm i ≠ perm.symm j := fun h ↦ hij (perm.symm.injective h)
        simp [P, hij, hne]
    · intro c _ hc
      have hne : i ≠ perm c := fun h ↦ hc (perm.symm_apply_eq.mpr h).symm
      simp [P, hne]
    · intro hi
      exact (hi (Finset.mem_univ (perm.symm i))).elim
  · intro r _ hr
    have hne : j ≠ perm r := fun h ↦ hr (perm.symm_apply_eq.mpr h).symm
    simp [P, hne]
  · intro hj
    exact (hj (Finset.mem_univ (perm.symm j))).elim

private lemma cstarMatrix_mem_unitary_iff_ofMatrix_symm {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) ℂ) :
    M ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ) ↔
      CStarMatrix.ofMatrix.symm M ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Unitary.mem_iff, Matrix.mem_unitaryGroup_iff']
  constructor
  · rintro ⟨h1, _⟩
    rw [Matrix.star_eq_conjTranspose, ← CStarMatrix.ofMatrix_symm_star,
      ← CStarMatrix.ofMatrix_symm_mul, h1]
    rfl
  · intro h1
    have h2 : CStarMatrix.ofMatrix.symm M * (CStarMatrix.ofMatrix.symm M)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr h1)
    constructor
    · apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
        ← Matrix.star_eq_conjTranspose, h1]
      rfl
    · apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star, h2]
      rfl

private lemma norm_sub_mul_unitary_right {n : ℕ} {A B C : CStarMatrix (Fin n) (Fin n) ℂ}
    (hC : C ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ)) :
    ‖A * C - B * C‖ = ‖A - B‖ := by
  rw [← sub_mul]
  exact CStarRing.norm_mul_coe_unitary (A - B) ⟨C, hC⟩

lemma continuousMap_circle_mem_unitary (f : C(unitInterval × unitInterval, Circle))
    (s : unitInterval) :
    ({ toFun := fun t ↦ (f (s, t) : ℂ)
       continuous_toFun := continuous_subtype_val.comp
         (f.continuous.comp (continuous_const.prodMk continuous_id)) } : C(unitInterval, ℂ)) ∈
      unitary C(unitInterval, ℂ) := by
  rw [Unitary.mem_iff]
  constructor <;> ext t <;>
    simp [Complex.conj_mul', Complex.mul_conj']

/-- Canonical path in `unitary C([0, 1], ℂ)` induced by a continuous map
`f : C([0, 1] × [0, 1], Circle)` via
`(circleHomotopyToUnitaryPath f s : C([0, 1], ℂ)) t = f (s, t)`. -/
def circleHomotopyToUnitaryPath (f : C(unitInterval × unitInterval, Circle)) :
    C(unitInterval, unitary C(unitInterval, ℂ)) where
  toFun s :=
    ⟨{ toFun := fun t ↦ (f (s, t) : ℂ)
       continuous_toFun := continuous_subtype_val.comp
         (f.continuous.comp (continuous_const.prodMk continuous_id)) },
     continuousMap_circle_mem_unitary f s⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry
      (fun s ↦
        { toFun := fun t ↦ (f (s, t) : ℂ)
          continuous_toFun := continuous_subtype_val.comp
            (f.continuous.comp (continuous_const.prodMk continuous_id)) }) ?_
    exact continuous_subtype_val.comp f.continuous

lemma circleHomotopyToUnitaryPath_def (f : C(unitInterval × unitInterval, Circle)) :
    circleHomotopyToUnitaryPath f =
      { toFun := fun s ↦
          ⟨{ toFun := fun t ↦ (f (s, t) : ℂ)
             continuous_toFun := continuous_subtype_val.comp
               (f.continuous.comp (continuous_const.prodMk continuous_id)) },
           continuousMap_circle_mem_unitary f s⟩
        continuous_toFun := Continuous.subtype_mk
          (ContinuousMap.continuous_of_continuous_uncurry
            (fun s ↦
              { toFun := fun t ↦ (f (s, t) : ℂ)
                continuous_toFun := continuous_subtype_val.comp
                  (f.continuous.comp (continuous_const.prodMk continuous_id)) })
            (continuous_subtype_val.comp f.continuous)) _ } := by rfl

@[simp]
lemma coe_circleHomotopyToUnitaryPath_apply (f : C(unitInterval × unitInterval, Circle))
    (s t : unitInterval) :
    (circleHomotopyToUnitaryPath f s : C(unitInterval, ℂ)) t = (f (s, t) : ℂ) := by rfl

private lemma unitaryPathLength_circleConst {k : ℕ} (lam : Fin k → C(unitInterval, Circle))
    (j : Fin k) :
    CStarAlgebra.unitaryPathLength
        (circleHomotopyToUnitaryPath
          ⟨fun p ↦ lam j p.1, (lam j).continuous.comp continuous_fst⟩) =
      eVariationOn (fun s : ℝ ↦ (lam j (Set.projIcc 0 1 zero_le_one s) : ℂ)) (Set.Icc 0 1) := by
  let γj := circleHomotopyToUnitaryPath
    ⟨fun p ↦ lam j p.1, (lam j).continuous.comp continuous_fst⟩
  have hedist : ∀ s₁ s₂ : ℝ,
      edist ((γj (Set.projIcc 0 1 zero_le_one s₁) : C(unitInterval, ℂ)))
          ((γj (Set.projIcc 0 1 zero_le_one s₂) : C(unitInterval, ℂ))) =
        edist (lam j (Set.projIcc 0 1 zero_le_one s₁) : ℂ)
          (lam j (Set.projIcc 0 1 zero_le_one s₂) : ℂ) := by
    intro s₁ s₂
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    congr 1
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro t
      simp [γj]
    · have h0 := ContinuousMap.norm_coe_le_norm
        ((γj (Set.projIcc 0 1 zero_le_one s₁) : C(unitInterval, ℂ)) -
          (γj (Set.projIcc 0 1 zero_le_one s₂) : C(unitInterval, ℂ))) 0
      simpa [γj] using h0
  rw [CStarAlgebra.unitaryPathLength_def, eVariationOn, eVariationOn]
  congr 1
  funext p
  refine Finset.sum_congr rfl fun i _ ↦ hedist _ _

end Helpers

/-! ### Section 3: Proposition `\label{we}` (Bhatia--Davis 1984) -/

section PropositionWe

private lemma bottleneckDist_circle_le_two {n : ℕ} (s t : Sym Circle n) :
    symBottleneckDist s t ≤ 2 := by
  obtain ⟨y, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨y', rfl⟩ := Sym.ofFn_surjective t
  refine (symBottleneckDist_ofFn_le_dist y y').trans ?_
  rw [dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 2)]
  intro i
  change dist (y i : ℂ) (y' i : ℂ) ≤ 2
  rw [Complex.dist_eq]
  calc
    ‖(y i : ℂ) - (y' i : ℂ)‖ ≤ ‖(y i : ℂ)‖ + ‖(y' i : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [Circle.norm_coe, Circle.norm_coe]
    _ = 2 := by norm_num

private lemma exists_min_circle_sep_of_inj {n : ℕ} (lam : Fin n → C(unitInterval, Circle))
    (hinj : ∀ t : unitInterval, Function.Injective fun i ↦ lam i t) :
    ∃ η : ℝ, 0 < η ∧ ∀ (t : unitInterval) (i j : Fin n),
      i ≠ j → η ≤ ‖(lam i t : ℂ) - (lam j t : ℂ)‖ := by
  by_cases hn : 2 ≤ n
  · let OffDiag := {p : Fin n × Fin n // p.1 ≠ p.2}
    have hOff : Nonempty OffDiag :=
      ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
    let φ : unitInterval × OffDiag → ℝ := fun q ↦
      ‖(lam q.2.1.1 q.1 : ℂ) - (lam q.2.1.2 q.1 : ℂ)‖
    have hφ_cont : Continuous φ := by
      have hswap : Continuous fun q : OffDiag × unitInterval ↦ φ (q.2, q.1) :=
        continuous_prod_of_discrete_left.mpr fun p ↦
          ((continuous_subtype_val.comp (lam p.1.1).continuous).sub
            (continuous_subtype_val.comp (lam p.1.2).continuous)).norm
      exact hswap.comp (continuous_snd.prodMk continuous_fst)
    obtain ⟨⟨t₀, p₀⟩, -, hmin⟩ :=
      isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := unitInterval × OffDiag))
        hφ_cont.continuousOn
    refine ⟨φ (t₀, p₀), ?_, fun t i j hij ↦ ?_⟩
    · refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
      exact p₀.2 (hinj t₀ (Circle.coe_injective heq))
    · exact hmin (Set.mem_univ (t, ⟨(i, j), hij⟩))
  · have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact ⟨1, zero_lt_one, fun t i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩

private lemma prop_we_sym_aux {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (hlt : ‖CStarMatrix.ofMatrix V.1 - CStarMatrix.ofMatrix U.1‖ < 2) :
    symBottleneckDist (unitarySpectrumSym n U) (unitarySpectrumSym n V) ≤
      ‖CStarMatrix.ofMatrix V.1 - CStarMatrix.ofMatrix U.1‖ := by
  let Uu : unitary (CStarMatrix (Fin n) (Fin n) ℂ) :=
    ⟨CStarMatrix.ofMatrix U.1, (cstarMatrix_mem_unitary_iff_ofMatrix_symm _).mpr U.2⟩
  let Vu : unitary (CStarMatrix (Fin n) (Fin n) ℂ) :=
    ⟨CStarMatrix.ofMatrix V.1, (cstarMatrix_mem_unitary_iff_ofMatrix_symm _).mpr V.2⟩
  have hrel_norm :
      ‖((Vu * star Uu : unitary (CStarMatrix (Fin n) (Fin n) ℂ)) :
        CStarMatrix (Fin n) (Fin n) ℂ) - 1‖ < 2 := by
    rw [← Unitary.norm_sub_eq Vu Uu]
    exact hlt
  let H : selfAdjoint (CStarMatrix (Fin n) (Fin n) ℂ) := Unitary.argSelfAdjoint (Vu * star Uu)
  have hexpH : selfAdjoint.expUnitary H = Vu * star Uu :=
    expUnitary_argSelfAdjoint hrel_norm
  have hH_le_pi : ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ ≤ Real.pi :=
    Unitary.norm_argSelfAdjoint_le_pi (Vu * star Uu)
  have hcosH :
      2 * (1 - Real.cos ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖) =
        ‖(Vu : CStarMatrix (Fin n) (Fin n) ℂ) - (Uu : _)‖ ^ 2 := by
    have h := Unitary.two_mul_one_sub_cos_norm_argSelfAdjoint hrel_norm
    rwa [← Unitary.norm_sub_eq Vu Uu] at h
  have hsinH :
      2 * Real.sin (‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ / 2) =
        ‖(Vu : CStarMatrix (Fin n) (Fin n) ℂ) - (Uu : _)‖ := by
    have hcos2 : Real.cos ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ =
        1 - 2 * Real.sin (‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ / 2)
      have h2 := Real.sin_sq_add_cos_sq (‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ / 2)
      have h3 : 2 * (‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ / 2) =
          ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by ring
      rw [h3] at h1
      linarith
    have hsq : (2 * Real.sin (‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ / 2)) ^ 2 =
        ‖(Vu : CStarMatrix (Fin n) (Fin n) ℂ) - (Uu : _)‖ ^ 2 := by
      linarith
    have hsin_nn : 0 ≤ Real.sin (‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    nlinarith [norm_nonneg ((Vu : CStarMatrix (Fin n) (Fin n) ℂ) - (Uu : _))]
  let X : CStarMatrix (Fin n) (Fin n) ℂ := Complex.I • (H : CStarMatrix (Fin n) (Fin n) ℂ)
  let γ : ℝ → CStarMatrix (Fin n) (Fin n) ℂ := fun t ↦ NormedSpace.exp (t • X) * (Uu : _)
  have hγ_u : ∀ t : ℝ, γ t ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ) := fun t ↦ by
    have hsm : t • X = Complex.I • ((t • H : selfAdjoint _) : CStarMatrix (Fin n) (Fin n) ℂ) := by
      simp [X, smul_comm t Complex.I]
    change NormedSpace.exp (t • X) * (Uu : _) ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ)
    rw [hsm, ← selfAdjoint.expUnitary_coe]
    exact Submonoid.mul_mem _ (selfAdjoint.expUnitary (t • H)).2 Uu.2
  have hγ_zero : γ 0 = Uu := by simp [γ]
  have hγ_one : γ 1 = Vu := by
    have h1 : NormedSpace.exp ((1 : ℝ) • X) = (selfAdjoint.expUnitary H : _) := by
      simp [X, selfAdjoint.expUnitary_coe]
    rw [show γ 1 = NormedSpace.exp ((1 : ℝ) • X) * (Uu : _) from rfl, h1, hexpH]
    simp [mul_assoc]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (NormedSpace.exp (t • X) * X * (Uu : _)) t := fun t ↦
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).mul_const (Uu : _)
  have hγ_diff : Differentiable ℝ γ := fun t ↦ (hγ_deriv t).differentiableAt
  have hγ_lip : ∀ t₁ t₂ : ℝ,
      ‖γ t₁ - γ t₂‖ ≤ ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ * |t₁ - t₂| := by
    intro t₁ t₂
    have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖NormedSpace.exp (t • X) * X * (Uu : _)‖ ≤
        ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ := fun t _ ↦ by
      have hsm :
          t • X = Complex.I • ((t • H : selfAdjoint _) : CStarMatrix (Fin n) (Fin n) ℂ) := by
        simp [X, smul_comm t Complex.I]
      have hexp_u : NormedSpace.exp (t • X) ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ) := by
        rw [hsm, ← selfAdjoint.expUnitary_coe]
        exact (selfAdjoint.expUnitary (t • H)).2
      exact (calc
        ‖NormedSpace.exp (t • X) * X * (Uu : _)‖
          = ‖NormedSpace.exp (t • X) * X‖ := CStarRing.norm_mul_coe_unitary _ Uu
        _ = ‖X‖ := CStarRing.norm_coe_unitary_mul ⟨NormedSpace.exp (t • X), hexp_u⟩ X
        _ = ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by simp [X, norm_smul]).le
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hγ_deriv t).hasDerivWithinAt) hbound (Set.mem_univ t₂) (Set.mem_univ t₁)
    simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt
  let approxStep : ∀ m : ℕ, ∃ G : C(unitInterval, Matrix.unitaryGroup (Fin n) ℂ),
      ‖CStarMatrix.ofMatrix (G 0).1 - (Uu : CStarMatrix (Fin n) (Fin n) ℂ)‖ <
        1 / ((m : ℝ) + 1) ∧
      ‖CStarMatrix.ofMatrix (G 1).1 - (Vu : CStarMatrix (Fin n) (Fin n) ℂ)‖ <
        1 / ((m : ℝ) + 1) ∧
      symBottleneckDist (unitarySpectrumSym n (G 0)) (unitarySpectrumSym n (G 1)) ≤
        ‖(Vu : CStarMatrix (Fin n) (Fin n) ℂ) - (Uu : _)‖ := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hexp_nhds :
        {A : CStarMatrix (Fin n) (Fin n) ℂ | ‖NormedSpace.exp A - 1‖ < ε} ∈
          𝓝 (0 : CStarMatrix (Fin n) (Fin n) ℂ) := by
      have hcont : ContinuousAt
          (fun A : CStarMatrix (Fin n) (Fin n) ℂ ↦ ‖NormedSpace.exp A - 1‖) 0 := by
        rw [ContinuousAt, NormedSpace.exp_zero, sub_self, norm_zero]
        simpa using ((NormedSpace.tendsto_exp_nhds_zero_nhds_one ℝ).sub
          (tendsto_const_nhds (x := (1 : CStarMatrix (Fin n) (Fin n) ℂ)))).norm
      exact hcont.preimage_mem_nhds (by simpa [NormedSpace.exp_zero] using Iio_mem_nhds hε)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hexp_nhds
    obtain ⟨S, hS_norm, hS_noRep⟩ := exists_skewHerm_exp_noRepeated
      (f := fun p : ℝ × ℝ ↦ γ p.1)
      (hγ_diff.comp differentiable_fst).differentiableOn (fun p _ ↦ hγ_u p.1) hr_pos
    let E : CStarMatrix (Fin n) (Fin n) ℂ :=
      NormedSpace.exp (S : CStarMatrix (Fin n) (Fin n) ℂ)
    have hE_u : E ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ) :=
      exp_mem_unitary_of_mem_skewHermSubmodule S.2
    have hE_diff : ‖E - 1‖ < ε :=
      hr_sub (by simpa [Metric.mem_ball, dist_zero_right] using hS_norm)
    let g : ℝ → CStarMatrix (Fin n) (Fin n) ℂ := fun t ↦ γ t * E
    have hg_u : ∀ t : ℝ, g t ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ) := fun t ↦
      Submonoid.mul_mem _ (hγ_u t) hE_u
    have hg_cont : Continuous g := hγ_diff.continuous.mul continuous_const
    have hg_lip : ∀ t₁ t₂ : ℝ, ‖g t₁ - g t₂‖ ≤
        ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ * |t₁ - t₂| := fun t₁ t₂ ↦ by
      rw [show g t₁ - g t₂ = γ t₁ * E - γ t₂ * E from rfl, norm_sub_mul_unitary_right hE_u]
      exact hγ_lip t₁ t₂
    let G : C(unitInterval, Matrix.unitaryGroup (Fin n) ℂ) :=
      { toFun t :=
          ⟨CStarMatrix.ofMatrix.symm (g (t : ℝ)),
            (cstarMatrix_mem_unitary_iff_ofMatrix_symm _).mp (hg_u (t : ℝ))⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := ℂ)).symm.continuous.comp
            (hg_cont.comp continuous_subtype_val) }
    have hG_ofMatrix : ∀ t : unitInterval, CStarMatrix.ofMatrix (G t).1 = g (t : ℝ) := fun t ↦
      Equiv.apply_symm_apply _ _
    let γSym : C(unitInterval, Sym Circle n) :=
      ⟨fun t ↦ unitarySpectrumSym n (G t), (continuous_unitarySpectrumSym n).comp G.continuous⟩
    have hγSym_mem : ∀ t : unitInterval, γSym t ∈ distinctSymSet Circle n := fun t ↦ by
      change unitarySpectrumSym n (G t) ∈ distinctSymSet Circle n
      rw [unitarySpectrumSym_mem_distinctSymSet_iff]
      exact (hasNoRepeatedEigenvalues_iff _).mp (hS_noRep (t, 0) ⟨t.2, unitInterval.zero_mem⟩)
    obtain ⟨lam, hlam_eq, hlam_inj⟩ :=
      exists_continuous_path_lift_of_mem_distinctSymSet γSym hγSym_mem
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := exists_min_circle_sep_of_inj lam hlam_inj
    have hlam_lip : ∀ (j : Fin n) (t₀ t : unitInterval),
        ‖(lam j t : ℂ) - (lam j t₀ : ℂ)‖ ≤ η₀ / 2 →
        ‖(lam j t : ℂ) - (lam j t₀ : ℂ)‖ ≤
          ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ * |(t : ℝ) - (t₀ : ℝ)| := by
      intro j t₀ t hsmall
      have hmin : ∀ r : Fin n,
          ‖(lam j t : ℂ) - (lam j t₀ : ℂ)‖ ≤ ‖(lam j t : ℂ) - (lam r t₀ : ℂ)‖ := by
        intro r
        rcases eq_or_ne r j with rfl | hrj
        · exact le_rfl
        · have hsep := hη₀ t₀ j r hrj.symm
          have htri : ‖(lam j t₀ : ℂ) - (lam r t₀ : ℂ)‖ ≤
              ‖(lam j t₀ : ℂ) - (lam j t : ℂ)‖ + ‖(lam j t : ℂ) - (lam r t₀ : ℂ)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          rw [norm_sub_rev (lam j t₀ : ℂ) (lam j t : ℂ)] at htri
          linarith
      obtain ⟨W₀, hW₀, d₀, hG0, hs0⟩ := unitarySpectrumSym_spec n (G t₀)
      obtain ⟨W, hW, d, hG, hs⟩ := unitarySpectrumSym_spec n (G t)
      have hlam_mem_d : lam j t ∈ Sym.ofFn d := by
        have heq : Sym.ofFn d = Sym.ofFn fun i ↦ lam i t := by
          rw [← hs]
          exact hlam_eq t
        rw [heq]
        exact Sym.mem_ofFn.mpr ⟨j, rfl⟩
      obtain ⟨k₀, hk₀⟩ := Sym.mem_ofFn.mp hlam_mem_d
      let v : C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ) := unitaryRowVec W k₀
      have hv_norm : ‖v‖ = 1 := norm_unitaryRowVec hW k₀
      have hgt_eig : CStarMatrix.toCLM (g (t : ℝ)) v = (lam j t : ℂ) • v := by
        rw [← hG_ofMatrix t, hG, ← hk₀]
        exact toCLM_diagConj_unitaryRowVec hW (fun i ↦ (d i : ℂ)) k₀
      have hgt0_eig : ∀ k : Fin n,
          CStarMatrix.toCLM (g (t₀ : ℝ))ᴴ (unitaryRowVec W₀ k) =
            star (d₀ k : ℂ) • unitaryRowVec W₀ k := fun k ↦ by
        rw [← hG_ofMatrix t₀, hG0]
        exact toCLM_conjTranspose_diagConj_unitaryRowVec hW₀ (fun i ↦ (d₀ i : ℂ)) k
      have hinner_diff : ∀ k : Fin n,
          ⟪unitaryRowVec W₀ k, CStarMatrix.toCLM (g (t : ℝ) - g (t₀ : ℝ)) v⟫_ℂ =
            ((lam j t : ℂ) - (d₀ k : ℂ)) * ⟪unitaryRowVec W₀ k, v⟫_ℂ := by
        intro k
        rw [map_sub, sub_apply, CStarModule.inner_sub_right, hgt_eig,
          CStarModule.inner_smul_right_complex, smul_eq_mul,
          ← CStarMatrix.inner_toCLM_conjTranspose_left, hgt0_eig k,
          CStarModule.inner_smul_left_complex, star_star, smul_eq_mul, sub_mul]
      have hd0_bound : ∀ k : Fin n,
          ‖(lam j t : ℂ) - (lam j t₀ : ℂ)‖ ≤ ‖(lam j t : ℂ) - (d₀ k : ℂ)‖ := by
        intro k
        have hmem : d₀ k ∈ Sym.ofFn fun i ↦ lam i t₀ := by
          have heq : Sym.ofFn d₀ = Sym.ofFn fun i ↦ lam i t₀ := by
            rw [← hs0]
            exact hlam_eq t₀
          rw [← heq]
          exact Sym.mem_ofFn.mpr ⟨k, rfl⟩
        obtain ⟨r, hr⟩ := Sym.mem_ofFn.mp hmem
        rw [← hr]
        exact hmin r
      have hsq_le : ‖(lam j t : ℂ) - (lam j t₀ : ℂ)‖ ^ 2 ≤ ‖g (t : ℝ) - g (t₀ : ℝ)‖ ^ 2 := by
        calc
          ‖(lam j t : ℂ) - (lam j t₀ : ℂ)‖ ^ 2
            = ‖(lam j t : ℂ) - (lam j t₀ : ℂ)‖ ^ 2 * ‖v‖ ^ 2 := by rw [hv_norm, one_pow, mul_one]
          _ = ‖(lam j t : ℂ) - (lam j t₀ : ℂ)‖ ^ 2 *
                ∑ k : Fin n, ‖⟪unitaryRowVec W₀ k, v⟫_ℂ‖ ^ 2 := by
                  rw [sum_norm_inner_unitaryRowVec_sq hW₀ v]
          _ = ∑ k : Fin n,
                ‖(lam j t : ℂ) - (lam j t₀ : ℂ)‖ ^ 2 * ‖⟪unitaryRowVec W₀ k, v⟫_ℂ‖ ^ 2 :=
                  Finset.mul_sum _ _ _
          _ ≤ ∑ k : Fin n,
                ‖(lam j t : ℂ) - (d₀ k : ℂ)‖ ^ 2 * ‖⟪unitaryRowVec W₀ k, v⟫_ℂ‖ ^ 2 := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  gcongr
                  exact hd0_bound k
          _ = ∑ k : Fin n, ‖((lam j t : ℂ) - (d₀ k : ℂ)) * ⟪unitaryRowVec W₀ k, v⟫_ℂ‖ ^ 2 := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [norm_mul, mul_pow]
          _ = ∑ k : Fin n,
                ‖⟪unitaryRowVec W₀ k, CStarMatrix.toCLM (g (t : ℝ) - g (t₀ : ℝ)) v⟫_ℂ‖ ^ 2 := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [hinner_diff k]
          _ = ‖CStarMatrix.toCLM (g (t : ℝ) - g (t₀ : ℝ)) v‖ ^ 2 :=
                sum_norm_inner_unitaryRowVec_sq hW₀ _
          _ ≤ (‖CStarMatrix.toCLM (g (t : ℝ) - g (t₀ : ℝ))‖ * ‖v‖) ^ 2 := by
                gcongr
                exact ContinuousLinearMap.le_opNorm _ _
          _ = ‖g (t : ℝ) - g (t₀ : ℝ)‖ ^ 2 := by
                rw [hv_norm, mul_one, CStarMatrix.norm_def]
      have hnorm_le : ‖(lam j t : ℂ) - (lam j t₀ : ℂ)‖ ≤ ‖g (t : ℝ) - g (t₀ : ℝ)‖ := by
        nlinarith [norm_nonneg ((lam j t : ℂ) - (lam j t₀ : ℂ)),
          norm_nonneg (g (t : ℝ) - g (t₀ : ℝ))]
      exact hnorm_le.trans (hg_lip (t : ℝ) (t₀ : ℝ))
    have hlam_bd : ∀ j : Fin n,
        ‖(lam j 1 : ℂ) - (lam j 0 : ℂ)‖ ≤
          ‖(Vu : CStarMatrix (Fin n) (Fin n) ℂ) - (Uu : _)‖ := by
      intro j
      have huc : UniformContinuous fun t : unitInterval ↦ (lam j t : ℂ) :=
        CompactSpace.uniformContinuous_of_continuous
          (continuous_subtype_val.comp (lam j).continuous)
      rw [Metric.uniformContinuous_iff] at huc
      obtain ⟨δ, hδ_pos, hδ⟩ := huc (η₀ / 2) (half_pos hη₀_pos)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
      let pt : ℕ → ℝ := fun k ↦ (k : ℝ) / ((N : ℝ) + 1)
      have hpt_mono : Monotone pt := fun a b hab ↦
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)
      have hpt_0 : pt 0 = 0 := by simp [pt]
      have hpt_N : pt (N + 1) = 1 := by
        simp [pt, div_self (by positivity : (N : ℝ) + 1 ≠ 0)]
      let f_line : ℝ → ℂ := fun s ↦ (lam j (Set.projIcc 0 1 zero_le_one s) : ℂ)
      have hpiece : ∀ k ∈ Finset.range (N + 1),
          eVariationOn f_line (Set.Icc (pt k) (pt (k + 1))) ≤
            ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖₊ * ENNReal.ofReal (pt (k + 1) - pt k) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hlip_k : LipschitzOnWith ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖₊ f_line
            (Set.Icc (pt k) (pt (k + 1))) := by
          refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
          have hs₁_01 : s₁ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_trans (by positivity) hs₁.1,
              hs₁.2.trans (by rw [← hpt_N]; exact hpt_mono (Nat.succ_le_of_lt hk))⟩
          have hs₂_01 : s₂ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_trans (by positivity) hs₂.1,
              hs₂.2.trans (by rw [← hpt_N]; exact hpt_mono (Nat.succ_le_of_lt hk))⟩
          let t₁ : unitInterval := Set.projIcc 0 1 zero_le_one s₁
          let t₂ : unitInterval := Set.projIcc 0 1 zero_le_one s₂
          have ht₁ : (t₁ : ℝ) = s₁ := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs₁_01)
          have ht₂ : (t₂ : ℝ) = s₂ := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs₂_01)
          have hdist : dist t₁ t₂ < δ := by
            rw [Subtype.dist_eq, Real.dist_eq, ht₁, ht₂]
            have hle : |s₁ - s₂| ≤ pt (k + 1) - pt k :=
              abs_sub_le_iff.mpr ⟨by linarith [hs₁.2, hs₂.1], by linarith [hs₁.1, hs₂.2]⟩
            have hdiff : pt (k + 1) - pt k = 1 / ((N : ℝ) + 1) := by
              simp only [pt, Nat.cast_succ]
              ring
            linarith
          have hsmall : ‖(lam j t₁ : ℂ) - (lam j t₂ : ℂ)‖ ≤ η₀ / 2 := by
            simpa only [Complex.dist_eq] using (hδ hdist).le
          have hbound := hlam_lip j t₂ t₁ hsmall
          simpa only [f_line, t₁, t₂, ht₁, ht₂, Complex.dist_eq, Real.dist_eq, coe_nnNorm] using
            hbound
        have hvar := hlip_k.comp_eVariationOn_le (g := id)
          (s := Set.Icc (pt k) (pt (k + 1))) (Set.mapsTo_id _)
        simpa [eVariationOn_id_Icc] using hvar
      have hvar_total : eVariationOn f_line (Set.Icc 0 1) ≤
          ENNReal.ofReal ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by
        rw [← hpt_0, ← hpt_N, ← eVariationOn.sum' f_line hpt_mono]
        calc
          ∑ k ∈ Finset.range (N + 1), eVariationOn f_line (Set.Icc (pt k) (pt (k + 1)))
            ≤ ∑ k ∈ Finset.range (N + 1),
                (‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖₊ : ℝ≥0∞) *
                  ENNReal.ofReal (pt (k + 1) - pt k) := Finset.sum_le_sum hpiece
          _ = (‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖₊ : ℝ≥0∞) *
                ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (pt (k + 1) - pt k) :=
                  (Finset.mul_sum _ _ _).symm
          _ = (‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖₊ : ℝ≥0∞) *
                ENNReal.ofReal (∑ k ∈ Finset.range (N + 1), (pt (k + 1) - pt k)) := by
                  rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
                    sub_nonneg.mpr (hpt_mono (Nat.le_succ k))]
          _ = (‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖₊ : ℝ≥0∞) * ENNReal.ofReal 1 := by
                rw [Finset.sum_range_sub pt, hpt_N, hpt_0, sub_zero]
          _ = ENNReal.ofReal ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by
                simp [ofReal_norm, eNorm_eq_nnNorm]
      let f_sq : C(unitInterval × unitInterval, Circle) :=
        ⟨fun p ↦ lam j p.1, (lam j).continuous.comp continuous_fst⟩
      let γj : C(unitInterval, unitary C(unitInterval, ℂ)) := circleHomotopyToUnitaryPath f_sq
      have hγj_len : CStarAlgebra.unitaryPathLength γj ≤
          ENNReal.ofReal ‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by
        simpa [γj, f_sq, unitaryPathLength_circleConst] using hvar_total
      obtain ⟨θ, hθ⟩ := exists_phaseLift_circlePath γj
      have hphase := (max_sub_le_unitaryPathLength_of_phaseLift γj hθ 0).trans hγj_len
      rw [ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hphase
      have hθ0 : Circle.exp (θ (0, 0)) = lam j 0 := by
        have h := congrArg (fun z : Circle ↦ (z : ℂ)) (hθ 0 0)
        exact Circle.coe_injective (by simpa [γj, f_sq] using h)
      have hθ1 : Circle.exp (θ (1, 0)) = lam j 1 := by
        have h := congrArg (fun z : Circle ↦ (z : ℂ)) (hθ 1 0)
        exact Circle.coe_injective (by simpa [γj, f_sq] using h)
      rw [← hθ1, ← hθ0, circle_dist_eq_two_mul_abs_sin]
      have hsin_abs : |Real.sin ((θ (1, 0) - θ (0, 0)) / 2)| =
          Real.sin (|θ (1, 0) - θ (0, 0)| / 2) := by
        have hsin_nn : 0 ≤ Real.sin (|θ (1, 0) - θ (0, 0)| / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        rcases le_total 0 (θ (1, 0) - θ (0, 0)) with hsign | hsign
        · rw [abs_of_nonneg hsign]
          exact abs_of_nonneg (by rwa [abs_of_nonneg hsign] at hsin_nn)
        · rw [abs_of_nonpos hsign]
          have heq : (θ (1, 0) - θ (0, 0)) / 2 = -(-(θ (1, 0) - θ (0, 0)) / 2) := by ring
          rw [heq, Real.sin_neg, abs_neg]
          exact abs_of_nonneg (by rwa [abs_of_nonpos hsign] at hsin_nn)
      have hsin_mono : Real.sin (|θ (1, 0) - θ (0, 0)| / 2) ≤
          Real.sin (‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ / 2) := by
        refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ (by linarith)
        · exact ⟨by linarith [Real.pi_pos, abs_nonneg (θ (1, 0) - θ (0, 0))], by linarith⟩
        · exact ⟨by linarith [Real.pi_pos, norm_nonneg (H : CStarMatrix (Fin n) (Fin n) ℂ)],
            by linarith⟩
      calc
        2 * |Real.sin ((θ (1, 0) - θ (0, 0)) / 2)|
          = 2 * Real.sin (|θ (1, 0) - θ (0, 0)| / 2) := by rw [hsin_abs]
        _ ≤ 2 * Real.sin (‖(H : CStarMatrix (Fin n) (Fin n) ℂ)‖ / 2) := by gcongr
        _ = ‖(Vu : CStarMatrix (Fin n) (Fin n) ℂ) - (Uu : _)‖ := hsinH
    have hb_mid : symBottleneckDist (unitarySpectrumSym n (G 0)) (unitarySpectrumSym n (G 1)) ≤
        ‖(Vu : CStarMatrix (Fin n) (Fin n) ℂ) - (Uu : _)‖ := by
      change symBottleneckDist (γSym 0) (γSym 1) ≤ _
      rw [hlam_eq 0, hlam_eq 1]
      refine (symBottleneckDist_ofFn_le_dist _ _).trans ?_
      rw [dist_pi_le_iff (norm_nonneg _)]
      intro j
      change dist (lam j 0 : ℂ) (lam j 1 : ℂ) ≤ _
      rw [dist_comm, Complex.dist_eq]
      exact hlam_bd j
    refine ⟨G, ?_, ?_, hb_mid⟩
    · rw [hG_ofMatrix 0]
      change ‖g 0 - (Uu : CStarMatrix (Fin n) (Fin n) ℂ)‖ < _
      rw [show g 0 = (Uu : _) * E from by dsimp only [g]; rw [hγ_zero]]
      have heq : (Uu : CStarMatrix (Fin n) (Fin n) ℂ) * E - (Uu : _) =
          (Uu : _) * (E - 1) := by simp [mul_sub, mul_one]
      rw [heq, CStarRing.norm_coe_unitary_mul Uu]
      exact hE_diff
    · rw [hG_ofMatrix 1]
      change ‖g 1 - (Vu : CStarMatrix (Fin n) (Fin n) ℂ)‖ < _
      rw [show g 1 = (Vu : _) * E from by dsimp only [g]; rw [hγ_one]]
      have heq : (Vu : CStarMatrix (Fin n) (Fin n) ℂ) * E - (Vu : _) =
          (Vu : _) * (E - 1) := by simp [mul_sub, mul_one]
      rw [heq, CStarRing.norm_coe_unitary_mul Vu]
      exact hE_diff
  choose G hG0 hG1 hGdist using approxStep
  have hG0_ofMat : Tendsto (fun m ↦ CStarMatrix.ofMatrix (G m 0).1) atTop
      (𝓝 (CStarMatrix.ofMatrix U.1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hG0 m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hG1_ofMat : Tendsto (fun m ↦ CStarMatrix.ofMatrix (G m 1).1) atTop
      (𝓝 (CStarMatrix.ofMatrix V.1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hG1 m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let L := (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := ℂ)).symm
  have hG0_tend : Tendsto (fun m ↦ G m 0) atTop (𝓝 U) := by
    rw [tendsto_subtype_rng]
    have hlim : L (CStarMatrix.ofMatrix U.1) = U.1 := by
      simp [L, CStarMatrix.ofMatrix_eq_ofMatrixL]
    rw [← hlim]
    exact (L.continuous.continuousAt.tendsto.comp hG0_ofMat).congr fun m ↦ by
      simp [L, CStarMatrix.ofMatrix_eq_ofMatrixL]
  have hG1_tend : Tendsto (fun m ↦ G m 1) atTop (𝓝 V) := by
    rw [tendsto_subtype_rng]
    have hlim : L (CStarMatrix.ofMatrix V.1) = V.1 := by
      simp [L, CStarMatrix.ofMatrix_eq_ofMatrixL]
    rw [← hlim]
    exact (L.continuous.continuousAt.tendsto.comp hG1_ofMat).congr fun m ↦ by
      simp [L, CStarMatrix.ofMatrix_eq_ofMatrixL]
  have hdist0_tend : Tendsto (fun m ↦
      symBottleneckDist (unitarySpectrumSym n (G m 0)) (unitarySpectrumSym n U))
      atTop (𝓝 0) :=
    (tendsto_bottleneckDist_unitarySpectrumSym n U).comp hG0_tend
  have hdist1_tend : Tendsto (fun m ↦
      symBottleneckDist (unitarySpectrumSym n (G m 1)) (unitarySpectrumSym n V))
      atTop (𝓝 0) :=
    (tendsto_bottleneckDist_unitarySpectrumSym n V).comp hG1_tend
  have hrhs_tend : Tendsto (fun m ↦
      symBottleneckDist (unitarySpectrumSym n (G m 0)) (unitarySpectrumSym n U) +
        ‖(Vu : CStarMatrix (Fin n) (Fin n) ℂ) - (Uu : _)‖ +
        symBottleneckDist (unitarySpectrumSym n (G m 1)) (unitarySpectrumSym n V))
      atTop (𝓝 ‖(Vu : CStarMatrix (Fin n) (Fin n) ℂ) - (Uu : _)‖) := by
    have hsum := (hdist0_tend.add
      (tendsto_const_nhds (x := ‖(Vu : CStarMatrix (Fin n) (Fin n) ℂ) - (Uu : _)‖))).add
      hdist1_tend
    simpa using hsum
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tend (Eventually.of_forall fun m ↦ ?_)
  calc
    symBottleneckDist (unitarySpectrumSym n U) (unitarySpectrumSym n V)
      ≤ symBottleneckDist (unitarySpectrumSym n U) (unitarySpectrumSym n (G m 0)) +
          symBottleneckDist (unitarySpectrumSym n (G m 0)) (unitarySpectrumSym n V) :=
            symBottleneckDist_triangle _ _ _
    _ ≤ symBottleneckDist (unitarySpectrumSym n U) (unitarySpectrumSym n (G m 0)) +
          (symBottleneckDist (unitarySpectrumSym n (G m 0)) (unitarySpectrumSym n (G m 1)) +
            symBottleneckDist (unitarySpectrumSym n (G m 1)) (unitarySpectrumSym n V)) := by
            gcongr
            exact symBottleneckDist_triangle _ _ _
    _ ≤ symBottleneckDist (unitarySpectrumSym n (G m 0)) (unitarySpectrumSym n U) +
          ‖(Vu : CStarMatrix (Fin n) (Fin n) ℂ) - (Uu : _)‖ +
          symBottleneckDist (unitarySpectrumSym n (G m 1)) (unitarySpectrumSym n V) := by
            rw [symBottleneckDist_comm (unitarySpectrumSym n U)]
            linarith [hGdist m]

/-- **Proposition `\label{we}` (Bhatia--Davis 1984, symmetric-power form)**: for any two
unitary matrices $U, V \in U(n)$, the bottleneck matching distance between their unordered
spectra is at most $\|U - V\|$. -/
theorem prop_we_sym {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    symBottleneckDist (unitarySpectrumSym n U) (unitarySpectrumSym n V) ≤
      ‖CStarMatrix.ofMatrix U.1 - CStarMatrix.ofMatrix V.1‖ := by
  by_cases h2 : 2 ≤ ‖CStarMatrix.ofMatrix U.1 - CStarMatrix.ofMatrix V.1‖
  · exact (bottleneckDist_circle_le_two _ _).trans h2
  · rw [norm_sub_rev] at h2 ⊢
    exact prop_we_sym_aux U V (not_le.mp h2)

/-- Alias for `prop_we_sym` (Bhatia--Davis 1984 unitary spectral variation inequality). -/
theorem bhatiaDavis_unitary_sym {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    symBottleneckDist (unitarySpectrumSym n U) (unitarySpectrumSym n V) ≤
      ‖CStarMatrix.ofMatrix U.1 - CStarMatrix.ofMatrix V.1‖ :=
  prop_we_sym U V

private lemma exists_circle_tuple_of_charpoly_roots {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    {u : Fin n → ℂ} (hu : U.1.charpoly.roots = Finset.univ.val.map u) :
    ∃ u' : Fin n → Circle,
      unitarySpectrumSym n U = Sym.ofFn u' ∧ ∀ i : Fin n, (u' i : ℂ) = u i := by
  obtain ⟨_, _, d, _, hs, hroots⟩ := unitarySpectrumSym_spec_roots n U
  have hsym : Sym.ofFn (fun i : Fin n ↦ (d i : ℂ)) = Sym.ofFn u := by
    apply Sym.coe_injective
    rw [Sym.coe_ofFn, Sym.coe_ofFn, ← Fin.univ_val_map, ← Fin.univ_val_map, ← hroots, hu]
  obtain ⟨perm, hperm⟩ := Sym.ofFn_eq_ofFn_iff.mp hsym
  refine ⟨d ∘ perm, ?_, fun i ↦ congrFun hperm i⟩
  rw [hs, Sym.ofFn_comp_perm]

/-- **Proposition `\label{we}` (`min_{σ} max_i` form, `1 ≤ n`)**: for unitaries
$U, V \in U(n)$ with eigenvalues $u_1, \dots, u_n$ and $v_1, \dots, v_n$,
$\min_{\sigma \in S_n} \max_i |u_i - v_{\sigma(i)}| \le \|U - V\|$. -/
theorem prop_we_inf'_sup {n : ℕ} (hn : 1 ≤ n) (U V : Matrix.unitaryGroup (Fin n) ℂ)
    {u v : Fin n → ℂ}
    (hu : U.1.charpoly.roots = Finset.univ.val.map u)
    (hv : V.1.charpoly.roots = Finset.univ.val.map v) :
    (Finset.univ.inf' Finset.univ_nonempty fun perm : Equiv.Perm (Fin n) ↦
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ ‖u i - v (perm i)‖) ≤
      ‖CStarMatrix.ofMatrix U.1 - CStarMatrix.ofMatrix V.1‖ := by
  obtain ⟨u', hu'_eq, hu'_coe⟩ := exists_circle_tuple_of_charpoly_roots U hu
  obtain ⟨v', hv'_eq, hv'_coe⟩ := exists_circle_tuple_of_charpoly_roots V hv
  have hbd := prop_we_sym U V
  rw [hu'_eq, hv'_eq, symBottleneckDist_ofFn_eq_inf'_sup hn] at hbd
  have hcongr :
      (Finset.univ.inf' Finset.univ_nonempty fun perm : Equiv.Perm (Fin n) ↦
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ dist (u' i) (v' (perm i))) =
      (Finset.univ.inf' Finset.univ_nonempty fun perm : Equiv.Perm (Fin n) ↦
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ ‖u i - v (perm i)‖) := by
    refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun perm ↦ ?_)
    refine congrArg (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩) (funext fun i ↦ ?_)
    change dist (u' i : ℂ) (v' (perm i) : ℂ) = ‖u i - v (perm i)‖
    rw [hu'_coe i, hv'_coe (perm i), Complex.dist_eq]
  rwa [hcongr] at hbd

/-- **Proposition `\label{we}` (explicit permutation form)**: for any unitaries $U, V \in U(n)$
with eigenvalues $u_1, \dots, u_n$ and $v_1, \dots, v_n$, there exists $\sigma \in S_n$ such that
$\|u_i - v_{\sigma(i)}\| \le \|U - V\|$ for all $i$. -/
theorem prop_we {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ)
    {u v : Fin n → ℂ}
    (hu : U.1.charpoly.roots = Finset.univ.val.map u)
    (hv : V.1.charpoly.roots = Finset.univ.val.map v) :
    ∃ perm : Equiv.Perm (Fin n), ∀ i : Fin n,
      ‖u i - v (perm i)‖ ≤ ‖CStarMatrix.ofMatrix U.1 - CStarMatrix.ofMatrix V.1‖ := by
  by_cases hn : 1 ≤ n
  · obtain ⟨perm, -, hperm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun perm : Equiv.Perm (Fin n) ↦
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ ‖u i - v (perm i)‖)
    refine ⟨perm, fun i ↦ ?_⟩
    have hsup := Finset.le_sup'
      (fun j : Fin n ↦ ‖u j - v (perm j)‖) (Finset.mem_univ i)
    exact hsup.trans (hperm.symm.trans_le (prop_we_inf'_sup hn U V hu hv))
  · have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨1, fun i ↦ Fin.elim0 i⟩

end PropositionWe

/-! ### Section 4: Remark `\label{remark}` (Global Simple-Spectrum Eigenvalue Diagonalization) -/

section Remark

/-- **Remark `\label{remark}`**: any continuous path $F_s \in U(M_k(C[0, 1]))$ such that $F_s(t)$
has no repeated eigenvalues for all $(s, t) \in [0, 1]^2$ admits globally continuous eigenvalue
functions $f_1, \dots, f_k : [0, 1]^2 \to S^1$ that are pairwise distinct at every $(s, t)$ and
pointwise unitarily diagonalize $F_s(t)$. -/
theorem remark_simple_unitary_diag {k : ℕ}
    (F : C(unitInterval, unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))))
    (hF : ∀ s t : unitInterval,
      HasNoRepeatedEigenvalues
        (evalMatrix (F s : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) t)) :
    ∃ f : Fin k → C(unitInterval × unitInterval, Circle),
      (∀ s t : unitInterval, Function.Injective fun j ↦ f j (s, t)) ∧
      (∀ s t : unitInterval, ∃ U ∈ Matrix.unitaryGroup (Fin k) ℂ,
        evalMatrix (F s : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) t =
          U * Matrix.diagonal (fun j ↦ (f j (s, t) : ℂ)) * star U) ∧
      (∀ s t : unitInterval,
        unitarySpectrumSym k
            ⟨evalMatrix (F s : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) t,
              evalMatrix_mem_unitaryGroup (F s) t⟩ =
          Sym.ofFn fun j ↦ f j (s, t)) := by
  let evalU : C(unitInterval × unitInterval, Matrix.unitaryGroup (Fin k) ℂ) :=
    { toFun p :=
        ⟨evalMatrix (F p.1 : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) p.2,
          evalMatrix_mem_unitaryGroup (F p.1) p.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have heq : (fun p : unitInterval × unitInterval ↦
            evalMatrix (F p.1 : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) p.2) =
            fun p ↦ CStarMatrix.ofMatrix.symm
              (matrixContinuousEquiv unitInterval k
                (F p.1 : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) p.2) := by
          funext p
          exact evalMatrix_eq_ofMatrix_symm _ p.2
        rw [heq]
        have hmat : Continuous fun s : unitInterval ↦
            matrixContinuousEquiv unitInterval k
              (F s : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) :=
          (isometry_matrixContinuousEquiv unitInterval k).continuous.comp
            (continuous_subtype_val.comp F.continuous)
        exact (CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k) (A := ℂ)).symm.continuous.comp
          (continuous_eval.comp (hmat.prodMap continuous_id)) }
  let Λ : C(unitInterval × unitInterval, Sym Circle k) :=
    ⟨fun p ↦ unitarySpectrumSym k (evalU p),
      (continuous_unitarySpectrumSym k).comp evalU.continuous⟩
  have hΛ : ∀ p : unitInterval × unitInterval, Λ p ∈ distinctSymSet Circle k := fun p ↦ by
    change unitarySpectrumSym k (evalU p) ∈ distinctSymSet Circle k
    rw [unitarySpectrumSym_mem_distinctSymSet_iff]
    exact (hasNoRepeatedEigenvalues_iff _).mp (hF p.1 p.2)
  obtain ⟨f, hf_eq, hf_inj⟩ := exists_continuous_homotopy_lift_of_mem_distinctSymSet Λ hΛ
  refine ⟨f, fun s t ↦ hf_inj (s, t), fun s t ↦ ?_, fun s t ↦ hf_eq (s, t)⟩
  obtain ⟨W, hW, d, hdiag, hs⟩ := unitarySpectrumSym_spec k (evalU (s, t))
  have hsym : Sym.ofFn d = Sym.ofFn fun j ↦ f j (s, t) := by
    rw [← hs]
    exact hf_eq (s, t)
  obtain ⟨perm, hperm⟩ := Sym.ofFn_eq_ofFn_iff.mp hsym
  let P : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j ↦ if i = perm j then 1 else 0
  have hP : P ∈ Matrix.unitaryGroup (Fin k) ℂ := permMatrix_mem_unitary perm
  refine ⟨W * P, Submonoid.mul_mem _ hW hP, ?_⟩
  have hdiag_f : P * Matrix.diagonal (fun j ↦ (f j (s, t) : ℂ)) * star P =
      Matrix.diagonal fun j ↦ (d j : ℂ) := by
    have hcoe : (fun j : Fin k ↦ (f j (s, t) : ℂ)) = fun j ↦ (d (perm j) : ℂ) := by
      funext j
      exact congrArg Subtype.val (congrFun hperm j).symm
    rw [hcoe]
    exact permMatrix_mul_diagonal_mul_star perm (fun j ↦ (d j : ℂ))
  have hWP_star : star (W * P) = star P * star W := Matrix.conjTranspose_mul W P
  change (evalU (s, t)).1 = _
  rw [hdiag, hWP_star, ← hdiag_f]
  simp only [Matrix.mul_assoc]

end Remark

/-! ### Section 5: Lemma `\label{ca}` (Path-Length Lower Bound via Spectral Variation) -/

section LemmaCa

private lemma norm_evalMatrix_sub_le {n : ℕ}
    (F : C(unitInterval, unitary (CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ))))
    (s₁ s₂ t : unitInterval) :
    ‖CStarMatrix.ofMatrix (evalMatrix (F s₁ : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) t) -
        CStarMatrix.ofMatrix
          (evalMatrix (F s₂ : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) t)‖ ≤
      ‖(F s₁ : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) - (F s₂ : _)‖ := by
  have heq :
      CStarMatrix.ofMatrix
            (evalMatrix (F s₁ : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) t) -
          CStarMatrix.ofMatrix
            (evalMatrix (F s₂ : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) t) =
        CStarMatrix.ofMatrix
          (evalMatrix ((F s₁ : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) -
            (F s₂ : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ))) t) := by
    rw [evalMatrix_sub, CStarMatrix.of_sub_of]
  rw [heq]
  exact norm_ofMatrix_evalMatrix_le _ t

private lemma exists_min_unitaryFun_sep {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → C(unitInterval, unitary C(unitInterval, ℂ)))
    (hdistinct : ∀ s t : unitInterval,
      Function.Injective fun j : Fin n ↦ (f j s : C(unitInterval, ℂ)) t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (s t : unitInterval) (i j : Fin n),
      i ≠ j → ε ≤ ‖(f i s : C(unitInterval, ℂ)) t - (f j s : C(unitInterval, ℂ)) t‖ := by
  let OffDiag := {p : Fin n × Fin n // p.1 ≠ p.2}
  have hOff : Nonempty OffDiag :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  let φ : (unitInterval × unitInterval) × OffDiag → ℝ := fun q ↦
    ‖(f q.2.1.1 q.1.1 : C(unitInterval, ℂ)) q.1.2 -
      (f q.2.1.2 q.1.1 : C(unitInterval, ℂ)) q.1.2‖
  have hφ_cont : Continuous φ := by
    have hswap : Continuous fun q : OffDiag × (unitInterval × unitInterval) ↦ φ (q.2, q.1) :=
      continuous_prod_of_discrete_left.mpr fun p ↦ by
        have h₁ : Continuous fun st : unitInterval × unitInterval ↦
            (f p.1.1 st.1 : C(unitInterval, ℂ)) st.2 :=
          continuous_eval.comp ((continuous_subtype_val.comp (f p.1.1).continuous).prodMap
            continuous_id)
        have h₂ : Continuous fun st : unitInterval × unitInterval ↦
            (f p.1.2 st.1 : C(unitInterval, ℂ)) st.2 :=
          continuous_eval.comp ((continuous_subtype_val.comp (f p.1.2).continuous).prodMap
            continuous_id)
        exact (h₁.sub h₂).norm
    exact hswap.comp (continuous_snd.prodMk continuous_fst)
  obtain ⟨⟨⟨s₀, t₀⟩, p₀⟩, -, hmin⟩ :=
    isCompact_univ.exists_isMinOn
      (Set.univ_nonempty (α := (unitInterval × unitInterval) × OffDiag)) hφ_cont.continuousOn
  refine ⟨φ ((s₀, t₀), p₀), ?_, fun s t i j hij ↦ ?_⟩
  · refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
    exact p₀.2 (hdistinct s₀ t₀ heq)
  · exact hmin (Set.mem_univ ((s, t), ⟨(i, j), hij⟩))

private lemma exists_perm_diag_matching {n : ℕ} (hn : 1 ≤ n)
    (F : C(unitInterval, unitary (CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ))))
    (f : Fin n → C(unitInterval, unitary C(unitInterval, ℂ)))
    (hdiag : ∀ s t : unitInterval, ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
      evalMatrix (F s : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) t =
        U * Matrix.diagonal (fun j ↦ (f j s : C(unitInterval, ℂ)) t) * star U)
    (s₁ s₂ t : unitInterval) :
    ∃ perm : Equiv.Perm (Fin n), ∀ i : Fin n,
      ‖(f i s₁ : C(unitInterval, ℂ)) t - (f (perm i) s₂ : C(unitInterval, ℂ)) t‖ ≤
        ‖(F s₁ : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) - (F s₂ : _)‖ := by
  obtain ⟨U₁, hU₁, hdiag₁⟩ := hdiag s₁ t
  obtain ⟨U₂, hU₂, hdiag₂⟩ := hdiag s₂ t
  let d₁ : Fin n → Circle := fun j ↦
    ⟨(f j s₁ : C(unitInterval, ℂ)) t,
      mem_sphere_zero_iff_norm.mpr (norm_eval_eq_one_of_mem_unitary (f j s₁) t)⟩
  let d₂ : Fin n → Circle := fun j ↦
    ⟨(f j s₂ : C(unitInterval, ℂ)) t,
      mem_sphere_zero_iff_norm.mpr (norm_eval_eq_one_of_mem_unitary (f j s₂) t)⟩
  let M₁ : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨evalMatrix (F s₁ : _) t, evalMatrix_mem_unitaryGroup (F s₁) t⟩
  let M₂ : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨evalMatrix (F s₂ : _) t, evalMatrix_mem_unitaryGroup (F s₂) t⟩
  have hspec₁ : unitarySpectrumSym n M₁ = Sym.ofFn d₁ :=
    unitarySpectrumSym_eq_of_eq_mul_diagonal_mul_star hU₁ hdiag₁
  have hspec₂ : unitarySpectrumSym n M₂ = Sym.ofFn d₂ :=
    unitarySpectrumSym_eq_of_eq_mul_diagonal_mul_star hU₂ hdiag₂
  have hbd : (Finset.univ.inf' Finset.univ_nonempty fun perm : Equiv.Perm (Fin n) ↦
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦
        dist (d₁ i) (d₂ (perm i))) ≤
      ‖(F s₁ : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) - (F s₂ : _)‖ := by
    rw [← symBottleneckDist_ofFn_eq_inf'_sup hn d₁ d₂, ← hspec₁, ← hspec₂]
    exact (prop_we_sym M₁ M₂).trans (norm_evalMatrix_sub_le F s₁ s₂ t)
  obtain ⟨perm, -, hperm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun perm : Equiv.Perm (Fin n) ↦
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ dist (d₁ i) (d₂ (perm i)))
  refine ⟨perm, fun i ↦ ?_⟩
  have hsup := Finset.le_sup' (fun j : Fin n ↦ dist (d₁ j) (d₂ (perm j))) (Finset.mem_univ i)
  have hle : dist (d₁ i) (d₂ (perm i)) ≤
      ‖(F s₁ : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) - (F s₂ : _)‖ :=
    hsup.trans (hperm.symm.trans_le hbd)
  change dist (d₁ i : ℂ) (d₂ (perm i) : ℂ) ≤ _ at hle
  simpa only [d₁, d₂, Complex.dist_eq] using hle

/-- **Lemma `\label{ca}`**: if $F_s \in U(M_n(C[0, 1]))$ is a continuous path pointwise unitarily
diagonalizable by continuous scalar unitaries $f^1_s, \dots, f^n_s \in U(C[0, 1])$ that remain
pairwise distinct at every $(s, t) \in [0, 1]^2$ (with no continuity assumption on the
diagonalizing unitaries $U_s(t)$), then $\mathrm{length}(f^j) \le \mathrm{length}(F)$ for all $j$.
-/
theorem lemma_ca {n : ℕ}
    (F : C(unitInterval, unitary (CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ))))
    (f : Fin n → C(unitInterval, unitary C(unitInterval, ℂ)))
    (hdiag : ∀ s t : unitInterval, ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
      evalMatrix (F s : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) t =
        U * Matrix.diagonal (fun j ↦ (f j s : C(unitInterval, ℂ)) t) * star U)
    (hdistinct : ∀ s t : unitInterval,
      Function.Injective (fun j : Fin n ↦ (f j s : C(unitInterval, ℂ)) t)) :
    ∀ j : Fin n, CStarAlgebra.unitaryPathLength (f j) ≤ CStarAlgebra.unitaryPathLength F := by
  intro j
  by_cases hn0 : n = 0
  · subst hn0
    exact Fin.elim0 j
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let fFun : ℝ → C(unitInterval, ℂ) := fun s ↦ (f j (Set.projIcc 0 1 zero_le_one s) : _)
  let FFun : ℝ → CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ) :=
    fun s ↦ (F (Set.projIcc 0 1 zero_le_one s) : _)
  by_cases hn2 : n < 2
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    rw [CStarAlgebra.unitaryPathLength_def, CStarAlgebra.unitaryPathLength_def]
    refine iSup_le fun ⟨m, u, hu, hus⟩ ↦ ?_
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (eVariationOn.sum_le (f := FFun) hu hus)
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t
    obtain ⟨perm, hperm⟩ := exists_perm_diag_matching (by omega) F f hdiag
      (Set.projIcc 0 1 zero_le_one (u (k + 1))) (Set.projIcc 0 1 zero_le_one (u k)) t
    have hperm_j : perm j = j := Subsingleton.elim (perm j) j
    have hpt := hperm j
    rw [hperm_j] at hpt
    simpa [fFun, FFun] using hpt
  · have hn2' : 2 ≤ n := by omega
    obtain ⟨ε, hε_pos, hε⟩ := exists_min_unitaryFun_sep hn2' f hdistinct
    let tupleMap : unitInterval → (Fin n → C(unitInterval, ℂ)) := fun s i ↦
      (f i s : C(unitInterval, ℂ))
    have huc : UniformContinuous tupleMap := CompactSpace.uniformContinuous_of_continuous
      (continuous_pi fun i ↦ continuous_subtype_val.comp (f i).continuous)
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε_pos)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    let pt : ℕ → ℝ := fun k ↦ (k : ℝ) / ((N : ℝ) + 1)
    have hpt_mono : Monotone pt := fun a b hab ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)
    have hpt_0 : pt 0 = 0 := by simp [pt]
    have hpt_N : pt (N + 1) = 1 := by
      simp [pt, div_self (by positivity : (N : ℝ) + 1 ≠ 0)]
    have hpiece : ∀ k ∈ Finset.range (N + 1),
        eVariationOn fFun (Set.Icc (pt k) (pt (k + 1))) ≤
          eVariationOn FFun (Set.Icc (pt k) (pt (k + 1))) := by
      intro k hk
      rw [Finset.mem_range] at hk
      refine iSup_le fun ⟨m, u, hu, hus⟩ ↦ ?_
      refine le_trans (Finset.sum_le_sum fun r _ ↦ ?_)
        (eVariationOn.sum_le (f := FFun) hu hus)
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      let s₁ : unitInterval := Set.projIcc 0 1 zero_le_one (u (r + 1))
      let s₂ : unitInterval := Set.projIcc 0 1 zero_le_one (u r)
      have hs₁_01 : u (r + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (by positivity) (hus (r + 1)).1,
          (hus (r + 1)).2.trans (by rw [← hpt_N]; exact hpt_mono (Nat.succ_le_of_lt hk))⟩
      have hs₂_01 : u r ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (by positivity) (hus r).1,
          (hus r).2.trans (by rw [← hpt_N]; exact hpt_mono (Nat.succ_le_of_lt hk))⟩
      have hs₁ : (s₁ : ℝ) = u (r + 1) :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs₁_01)
      have hs₂ : (s₂ : ℝ) = u r := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs₂_01)
      have hdist : dist s₁ s₂ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, hs₁, hs₂]
        have hle : |u (r + 1) - u r| ≤ pt (k + 1) - pt k :=
          abs_sub_le_iff.mpr ⟨by linarith [(hus (r + 1)).2, (hus r).1],
            by linarith [(hus (r + 1)).1, (hus r).2]⟩
        have hdiff : pt (k + 1) - pt k = 1 / ((N : ℝ) + 1) := by
          simp only [pt, Nat.cast_succ]
          ring
        linarith
      have hclose : ∀ i : Fin n,
          ‖(f i s₁ : C(unitInterval, ℂ)) - (f i s₂ : C(unitInterval, ℂ))‖ < ε / 2 := fun i ↦ by
        have hpi := (dist_le_pi_dist (tupleMap s₁) (tupleMap s₂) i).trans_lt (hδ hdist)
        simpa [tupleMap, dist_eq_norm] using hpi
      change ‖(f j s₁ : C(unitInterval, ℂ)) - (f j s₂ : C(unitInterval, ℂ))‖ ≤
        ‖(F s₁ : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) - (F s₂ : _)‖
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro t
      obtain ⟨perm, hperm⟩ := exists_perm_diag_matching hn1 F f hdiag s₁ s₂ t
      by_cases hfix : perm j = j
      · have hpt := hperm j
        rw [hfix] at hpt
        simpa using hpt
      · have hpt := hperm j
        have hsep := hε s₁ t j (perm j) (Ne.symm hfix)
        have hc_perm : ‖(f (perm j) s₁ : C(unitInterval, ℂ)) t -
            (f (perm j) s₂ : C(unitInterval, ℂ)) t‖ < ε / 2 :=
          lt_of_le_of_lt
            (ContinuousMap.norm_coe_le_norm
              ((f (perm j) s₁ : C(unitInterval, ℂ)) - (f (perm j) s₂ : C(unitInterval, ℂ))) t)
            (hclose (perm j))
        have hc_j : ‖(f j s₁ : C(unitInterval, ℂ)) t - (f j s₂ : C(unitInterval, ℂ)) t‖ <
            ε / 2 :=
          lt_of_le_of_lt
            (ContinuousMap.norm_coe_le_norm
              ((f j s₁ : C(unitInterval, ℂ)) - (f j s₂ : C(unitInterval, ℂ))) t)
            (hclose j)
        have htri : ‖(f j s₁ : C(unitInterval, ℂ)) t - (f (perm j) s₁ : C(unitInterval, ℂ)) t‖ ≤
            ‖(f j s₁ : C(unitInterval, ℂ)) t - (f (perm j) s₂ : C(unitInterval, ℂ)) t‖ +
              ‖(f (perm j) s₂ : C(unitInterval, ℂ)) t - (f (perm j) s₁ : C(unitInterval, ℂ)) t‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        rw [norm_sub_rev ((f (perm j) s₂ : C(unitInterval, ℂ)) t)] at htri
        change ‖(f j s₁ : C(unitInterval, ℂ)) t - (f j s₂ : C(unitInterval, ℂ)) t‖ ≤
          ‖(F s₁ : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) - (F s₂ : _)‖
        linarith
    have hsum_f := eVariationOn.sum' fFun hpt_mono (n := N + 1)
    rw [hpt_0, hpt_N] at hsum_f
    have hsum_F := eVariationOn.sum' FFun hpt_mono (n := N + 1)
    rw [hpt_0, hpt_N] at hsum_F
    rw [CStarAlgebra.unitaryPathLength_def, CStarAlgebra.unitaryPathLength_def,
      ← hsum_f, ← hsum_F]
    exact Finset.sum_le_sum hpiece

/-- Circle-homotopy corollary of **Lemma `\label{ca}`**: given continuous circle-valued functions
`f : Fin n → C([0, 1] × [0, 1], Circle)` that are pointwise distinct and unitarily diagonalize
$F_s(t)$, each `circleHomotopyToUnitaryPath (f j)` has unitary path length at most
`unitaryPathLength F`. -/
theorem lemma_ca_circle {n : ℕ}
    (F : C(unitInterval, unitary (CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ))))
    (f : Fin n → C(unitInterval × unitInterval, Circle))
    (hdiag : ∀ s t : unitInterval, ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
      evalMatrix (F s : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) t =
        U * Matrix.diagonal (fun j ↦ (f j (s, t) : ℂ)) * star U)
    (hdistinct : ∀ s t : unitInterval,
      Function.Injective fun j : Fin n ↦ f j (s, t)) :
    ∀ j : Fin n,
      CStarAlgebra.unitaryPathLength (circleHomotopyToUnitaryPath (f j)) ≤
        CStarAlgebra.unitaryPathLength F :=
  lemma_ca F (fun j ↦ circleHomotopyToUnitaryPath (f j))
    (fun s t ↦ by simpa [coe_circleHomotopyToUnitaryPath_apply] using hdiag s t)
    (fun s t i j hij ↦ hdistinct s t (Circle.coe_injective hij))

/-- Supremum (`1 ≤ n`) form of **Lemma `\label{ca}`**:
$\max_{j} \mathrm{length}(f^j) \le \mathrm{length}(F)$. -/
theorem lemma_ca_sup {n : ℕ} (hn : 1 ≤ n)
    (F : C(unitInterval, unitary (CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ))))
    (f : Fin n → C(unitInterval, unitary C(unitInterval, ℂ)))
    (hdiag : ∀ s t : unitInterval, ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
      evalMatrix (F s : CStarMatrix (Fin n) (Fin n) C(unitInterval, ℂ)) t =
        U * Matrix.diagonal (fun j ↦ (f j s : C(unitInterval, ℂ)) t) * star U)
    (hdistinct : ∀ s t : unitInterval,
      Function.Injective (fun j : Fin n ↦ (f j s : C(unitInterval, ℂ)) t)) :
    (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j : Fin n ↦
      CStarAlgebra.unitaryPathLength (f j)) ≤ CStarAlgebra.unitaryPathLength F :=
  Finset.sup'_le _ _ fun j _ ↦ lemma_ca F f hdiag hdistinct j

end LemmaCa

end Papers.arxiv_1212_6809

end
