module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Yin, Hehu Xie, "Metric tensors for
   the interpolation error and its gradient in $L^p$ norm", arXiv:1201.1632 (v1),
   https://arxiv.org/abs/1201.1632. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Quadratic Interpolation Error Identities on Planar Triangles

This module formalizes the foundational quadratic interpolation error representations and exact
$H^1(T)$ elementwise error identity on planar triangles
`T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` from Section 2 of Yin–Xie
(`arXiv:1201.1632v1`):

1. **Cyclic edge vectors** (`triEdge`, Figure 1 / `Affine_map.eps`): `edgeEnd T i - edgeStart T i`,
   satisfying `∑ i, triEdge T i = 0` and `‖triEdge T i‖ = FiniteElement.edgeLength T i`.
2. **Quadratic functions and `polyFunSubmodule` bridge**: `quadraticFun H b c`, smoothness,
   constant Hessian `TauCeti.PDE.hessianMatrix`, and exact equivalence with
   `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2`.
3. **Lagrangian linear interpolant and barycentric error**: `linearInterpolant T u`,
   `interpError T u`, and `interpError_eq_barycentric`.
4. **Theorem 2.1 (`error_estimate_H1`, `(2.3)`)**: exact $H^1(T)$ seminorm identity for quadratic
   functions.

## Main declarations

* `triEdge`, `sum_triEdge`, `norm_triEdge_eq_edgeLength`
* `quadraticFun`, `mem_polyFunSubmodule_two_iff_quadraticFun`,
  `hessianMatrix_quadraticFun_of_isSymm`, `eq_quadraticFun_taylor_of_mem_polyFunSubmodule_two`
* `linearInterpolant`, `interpError`, `interpError_eq_barycentric`, `gradient_interpError_eq`
* `inner_affineGrad_barycentricCoord`, `error_estimate_H1_integral`, `error_estimate_H1`

## Source correspondence

* `Metric_tensors_for_the_interpolation_error_and_its_gradient_in_Lp_norm.tex`, lines 214–227:
  - Theorem 2.1 (Equation `(2.3)`): `error_estimate_H1_integral`, `error_estimate_H1`.
* Figure 1 (`Affine_map.eps`, lines 440–455): cyclic edge orientation `triEdge`.

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1201_1632

open Finset MeasureTheory Set WithLp
open scoped ENNReal InnerProductSpace Matrix

/-! ### 1. Cyclic Edge Vectors -/

section EdgeVectors

/-- Cyclic edge vector `edgeEnd T i - edgeStart T i` opposite vertex `i` of a planar triangle `T`
(oriented cyclically `a₂ → a₃ → a₁ → a₂`). -/
def triEdge (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  FiniteElement.edgeEnd T i - FiniteElement.edgeStart T i

/-- Definitional unfolding of `triEdge`. -/
theorem triEdge_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    triEdge T i = FiniteElement.edgeEnd T i - FiniteElement.edgeStart T i := by
  rw [triEdge]

@[simp]
theorem triEdge_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triEdge T 0 = T.points 2 - T.points 1 := by
  rw [triEdge_def, FiniteElement.edgeEnd_zero, FiniteElement.edgeStart_zero]

@[simp]
theorem triEdge_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triEdge T 1 = T.points 0 - T.points 2 := by
  rw [triEdge_def, FiniteElement.edgeEnd_one, FiniteElement.edgeStart_one]

@[simp]
theorem triEdge_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triEdge T 2 = T.points 1 - T.points 0 := by
  rw [triEdge_def, FiniteElement.edgeEnd_two, FiniteElement.edgeStart_two]

/-- The Euclidean norm of `triEdge T i` equals `FiniteElement.edgeLength T i`. -/
@[simp]
theorem norm_triEdge_eq_edgeLength (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : ‖triEdge T i‖ = FiniteElement.edgeLength T i := by
  rw [triEdge_def, FiniteElement.edgeLength_def]

/-- The three cyclic edge vectors of a planar triangle sum to zero. -/
@[simp]
theorem sum_triEdge (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ i : Fin 3, triEdge T i = 0 := by
  simpa [triEdge_def] using FiniteElement.sum_edgeEnd_sub_edgeStart T

end EdgeVectors

/-! ### 2. Quadratic Functions and `Module.polyFunSubmodule` Bridge -/

section QuadraticFunctions

/-- Canonical quadratic function `(1 / 2) * (x ⬝ᵥ H x) + ⟪b, x⟫ + c` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def quadraticFun {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) + ⟪b, x⟫_ℝ + c

/-- Unapplied definitional unfolding of `quadraticFun`. -/
theorem quadraticFun_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    quadraticFun H b c = fun x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) + ⟪b, x⟫_ℝ + c := by
  ext x; rw [quadraticFun]

/-- Pointwise evaluation formula for `quadraticFun`. -/
@[simp]
theorem quadraticFun_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadraticFun H b c x = (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) + ⟪b, x⟫_ℝ + c := by
  rw [quadraticFun_def]

private lemma dot_mulVec_symm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (y z : EuclideanSpace ℝ (Fin d)) :
    y.ofLp ⬝ᵥ (H *ᵥ z.ofLp) = z.ofLp ⬝ᵥ (H *ᵥ y.ofLp) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hH.eq
  simp only [Matrix.transpose_apply] at hij
  rw [hij]; ring

/-- Every `quadraticFun H b c` is smooth of arbitrary order `n`. -/
theorem contDiff_quadraticFun {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (quadraticFun H b c) := by
  let p : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hfun : quadraticFun H b c = fun x ↦
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, H i j * (p i x * p j x) +
        (innerSL ℝ b) x + c := by
    ext x
    rw [quadraticFun_apply, innerSL_apply_apply]
    have hq : x.ofLp ⬝ᵥ (H *ᵥ x.ofLp) =
        ∑ i : Fin d, ∑ j : Fin d, H i j * (p i x * p j x) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change x.ofLp i * (H i j * x.ofLp j) = H i j * (x i * x j); ring
    rw [hq]
  rw [hfun]
  have hsum : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, ∑ j : Fin d, H i j * (p i x * p j x)) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (contDiff_const (c := H i j)).mul ((p i).contDiff.mul (p j).contDiff)
  exact (((contDiff_const (c := (1 / 2 : ℝ))).mul hsum).add
    (innerSL ℝ b).contDiff).add contDiff_const

private lemma hasFDerivAt_quadraticFun_of_isSymm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (quadraticFun H b c)
      (innerSL ℝ (WithLp.toLp 2 (H *ᵥ x.ofLp) + b)) x := by
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin H).toContinuousLinearMap
  have hA_eq : ∀ y : EuclideanSpace ℝ (Fin d), A y = WithLp.toLp 2 (H *ᵥ y.ofLp) := fun y ↦ by
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hdot : ∀ y z : EuclideanSpace ℝ (Fin d), ⟪y, A z⟫_ℝ = y.ofLp ⬝ᵥ (H *ᵥ z.ofLp) :=
    fun y z ↦ by
      rw [hA_eq z, PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
  have hfun : quadraticFun H b c = fun y ↦ (1 / 2 : ℝ) * ⟪y, A y⟫_ℝ + ⟪b, y⟫_ℝ + c := by
    ext y; rw [quadraticFun_apply, hdot y y]
  rw [hfun]
  have htot := ((((hasFDerivAt_id x).inner ℝ A.hasFDerivAt).const_mul (1 / 2 : ℝ)).add
    (innerSL ℝ b).hasFDerivAt).add_const c
  refine htot.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    innerSL_apply_apply, smul_eq_mul, id_eq]
  have hsym : ⟪x, A v⟫_ℝ = ⟪v, A x⟫_ℝ := by
    rw [hdot x v, hdot v x, dot_mulVec_symm hH x v]
  rw [hsym, real_inner_comm (A x) v, hA_eq x, inner_add_left]
  ring

/-- Gradient of `quadraticFun H b c` when `H` is symmetric:
`∇(quadraticFun H b c)(x) = H x + b`. -/
theorem gradient_quadraticFun_of_isSymm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (quadraticFun H b c) x = WithLp.toLp 2 (H *ᵥ x.ofLp) + b :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_quadraticFun_of_isSymm hH b c x)).gradient

/-- Constant Hessian of `quadraticFun H b c` when `H` is symmetric:
`TauCeti.PDE.hessianMatrix (quadraticFun H b c) x = H`. -/
theorem hessianMatrix_quadraticFun_of_isSymm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.hessianMatrix (quadraticFun H b c) x = H := by
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin H).toContinuousLinearMap
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (innerSL ℝ).comp A
  have hA_eq : ∀ y : EuclideanSpace ℝ (Fin d), A y = WithLp.toLp 2 (H *ᵥ y.ofLp) := fun y ↦ by
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hfderiv : fderiv ℝ (quadraticFun H b c) = fun y ↦ L y + innerSL ℝ b := by
    ext y v
    rw [(hasFDerivAt_quadraticFun_of_isSymm hH b c y).fderiv]
    simp [L, hA_eq y]
  have h2 : HasFDerivAt (fderiv ℝ (quadraticFun H b c)) L x := by
    rw [hfderiv]; exact L.hasFDerivAt.add_const (innerSL ℝ b)
  ext i j
  rw [TauCeti.PDE.hessianMatrix_apply, h2.fderiv]
  simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    hA_eq (EuclideanSpace.single i 1), PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp only [PiLp.single_apply, ↓reduceIte, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp only [↓reduceIte, mul_one, one_mul]
  have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j i) hH.eq
  simp only [Matrix.transpose_apply] at hij
  exact hij.symm

private lemma finsupp_degree_le_two_cases {d : ℕ} {s : Fin d →₀ ℕ}
    (hs : s.sum (fun _ e ↦ e) ≤ 2) :
    s = 0 ∨ (∃ i : Fin d, s = Finsupp.single i 1) ∨
      (∃ i j : Fin d, s = Finsupp.single i 1 + Finsupp.single j 1) := by
  induction s using Finsupp.induction with
  | zero => exact Or.inl rfl
  | @single_add i n s' hi hn ih =>
    have hsum : (Finsupp.single i n + s').sum (fun _ e ↦ e) = n + s'.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    have hle : s'.sum (fun _ e ↦ e) ≤ 2 := by omega
    rcases ih hle with rfl | ⟨j, rfl⟩ | ⟨j, k, rfl⟩
    · have hle2 : n ≤ 2 := by simpa [Finsupp.sum_single_index] using hsum.symm.trans_le hs
      have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inr (Or.inl ⟨i, by simp⟩)
      · exact Or.inr (Or.inr ⟨i, i, by rw [← Finsupp.single_add, add_zero]⟩)
    · have hn1 : n = 1 := by simp [Finsupp.sum_single_index] at hsum; omega
      subst hn1; exact Or.inr (Or.inr ⟨i, j, rfl⟩)
    · exfalso
      have h2 : (Finsupp.single j 1 + Finsupp.single k 1).sum (fun _ e ↦ e) = 2 := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
      omega

private lemma quadraticFun_add {d : ℕ} (H₁ H₂ : Matrix (Fin d) (Fin d) ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin d)) (c₁ c₂ : ℝ) :
    quadraticFun H₁ b₁ c₁ + quadraticFun H₂ b₂ c₂ =
      quadraticFun (H₁ + H₂) (b₁ + b₂) (c₁ + c₂) := by
  ext x
  simp only [Pi.add_apply, quadraticFun_apply, Matrix.add_mulVec, dotProduct_add, inner_add_left]
  ring

private lemma eval_monomial_quadraticFun {d : ℕ} {s : Fin d →₀ ℕ} (a : ℝ)
    (hs : s.sum (fun _ e ↦ e) ≤ 2) :
    ∃ (H : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      H.IsSymm ∧ (fun x : EuclideanSpace ℝ (Fin d) ↦
        MvPolynomial.eval x.ofLp (MvPolynomial.monomial s a)) = quadraticFun H b c := by
  rcases finsupp_degree_le_two_cases hs with rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
  · refine ⟨0, 0, a, Matrix.isSymm_zero, ?_⟩; ext x; simp
  · refine ⟨0, a • EuclideanSpace.single i 1, 0, Matrix.isSymm_zero, ?_⟩
    ext x
    rw [MvPolynomial.eval_monomial,
      Finsupp.prod_single_index (h := fun n e ↦ x.ofLp n ^ e) (pow_zero _), pow_one,
      quadraticFun_apply, Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_add, add_zero,
      inner_smul_left, conj_trivial, PiLp.inner_apply]
    simp [RCLike.inner_apply]
  · refine ⟨a • (Matrix.single i j 1 + Matrix.single j i 1), 0, 0, ?_, ?_⟩
    · exact (Matrix.IsSymm.smul (by ext p q; simp [Matrix.single_apply, and_comm, add_comm]) a)
    · ext x
      rw [MvPolynomial.eval_monomial,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun n e ↦ x.ofLp n ^ e) (pow_zero _),
        Finsupp.prod_single_index (h := fun n e ↦ x.ofLp n ^ e) (pow_zero _)]
      simp only [pow_one, quadraticFun_apply, inner_zero_left, add_zero, Matrix.smul_mulVec,
        Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
      have hdot : ∀ p q : Fin d,
          x.ofLp ⬝ᵥ (Matrix.single p q (1 : ℝ) *ᵥ x.ofLp) = x.ofLp p * x.ofLp q := fun p q ↦ by
        simp only [dotProduct, Matrix.mulVec, Matrix.single_apply]
        rw [Finset.sum_eq_single p (fun r _ hr ↦ by simp [hr.symm]) (by simp)]
        rw [Finset.sum_eq_single q (fun s _ hs ↦ by simp [hs.symm]) (by simp)]
        simp
      rw [hdot i j, hdot j i]; ring

/-- A function `u : EuclideanSpace ℝ (Fin d) → ℝ` belongs to
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2` if and only if it is of the form
`quadraticFun H b c` for some symmetric matrix `H`, vector `b`, and scalar `c`. -/
theorem mem_polyFunSubmodule_two_iff_quadraticFun {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2 ↔
      ∃ (H : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        H.IsSymm ∧ u = quadraticFun H b c := by
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  constructor
  · rintro ⟨p, hp, hpu⟩
    have hpdeg : p.totalDegree ≤ 2 := (MvPolynomial.mem_restrictTotalDegree _ 2 p).mp hp
    have hu_eq : u = ∑ s ∈ p.support, fun x : EuclideanSpace ℝ (Fin d) ↦
        MvPolynomial.eval x.ofLp (MvPolynomial.monomial s (p.coeff s)) := by
      ext x; rw [hpu x, Finset.sum_apply]; conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
    have hsum : ∀ S : Finset (Fin d →₀ ℕ), (∀ s ∈ S, s.sum (fun _ e ↦ e) ≤ 2) →
        ∃ (H : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ),
          H.IsSymm ∧ (∑ s ∈ S, fun x : EuclideanSpace ℝ (Fin d) ↦
            MvPolynomial.eval x.ofLp (MvPolynomial.monomial s (p.coeff s))) =
              quadraticFun H b c := by
      classical
      intro S; induction S using Finset.induction_on with
      | empty => intro _; exact ⟨0, 0, 0, Matrix.isSymm_zero, by ext x; simp⟩
      | @insert a S ha ih =>
        intro hS
        obtain ⟨H₁, b₁, c₁, hH₁, heq₁⟩ :=
          eval_monomial_quadraticFun (p.coeff a) (hS a (Finset.mem_insert_self a S))
        obtain ⟨H₂, b₂, c₂, hH₂, heq₂⟩ := ih fun s hs ↦ hS s (Finset.mem_insert_of_mem hs)
        exact ⟨H₁ + H₂, b₁ + b₂, c₁ + c₂, hH₁.add hH₂, by
          rw [Finset.sum_insert ha, heq₁, heq₂, quadraticFun_add]⟩
    obtain ⟨H, b, c, hH, heq⟩ := hsum p.support fun s hs ↦
      (Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e) hs).trans hpdeg
    exact ⟨H, b, c, hH, hu_eq.trans heq⟩
  · rintro ⟨H, b, c, _, rfl⟩
    let p : MvPolynomial (Fin d) ℝ :=
      MvPolynomial.C c + ∑ i : Fin d, MvPolynomial.C (b.ofLp i) * MvPolynomial.X i +
        ∑ i : Fin d, ∑ j : Fin d,
          MvPolynomial.C ((1 / 2 : ℝ) * H i j) * (MvPolynomial.X i * MvPolynomial.X j)
    refine ⟨p, (MvPolynomial.mem_restrictTotalDegree _ 2 p).mpr ?_, fun x ↦ ?_⟩
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans
          (max_le (by rw [MvPolynomial.totalDegree_C]; omega)
            (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
              (MvPolynomial.totalDegree_mul _ _).trans
                (by rw [MvPolynomial.totalDegree_C, zero_add]
                    exact (MvPolynomial.totalDegree_X i).trans_le (by decide)))))
        (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
          MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, zero_add]
                exact (MvPolynomial.totalDegree_mul _ _).trans
                  (by linarith [MvPolynomial.totalDegree_X (R := ℝ) i,
                    MvPolynomial.totalDegree_X (R := ℝ) j]))))
    · simp only [p, quadraticFun_apply, map_add, map_sum, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X]
      have hquad : (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) =
          ∑ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) * H i j * (x.ofLp i * x.ofLp j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hlin : ⟪b, x⟫_ℝ = ∑ i : Fin d, b.ofLp i * x.ofLp i := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
      rw [hquad, hlin]; ring

/-- Every `u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2` is smooth of arbitrary
order. -/
theorem contDiff_of_mem_polyFunSubmodule_two {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) (n : WithTop ℕ∞) :
    ContDiff ℝ n u := by
  obtain ⟨H, b, c, _, rfl⟩ := mem_polyFunSubmodule_two_iff_quadraticFun.mp hu
  exact contDiff_quadraticFun H b c n

/-- A quadratic function `u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2` has
constant Hessian matrix everywhere. -/
theorem hessianMatrix_const_of_mem_polyFunSubmodule_two {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.hessianMatrix u x = TauCeti.PDE.hessianMatrix u 0 := by
  obtain ⟨H, b, c, hH, rfl⟩ := mem_polyFunSubmodule_two_iff_quadraticFun.mp hu
  rw [hessianMatrix_quadraticFun_of_isSymm hH, hessianMatrix_quadraticFun_of_isSymm hH]

/-- The constant Hessian matrix `TauCeti.PDE.hessianMatrix u 0` of
`u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2` is symmetric. -/
theorem hessianMatrix_zero_isSymm_of_mem_polyFunSubmodule_two {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) :
    (TauCeti.PDE.hessianMatrix u 0).IsSymm := by
  obtain ⟨H, b, c, hH, rfl⟩ := mem_polyFunSubmodule_two_iff_quadraticFun.mp hu
  rwa [hessianMatrix_quadraticFun_of_isSymm hH]

/-- Exact second-order Taylor representation of any quadratic function
`u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2`. -/
theorem eq_quadraticFun_taylor_of_mem_polyFunSubmodule_two {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) :
    u = quadraticFun (TauCeti.PDE.hessianMatrix u 0) (gradient u 0) (u 0) := by
  obtain ⟨H, b, c, hH, rfl⟩ := mem_polyFunSubmodule_two_iff_quadraticFun.mp hu
  rw [hessianMatrix_quadraticFun_of_isSymm hH, gradient_quadraticFun_of_isSymm hH]
  have hz : (WithLp.toLp 2 (H *ᵥ (0 : EuclideanSpace ℝ (Fin d)).ofLp) + b) = b := by
    ext i; simp
  rw [hz, show quadraticFun H b c 0 = c by simp]

end QuadraticFunctions

/-! ### 3. Lagrangian Linear Interpolant and Barycentric Error Representation -/

section LinearInterpolant

private lemma affineMap_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

/-- Lagrangian linear finite element interpolant
`u_I(x) = ∑ i, u (T.points i) * barycentricCoord T i x` on a `d`-simplex `T`. -/
noncomputable def linearInterpolant {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  ∑ i : Fin (d + 1), u (T.points i) • FiniteElement.barycentricCoord T i

/-- Unapplied definitional unfolding of `linearInterpolant`. -/
theorem linearInterpolant_def {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    linearInterpolant T u =
      ∑ i : Fin (d + 1), u (T.points i) • FiniteElement.barycentricCoord T i := by
  rw [linearInterpolant]

/-- Pointwise evaluation formula for `linearInterpolant`. -/
@[simp]
theorem linearInterpolant_apply {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linearInterpolant T u x =
      ∑ i : Fin (d + 1), u (T.points i) * FiniteElement.barycentricCoord T i x := by
  rw [linearInterpolant_def, affineMap_sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- The Lagrangian linear interpolant reproduces `u` at every vertex of `T`. -/
theorem linearInterpolant_apply_vertex {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin (d + 1)) :
    linearInterpolant T u (T.points j) = u (T.points j) := by
  simp [linearInterpolant_apply, FiniteElement.barycentricCoord_apply_vertex]

/-- The Lagrangian linear interpolant reproduces every affine function `p`. -/
theorem linearInterpolant_of_affine {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    linearInterpolant T p = p := by
  ext x
  have hx := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw := (FiniteElement.simplexAffineBasis T).sum_coord_apply_eq_one x
  have hp := Finset.univ.map_affineCombination (FiniteElement.simplexAffineBasis T)
    (fun i ↦ (FiniteElement.simplexAffineBasis T).coord i x) hw p
  rw [hx] at hp
  rw [linearInterpolant_apply, hp, Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [Function.comp_apply, FiniteElement.simplexAffineBasis_apply,
    ← FiniteElement.barycentricCoord_def, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Every affine function `p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ` is smooth of arbitrary order. -/
theorem contDiff_affineMap {d : ℕ} (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n p := by
  have hp : (p : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun x ↦ p.linear.toContinuousLinearMap x + p 0 := by
    ext x
    have hv := p.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at hv
    simp [hv, add_comm]
  rw [hp]
  exact p.linear.toContinuousLinearMap.contDiff.add contDiff_const

/-- `linearInterpolant T u` is smooth of arbitrary order `n`. -/
theorem contDiff_linearInterpolant {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x ↦ linearInterpolant T u x) :=
  contDiff_affineMap (linearInterpolant T u) n

/-- Linear interpolation error `e = u - u_I` on a `d`-simplex `T`. -/
noncomputable def interpError {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u x - linearInterpolant T u x

/-- Unapplied definitional unfolding of `interpError`. -/
theorem interpError_def {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    interpError T u = fun x ↦ u x - linearInterpolant T u x := by
  ext x; rw [interpError]

/-- Pointwise evaluation formula for `interpError`. -/
@[simp]
theorem interpError_apply {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    interpError T u x = u x - linearInterpolant T u x := by
  rw [interpError_def]

/-- The linear interpolation error vanishes at every vertex of `T`. -/
theorem interpError_apply_vertex {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin (d + 1)) :
    interpError T u (T.points j) = 0 := by
  simp [interpError_apply]

/-- Every affine function `p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ` belongs to
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2`. -/
theorem affineMap_mem_polyFunSubmodule_two {d : ℕ} (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    (p : EuclideanSpace ℝ (Fin d) → ℝ) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2 := by
  rw [mem_polyFunSubmodule_two_iff_quadraticFun]
  refine ⟨0, FiniteElement.affineGrad p, p 0, Matrix.isSymm_zero, ?_⟩
  ext x
  have hv := p.map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at hv
  rw [quadraticFun_apply, Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_add,
    FiniteElement.inner_affineGrad, hv, add_comm]

/-- If `u` is quadratic (`u ∈ polyFunSubmodule ... 2`), then so is `interpError T u`. -/
theorem interpError_mem_polyFunSubmodule_two {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) :
    interpError T u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2 := by
  rw [interpError_def]
  exact Submodule.sub_mem _ hu (affineMap_mem_polyFunSubmodule_two (linearInterpolant T u))

/-- Smoothness of `interpError T u` whenever `u` is `C^n`. -/
theorem contDiff_interpError {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {n : WithTop ℕ∞} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (interpError T u) := by
  rw [interpError_def]
  exact hu.sub (contDiff_linearInterpolant T u n)

/-- **Exact barycentric error representation** on a planar triangle `T`: for any quadratic
function `u`, setting `H := TauCeti.PDE.hessianMatrix u 0` and
`d i := (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp)`, we have
`interpError T u x = -(1 / 2) * (d 0 * λ₁ λ₂ + d 1 * λ₂ λ₀ + d 2 * λ₀ λ₁)`. -/
theorem interpError_eq_barycentric (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let H := TauCeti.PDE.hessianMatrix u 0
    let d : Fin 3 → ℝ := fun i ↦ (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp)
    let lam := fun i ↦ FiniteElement.barycentricCoord T i x
    interpError T u x =
      -(1 / 2 : ℝ) * (d 0 * (lam 1 * lam 2) + d 1 * (lam 2 * lam 0) + d 2 * (lam 0 * lam 1)) := by
  intro H d lam
  have hH : H.IsSymm := hessianMatrix_zero_isSymm_of_mem_polyFunSubmodule_two hu
  have hu_taylor := eq_quadraticFun_taylor_of_mem_polyFunSubmodule_two hu
  set b := gradient u 0; set c := u 0
  have hx : x = ∑ i : Fin 3, lam i • T.points i := by
    have h1 := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
    have hw := (FiniteElement.simplexAffineBasis T).sum_coord_apply_eq_one x
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at h1
    simpa [lam, FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_apply]
      using h1.symm
  have hsum_lam : lam 0 + lam 1 + lam 2 = 1 := by
    have h := FiniteElement.sum_barycentricCoord T x; rwa [Fin.sum_univ_three] at h
  let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y z ↦ y.ofLp ⬝ᵥ (H *ᵥ z.ofLp)
  have hB_sub : ∀ y z, B (y - z) (y - z) = B y y - 2 * B y z + B z z := fun y z ↦ by
    simp only [B, WithLp.ofLp_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
    have hzy : z.ofLp ⬝ᵥ (H *ᵥ y.ofLp) = y.ofLp ⬝ᵥ (H *ᵥ z.ofLp) := dot_mulVec_symm hH z y
    linarith
  have hd0 : d 0 = B (T.points 2) (T.points 2) - 2 * B (T.points 2) (T.points 1) +
      B (T.points 1) (T.points 1) := by
    change B (triEdge T 0) (triEdge T 0) = _; rw [triEdge_zero, hB_sub]
  have hd1 : d 1 = B (T.points 0) (T.points 0) - 2 * B (T.points 0) (T.points 2) +
      B (T.points 2) (T.points 2) := by
    change B (triEdge T 1) (triEdge T 1) = _; rw [triEdge_one, hB_sub]
  have hd2 : d 2 = B (T.points 1) (T.points 1) - 2 * B (T.points 1) (T.points 0) +
      B (T.points 0) (T.points 0) := by
    change B (triEdge T 2) (triEdge T 2) = _; rw [triEdge_two, hB_sub]
  have hBx : B x x = lam 0 ^ 2 * B (T.points 0) (T.points 0) +
      lam 1 ^ 2 * B (T.points 1) (T.points 1) + lam 2 ^ 2 * B (T.points 2) (T.points 2) +
      2 * lam 0 * lam 1 * B (T.points 1) (T.points 0) +
      2 * lam 1 * lam 2 * B (T.points 2) (T.points 1) +
      2 * lam 2 * lam 0 * B (T.points 0) (T.points 2) := by
    have hBl : ∀ y₁ y₂ z, B (y₁ + y₂) z = B y₁ z + B y₂ z := fun _ _ _ ↦ by
      simp [B, Matrix.mulVec]; ring
    have hBr : ∀ y z₁ z₂, B y (z₁ + z₂) = B y z₁ + B y z₂ := fun _ _ _ ↦ by
      simp [B, Matrix.mulVec]; ring
    have hSl : ∀ r y z, B (r • y) z = r * B y z := fun _ _ _ ↦ by
      simp [B, Matrix.mulVec]; ring
    have hSr : ∀ r y z, B y (r • z) = r * B y z := fun _ _ _ ↦ by
      simp [B, Matrix.mulVec]; ring
    conv_lhs => rw [hx, Fin.sum_univ_three]
    simp only [hBl, hBr, hSl, hSr]
    dsimp only [B]
    rw [dot_mulVec_symm hH (T.points 0) (T.points 1),
      dot_mulVec_symm hH (T.points 1) (T.points 2),
      dot_mulVec_symm hH (T.points 2) (T.points 0)]
    ring
  have hlin_b : ⟪b, T.points 0⟫_ℝ * lam 0 + ⟪b, T.points 1⟫_ℝ * lam 1 +
      ⟪b, T.points 2⟫_ℝ * lam 2 = ⟪b, x⟫_ℝ := by
    have hsum : ∑ i : Fin 3, ⟪b, T.points i⟫_ℝ * lam i = ⟪b, x⟫_ℝ := by
      conv_rhs => rw [hx, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, mul_comm]
    rwa [Fin.sum_univ_three] at hsum
  rw [interpError_apply, linearInterpolant_apply, hu_taylor, Fin.sum_univ_three]
  simp only [quadraticFun_apply]
  change (1 / 2 : ℝ) * B x x + ⟪b, x⟫_ℝ + c -
    (((1 / 2 : ℝ) * B (T.points 0) (T.points 0) + ⟪b, T.points 0⟫_ℝ + c) * lam 0 +
     ((1 / 2 : ℝ) * B (T.points 1) (T.points 1) + ⟪b, T.points 1⟫_ℝ + c) * lam 1 +
     ((1 / 2 : ℝ) * B (T.points 2) (T.points 2) + ⟪b, T.points 2⟫_ℝ + c) * lam 2) = _
  rw [hBx, hd0, hd1, hd2, ← hlin_b, show lam 0 = 1 - lam 1 - lam 2 by linarith]
  ring

/-- Indexed cyclic `(i + 1, i + 2)` form of `interpError_eq_barycentric`. -/
theorem interpError_eq_sum_barycentric (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let H := TauCeti.PDE.hessianMatrix u 0
    let d : Fin 3 → ℝ := fun i ↦ (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp)
    interpError T u x =
      -(1 / 2 : ℝ) * ∑ i : Fin 3,
        d i * (FiniteElement.barycentricCoord T (i + 1) x *
          FiniteElement.barycentricCoord T (i + 2) x) := by
  intro H d
  rw [interpError_eq_barycentric T hu x, Fin.sum_univ_three]; rfl

end LinearInterpolant

/-! ### 4. Theorem 2.1: Exact $H^1$ Error Estimate `(2.3)` -/

section ErrorEstimateH1

private lemma hasGradientAt_affineMap {d : ℕ} (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ p y) (FiniteElement.affineGrad p) x := by
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  have hp : (fun y ↦ p y) = fun y ↦ (innerSL ℝ (FiniteElement.affineGrad p)) y + p 0 := by
    ext y
    have hv := p.map_vadd 0 y; simp only [vadd_eq_add, add_zero] at hv
    rw [innerSL_apply_apply, FiniteElement.inner_affineGrad, hv, add_comm]
  rw [hp]
  exact (innerSL ℝ (FiniteElement.affineGrad p)).hasFDerivAt.add_const (p 0)

/-- The gradient of each barycentric coordinate `barycentricCoord T i` equals
`FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)`. -/
theorem gradient_barycentricCoord {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ FiniteElement.barycentricCoord T i y) x =
      FiniteElement.affineGrad (FiniteElement.barycentricCoord T i) :=
  (hasGradientAt_affineMap (FiniteElement.barycentricCoord T i) x).gradient

/-- The barycentric gradients sum to zero on any simplex `T`. -/
@[simp]
theorem sum_affineGrad_barycentricCoord {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∑ i : Fin (d + 1), FiniteElement.affineGrad (FiniteElement.barycentricCoord T i) = 0 := by
  rw [← FiniteElement.affineGrad_sum]
  have h1 : (∑ i : Fin (d + 1), FiniteElement.barycentricCoord T i) =
      AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (1 : ℝ) := by
    ext x; rw [affineMap_sum_apply, AffineMap.const_apply]
    exact FiniteElement.sum_barycentricCoord T x
  rw [h1, FiniteElement.affineGrad_const]

/-- Exact inner-product duality between barycentric gradients and cyclic edge vectors:
`4 * (triArea T)^2 * ⟪affineGrad (λ_i), affineGrad (λ_j)⟫ = ⟪triEdge T i, triEdge T j⟫`. -/
theorem inner_affineGrad_barycentricCoord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 3) :
    4 * FiniteElement.triArea T ^ 2 *
        ⟪FiniteElement.affineGrad (FiniteElement.barycentricCoord T i),
          FiniteElement.affineGrad (FiniteElement.barycentricCoord T j)⟫_ℝ =
      ⟪triEdge T i, triEdge T j⟫_ℝ := by
  have hi := FiniteElement.two_mul_triSignedArea_smul_affineGrad_barycentricCoord T i
  have hj := FiniteElement.two_mul_triSignedArea_smul_affineGrad_barycentricCoord T j
  have hinner : ⟪(2 * FiniteElement.triSignedArea T) •
      FiniteElement.affineGrad (FiniteElement.barycentricCoord T i),
      (2 * FiniteElement.triSignedArea T) •
      FiniteElement.affineGrad (FiniteElement.barycentricCoord T j)⟫_ℝ =
      ⟪EuclideanSpace.rotQuarterFinTwoₗᵢ (triEdge T i),
        EuclideanSpace.rotQuarterFinTwoₗᵢ (triEdge T j)⟫_ℝ := by
    rw [hi, hj, triEdge_def, triEdge_def]
  rw [inner_smul_left, inner_smul_right, conj_trivial,
    EuclideanSpace.rotQuarterFinTwoₗᵢ.inner_map_map] at hinner
  rw [← hinner, FiniteElement.triArea_eq_abs_triSignedArea, sq_abs]; ring

/-- Explicit gradient of `interpError T u` for any quadratic function `u` on `T`. -/
theorem gradient_interpError_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let H := TauCeti.PDE.hessianMatrix u 0
    let d : Fin 3 → ℝ := fun i ↦ (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp)
    let lam := fun i ↦ FiniteElement.barycentricCoord T i x
    let g := fun i ↦ FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)
    gradient (interpError T u) x =
      -(1 / 2 : ℝ) •
        (lam 0 • (d 1 • g 2 + d 2 • g 1) +
         lam 1 • (d 2 • g 0 + d 0 • g 2) +
         lam 2 • (d 0 • g 1 + d 1 • g 0)) := by
  intro H d lam g
  have hfun : interpError T u = fun y ↦ -(1 / 2 : ℝ) *
      (d 0 * (FiniteElement.barycentricCoord T 1 y * FiniteElement.barycentricCoord T 2 y) +
       d 1 * (FiniteElement.barycentricCoord T 2 y * FiniteElement.barycentricCoord T 0 y) +
       d 2 * (FiniteElement.barycentricCoord T 0 y * FiniteElement.barycentricCoord T 1 y)) := by
    ext y; exact interpError_eq_barycentric T hu y
  have hf : ∀ i : Fin 3, HasFDerivAt (fun y ↦ FiniteElement.barycentricCoord T i y)
      (innerSL ℝ (g i)) x := fun i ↦
    hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_affineMap (FiniteElement.barycentricCoord T i) x)
  have hprod : ∀ i j : Fin 3, HasFDerivAt
      (fun y ↦ FiniteElement.barycentricCoord T i y * FiniteElement.barycentricCoord T j y)
      (innerSL ℝ (lam i • g j + lam j • g i)) x := fun i j ↦ by
    convert (hf i).mul (hf j) using 1
    ext v; simp [innerSL_apply_apply, lam, mul_comm]
  have hlin : HasFDerivAt (interpError T u) (innerSL ℝ (-(1 / 2 : ℝ) •
      (lam 0 • (d 1 • g 2 + d 2 • g 1) + lam 1 • (d 2 • g 0 + d 0 • g 2) +
       lam 2 • (d 0 • g 1 + d 1 • g 0)))) x := by
    rw [hfun]
    convert ((((hprod 1 2).const_mul (d 0)).add ((hprod 2 0).const_mul (d 1))).add
      ((hprod 0 1).const_mul (d 2))).const_mul (-(1 / 2 : ℝ)) using 1
    ext v
    simp only [smul_apply, add_apply, innerSL_apply_apply, inner_smul_left, inner_add_left,
      conj_trivial, smul_eq_mul]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hlin).gradient

private lemma eLpNorm_two_toReal_sq_eq_integral
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    (MeasureTheory.eLpNorm f 2 (MeasureTheory.volume.restrict T.closedSimplex)).toReal ^ 2 =
      ∫ x in T.closedSimplex, f x ^ 2 := by
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict T.closedSimplex) :=
    ⟨by simpa using T.isCompact_closedSimplex.measure_lt_top⟩
  obtain ⟨C, hC⟩ := T.isCompact_closedSimplex.exists_bound_of_continuousOn hf.continuousOn
  have hmem : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict T.closedSimplex) := by
    refine MeasureTheory.MemLp.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [MeasureTheory.ae_restrict_mem T.measurableSet_closedSimplex] with x hx
    exact hC x hx
  have he : MeasureTheory.eLpNorm f 2 (MeasureTheory.volume.restrict T.closedSimplex) =
      ENNReal.ofReal ((∫ a in T.closedSimplex, ‖f a‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
    simpa using hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.coe_ne_top
  rw [he]
  have hint : 0 ≤ ∫ a in T.closedSimplex, ‖f a‖ ^ (2 : ℝ) :=
    MeasureTheory.integral_nonneg fun a ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hint _), ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hint, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  refine MeasureTheory.setIntegral_congr_fun T.measurableSet_closedSimplex fun a _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma integrableOn_barycentric_mul (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 3) :
    MeasureTheory.IntegrableOn
      (fun x ↦ FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T j x)
      T.closedSimplex :=
  ((contDiff_affineMap (FiniteElement.barycentricCoord T i) 0).continuous.mul
    (contDiff_affineMap (FiniteElement.barycentricCoord T j)
      0).continuous).continuousOn.integrableOn_compact T.isCompact_closedSimplex

private lemma integral_barycentric_mul_self (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    ∫ x in T.closedSimplex,
        FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T i x =
      FiniteElement.triArea T / 6 := by
  simp_rw [← sq]
  fin_cases i
  · change ∫ x in T.closedSimplex, FiniteElement.barycentricCoord T 0 x ^ 2 = _
    have h := FiniteElement.integral_barycentricCoord_pow_mul T 2 0 0
    simp only [pow_zero, mul_one] at h; rw [h]; norm_num; ring
  · change ∫ x in T.closedSimplex, FiniteElement.barycentricCoord T 1 x ^ 2 = _
    have h := FiniteElement.integral_barycentricCoord_pow_mul T 0 2 0
    simp only [pow_zero, one_mul, mul_one] at h; rw [h]; norm_num; ring
  · change ∫ x in T.closedSimplex, FiniteElement.barycentricCoord T 2 x ^ 2 = _
    have h := FiniteElement.integral_barycentricCoord_pow_mul T 0 0 2
    simp only [pow_zero, one_mul] at h; rw [h]; norm_num; ring

private lemma integral_barycentric_mul_ne (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j : Fin 3} (hij : i ≠ j) :
    ∫ x in T.closedSimplex,
        FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T j x =
      FiniteElement.triArea T / 12 := by
  have hcomm : ∀ p q : Fin 3,
      (fun x ↦ FiniteElement.barycentricCoord T p x * FiniteElement.barycentricCoord T q x) =
      fun x ↦ FiniteElement.barycentricCoord T q x * FiniteElement.barycentricCoord T p x :=
    fun p q ↦ funext fun x ↦ mul_comm _ _
  have h01 := FiniteElement.integral_barycentricCoord_pow_mul T 1 1 0
  have h02 := FiniteElement.integral_barycentricCoord_pow_mul T 1 0 1
  have h12 := FiniteElement.integral_barycentricCoord_pow_mul T 0 1 1
  simp only [pow_zero, pow_one, mul_one] at h01 h02
  simp only [pow_zero, pow_one, one_mul] at h12
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · change ∫ x in T.closedSimplex,
        FiniteElement.barycentricCoord T 0 x * FiniteElement.barycentricCoord T 1 x = _
    rw [h01]; norm_num; ring
  · change ∫ x in T.closedSimplex,
        FiniteElement.barycentricCoord T 0 x * FiniteElement.barycentricCoord T 2 x = _
    rw [h02]; norm_num; ring
  · change ∫ x in T.closedSimplex,
        FiniteElement.barycentricCoord T 1 x * FiniteElement.barycentricCoord T 0 x = _
    rw [hcomm 1 0, h01]; norm_num; ring
  · change ∫ x in T.closedSimplex,
        FiniteElement.barycentricCoord T 1 x * FiniteElement.barycentricCoord T 2 x = _
    rw [h12]; norm_num; ring
  · change ∫ x in T.closedSimplex,
        FiniteElement.barycentricCoord T 2 x * FiniteElement.barycentricCoord T 0 x = _
    rw [hcomm 2 0, h02]; norm_num; ring
  · change ∫ x in T.closedSimplex,
        FiniteElement.barycentricCoord T 2 x * FiniteElement.barycentricCoord T 1 x = _
    rw [hcomm 2 1, h12]; norm_num; ring

private lemma integral_fin_three (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ i, MeasureTheory.IntegrableOn (f i) T.closedSimplex) :
    ∫ x in T.closedSimplex, ∑ i : Fin 3, f i x =
      ∑ i : Fin 3, ∫ x in T.closedSimplex, f i x := by
  simp only [Fin.sum_univ_three]
  rw [MeasureTheory.integral_add (f := fun x ↦ f 0 x + f 1 x) ((hf 0).add (hf 1)) (hf 2),
    MeasureTheory.integral_add (hf 0) (hf 1)]

/-- **Theorem 2.1 (Integral form, `(2.3)`)**: exact elementwise $H^1$ seminorm identity for
the Lagrangian linear interpolation error of a quadratic function `u` on a planar triangle `T`. -/
theorem error_estimate_H1_integral (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    ∫ x in T.closedSimplex, ‖gradient (interpError T u) x‖ ^ 2 =
      (1 / (48 * FiniteElement.triArea T)) *
        ∑ i : Fin 3,
          ((triEdge T (i + 1)).ofLp ⬝ᵥ
            (TauCeti.PDE.hessianMatrix u 0 *ᵥ (triEdge T (i + 2)).ofLp)) ^ 2 *
            ‖triEdge T i‖ ^ 2 := by
  set H := TauCeti.PDE.hessianMatrix u 0
  have hH : H.IsSymm := hessianMatrix_zero_isSymm_of_mem_polyFunSubmodule_two hu
  let d : Fin 3 → ℝ := fun i ↦ (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp)
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)
  let w : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ d (i + 1) • g (i + 2) + d (i + 2) • g (i + 1)
  have hgrad : ∀ x, ‖gradient (interpError T u) x‖ ^ 2 =
      (1 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        ⟪w i, w j⟫_ℝ * (FiniteElement.barycentricCoord T i x *
          FiniteElement.barycentricCoord T j x) := fun x ↦ by
    have hsum_w : -(1 / 2 : ℝ) •
        (FiniteElement.barycentricCoord T 0 x • (d 1 • g 2 + d 2 • g 1) +
         FiniteElement.barycentricCoord T 1 x • (d 2 • g 0 + d 0 • g 2) +
         FiniteElement.barycentricCoord T 2 x • (d 0 • g 1 + d 1 • g 0)) =
        -(1 / 2 : ℝ) • ∑ i : Fin 3, FiniteElement.barycentricCoord T i x • w i := by
      simp [w, Fin.sum_univ_three]
    rw [gradient_interpError_eq T hu x, hsum_w, norm_smul, Real.norm_eq_abs, mul_pow,
      show |-(1 / 2 : ℝ)| ^ 2 = (1 / 4 : ℝ) by norm_num, ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
  simp_rw [hgrad]
  rw [MeasureTheory.integral_const_mul]
  have hint_inner : ∀ i j : Fin 3, MeasureTheory.IntegrableOn (fun x ↦ ⟪w i, w j⟫_ℝ *
      (FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T j x))
      T.closedSimplex := fun i j ↦ (integrableOn_barycentric_mul T i j).const_mul _
  have hint_outer : ∀ i : Fin 3, MeasureTheory.IntegrableOn
      (fun x ↦ ∑ j : Fin 3, ⟪w i, w j⟫_ℝ *
        (FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T j x))
      T.closedSimplex := fun i ↦ by
    simp_rw [Fin.sum_univ_three]
    exact ((hint_inner i 0).add (hint_inner i 1)).add (hint_inner i 2)
  rw [integral_fin_three T hint_outer]
  have hsum_int : ∀ i : Fin 3,
      ∫ x in T.closedSimplex, ∑ j : Fin 3, ⟪w i, w j⟫_ℝ *
        (FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T j x) =
      ∑ j : Fin 3, ⟪w i, w j⟫_ℝ * ∫ x in T.closedSimplex,
        FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T j x := fun i ↦ by
    rw [integral_fin_three T (hint_inner i)]
    exact Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
  simp_rw [hsum_int]
  let c : Fin 3 → ℝ := fun i ↦ (triEdge T (i + 1)).ofLp ⬝ᵥ (H *ᵥ (triEdge T (i + 2)).ofLp)
  have hedge_sum : triEdge T 0 + triEdge T 1 + triEdge T 2 = 0 := by
    have h := sum_triEdge T; rwa [Fin.sum_univ_three] at h
  have hd_eq : ∀ i : Fin 3, d i = -(c (i + 1) + c (i + 2)) := fun i ↦ by
    have htri : triEdge T i = -(triEdge T (i + 1) + triEdge T (i + 2)) := by
      fin_cases i
      · exact eq_neg_of_add_eq_zero_left
          (by change triEdge T 0 + (triEdge T 1 + triEdge T 2) = 0; rw [← hedge_sum]; abel)
      · exact eq_neg_of_add_eq_zero_left
          (by change triEdge T 1 + (triEdge T 2 + triEdge T 0) = 0; rw [← hedge_sum]; abel)
      · exact eq_neg_of_add_eq_zero_left
          (by change triEdge T 2 + (triEdge T 0 + triEdge T 1) = 0; rw [← hedge_sum]; abel)
    have hadd_l : (triEdge T (i + 1) + triEdge T (i + 2)).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp) =
        c (i + 2) + c (i + 1) := by
      simp only [WithLp.ofLp_add, add_dotProduct, c]
      have hA : (triEdge T (i + 1)).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp) = c (i + 2) := by
        rw [dot_mulVec_symm hH]; fin_cases i <;> rfl
      have hB : (triEdge T (i + 2)).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp) = c (i + 1) := by
        fin_cases i <;> rfl
      rw [hA, hB]
    have h1 : d i =
        -((triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T (i + 1) + triEdge T (i + 2)).ofLp)) := by
      change (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T i).ofLp) = _
      conv_lhs => rhs; rhs; rw [htri]
      rw [WithLp.ofLp_neg, Matrix.mulVec_neg, dotProduct_neg]
    have h2 : (triEdge T i).ofLp ⬝ᵥ (H *ᵥ (triEdge T (i + 1) + triEdge T (i + 2)).ofLp) =
        c (i + 2) + c (i + 1) := by
      rw [dot_mulVec_symm hH, hadd_l]
    rw [h1, h2]; ring
  have hg_sum : g 0 + g 1 + g 2 = 0 := by
    have h := sum_affineGrad_barycentricCoord T; rw [Fin.sum_univ_three] at h; exact h
  let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ c i • g i
  have hw : ∀ i : Fin 3, w i = a i - a (i + 1) - a (i + 2) := fun i ↦ by
    have hgi : g i = -(g (i + 1) + g (i + 2)) := by
      fin_cases i
      · exact eq_neg_of_add_eq_zero_left (by change g 0 + (g 1 + g 2) = 0; rw [← hg_sum]; abel)
      · exact eq_neg_of_add_eq_zero_left (by change g 1 + (g 2 + g 0) = 0; rw [← hg_sum]; abel)
      · exact eq_neg_of_add_eq_zero_left (by change g 2 + (g 0 + g 1) = 0; rw [← hg_sum]; abel)
    have h1 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    have h2 : i + 1 + 2 = i := by fin_cases i <;> decide
    have h3 : i + 2 + 1 = i := by fin_cases i <;> decide
    have h4 : i + 2 + 2 = i + 1 := by fin_cases i <;> decide
    simp only [w, a, hd_eq (i + 1), hd_eq (i + 2), h1, h2, h3, h4, hgi]; module
  have hsum_prod : ∑ i : Fin 3, ∑ j : Fin 3, ⟪w i, w j⟫_ℝ *
      ∫ x in T.closedSimplex,
        FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T j x =
      (FiniteElement.triArea T / 12) *
        (⟪w 0, w 0⟫_ℝ + ⟪w 1, w 1⟫_ℝ + ⟪w 2, w 2⟫_ℝ +
          ⟪w 0 + w 1 + w 2, w 0 + w 1 + w 2⟫_ℝ) := by
    simp only [Fin.sum_univ_three]
    rw [integral_barycentric_mul_self T 0, integral_barycentric_mul_self T 1,
      integral_barycentric_mul_self T 2,
      integral_barycentric_mul_ne T (by decide : (0 : Fin 3) ≠ 1),
      integral_barycentric_mul_ne T (by decide : (0 : Fin 3) ≠ 2),
      integral_barycentric_mul_ne T (by decide : (1 : Fin 3) ≠ 0),
      integral_barycentric_mul_ne T (by decide : (1 : Fin 3) ≠ 2),
      integral_barycentric_mul_ne T (by decide : (2 : Fin 3) ≠ 0),
      integral_barycentric_mul_ne T (by decide : (2 : Fin 3) ≠ 1)]
    simp only [inner_add_left, inner_add_right]
    rw [real_inner_comm (w 1) (w 0), real_inner_comm (w 2) (w 0), real_inner_comm (w 2) (w 1)]
    ring
  rw [hsum_prod]
  have hquad_cancel : ⟪w 0, w 0⟫_ℝ + ⟪w 1, w 1⟫_ℝ + ⟪w 2, w 2⟫_ℝ +
      ⟪w 0 + w 1 + w 2, w 0 + w 1 + w 2⟫_ℝ =
      4 * (⟪a 0, a 0⟫_ℝ + ⟪a 1, a 1⟫_ℝ + ⟪a 2, a 2⟫_ℝ) := by
    have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
    simp only [Fin.isValue, Fin.reduceAdd] at hw0 hw1 hw2
    have hws : w 0 + w 1 + w 2 = -a 0 - a 1 - a 2 := by rw [hw0, hw1, hw2]; abel
    rw [hws, hw0, hw1, hw2]
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right]
    rw [real_inner_comm (a 1) (a 0), real_inner_comm (a 2) (a 0), real_inner_comm (a 2) (a 1)]
    ring
  have ha : ∀ i : Fin 3,
      ⟪a i, a i⟫_ℝ = c i ^ 2 * ‖triEdge T i‖ ^ 2 / (4 * FiniteElement.triArea T ^ 2) := fun i ↦ by
    have hA : 4 * FiniteElement.triArea T ^ 2 ≠ 0 := by
      have := FiniteElement.triArea_pos T; positivity
    have hi := inner_affineGrad_barycentricCoord T i i
    rw [real_inner_self_eq_norm_sq] at hi
    simp only [a, inner_smul_left, inner_smul_right, conj_trivial]
    rw [show ⟪g i, g i⟫_ℝ = ‖triEdge T i‖ ^ 2 / (4 * FiniteElement.triArea T ^ 2) from
      eq_div_of_mul_eq hA (by simpa [mul_comm, g] using hi)]
    ring
  rw [hquad_cancel, ha 0, ha 1, ha 2, Fin.sum_univ_three]
  have hA : FiniteElement.triArea T ≠ 0 := FiniteElement.triArea_ne_zero T
  change (1 / 4 : ℝ) * ((FiniteElement.triArea T / 12) *
      (4 * (c 0 ^ 2 * ‖triEdge T 0‖ ^ 2 / (4 * FiniteElement.triArea T ^ 2) +
            c 1 ^ 2 * ‖triEdge T 1‖ ^ 2 / (4 * FiniteElement.triArea T ^ 2) +
            c 2 ^ 2 * ‖triEdge T 2‖ ^ 2 / (4 * FiniteElement.triArea T ^ 2)))) =
    1 / (48 * FiniteElement.triArea T) *
      (c 0 ^ 2 * ‖triEdge T 0‖ ^ 2 + c 1 ^ 2 * ‖triEdge T 1‖ ^ 2 + c 2 ^ 2 * ‖triEdge T 2‖ ^ 2)
  field_simp [hA]; ring

/-- **Theorem 2.1 (`\label{Theorem2.1,error_estimate_H1}`, `(2.3)`)**: exact $H^1(T)$ seminorm
identity for the Lagrangian linear interpolation error of a quadratic function `u` in `eLpNorm`
form. -/
theorem error_estimate_H1 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2) :
    (MeasureTheory.eLpNorm (fun x ↦ ‖gradient (interpError T u) x‖) 2
      (MeasureTheory.volume.restrict T.closedSimplex)).toReal ^ 2 =
      (1 / (48 * FiniteElement.triArea T)) *
        ∑ i : Fin 3,
          ((triEdge T (i + 1)).ofLp ⬝ᵥ
            (TauCeti.PDE.hessianMatrix u 0 *ᵥ (triEdge T (i + 2)).ofLp)) ^ 2 *
            ‖triEdge T i‖ ^ 2 := by
  have hcont : Continuous fun x ↦ ‖gradient (interpError T u) x‖ := by
    refine Continuous.norm ?_
    have he := contDiff_interpError T (contDiff_of_mem_polyFunSubmodule_two hu 2)
    have hfd : Continuous (fderiv ℝ (interpError T u)) :=
      (he.fderiv_right (m := 1) (by decide)).continuous
    have hgrad : gradient (interpError T u) =
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
          (fderiv ℝ (interpError T u) x) := by
      ext x; rw [gradient]
    rw [hgrad]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp hfd
  rw [eLpNorm_two_toReal_sq_eq_integral T hcont]
  simpa using error_estimate_H1_integral T hu

end ErrorEstimateH1

end Papers.arxiv_1201_1632
