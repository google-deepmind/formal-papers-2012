module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vissarion Fisikopoulos, Luis Peñaranda,
   "Faster Geometric Algorithms via Dynamic Determinant Computation", arXiv:1206.7067,
   https://arxiv.org/abs/1206.7067, DOI: https://doi.org/10.1016/j.comgeo.2015.12.001. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1206_7067.DynamicDet

/-!
# Discrete Geometry, Orientation Determinants, and Triangulations (Section 3 of `arXiv:1206.7067`)

This module formalizes the geometric definitions and structural theorems from Section 3 of
Fisikopoulos–Peñaranda (`arXiv:1206.7067`), on the canonical carrier `EuclideanSpace ℝ (Fin d)`:

1. **Homogeneous coordinates and orientation matrices** (`homogVec`, `orientationMatrix`,
   `orientationDet`, `orientationAffineMap`):
   - `orientationMatrix_update` and `orientationDet_update_eq_adjugate_dot` link replacing a point
     in a `(d + 1)`-tuple directly to column updates and Equation (4) (`det_updateCol_adjugate`).
   - `affineIndependent_iff_orientationDet_ne_zero`: `d + 1` points form a `d`-simplex iff their
     orientation determinant is nonzero.
   - `mem_convexHull_simplex_iff_orientationDet_mul_nonneg`: Cramer / barycentric characterization
     of simplex membership for point location (`q ∈ conv(C)` iff every facet orientation test has
     the same sign as `det(A_C)`).
2. **Supporting hyperplanes, faces, and visibility** (`IsSupportingHyperplane`, `IsProperFace`,
   `IsVisibleFace`), linked to `Cslib.Polyhedra.IsPolytopeFace`:
   - `isVisibleFace_simplexFacet_iff`: a facet `F` of `conv(S)` belonging to a `d`-simplex
     `C = F ∪ {u}` is visible from `a` iff `det(A_{F ∪ {a}}) * det(A_C) < 0`.
3. **General position, triangulations, and facet bounds** (`IsGeneralPosition`, `Triangulation`,
   `Triangulation.toSimplicialComplex`, `card_triangulationFacets_le`):
   - Bridges directly to Mathlib's `Geometry.SimplicialComplex`.
   - Proves the paper's combinatorial bound (`main.tex:444-447`): a triangulation with `t`
     `d`-simplices has at most `(d + 1) * t` facets (`(d - 1)`-faces).
4. **Lexicographic ordering** (`lexLt`, `lexLe`, `notMem_convexHull_of_lexLt`):
   - Any point strictly lexicographically greater than every point of a finite set `S` lies
     strictly outside `conv(S)`.
-/

public section

namespace Papers.arxiv_1206_7067

open Matrix Set Finset
open scoped Matrix

/-! ## 1. Homogeneous Coordinates and Orientation Determinants -/

section Orientation

/-- Homogeneous coordinate vector `vec(a) = (a, 1) ∈ ℝ^{d + 1}` for `a ∈ ℝ^d` (`main.tex:330`). -/
def homogVec {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.snoc (fun k ↦ a k) 1

@[simp] theorem homogVec_castSucc {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    homogVec a k.castSucc = a k := by
  simp [homogVec]

@[simp] theorem homogVec_last {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    homogVec a (Fin.last d) = 1 := by
  simp [homogVec]

/-- Orientation `(d + 1) × (d + 1)` matrix `A_C` whose `j`-th column is `homogVec (C j)`
(`main.tex:333-337`). -/
def orientationMatrix {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun r j ↦ homogVec (C j) r

@[simp] theorem orientationMatrix_apply {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (r j : Fin (d + 1)) :
    orientationMatrix C r j = homogVec (C j) r := by
  simp [orientationMatrix]

/-- Orientation determinant `det(A_C)` of `d + 1` points in `ℝ^d`. -/
def orientationDet {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (orientationMatrix C).det

/-- The matrix determinant of `orientationMatrix C` equals `orientationDet C`. -/
theorem det_orientationMatrix {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (orientationMatrix C).det = orientationDet C := by
  rfl

/-- Replacing point `i` of `C` by `q` updates column `i` of `orientationMatrix C` to
`homogVec q`. -/
theorem orientationMatrix_update {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) (q : EuclideanSpace ℝ (Fin d)) :
    orientationMatrix (Function.update C i q) =
      (orientationMatrix C).updateCol i (homogVec q) := by
  ext r j
  by_cases h : j = i
  · subst h; simp [orientationMatrix, Matrix.updateCol_self]
  · simp [orientationMatrix, Matrix.updateCol_ne h, Function.update_of_ne h]

/-- Equation (4) specialized to orientation predicates:
`det(A_{C[i ↦ q]}) = det(A_C) + e_i^T A_C^{adj} (vec(q) - vec(C i))`. -/
theorem orientationDet_update_eq_add_adjugate {d : ℕ}
    (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) (q : EuclideanSpace ℝ (Fin d)) :
    orientationDet (Function.update C i q) =
      orientationDet C +
        Pi.single i (1 : ℝ) ⬝ᵥ
          ((orientationMatrix C).adjugate *ᵥ (homogVec q - homogVec (C i))) := by
  rw [orientationDet, orientationMatrix_update, det_updateCol_adjugate]
  rfl

/-- Laplace-expansion form of the updated orientation determinant:
`det(A_{C[i ↦ q]}) = (A_C^{adj} *ᵥ vec(q)) i`. -/
theorem orientationDet_update_eq_adjugate_dot {d : ℕ}
    (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) (q : EuclideanSpace ℝ (Fin d)) :
    orientationDet (Function.update C i q) =
      ((orientationMatrix C).adjugate *ᵥ homogVec q) i := by
  simpa [orientationDet, orientationMatrix_update] using
    det_updateCol_adjugate_eq_mulVec (orientationMatrix C) i (homogVec q)

/-- Updating slot `i` with `C i` leaves `orientationDet C` unchanged. -/
theorem orientationDet_update_self {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) :
    orientationDet (Function.update C i (C i)) = orientationDet C := by
  simp [orientationDet]

/-- Updating slot `i` with another vertex `C j` (`j ≠ i`) produces a zero determinant. -/
theorem orientationDet_update_eq_zero_of_ne {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    {i j : Fin (d + 1)} (hij : j ≠ i) :
    orientationDet (Function.update C i (C j)) = 0 := by
  unfold orientationDet
  refine Matrix.det_zero_of_column_eq hij.symm fun r ↦ ?_
  simp [orientationMatrix, Function.update_of_ne hij]

/-- Affine functional `x ↦ det(A_{C[i ↦ x]})` vanishing on the opposite facet `{C j | j ≠ i}`. -/
def orientationAffineMap {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ where
  toFun x := (∑ k : Fin d, (orientationMatrix C).adjugate i k.castSucc * x k) +
    (orientationMatrix C).adjugate i (Fin.last d)
  linear :=
    { toFun := fun v ↦ ∑ k : Fin d, (orientationMatrix C).adjugate i k.castSucc * v k
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring }
  map_vadd' p v := by
    simp only [vadd_eq_add, PiLp.add_apply, mul_add, Finset.sum_add_distrib, LinearMap.coe_mk,
      AddHom.coe_mk]
    ring

/-- Evaluation of `orientationAffineMap C i` equals the updated orientation determinant. -/
theorem orientationAffineMap_apply {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    orientationAffineMap C i x = orientationDet (Function.update C i x) := by
  rw [orientationDet_update_eq_adjugate_dot]
  simp only [orientationAffineMap, AffineMap.coe_mk, mulVec, dotProduct, Fin.sum_univ_castSucc,
    homogVec_castSucc, homogVec_last, mul_one]

/-- `orientationAffineMap C i` evaluates to `orientationDet C` at `C i`. -/
theorem orientationAffineMap_self {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) :
    orientationAffineMap C i (C i) = orientationDet C := by
  rw [orientationAffineMap_apply, orientationDet_update_self]

/-- `orientationAffineMap C i` vanishes at every opposite vertex `C j` (`j ≠ i`). -/
theorem orientationAffineMap_other {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    {i j : Fin (d + 1)} (hij : j ≠ i) :
    orientationAffineMap C i (C j) = 0 := by
  rw [orientationAffineMap_apply, orientationDet_update_eq_zero_of_ne C hij]

/-- Coordinate evaluation of a finite linear combination in `EuclideanSpace ℝ (Fin d)`. -/
private theorem euclideanSpace_sum_smul_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (p : ι → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ j ∈ s, w j • p j) k = ∑ j ∈ s, w j * p j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Evaluation of an affine map on an affine combination `∑ w_i p_i` (`∑ w_i = 1`). -/
private theorem affineMap_sum_smul {d : ℕ} {ι : Type*} (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (s : Finset ι) (w : ι → ℝ) (p : ι → EuclideanSpace ℝ (Fin d))
    (hw : ∑ i ∈ s, w i = 1) :
    ℓ (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i * ℓ (p i) := by
  have hdec : ∀ x : EuclideanSpace ℝ (Fin d), ℓ x = ℓ.linear x + ℓ 0 := fun x ↦ by
    have := ℓ.map_vadd (0 : EuclideanSpace ℝ (Fin d)) x
    simpa [vadd_eq_add] using this
  rw [hdec, map_sum]
  simp only [map_smul, smul_eq_mul]
  calc
    (∑ i ∈ s, w i * ℓ.linear (p i)) + ℓ 0
        = (∑ i ∈ s, w i * ℓ.linear (p i)) + (∑ i ∈ s, w i) * ℓ 0 := by rw [hw, one_mul]
    _ = ∑ i ∈ s, w i * (ℓ.linear (p i) + ℓ 0) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i ∈ s, w i * ℓ (p i) := Finset.sum_congr rfl fun i _ ↦ by rw [← hdec]

/-- Homogeneous matrix-vector product `A_C *ᵥ w = 0` iff `∑ w = 0` and `∑ w_j C_j = 0`. -/
private theorem orientationMatrix_mulVec_eq_zero_iff {d : ℕ}
    (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (w : Fin (d + 1) → ℝ) :
    orientationMatrix C *ᵥ w = 0 ↔
      (∑ j : Fin (d + 1), w j = 0) ∧ (∑ j : Fin (d + 1), w j • C j = 0) := by
  constructor
  · intro h
    have hlast : ∑ j : Fin (d + 1), w j = 0 := by
      have h0 := congrFun h (Fin.last d)
      simpa [mulVec, dotProduct, orientationMatrix] using h0
    refine ⟨hlast, ?_⟩
    ext k
    have hk := congrFun h k.castSucc
    simp only [mulVec, dotProduct, orientationMatrix_apply, homogVec_castSucc, Pi.zero_apply] at hk
    rw [euclideanSpace_sum_smul_apply, PiLp.zero_apply]
    simpa [mul_comm] using hk
  · rintro ⟨hsum, hlin⟩
    ext r
    refine Fin.lastCases ?_ (fun k ↦ ?_) r
    · simpa [mulVec, dotProduct, orientationMatrix] using hsum
    · have hk : (∑ j : Fin (d + 1), w j • C j) k = 0 := by rw [hlin]; rfl
      rw [euclideanSpace_sum_smul_apply] at hk
      simp only [mulVec, dotProduct, orientationMatrix_apply, homogVec_castSucc, Pi.zero_apply]
      simpa [mul_comm] using hk

/-- **Fundamental orientation characterization**: `d + 1` points in `ℝ^d` are affinely
independent (i.e. form a `d`-simplex) if and only if their orientation determinant is nonzero. -/
theorem affineIndependent_iff_orientationDet_ne_zero {d : ℕ}
    (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    AffineIndependent ℝ C ↔ orientationDet C ≠ 0 := by
  rw [affineIndependent_iff, orientationDet, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro hind
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨w, hw_ne, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    rw [orientationMatrix_mulVec_eq_zero_iff] at hAw
    have hw_zero : ∀ j, w j = 0 := fun j ↦
      hind Finset.univ w hAw.1 hAw.2 j (Finset.mem_univ j)
    exact hw_ne (funext hw_zero)
  · intro hunit s w hw hcomb i hi
    let w' : Fin (d + 1) → ℝ := fun j ↦ if j ∈ s then w j else 0
    have hw'1 : ∑ j : Fin (d + 1), w' j = 0 := by
      rw [← hw]
      have hsub := Finset.sum_subset (Finset.subset_univ s) (f := w')
        (fun j _ hj ↦ by simp [w', hj])
      rw [← hsub]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [w', hj]
    have hw'2 : ∑ j : Fin (d + 1), w' j • C j = 0 := by
      rw [← hcomb]
      have hsub := Finset.sum_subset (Finset.subset_univ s) (f := fun j ↦ w' j • C j)
        (fun j _ hj ↦ by simp [w', hj])
      rw [← hsub]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [w', hj]
    have hmul : orientationMatrix C *ᵥ w' = 0 :=
      (orientationMatrix_mulVec_eq_zero_iff C w').mpr ⟨hw'1, hw'2⟩
    have hw0 : w' = 0 := by
      have hinv := nonsing_inv_mul (orientationMatrix C)
        ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
      have := congrArg (fun v ↦ (orientationMatrix C)⁻¹ *ᵥ v) hmul
      simpa [mulVec_mulVec, hinv] using this
    have hi0 := congrFun hw0 i
    simpa [w', hi] using hi0

/-- Barycentric representation of any point `q ∈ ℝ^d` with respect to an affinely independent
`d`-simplex `C`: the unique barycentric weights are
`w i = det(A_{C[i ↦ q]}) / det(A_C)`. -/
theorem barycentric_coords_eq_orientationDet_div {d : ℕ}
    {C : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hC : AffineIndependent ℝ C)
    (q : EuclideanSpace ℝ (Fin d)) :
    let w : Fin (d + 1) → ℝ := fun i ↦ orientationDet (Function.update C i q) / orientationDet C
    (∑ i, w i = 1) ∧ (∑ i, w i • C i = q) := by
  have hdet : orientationDet C ≠ 0 := (affineIndependent_iff_orientationDet_ne_zero C).mp hC
  intro w
  have hAw : orientationMatrix C *ᵥ w = homogVec q := by
    have hvec : w = (orientationDet C)⁻¹ • ((orientationMatrix C).adjugate *ᵥ homogVec q) := by
      ext i
      simp [w, orientationDet_update_eq_adjugate_dot, div_eq_inv_mul]
    rw [hvec, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul,
      show (orientationMatrix C).det = orientationDet C from rfl, inv_mul_cancel₀ hdet, one_smul]
  constructor
  · have hlast := congrFun hAw (Fin.last d)
    simpa [mulVec, dotProduct, orientationMatrix] using hlast
  · ext k
    have hk := congrFun hAw k.castSucc
    simp only [mulVec, dotProduct, orientationMatrix_apply, homogVec_castSucc] at hk
    rw [euclideanSpace_sum_smul_apply]
    simpa [mul_comm] using hk

/-- Uniqueness of barycentric weights for a `d`-simplex `C`. -/
theorem barycentric_coords_unique {d : ℕ}
    {C : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hC : AffineIndependent ℝ C)
    {q : EuclideanSpace ℝ (Fin d)} {v : Fin (d + 1) → ℝ}
    (hv_sum : ∑ i, v i = 1) (hv_comb : ∑ i, v i • C i = q) :
    ∀ i, v i = orientationDet (Function.update C i q) / orientationDet C := by
  have hdet : orientationDet C ≠ 0 := (affineIndependent_iff_orientationDet_ne_zero C).mp hC
  set w : Fin (d + 1) → ℝ := fun i ↦ orientationDet (Function.update C i q) / orientationDet C
  obtain ⟨hw_sum, hw_comb⟩ := barycentric_coords_eq_orientationDet_div hC q
  have hdiff_sum : ∑ i, (v i - w i) = 0 := by
    rw [Finset.sum_sub_distrib, hv_sum, hw_sum, sub_self]
  have hdiff_comb : ∑ i, (v i - w i) • C i = 0 := by
    have hwc : ∑ i, w i • C i = q := hw_comb
    simp only [sub_smul, Finset.sum_sub_distrib, hv_comb, hwc, sub_self]
  have hmul : orientationMatrix C *ᵥ (v - w) = 0 :=
    (orientationMatrix_mulVec_eq_zero_iff C (v - w)).mpr ⟨hdiff_sum, hdiff_comb⟩
  have hunit : IsUnit (orientationMatrix C) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinv := nonsing_inv_mul (orientationMatrix C)
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hvw0 : v - w = 0 := by
    have := congrArg (fun x ↦ (orientationMatrix C)⁻¹ *ᵥ x) hmul
    simpa [mulVec_mulVec, hinv] using this
  intro i
  exact sub_eq_zero.mp (congrFun hvw0 i)

/-- **Point-location characterization of simplex membership**: for any `d`-simplex `C`, a query
point `q ∈ ℝ^d` lies in `conv(C)` if and only if for every `i`, the updated orientation
determinant `det(A_{C[i ↦ q]})` has the same sign as (or is zero with) `det(A_C)`. -/
theorem mem_convexHull_simplex_iff_orientationDet_mul_nonneg {d : ℕ}
    {C : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hC : AffineIndependent ℝ C)
    (q : EuclideanSpace ℝ (Fin d)) :
    q ∈ convexHull ℝ (Set.range C) ↔
      ∀ i : Fin (d + 1), 0 ≤ orientationDet (Function.update C i q) * orientationDet C := by
  have hdet : orientationDet C ≠ 0 := (affineIndependent_iff_orientationDet_ne_zero C).mp hC
  have hsign : ∀ a : ℝ, 0 ≤ a / orientationDet C ↔ 0 ≤ a * orientationDet C := fun a ↦ by
    have hpos : 0 < (orientationDet C) ^ 2 := sq_pos_of_ne_zero hdet
    constructor
    · intro h
      have := mul_nonneg h (le_of_lt hpos)
      have heq : a / orientationDet C * orientationDet C ^ 2 = a * orientationDet C := by
        field_simp [hdet]
      linarith
    · intro h
      have heq : a / orientationDet C = (a * orientationDet C) / orientationDet C ^ 2 := by
        field_simp [hdet]
      rw [heq]
      exact div_nonneg h (le_of_lt hpos)
  constructor
  · intro hq
    classical
    have hrange : Set.range C = ↑(Finset.univ.image C) := by simp
    rw [hrange, Finset.mem_convexHull] at hq
    rcases hq with ⟨w, hw0, hw1, hcm⟩
    have hinj : Function.Injective C := hC.injective
    let v : Fin (d + 1) → ℝ := fun i ↦ w (C i)
    have hv1 : ∑ i, v i = 1 := by
      simpa [v, Finset.sum_image (fun a _ b _ h ↦ hinj h)] using hw1
    have hv_comb : ∑ i, v i • C i = q := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
      simpa [v, Finset.sum_image (fun a _ b _ h ↦ hinj h)] using hcm
    intro i
    rw [← hsign, ← barycentric_coords_unique hC hv1 hv_comb i]
    exact hw0 (C i) (Finset.mem_image_of_mem C (Finset.mem_univ i))
  · intro hnonneg
    obtain ⟨hw1, hw_comb⟩ := barycentric_coords_eq_orientationDet_div hC q
    set w : Fin (d + 1) → ℝ := fun i ↦ orientationDet (Function.update C i q) / orientationDet C
    have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hsign _).mpr (hnonneg i)
    have hcm : Finset.univ.centerMass w C = q := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      exact hw_comb
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ hw0 i)
      (by linarith) (fun i _ ↦ Set.mem_range_self i)

/-- Every affine functional vanishing on the `d` vertices `{C j | j ≠ i}` of a `d`-simplex `C` is
a scalar multiple of `orientationAffineMap C i`. -/
theorem affineMap_eq_smul_orientationAffineMap {d : ℕ}
    {C : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hC : AffineIndependent ℝ C)
    (i : Fin (d + 1)) (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (hvan : ∀ j : Fin (d + 1), j ≠ i → ℓ (C j) = 0) (x : EuclideanSpace ℝ (Fin d)) :
    ℓ x = (ℓ (C i) / orientationDet C) * orientationAffineMap C i x := by
  obtain ⟨hw1, hw_comb⟩ := barycentric_coords_eq_orientationDet_div hC x
  set w : Fin (d + 1) → ℝ := fun j ↦ orientationDet (Function.update C j x) / orientationDet C
  have hmap : ℓ x = ∑ j : Fin (d + 1), w j * ℓ (C j) := by
    rw [← hw_comb]
    exact affineMap_sum_smul ℓ Finset.univ w C hw1
  rw [hmap, Finset.sum_eq_single i]
  · simp only [w, orientationAffineMap_apply]
    ring
  · intro j _ hji
    rw [hvan j hji, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end Orientation

/-! ## 2. Supporting Hyperplanes, Faces, and Visibility -/

section FacesAndVisibility

/-- An affine functional `ℓ` defines a **supporting hyperplane** `{x | ℓ x = 0}` of `P`
(`main.tex:309-311`): `ℓ` is non-constant, `P` lies in the closed half-space `{x | 0 ≤ ℓ x}`,
and `P` meets `{x | ℓ x = 0}`. -/
def IsSupportingHyperplane {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) : Prop :=
  ℓ.linear ≠ 0 ∧ (∀ x ∈ P, 0 ≤ ℓ x) ∧ (∃ x ∈ P, ℓ x = 0)

/-- Characterization of `IsSupportingHyperplane`. -/
theorem isSupportingHyperplane_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ} :
    IsSupportingHyperplane P ℓ ↔ ℓ.linear ≠ 0 ∧ (∀ x ∈ P, 0 ≤ ℓ x) ∧ (∃ x ∈ P, ℓ x = 0) :=
  Iff.rfl

/-- A supporting hyperplane has nonzero linear part. -/
theorem IsSupportingHyperplane.linear_ne_zero {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ} (h : IsSupportingHyperplane P ℓ) :
    ℓ.linear ≠ 0 := h.1

/-- A supporting hyperplane is nonnegative on `P`. -/
theorem IsSupportingHyperplane.nonneg_of_mem {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ} (h : IsSupportingHyperplane P ℓ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P) : 0 ≤ ℓ x := h.2.1 x hx

/-- A supporting hyperplane attains `0` at some point of `P`. -/
theorem IsSupportingHyperplane.exists_eq_zero {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ} (h : IsSupportingHyperplane P ℓ) :
    ∃ x ∈ P, ℓ x = 0 := h.2.2

/-- A **proper face** of `P` (`main.tex:312-314`): the intersection of `P` with a supporting
hyperplane that does not contain `P`. -/
def IsProperFace {d : ℕ} (P F : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
    IsSupportingHyperplane P ℓ ∧ (∃ x ∈ P, 0 < ℓ x) ∧ F = {x ∈ P | ℓ x = 0}

/-- Characterization of `IsProperFace` across module boundaries. -/
theorem isProperFace_iff {d : ℕ} {P F : Set (EuclideanSpace ℝ (Fin d))} :
    IsProperFace P F ↔
      ∃ ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
        IsSupportingHyperplane P ℓ ∧ (∃ x ∈ P, 0 < ℓ x) ∧ F = {x ∈ P | ℓ x = 0} := by
  rfl

/-- Every proper face of a convex set `P` is a polytope face in `Cslib.Polyhedra`. -/
theorem IsProperFace.isPolytopeFace {d : ℕ} {P F : Set (EuclideanSpace ℝ (Fin d))}
    (hP : Convex ℝ P) (hF : IsProperFace P F) : Cslib.Polyhedra.IsPolytopeFace P F := by
  rcases hF with ⟨ℓ, ⟨_, hge, _⟩, _, rfl⟩
  have h2 : ∀ (x y : EuclideanSpace ℝ (Fin d)) (a b : ℝ), a + b = 1 →
      ℓ (a • x + b • y) = a * ℓ x + b * ℓ y := fun x y a b hab ↦ by
    have hsum := affineMap_sum_smul ℓ (Finset.univ : Finset (Fin 2)) ![a, b] ![x, y]
      (by simpa [Fin.sum_univ_two] using hab)
    simpa [Fin.sum_univ_two] using hsum
  refine ⟨⟨fun _ hx ↦ hx.1, ?_⟩, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ x hx_mem hx_seg
    rcases hx_seg with ⟨a, b, ha, hb, hab, rfl⟩
    have h0 : ℓ (a • x₁ + b • x₂) = 0 := hx_mem.2
    rw [h2 x₁ x₂ a b hab] at h0
    have h1 : 0 ≤ ℓ x₁ := hge x₁ hx₁
    have h2' : 0 ≤ ℓ x₂ := hge x₂ hx₂
    have hx1_0 : ℓ x₁ = 0 := by nlinarith
    exact ⟨hx₁, hx1_0⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨hP hx.1 hy.1 ha hb hab, ?_⟩
    rw [h2 x y a b hab, hx.2, hy.2, mul_zero, mul_zero, add_zero]

/-- A proper face `F` of `P` is **strictly visible** from `a ∈ ℝ^d` (`main.tex:315-318`,
under general position): there is a supporting hyperplane `{x | ℓ x = 0}` defining `F` with `P`
in `{x | 0 ≤ ℓ x}` and `a` strictly in the opposite open half-space `{x | ℓ x < 0}`. -/
def IsVisibleFace {d : ℕ} (P F : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
    IsSupportingHyperplane P ℓ ∧ (∃ x ∈ P, 0 < ℓ x) ∧ F = {x ∈ P | ℓ x = 0} ∧ ℓ a < 0

/-- **Visibility–Determinant Equivalence (`main.tex:358-364, 412`)**:
Let `C` be a `d`-simplex contained in `P` such that its opposite facet `F = conv({C j | j ≠ i})`
is a proper face of `P`. Then `F` is strictly visible from `a` if and only if
`det(A_{C[i ↦ a]}) * det(A_C) < 0`. -/
theorem isVisibleFace_simplexFacet_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {C : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hC : AffineIndependent ℝ C)
    (hCP : ∀ j, C j ∈ P) (i : Fin (d + 1))
    (hF : IsProperFace P (convexHull ℝ (C '' {j | j ≠ i})))
    (a : EuclideanSpace ℝ (Fin d)) :
    IsVisibleFace P (convexHull ℝ (C '' {j | j ≠ i})) a ↔
      orientationDet (Function.update C i a) * orientationDet C < 0 := by
  have hdet : orientationDet C ≠ 0 := (affineIndependent_iff_orientationDet_ne_zero C).mp hC
  have hdet_sq : 0 < orientationDet C ^ 2 := sq_pos_of_ne_zero hdet
  have hCi_notMem : C i ∉ convexHull ℝ (C '' {j | j ≠ i}) := by
    classical
    intro hmem
    have hset : C '' {j | j ≠ i} = ↑((Finset.univ.filter (· ≠ i)).image C) := by
      ext x; simp
    rw [hset, Finset.mem_convexHull] at hmem
    rcases hmem with ⟨w, _, hw1, hcm⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
    have hval := congrArg (orientationAffineMap C i) hcm
    rw [affineMap_sum_smul _ _ _ _ hw1, orientationAffineMap_self] at hval
    have hsum0 : ∑ x ∈ (Finset.univ.filter (· ≠ i)).image C, w x * orientationAffineMap C i x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        rw [orientationAffineMap_other C (Finset.mem_filter.mp hj).2, mul_zero]
    exact hdet (hval.symm.trans hsum0)
  constructor
  · rintro ⟨ℓ, ⟨_, hge, _⟩, _, hFeq, hla⟩
    have hvan : ∀ j : Fin (d + 1), j ≠ i → ℓ (C j) = 0 := by
      intro j hj
      have hj_mem : C j ∈ convexHull ℝ (C '' {k | k ≠ i}) :=
        subset_convexHull ℝ _ ⟨j, hj, rfl⟩
      rw [hFeq] at hj_mem
      exact hj_mem.2
    have hCi_pos : 0 < ℓ (C i) := by
      have h0 : 0 ≤ ℓ (C i) := hge (C i) (hCP i)
      refine lt_of_le_of_ne h0 ?_
      intro heq
      have hmem : C i ∈ {x ∈ P | ℓ x = 0} := ⟨hCP i, heq.symm⟩
      rw [← hFeq] at hmem
      exact hCi_notMem hmem
    have hla_eq := affineMap_eq_smul_orientationAffineMap hC i ℓ hvan a
    rw [orientationAffineMap_apply] at hla_eq
    have hmul : (ℓ (C i) / orientationDet C) * orientationDet (Function.update C i a) < 0 := by
      linarith
    have hmul2 : ℓ (C i) * (orientationDet (Function.update C i a) * orientationDet C) < 0 := by
      have heq : ℓ (C i) * (orientationDet (Function.update C i a) * orientationDet C) =
          ((ℓ (C i) / orientationDet C) * orientationDet (Function.update C i a)) *
            orientationDet C ^ 2 := by
        field_simp [hdet]
      rw [heq]
      exact mul_neg_of_neg_of_pos hmul hdet_sq
    nlinarith
  · intro hneg
    rcases hF with ⟨ℓ, hsupp, hstrict, hFeq⟩
    have hvan : ∀ j : Fin (d + 1), j ≠ i → ℓ (C j) = 0 := by
      intro j hj
      have hj_mem : C j ∈ convexHull ℝ (C '' {k | k ≠ i}) :=
        subset_convexHull ℝ _ ⟨j, hj, rfl⟩
      rw [hFeq] at hj_mem
      exact hj_mem.2
    have hCi_pos : 0 < ℓ (C i) := by
      have h0 : 0 ≤ ℓ (C i) := hsupp.2.1 (C i) (hCP i)
      refine lt_of_le_of_ne h0 ?_
      intro heq
      have hmem : C i ∈ {x ∈ P | ℓ x = 0} := ⟨hCP i, heq.symm⟩
      rw [← hFeq] at hmem
      exact hCi_notMem hmem
    refine ⟨ℓ, hsupp, hstrict, hFeq, ?_⟩
    rw [affineMap_eq_smul_orientationAffineMap hC i ℓ hvan a, orientationAffineMap_apply]
    have heq : ℓ (C i) / orientationDet C * orientationDet (Function.update C i a) =
        ℓ (C i) * (orientationDet (Function.update C i a) * orientationDet C) /
          orientationDet C ^ 2 := by
      field_simp [hdet]
    rw [heq]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hCi_pos hneg) hdet_sq

end FacesAndVisibility

/-! ## 3. General Position, Triangulations, and Combinatorial Facet Bounds -/

section Triangulations

/-- A finite pointset `A ⊂ ℝ^d` is in **general position** (`main.tex:338`) if every `d + 1`
distinct points of `A` are affinely independent (equivalently, have nonzero orientation
determinant). -/
def IsGeneralPosition {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ C : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
    (∀ i, C i ∈ A) → Function.Injective C → AffineIndependent ℝ C

/-- Equivalent characterization of general position via subsets of cardinality `d + 1`. -/
theorem isGeneralPosition_iff_subset_card {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) :
    IsGeneralPosition A ↔
      ∀ S ⊆ A, S.card = d + 1 → AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d)) := by
  constructor
  · intro hgp S hSA hcard
    have e : Fin (d + 1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    have hind : AffineIndependent ℝ (fun i : Fin (d + 1) ↦ (e i : EuclideanSpace ℝ (Fin d))) :=
      hgp _ (fun i ↦ hSA (e i).2) (Subtype.val_injective.comp e.injective)
    convert hind.comp_embedding e.symm.toEmbedding using 1
    ext x
    simp
  · intro hsub C hCA hinj
    let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image C
    have hSA : S ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hCA i
    have hcard : S.card = d + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hind := hsub S hSA hcard
    let f : Fin (d + 1) ↪ S :=
      ⟨fun i ↦ ⟨C i, Finset.mem_image_of_mem C (Finset.mem_univ i)⟩,
        fun a b h ↦ hinj (congrArg Subtype.val h)⟩
    exact hind.comp_embedding f

/-- Construct `IsGeneralPosition A` by showing every `(d + 1)`-tuple of distinct points in `A`
has nonzero orientation determinant. -/
theorem isGeneralPosition_of_orientationDet_ne_zero {d : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin d))}
    (h : ∀ C : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∀ i, C i ∈ A) → Function.Injective C → orientationDet C ≠ 0) :
    IsGeneralPosition A :=
  fun C hC hinj ↦ (affineIndependent_iff_orientationDet_ne_zero C).mpr (h C hC hinj)

/-- For two subfaces `u, v ⊆ C` of an affinely independent simplex `C`,
`conv(u) ∩ conv(v) ⊆ conv(u ∩ v)`. -/
theorem mem_convexHull_inter_of_affineIndependent {d : ℕ}
    {C u v : Finset (EuclideanSpace ℝ (Fin d))}
    (hC : AffineIndependent ℝ ((↑) : C → EuclideanSpace ℝ (Fin d)))
    (hu : u ⊆ C) (hv : v ⊆ C) {x : EuclideanSpace ℝ (Fin d)}
    (hxu : x ∈ convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin d))))
    (hxv : x ∈ convexHull ℝ (v : Set (EuclideanSpace ℝ (Fin d)))) :
    x ∈ convexHull ℝ ((u ∩ v : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  rw [Finset.mem_convexHull] at hxu hxv ⊢
  rcases hxu with ⟨wu, hwu0, hwu1, hcm_u⟩
  rcases hxv with ⟨wv, hwv0, hwv1, hcm_v⟩
  let wu' : C → ℝ := fun p ↦ if p.val ∈ u then wu p.val else 0
  let wv' : C → ℝ := fun p ↦ if p.val ∈ v then wv p.val else 0
  have hwu'_sum : ∑ p : C, wu' p = 1 := by
    rw [← hwu1]
    have hsum := Finset.sum_subset hu (f := fun y ↦ if y ∈ u then wu y else 0)
      (fun y _ hyu ↦ by simp [hyu])
    calc
      ∑ p : C, wu' p = ∑ y ∈ C, if y ∈ u then wu y else 0 :=
        Finset.sum_coe_sort C (fun y ↦ if y ∈ u then wu y else 0)
      _ = ∑ y ∈ u, if y ∈ u then wu y else 0 := hsum.symm
      _ = ∑ y ∈ u, wu y := Finset.sum_congr rfl fun y hy ↦ by simp [hy]
  have hwv'_sum : ∑ p : C, wv' p = 1 := by
    rw [← hwv1]
    have hsum := Finset.sum_subset hv (f := fun y ↦ if y ∈ v then wv y else 0)
      (fun y _ hyv ↦ by simp [hyv])
    calc
      ∑ p : C, wv' p = ∑ y ∈ C, if y ∈ v then wv y else 0 :=
        Finset.sum_coe_sort C (fun y ↦ if y ∈ v then wv y else 0)
      _ = ∑ y ∈ v, if y ∈ v then wv y else 0 := hsum.symm
      _ = ∑ y ∈ v, wv y := Finset.sum_congr rfl fun y hy ↦ by simp [hy]
  have hwu'_comb : ∑ p : C, wu' p • (p : EuclideanSpace ℝ (Fin d)) = x := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hwu1] at hcm_u
    rw [← hcm_u]
    have hsum := Finset.sum_subset hu (f := fun y ↦ (if y ∈ u then wu y else 0) • y)
      (fun y _ hyu ↦ by simp [hyu])
    calc
      ∑ p : C, wu' p • (p : EuclideanSpace ℝ (Fin d))
          = ∑ y ∈ C, (if y ∈ u then wu y else 0) • y :=
            Finset.sum_coe_sort C (fun y ↦ (if y ∈ u then wu y else 0) • y)
      _ = ∑ y ∈ u, (if y ∈ u then wu y else 0) • y := hsum.symm
      _ = ∑ y ∈ u, wu y • y := Finset.sum_congr rfl fun y hy ↦ by simp [hy]
  have hwv'_comb : ∑ p : C, wv' p • (p : EuclideanSpace ℝ (Fin d)) = x := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hwv1] at hcm_v
    rw [← hcm_v]
    have hsum := Finset.sum_subset hv (f := fun y ↦ (if y ∈ v then wv y else 0) • y)
      (fun y _ hyv ↦ by simp [hyv])
    calc
      ∑ p : C, wv' p • (p : EuclideanSpace ℝ (Fin d))
          = ∑ y ∈ C, (if y ∈ v then wv y else 0) • y :=
            Finset.sum_coe_sort C (fun y ↦ (if y ∈ v then wv y else 0) • y)
      _ = ∑ y ∈ v, (if y ∈ v then wv y else 0) • y := hsum.symm
      _ = ∑ y ∈ v, wv y • y := Finset.sum_congr rfl fun y hy ↦ by simp [hy]
  have hdiff0 : ∀ p : C, wu' p = wv' p := by
    have hsum0 : ∑ p : C, (wu' p - wv' p) = 0 := by
      rw [Finset.sum_sub_distrib, hwu'_sum, hwv'_sum, sub_self]
    have hcomb0 : ∑ p : C, (wu' p - wv' p) • (p : EuclideanSpace ℝ (Fin d)) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hwu'_comb, hwv'_comb, sub_self]
    intro p
    have hz := (affineIndependent_iff.mp hC) Finset.univ (fun q ↦ wu' q - wv' q)
      hsum0 hcomb0 p (Finset.mem_univ p)
    exact sub_eq_zero.mp hz
  have hwu_inter : ∑ y ∈ u ∩ v, wu y = 1 := by
    rw [← hwu1]
    refine Finset.sum_subset Finset.inter_subset_left fun y hyu hyuv ↦ ?_
    have hyv : y ∉ v := fun h ↦ hyuv (Finset.mem_inter.mpr ⟨hyu, h⟩)
    have hEq := hdiff0 ⟨y, hu hyu⟩
    simpa [wu', wv', hyu, hyv] using hEq
  refine ⟨wu, fun y hy ↦ hwu0 y (Finset.mem_inter.mp hy).1, hwu_inter, ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hwu_inter]
  rw [Finset.centerMass_eq_of_sum_1 _ _ hwu1] at hcm_u
  rw [← hcm_u]
  refine Finset.sum_subset Finset.inter_subset_left fun y hyu hyuv ↦ ?_
  have hyv : y ∉ v := fun h ↦ hyuv (Finset.mem_inter.mpr ⟨hyu, h⟩)
  have hEq := hdiff0 ⟨y, hu hyu⟩
  have h0 : wu y = 0 := by simpa [wu', wv', hyu, hyv] using hEq
  simp [h0]

/-- A **triangulation** of a finite `d`-dimensional pointset `A ⊂ ℝ^d` (`main.tex:321-325`):
a finite collection of `d`-simplices (cells) with vertices in `A` whose convex hulls cover
`conv(A)` and intersect pairwise along common faces. -/
@[ext]
structure Triangulation {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) where
  /-- The `d`-dimensional simplicial cells of the triangulation. -/
  cells : Finset (Finset (EuclideanSpace ℝ (Fin d)))
  /-- Every cell's vertices belong to `A`. -/
  subset_points : ∀ C ∈ cells, C ⊆ A
  /-- Every cell has `d + 1` vertices (a `d`-simplex). -/
  card_eq : ∀ C ∈ cells, C.card = d + 1
  /-- Every cell's vertices are affinely independent. -/
  indep : ∀ C ∈ cells, AffineIndependent ℝ ((↑) : C → EuclideanSpace ℝ (Fin d))
  /-- The convex hulls of the cells cover `conv(A)`. -/
  union_eq : (⋃ C ∈ cells, convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin d)))) =
    convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d)))
  /-- Every pair of cells intersects along their common face `conv(C₁ ∩ C₂)`. -/
  inter_eq : ∀ C₁ ∈ cells, ∀ C₂ ∈ cells,
    convexHull ℝ (C₁ : Set (EuclideanSpace ℝ (Fin d))) ∩
      convexHull ℝ (C₂ : Set (EuclideanSpace ℝ (Fin d))) =
      convexHull ℝ ((C₁ ∩ C₂ : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))

namespace Triangulation

/-- Downward closure of a triangulation's cells, forming a canonical Mathlib
`Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))`. -/
def toSimplicialComplex {d : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))}
    (T : Triangulation A) : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)) where
  faces := {s : Finset (EuclideanSpace ℝ (Fin d)) | s.Nonempty ∧ ∃ C ∈ T.cells, s ⊆ C}
  indep := by
    rintro s ⟨_, C, hC, hsC⟩
    let emb : s ↪ C :=
      ⟨fun x ↦ ⟨x.1, hsC x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : C → _) h)⟩
    exact (T.indep C hC).comp_embedding emb
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht ↦ ⟨ht, ?_⟩⟩
    rcases hs.2 with ⟨C, hC, hsC⟩
    exact ⟨C, hC, hts.trans hsC⟩
  inter_subset_convexHull := by
    rintro s t ⟨_, C₁, hC₁, hsC₁⟩ ⟨_, C₂, hC₂, htC₂⟩ x ⟨hxs, hxt⟩
    classical
    have hx12 : x ∈ convexHull ℝ ((C₁ ∩ C₂ : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [← T.inter_eq C₁ hC₁ C₂ hC₂]
      exact ⟨convexHull_mono (by exact_mod_cast hsC₁) hxs,
        convexHull_mono (by exact_mod_cast htC₂) hxt⟩
    have hx_tC1 : x ∈ convexHull ℝ ((t ∩ (C₁ ∩ C₂) : Finset _) : Set (EuclideanSpace ℝ (Fin d))) :=
      mem_convexHull_inter_of_affineIndependent (T.indep C₂ hC₂) htC₂
        Finset.inter_subset_right hxt hx12
    have hsub1 : t ∩ (C₁ ∩ C₂) ⊆ C₁ := fun y hy ↦
      (Finset.mem_inter.mp (Finset.mem_inter.mp hy).2).1
    have hres := mem_convexHull_inter_of_affineIndependent (T.indep C₁ hC₁) hsC₁ hsub1 hxs hx_tC1
    refine convexHull_mono ?_ hres
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_inter] at hy
    exact ⟨Finset.mem_coe.mpr hy.1, Finset.mem_coe.mpr hy.2.1⟩

/-- The underlying space of `T.toSimplicialComplex` equals `conv(A)`. -/
theorem toSimplicialComplex_space {d : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))}
    (T : Triangulation A) :
    T.toSimplicialComplex.space = convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))) := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff, ← T.union_eq, Set.mem_iUnion₂]
  constructor
  · rintro ⟨s, hs, hxs⟩
    rcases hs with ⟨_, C, hC, hsC⟩
    exact ⟨C, hC, convexHull_mono (by exact_mod_cast hsC) hxs⟩
  · rintro ⟨C, hC, hxC⟩
    have hne : C.Nonempty := Finset.card_pos.mp (by rw [T.card_eq C hC]; omega)
    refine ⟨C, ?_, hxC⟩
    exact ⟨hne, C, hC, Finset.Subset.rfl⟩

end Triangulation

/-- The `(d - 1)`-faces (facets) of a `d`-simplex cell `C`: all `d`-element subsets of `C`. -/
def cellFacets {d : ℕ} (C : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
  C.powersetCard d

/-- Membership characterization for `cellFacets`. -/
theorem mem_cellFacets_iff {d : ℕ} {C F : Finset (EuclideanSpace ℝ (Fin d))} :
    F ∈ cellFacets C ↔ F ⊆ C ∧ F.card = d := by
  simp [cellFacets]

/-- Each `d`-simplex cell has exactly `d + 1` facets. -/
theorem card_cellFacets {d : ℕ} {C : Finset (EuclideanSpace ℝ (Fin d))}
    (hcard : C.card = d + 1) :
    (cellFacets C).card = d + 1 := by
  simp [cellFacets, Finset.card_powersetCard, hcard, Nat.choose_succ_self_right]

/-- The set of all `(d - 1)`-faces of a triangulation `T`. -/
noncomputable def triangulationFacets {d : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))}
    (T : Triangulation A) : Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
  T.cells.biUnion cellFacets

/-- Membership characterization for `triangulationFacets`. -/
theorem mem_triangulationFacets_iff {d : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))}
    {T : Triangulation A} {F : Finset (EuclideanSpace ℝ (Fin d))} :
    F ∈ triangulationFacets T ↔ ∃ C ∈ T.cells, F ∈ cellFacets C := by
  classical
  simp [triangulationFacets]

/-- **Combinatorial facet bound (`main.tex:444-447`)**: the number of `(d - 1)`-faces of a
triangulation `T` with `t = T.cells.card` cells is at most `(d + 1) * t`. -/
theorem card_triangulationFacets_le {d : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))}
    (T : Triangulation A) :
    (triangulationFacets T).card ≤ (d + 1) * T.cells.card := by
  classical
  calc
    (triangulationFacets T).card ≤ ∑ C ∈ T.cells, (cellFacets C).card := Finset.card_biUnion_le
    _ = ∑ _C ∈ T.cells, (d + 1) := Finset.sum_congr rfl fun C hC ↦ card_cellFacets (T.card_eq C hC)
    _ = T.cells.card * (d + 1) := by simp
    _ = (d + 1) * T.cells.card := mul_comm _ _

end Triangulations

/-! ## 4. Lexicographic Order on `ℝ^d` and Convex-Hull Separation -/

section LexOrder

/-- Strict lexicographic order on `EuclideanSpace ℝ (Fin d)` (`main.tex:383`). -/
def lexLt {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ k : Fin d, (∀ j : Fin d, j < k → x j = y j) ∧ x k < y k

/-- Non-strict lexicographic order on `EuclideanSpace ℝ (Fin d)`. -/
def lexLe {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : Prop :=
  x = y ∨ lexLt x y

theorem lexLt_irrefl {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ¬ lexLt x x := by
  rintro ⟨k, _, hlt⟩
  exact lt_irrefl _ hlt

theorem lexLt_trans {d : ℕ} {x y z : EuclideanSpace ℝ (Fin d)}
    (hxy : lexLt x y) (hyz : lexLt y z) : lexLt x z := by
  rcases hxy with ⟨k₁, heq₁, hlt₁⟩
  rcases hyz with ⟨k₂, heq₂, hlt₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j (hj.trans hlt)), ?_⟩
    rw [← heq₂ k₁ hlt]
    exact hlt₁
  · exact ⟨k₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j hj), hlt₁.trans hlt₂⟩
  · refine ⟨k₂, fun j hj ↦ (heq₁ j (hj.trans hgt)).trans (heq₂ j hj), ?_⟩
    rw [heq₁ k₂ hgt]
    exact hlt₂

theorem lexLt_trichotomy {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    lexLt x y ∨ x = y ∨ lexLt y x := by
  classical
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · have hex : ∃ k : Fin d, x k ≠ y k := by
      by_contra hall
      push Not at hall
      exact hxy (by ext k; exact hall k)
    let S : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ x k ≠ y k
    have hSne : S.Nonempty := by
      rcases hex with ⟨k, hk⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k₀ : Fin d := S.min' hSne
    have hk₀_mem : x k₀ ≠ y k₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    have hk₀_min : ∀ j : Fin d, j < k₀ → x j = y j := by
      intro j hj
      by_contra hne
      have hle : k₀ ≤ j := S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      exact not_lt_of_ge hle hj
    rcases lt_or_gt_of_ne hk₀_mem with hlt | hgt
    · exact Or.inl ⟨k₀, hk₀_min, hlt⟩
    · exact Or.inr (Or.inr ⟨k₀, fun j hj ↦ (hk₀_min j hj).symm, hgt⟩)

theorem lexLe_total {d : ℕ} : Std.Total (lexLe (d := d)) := by
  refine ⟨fun x y ↦ ?_⟩
  rcases lexLt_trichotomy x y with h | rfl | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr h)

theorem lexLe_trans {d : ℕ} : IsTrans (EuclideanSpace ℝ (Fin d)) (lexLe (d := d)) := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  rcases hxy with rfl | hxy
  · exact hyz
  · rcases hyz with rfl | hyz
    · exact Or.inr hxy
    · exact Or.inr (lexLt_trans hxy hyz)

theorem lexLe_antisymm {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : lexLe x y) (hyx : lexLe y x) : x = y := by
  rcases hxy with rfl | hxy
  · rfl
  · rcases hyx with rfl | hyx
    · rfl
    · exact (lexLt_irrefl x (lexLt_trans hxy hyx)).elim

theorem lexLt_of_lexLe_of_ne {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : lexLe x y) (hne : x ≠ y) : lexLt x y := by
  rcases hxy with rfl | hlt
  · exact (hne rfl).elim
  · exact hlt

/-- **Lexicographic separation theorem (`main.tex:383-395`)**: if `a` is strictly
lexicographically greater than every point of a finite set `S`, then `a ∉ conv(S)`. This
justifies why Algorithm 1 (`AlgBB`) inserts every point `a_k` (`k ≥ d + 2`) strictly outside the
previously constructed convex hull. -/
theorem notMem_convexHull_of_lexLt {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)}
    (hlex : ∀ p ∈ S, lexLt p a) :
    a ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
  intro ha
  rw [Finset.mem_convexHull] at ha
  rcases ha with ⟨w, hw0, hw1, hcm⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  -- By strong induction on coordinate `r < d`, every `p ∈ S` with `w p > 0` agrees with `a` on
  -- all coordinates `0, …, r - 1`.
  have hprefix : ∀ (r : ℕ), r ≤ d → ∀ p ∈ S, 0 < w p → ∀ j : Fin d, j.val < r → p j = a j := by
    intro r
    induction r with
    | zero => intro _ _ _ _ j hj; omega
    | succ m ih =>
      intro hm p hp hwp j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact ih (Nat.le_of_succ_le hm) p hp hwp j hlt
      · have hj_eq : j = ⟨m, hm⟩ := Fin.ext heq
        subst hj_eq
        have hle_all : ∀ q ∈ S, 0 < w q → q ⟨m, hm⟩ ≤ a ⟨m, hm⟩ := by
          intro q hq hwq
          rcases hlex q hq with ⟨k, hkeq, hklt⟩
          rcases lt_trichotomy k ⟨m, hm⟩ with hk_lt | rfl | hk_gt
          · have hprev := ih (Nat.le_of_succ_le hm) q hq hwq k hk_lt
            exact (ne_of_lt hklt hprev).elim
          · exact le_of_lt hklt
          · exact le_of_eq (hkeq ⟨m, hm⟩ hk_gt)
        have hsum_eq : ∑ q ∈ S, w q * (a ⟨m, hm⟩ - q ⟨m, hm⟩) = 0 := by
          have hcoord : ∑ q ∈ S, w q * q ⟨m, hm⟩ = a ⟨m, hm⟩ := by
            have := congrFun (congrArg WithLp.ofLp hcm) ⟨m, hm⟩
            simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using this
          calc
            ∑ q ∈ S, w q * (a ⟨m, hm⟩ - q ⟨m, hm⟩)
                = (∑ q ∈ S, w q) * a ⟨m, hm⟩ - ∑ q ∈ S, w q * q ⟨m, hm⟩ := by
                  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
            _ = 1 * a ⟨m, hm⟩ - a ⟨m, hm⟩ := by rw [hw1, hcoord]
            _ = 0 := by ring
        have hterm0 : w p * (a ⟨m, hm⟩ - p ⟨m, hm⟩) = 0 := by
          have hnonneg : ∀ q ∈ S, 0 ≤ w q * (a ⟨m, hm⟩ - q ⟨m, hm⟩) := by
            intro q hq
            rcases eq_or_lt_of_le (hw0 q hq) with h0 | hpos
            · simp [← h0]
            · exact mul_nonneg (le_of_lt hpos) (sub_nonneg.mpr (hle_all q hq hpos))
          exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq p hp
        have hdiff0 : a ⟨m, hm⟩ - p ⟨m, hm⟩ = 0 :=
          (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwp)
        linarith
  have hex_pos : ∃ p ∈ S, 0 < w p := by
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ p ∈ S, w p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ le_antisymm (hnone p hp) (hw0 p hp)
    linarith
  rcases hex_pos with ⟨p, hp, hwp⟩
  have hpa : p = a := by
    ext k
    exact hprefix d (le_refl d) p hp hwp k k.isLt
  rw [hpa] at hp
  exact lexLt_irrefl a (hlex a hp)

end LexOrder

end Papers.arxiv_1206_7067
