module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Luo, "An Invariant of Algebraic
   Curves from the Pascal Theorem", arXiv:1201.1344 (v1), https://arxiv.org/abs/1201.1344.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus

import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Projective Plane Foundations, Point-Line Duality, and Plane Curve Line Restrictions

This module formalizes under standard Lean axioms the projective-geometric preliminaries,
point-line duality, planar figure duality, non-concurrent line triangles, and algebraic plane
curve line-component and line-restriction foundations from Zhongxuan Luo, *"An Invariant of
Algebraic Curves from the Pascal Theorem"*, `arXiv:1201.1344v1`.

Working over an arbitrary field `K` on the projective plane `ℙ K (Fin 3 → K)`, we establish:

## Main declarations

- **Affine chart embedding and projective plane duality**:
  - `Papers.arxiv_1201_1344.affineToProj`, `Papers.arxiv_1201_1344.affineToProj_eq_iff`,
    `Papers.arxiv_1201_1344.affineToProj_injective`,
    `Papers.arxiv_1201_1344.mk_eq_affineToProj`,
    `Papers.arxiv_1201_1344.eq_affineToProj_of_rep_two_ne_zero`: standard affine embedding
    `(x, y) ↦ [x : y : 1]` and dehomogenization on `x₃ ≠ 0`.
  - `Papers.arxiv_1201_1344.dualLine`, `Papers.arxiv_1201_1344.mem_dualLine_iff`,
    `Papers.arxiv_1201_1344.mem_dualLine_comm`, `Papers.arxiv_1201_1344.dualLine_injective`,
    `Papers.arxiv_1201_1344.finrank_submodule_dualLine`: point-line duality via vanishing dot
    product on `ℙ K (Fin 3 → K)`.
  - `Papers.arxiv_1201_1344.IsConcurrent`,
    `Papers.arxiv_1201_1344.isConcurrent_triple_iff_det_eq_zero`,
    `Papers.arxiv_1201_1344.isCollinear_triple_iff_det_eq_zero`,
    `Papers.arxiv_1201_1344.isCollinear_triple_iff_isConcurrent_triple`: determinant criteria and
    two-dimensional principle of duality between collinearity and concurrency.
  - `Papers.arxiv_1201_1344.cross3`, `Papers.arxiv_1201_1344.joinLine`,
    `Papers.arxiv_1201_1344.meetPoint`,
    `Papers.arxiv_1201_1344.triangle_joinLines_and_not_isCollinear`,
    `Papers.arxiv_1201_1344.linearIndependent_reps_of_not_isConcurrent`: join lines `(u, v)`,
    intersection points `<a, b>`, and non-concurrent line triangles.
  - `Papers.arxiv_1201_1344.PlanarFigure`, `Papers.arxiv_1201_1344.PlanarFigure.dual`,
    `Papers.arxiv_1201_1344.PlanarFigure.Incident`,
    `Papers.arxiv_1201_1344.PlanarFigure.incident_dual_iff`,
    `Papers.arxiv_1201_1344.PlanarFigure.collinear_points_iff_concurrent_dual_lines`,
    `Papers.arxiv_1201_1344.PlanarFigure.ofTriangle`,
    `Papers.arxiv_1201_1344.PlanarFigure.coordTriangle`: planar projective figures, dual figures
    `Δ^*`, dual incidence, and non-degenerate triangle planar figures.
- **Projective plane curves, line components, and line restrictions**:
  - `Papers.arxiv_1201_1344.curveZeroLocus`, `Papers.arxiv_1201_1344.curveZeroLocus_mul`,
    `Papers.arxiv_1201_1344.curveZeroLocus_eq_complexProjectiveZeroLocus`: homogeneous plane
    curve zero loci in `ℙ K (Fin 3 → K)`.
  - `Papers.arxiv_1201_1344.linePoly`, `Papers.arxiv_1201_1344.curveZeroLocus_linePoly`,
    `Papers.arxiv_1201_1344.IsLineComponent`,
    `Papers.arxiv_1201_1344.isLineComponent_iff_linearForm_dvd`: homogeneous linear forms of dual
    lines and divisibility characterization of line components.
  - `Papers.arxiv_1201_1344.restrictToLine`,
    `Papers.arxiv_1201_1344.isHomogeneous_restrictToLine`,
    `Papers.arxiv_1201_1344.eval_restrictToLine`,
    `Papers.arxiv_1201_1344.restrictToLine_eq_zero_iff_isLineComponent`: two-parameter linear
    restriction of a plane polynomial to a projective line and equivalence between identical
    vanishing on `(u, v)` and `IsLineComponent (joinLine huv) F`.

## Source correspondence

Citing `Invariant_Luo_Final.tex` (lines 81–261):

- Section 1 (lines 83–92, 159–170): projective plane curves `curveZeroLocus`, `linePoly`,
  `IsLineComponent`, `restrictToLine`, `restrictToLine_eq_zero_iff_isLineComponent`.
- Section 2 (lines 188–255): affine coordinates and dehomogenization (`affineToProj`,
  `mk_eq_affineToProj`, `eq_affineToProj_of_rep_two_ne_zero`); point-line duality and determinant
  criteria (`dualLine`, `mem_dualLine_comm`, `IsConcurrent`, `isConcurrent_triple_iff_det_eq_zero`,
  `isCollinear_triple_iff_det_eq_zero`, `isCollinear_triple_iff_isConcurrent_triple`);
  Definition 2.1 (lines 229–234): `PlanarFigure`, `PlanarFigure.dual`, `PlanarFigure.Incident`,
  `PlanarFigure.ofTriangle`, `not_isConcurrent_coordPoints`, `PlanarFigure.coordTriangle`.
- Section 3 opening notation (lines 256–261): join lines `a = (u, v)` (`joinLine`), intersection
  points `u = <a, b>` (`meetPoint`), and non-concurrent line triangles
  (`pairwise_ne_of_not_isConcurrent`, `triangle_vertices_notMem_opposite`,
  `triangle_vertices_pairwise_ne`, `triangle_joinLines_and_not_isCollinear`,
  `linearIndependent_reps_of_not_isConcurrent`).

## Formalization notes

None in the sections formalized in this module.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_1201_1344

section ProjectiveDuality

variable {K : Type*} [Field K]

/-- Nonzero witness for affine homogeneous coordinate vector `![x, y, 1]`. -/
theorem affineVec_ne_zero (x y : K) : (![x, y, 1] : Fin 3 → K) ≠ 0 := by
  intro h
  have h2 := congrFun h (2 : Fin 3)
  simp at h2

/-- Standard affine embedding `(x, y) ↦ [x : y : 1]` of `K × K` into the projective plane
`ℙ K (Fin 3 → K)`. -/
@[expose] def affineToProj (x y : K) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![x, y, 1] (affineVec_ne_zero x y)

/-- Unfolding equation for `affineToProj`. -/
theorem affineToProj_def (x y : K) :
    affineToProj x y = Projectivization.mk K ![x, y, 1] (affineVec_ne_zero x y) := by
  rfl

/-- Two affine coordinate pairs map to the same projective point if and only if they are equal. -/
@[grind =]
theorem affineToProj_eq_iff {x₁ y₁ x₂ y₂ : K} :
    affineToProj x₁ y₁ = affineToProj x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  rw [affineToProj_def, affineToProj_def, Projectivization.mk_eq_mk_iff']
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨1, by simp [hx, hy]⟩⟩
  have hc1 : c = 1 := by simpa using congrFun hc (2 : Fin 3)
  subst hc1
  exact ⟨by simpa using (congrFun hc (0 : Fin 3)).symm,
    by simpa using (congrFun hc (1 : Fin 3)).symm⟩

/-- The uncurried affine chart embedding `(x, y) ↦ affineToProj x y` is injective. -/
theorem affineToProj_injective :
    Function.Injective (Function.uncurry (affineToProj (K := K))) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  simpa [Function.uncurry, affineToProj_eq_iff] using h

/-- A projective point `[x₁ : x₂ : x₃]` with `x₃ ≠ 0` equals `affineToProj (x₁ / x₃) (x₂ / x₃)`. -/
theorem mk_eq_affineToProj {v : Fin 3 → K} (hv : v ≠ 0) (hv2 : v 2 ≠ 0) :
    Projectivization.mk K v hv = affineToProj (v 0 / v 2) (v 1 / v 2) := by
  rw [affineToProj_def, Projectivization.mk_eq_mk_iff']
  refine ⟨v 2, funext fun i ↦ ?_⟩
  fin_cases i <;> simp [mul_div_cancel₀ _ hv2]

/-- Any projective point `p` with `p.rep 2 ≠ 0` is represented in affine coordinates as
`affineToProj (p.rep 0 / p.rep 2) (p.rep 1 / p.rep 2)`. -/
theorem eq_affineToProj_of_rep_two_ne_zero {p : ℙ K (Fin 3 → K)} (hp : p.rep 2 ≠ 0) :
    p = affineToProj (p.rep 0 / p.rep 2) (p.rep 1 / p.rep 2) := by
  conv_lhs => rw [← p.mk_rep]
  exact mk_eq_affineToProj p.rep_ne_zero hp

/-- The projective line dual to `L : ℙ K (Fin 3 → K)`, consisting of all points `p` whose
underlying 1-dimensional subspace is orthogonal under `dotProduct` to `L.submodule`. -/
def dualLine (L : ℙ K (Fin 3 → K)) : Projectivization.Subspace K (Fin 3 → K) where
  carrier := {p | ∀ w ∈ L.submodule, ∀ v ∈ p.submodule, dotProduct w v = 0}
  mem_add' v₁ v₂ hv₁ hv₂ _ h₁ h₂ w hw u hu := by
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [smul_add, dotProduct_add]
    have hc₁ : c • v₁ ∈ (Projectivization.mk K v₁ hv₁).submodule := by
      rw [Projectivization.submodule_mk]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v₁)
    have hc₂ : c • v₂ ∈ (Projectivization.mk K v₂ hv₂).submodule := by
      rw [Projectivization.submodule_mk]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v₂)
    rw [h₁ w hw _ hc₁, h₂ w hw _ hc₂, add_zero]

/-- Unfolding the carrier of `dualLine`. -/
theorem dualLine_def (L : ℙ K (Fin 3 → K)) :
    (dualLine L : Set (ℙ K (Fin 3 → K))) =
      {p | ∀ w ∈ L.submodule, ∀ v ∈ p.submodule, dotProduct w v = 0} := by
  rfl

/-- A point `p` lies on `dualLine L` if and only if `dotProduct L.rep p.rep = 0`. -/
@[simp, grind =]
theorem mem_dualLine_iff {L p : ℙ K (Fin 3 → K)} :
    p ∈ dualLine L ↔ dotProduct L.rep p.rep = 0 := by
  change (∀ w ∈ L.submodule, ∀ v ∈ p.submodule, dotProduct w v = 0) ↔ _
  rw [L.submodule_eq, p.submodule_eq]
  simp only [Submodule.mem_span_singleton, forall_exists_index, forall_apply_eq_imp_iff,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  refine ⟨fun h ↦ by simpa using h 1 1, fun h a b ↦ by rw [h, mul_zero, mul_zero]⟩

/-- Coordinate criterion for incidence `mk K v hv ∈ dualLine L`. -/
theorem mk_mem_dualLine_iff {L : ℙ K (Fin 3 → K)} {v : Fin 3 → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ dualLine L ↔ dotProduct L.rep v = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [mem_dualLine_iff, ← hc, Units.smul_def, dotProduct_smul, smul_eq_mul, mul_eq_zero,
    or_iff_right c.ne_zero]

/-- Coordinate criterion for incidence `p ∈ dualLine (mk K w hw)`. -/
theorem mem_dualLine_mk_iff {w : Fin 3 → K} (hw : w ≠ 0) {p : ℙ K (Fin 3 → K)} :
    p ∈ dualLine (Projectivization.mk K w hw) ↔ dotProduct w p.rep = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K w hw
  rw [mem_dualLine_iff, ← hc, Units.smul_def, smul_dotProduct, smul_eq_mul, mul_eq_zero,
    or_iff_right c.ne_zero]

/-- Homogeneous coordinate criterion for incidence `mk K v hv ∈ dualLine (mk K w hw)`. -/
theorem mk_mem_dualLine_mk_iff {w v : Fin 3 → K} (hw : w ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ dualLine (Projectivization.mk K w hw) ↔ dotProduct w v = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [mem_dualLine_mk_iff hw, ← hc, Units.smul_def, dotProduct_smul, smul_eq_mul, mul_eq_zero,
    or_iff_right c.ne_zero]

/-- Symmetry of projective point-line duality: `p ∈ dualLine L ↔ L ∈ dualLine p`. -/
theorem mem_dualLine_comm {L p : ℙ K (Fin 3 → K)} :
    p ∈ dualLine L ↔ L ∈ dualLine p := by
  rw [mem_dualLine_iff, mem_dualLine_iff, dotProduct_comm]

private def dotLinearForm (w : Fin 3 → K) : (Fin 3 → K) →ₗ[K] K where
  toFun v := dotProduct w v
  map_add' := dotProduct_add w
  map_smul' c v := by simp [dotProduct_smul]

private lemma submodule_dualLine_eq_ker (L : ℙ K (Fin 3 → K)) :
    (dualLine L).submodule = LinearMap.ker (dotLinearForm L.rep) := by
  ext v
  by_cases hv : v = 0
  · subst hv; simp
  · rw [Projectivization.Subspace.mem_submodule_iff _ hv, mk_mem_dualLine_iff hv,
      LinearMap.mem_ker, dotLinearForm]
    rfl

/-- Membership of any vector `v : Fin 3 → K` in `(dualLine L).submodule` is equivalent to
`dotProduct L.rep v = 0`. -/
theorem mem_submodule_dualLine_iff {L : ℙ K (Fin 3 → K)} {v : Fin 3 → K} :
    v ∈ (dualLine L).submodule ↔ dotProduct L.rep v = 0 := by
  rw [submodule_dualLine_eq_ker, LinearMap.mem_ker]
  rfl

/-- Every projective line `dualLine L` in `ℙ K (Fin 3 → K)` corresponds to a 2-dimensional
vector subspace of `Fin 3 → K`. -/
theorem finrank_submodule_dualLine (L : ℙ K (Fin 3 → K)) :
    Module.finrank K (dualLine L).submodule = 2 := by
  rw [submodule_dualLine_eq_ker]
  have hsurj : Function.Surjective (dotLinearForm L.rep) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp L.rep_ne_zero
    intro c
    refine ⟨Pi.single i (c / L.rep i), ?_⟩
    simp [dotLinearForm, mul_div_cancel₀ _ hi]
  have hrng : Module.finrank K (LinearMap.range (dotLinearForm L.rep)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hsum := LinearMap.finrank_range_add_finrank_ker (dotLinearForm L.rep)
  rw [hrng, Module.finrank_fin_fun] at hsum
  omega

/-- Projective duality `L ↦ dualLine L` is injective on `ℙ K (Fin 3 → K)`. -/
theorem dualLine_injective : Function.Injective (dualLine (K := K)) := by
  intro L₁ L₂ h
  have hsub : ∀ v : Fin 3 → K, dotProduct L₁.rep v = 0 ↔ dotProduct L₂.rep v = 0 := fun v ↦ by
    simp only [← mem_submodule_dualLine_iff, h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp L₁.rep_ne_zero
  have hrel : ∀ j : Fin 3, L₂.rep j = (L₂.rep i / L₁.rep i) * L₁.rep j := fun j ↦ by
    let v : Fin 3 → K := (L₁.rep j) • Pi.single i 1 - (L₁.rep i) • Pi.single j 1
    have hv₁ : dotProduct L₁.rep v = 0 := by simp [v, mul_comm]
    have hv₂ : dotProduct L₂.rep v = 0 := (hsub v).mp hv₁
    simp only [v, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul,
      sub_eq_zero] at hv₂
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    exact by linear_combination -hv₂
  have hrep : (L₂.rep i / L₁.rep i) • L₁.rep = L₂.rep := funext fun j ↦ (hrel j).symm
  rw [← L₁.mk_rep, ← L₂.mk_rep, eq_comm, Projectivization.mk_eq_mk_iff']
  exact ⟨L₂.rep i / L₁.rep i, hrep⟩

/-- A set `S` of projective lines in `ℙ K (Fin 3 → K)` is concurrent if there exists a point `p`
lying on `dualLine l` for every `l ∈ S`. -/
def IsConcurrent (S : Set (ℙ K (Fin 3 → K))) : Prop :=
  ∃ p : ℙ K (Fin 3 → K), ∀ l ∈ S, p ∈ dualLine l

/-- Unfolding equation for `IsConcurrent`. -/
theorem isConcurrent_def (S : Set (ℙ K (Fin 3 → K))) :
    IsConcurrent S = ∃ p : ℙ K (Fin 3 → K), ∀ l ∈ S, p ∈ dualLine l := by
  rfl

/-- Membership-level unfolding equivalence for `IsConcurrent`. -/
@[grind =]
theorem isConcurrent_iff {S : Set (ℙ K (Fin 3 → K))} :
    IsConcurrent S ↔ ∃ p : ℙ K (Fin 3 → K), ∀ l ∈ S, p ∈ dualLine l :=
  Iff.rfl

/-- Three projective lines `a, b, c` are concurrent if and only if the `3 × 3` determinant of their
homogeneous representatives vanishes. -/
theorem isConcurrent_triple_iff_det_eq_zero {a b c : ℙ K (Fin 3 → K)} :
    IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))) ↔
      Matrix.det (Matrix.of ![a.rep, b.rep, c.rep]) = 0 := by
  rw [isConcurrent_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.rep, p.rep_ne_zero, ?_⟩, fun ⟨v, hv, hmul⟩ ↦ ?_⟩
  · ext i
    fin_cases i
    · simpa [Matrix.mulVec] using hp a (by simp)
    · simpa [Matrix.mulVec] using hp b (by simp)
    · simpa [Matrix.mulVec] using hp c (by simp)
  · refine ⟨Projectivization.mk K v hv, fun l hl ↦ ?_⟩
    rcases hl with rfl | rfl | rfl
    · exact (mk_mem_dualLine_iff hv).mpr (by simpa [Matrix.mulVec] using congrFun hmul 0)
    · exact (mk_mem_dualLine_iff hv).mpr (by simpa [Matrix.mulVec] using congrFun hmul 1)
    · exact (mk_mem_dualLine_iff hv).mpr (by simpa [Matrix.mulVec] using congrFun hmul 2)

/-- Three points `u, v, w` in `ℙ K (Fin 3 → K)` are collinear if and only if the `3 × 3`
determinant of their homogeneous representatives vanishes. -/
theorem isCollinear_triple_iff_det_eq_zero {u v w : ℙ K (Fin 3 → K)} :
    Projectivization.IsCollinear ({u, v, w} : Set (ℙ K (Fin 3 → K))) ↔
      Matrix.det (Matrix.of ![u.rep, v.rep, w.rep]) = 0 := by
  refine ⟨fun ⟨M, _, hM2, hsub⟩ ↦ ?_, fun hdet ↦ ?_⟩
  · rw [← Matrix.exists_vecMul_eq_zero_iff]
    by_contra! hli
    have hlin : LinearIndependent K ![u.rep, v.rep, w.rep] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g = 0 := by
        by_contra hg0
        exact hli g hg0 (funext fun j ↦ by
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hg j)
      exact fun i ↦ congrFun h0 i
    have hspan : Submodule.span K (Set.range ![u.rep, v.rep, w.rep]) ≤ M.submodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact (M.mem_submodule_iff u.rep_ne_zero).mpr (by simpa using hsub (by simp))
      · exact (M.mem_submodule_iff v.rep_ne_zero).mpr (by simpa using hsub (by simp))
      · exact (M.mem_submodule_iff w.rep_ne_zero).mpr (by simpa using hsub (by simp))
    have h3 : 3 ≤ Module.finrank K M.submodule := by
      calc 3 = Module.finrank K (Submodule.span K (Set.range ![u.rep, v.rep, w.rep])) := by
            simp [finrank_span_eq_card hlin]
        _ ≤ Module.finrank K M.submodule := Submodule.finrank_mono hspan
    omega
  · obtain ⟨l, hl, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let L : ℙ K (Fin 3 → K) := Projectivization.mk K l hl
    refine ⟨dualLine L, inferInstance, (finrank_submodule_dualLine L).le, fun p hp ↦ ?_⟩
    rcases hp with rfl | rfl | rfl
    · exact (mem_dualLine_mk_iff hl).mpr
        (by rw [dotProduct_comm]; simpa [Matrix.mulVec] using congrFun hmul 0)
    · exact (mem_dualLine_mk_iff hl).mpr
        (by rw [dotProduct_comm]; simpa [Matrix.mulVec] using congrFun hmul 1)
    · exact (mem_dualLine_mk_iff hl).mpr
        (by rw [dotProduct_comm]; simpa [Matrix.mulVec] using congrFun hmul 2)

/-- Homogeneous coordinate determinant criterion for collinearity of three points `[x], [y], [z]`.
-/
theorem isCollinear_triple_mk_iff {x y z : Fin 3 → K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    Projectivization.IsCollinear
        ({Projectivization.mk K x hx, Projectivization.mk K y hy,
          Projectivization.mk K z hz} : Set (ℙ K (Fin 3 → K))) ↔
      Matrix.det (Matrix.of ![x, y, z]) = 0 := by
  rw [isCollinear_triple_iff_det_eq_zero]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep K y hy
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K z hz
  rw [← ha, ← hb, ← hc]
  have hrow : Matrix.of ![a • x, b • y, c • z] =
      Matrix.diagonal ![(a : K), (b : K), (c : K)] * Matrix.of ![x, y, z] := by
    ext i j
    fin_cases i <;> simp [Units.smul_def]
  rw [hrow, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
  simp [a.ne_zero, b.ne_zero, c.ne_zero]

/-- Two-dimensional principle of duality: three points in `ℙ K (Fin 3 → K)` are collinear if and
only if their dual lines are concurrent. -/
theorem isCollinear_triple_iff_isConcurrent_triple {u v w : ℙ K (Fin 3 → K)} :
    Projectivization.IsCollinear ({u, v, w} : Set (ℙ K (Fin 3 → K))) ↔
      IsConcurrent ({u, v, w} : Set (ℙ K (Fin 3 → K))) := by
  rw [isCollinear_triple_iff_det_eq_zero, isConcurrent_triple_iff_det_eq_zero]

/-- Explicit 3D vector cross product on `Fin 3 → K`. -/
def cross3 (x y : Fin 3 → K) : Fin 3 → K :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- Unfolding equation for `cross3`. -/
theorem cross3_def (x y : Fin 3 → K) :
    cross3 x y = ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0] := by
  rfl

private lemma cross3_eq_crossProduct (x y : Fin 3 → K) : cross3 x y = crossProduct x y :=
  rfl

/-- Two vectors `x, y : Fin 3 → K` have nonzero 3D cross product if and only if they are linearly
independent over `K`. -/
theorem cross3_ne_zero_iff_linearIndependent {x y : Fin 3 → K} :
    cross3 x y ≠ 0 ↔ LinearIndependent K ![x, y] :=
  crossProduct_ne_zero_iff_linearIndependent

/-- The projective line `joinLine hpq : ℙ K (Fin 3 → K)` joining two distinct points `p ≠ q`,
represented in dual homogeneous coordinates by `cross3 p.rep q.rep`. -/
noncomputable def joinLine {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K (cross3 p.rep q.rep)
    (cross3_ne_zero_iff_linearIndependent.mpr
      (Projectivization.linearIndependent_pair_iff_ne.mpr hpq))

/-- Explicit coordinate formula for `joinLine` on `Projectivization.mk` representatives. -/
theorem joinLine_mk {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) :
    joinLine huv = Projectivization.mk K (cross3 u v) (by
      rw [cross3_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff' hu]
      intro a ha
      apply huv
      rw [eq_comm, Projectivization.mk_eq_mk_iff']
      exact ⟨a, ha⟩) := by
  rw [joinLine, Projectivization.mk_eq_mk_iff']
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  refine ⟨(a : K) * (b : K), ?_⟩
  rw [← ha, ← hb, cross3_eq_crossProduct, cross3_eq_crossProduct, Units.smul_def, Units.smul_def,
    LinearMap.map_smul₂, LinearMap.map_smul, smul_smul]

/-- The first endpoint `p` lies on `dualLine (joinLine hpq)`. -/
theorem left_mem_dualLine_joinLine {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q) :
    p ∈ dualLine (joinLine hpq) := by
  rw [joinLine, mem_dualLine_mk_iff, dotProduct_comm, cross3_eq_crossProduct]
  exact dot_self_cross p.rep q.rep

/-- The second endpoint `q` lies on `dualLine (joinLine hpq)`. -/
theorem right_mem_dualLine_joinLine {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q) :
    q ∈ dualLine (joinLine hpq) := by
  rw [joinLine, mem_dualLine_mk_iff, dotProduct_comm, cross3_eq_crossProduct]
  exact dot_cross_self p.rep q.rep

/-- Symmetry of the join line: `joinLine hpq = joinLine hpq.symm`. -/
theorem joinLine_comm {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q) :
    joinLine hpq = joinLine hpq.symm := by
  rw [joinLine, joinLine, Projectivization.mk_eq_mk_iff']
  refine ⟨-1, ?_⟩
  rw [cross3_eq_crossProduct, cross3_eq_crossProduct, neg_one_smul, cross_anticomm]

/-- Uniqueness of the join line: any line `L` containing two distinct points `p ≠ q` equals
`joinLine hpq`. -/
theorem eq_joinLine_of_mem {p q L : ℙ K (Fin 3 → K)} (hpq : p ≠ q)
    (hp : p ∈ dualLine L) (hq : q ∈ dualLine L) :
    L = joinLine hpq := by
  apply dualLine_injective
  apply Projectivization.Subspace.submodule.injective
  refine Projectivization.line_unique hpq (dualLine L).submodule
    (dualLine (joinLine hpq)).submodule (finrank_submodule_dualLine L)
    (finrank_submodule_dualLine (joinLine hpq)) ?_ ?_ ?_ ?_
  · simpa only [Submodule.projectivization,
      Projectivization.Subspace.submodule.symm_apply_apply] using hp
  · simpa only [Submodule.projectivization,
      Projectivization.Subspace.submodule.symm_apply_apply] using hq
  · simpa only [Submodule.projectivization,
      Projectivization.Subspace.submodule.symm_apply_apply] using left_mem_dualLine_joinLine hpq
  · simpa only [Submodule.projectivization,
      Projectivization.Subspace.submodule.symm_apply_apply] using right_mem_dualLine_joinLine hpq

/-- The underlying subspace of `dualLine (joinLine hpq)` is `Subspace.span {p, q}`. -/
theorem dualLine_joinLine_eq_span {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q) :
    dualLine (joinLine hpq) = Projectivization.Subspace.span {p, q} := by
  have hle : Projectivization.Subspace.span {p, q} ≤ dualLine (joinLine hpq) := by
    rw [Projectivization.Subspace.span_le_subspace_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨left_mem_dualLine_joinLine hpq, right_mem_dualLine_joinLine hpq⟩
  apply Projectivization.Subspace.submodule.injective
  have hsub_le : Submodule.span K {p.rep, q.rep} ≤
      (Projectivization.Subspace.span {p, q}).submodule := by
    rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · refine ((Projectivization.Subspace.span {p, q}).mem_submodule_iff p.rep_ne_zero).mpr ?_
      rw [p.mk_rep]
      exact Projectivization.Subspace.subset_span _ (by simp)
    · refine ((Projectivization.Subspace.span {p, q}).mem_submodule_iff q.rep_ne_zero).mpr ?_
      rw [q.mk_rep]
      exact Projectivization.Subspace.subset_span _ (by simp)
  have hli : LinearIndependent K ![p.rep, q.rep] :=
    Projectivization.linearIndependent_pair_iff_ne.mpr hpq
  have hfr : Module.finrank K (Submodule.span K {p.rep, q.rep}) = 2 := by
    rw [← Matrix.range_cons_cons_empty p.rep q.rep ![], finrank_span_eq_card hli]
    simp
  have hle' : (Projectivization.Subspace.span {p, q}).submodule ≤
      (dualLine (joinLine hpq)).submodule :=
    Projectivization.Subspace.submodule.monotone hle
  have heq : Submodule.span K {p.rep, q.rep} = (dualLine (joinLine hpq)).submodule :=
    Submodule.eq_of_le_of_finrank_eq (hsub_le.trans hle')
      (hfr.trans (finrank_submodule_dualLine (joinLine hpq)).symm)
  exact le_antisymm (heq ▸ hsub_le) hle'

/-- For `p ≠ q`, the underlying vector submodule of `dualLine (joinLine hpq)` is spanned by
`p.rep` and `q.rep`. -/
theorem submodule_dualLine_joinLine {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q) :
    (dualLine (joinLine hpq)).submodule = Submodule.span K {p.rep, q.rep} := by
  have hli : LinearIndependent K ![p.rep, q.rep] :=
    Projectivization.linearIndependent_pair_iff_ne.mpr hpq
  exact Projectivization.line_unique' p.rep_ne_zero q.rep_ne_zero hli
    (dualLine (joinLine hpq)).submodule (finrank_submodule_dualLine _)
    (by simpa [Submodule.projectivization] using left_mem_dualLine_joinLine hpq)
    (by simpa [Submodule.projectivization] using right_mem_dualLine_joinLine hpq)

/-- A point `r` lies on `dualLine (joinLine hpq)` if and only if `{p, q, r}` is collinear. -/
theorem mem_dualLine_joinLine_iff_isCollinear {p q r : ℙ K (Fin 3 → K)} (hpq : p ≠ q) :
    r ∈ dualLine (joinLine hpq) ↔
      Projectivization.IsCollinear ({p, q, r} : Set (ℙ K (Fin 3 → K))) := by
  rw [joinLine, mem_dualLine_mk_iff, isCollinear_triple_iff_det_eq_zero, cross3_eq_crossProduct,
    dotProduct_comm, ← triple_product_permutation, ← triple_product_permutation,
    triple_product_eq_det]
  rfl

/-- The intersection point `<a, b>` of two distinct projective lines `a ≠ b`, defined dually as
`joinLine hab`. -/
noncomputable def meetPoint {a b : ℙ K (Fin 3 → K)} (hab : a ≠ b) : ℙ K (Fin 3 → K) :=
  joinLine hab

/-- Unfolding equation `meetPoint hab = joinLine hab`. -/
theorem meetPoint_def {a b : ℙ K (Fin 3 → K)} (hab : a ≠ b) :
    meetPoint hab = joinLine hab := by
  rfl

/-- `meetPoint hab` lies on the first line `a`. -/
theorem meetPoint_mem_left {a b : ℙ K (Fin 3 → K)} (hab : a ≠ b) :
    meetPoint hab ∈ dualLine a :=
  mem_dualLine_comm.mp (left_mem_dualLine_joinLine hab)

/-- `meetPoint hab` lies on the second line `b`. -/
theorem meetPoint_mem_right {a b : ℙ K (Fin 3 → K)} (hab : a ≠ b) :
    meetPoint hab ∈ dualLine b :=
  mem_dualLine_comm.mp (right_mem_dualLine_joinLine hab)

/-- Symmetry of line intersection: `meetPoint hab = meetPoint hab.symm`. -/
theorem meetPoint_comm {a b : ℙ K (Fin 3 → K)} (hab : a ≠ b) :
    meetPoint hab = meetPoint hab.symm :=
  joinLine_comm hab

/-- Uniqueness of line intersection: any point `p` lying on two distinct lines `a ≠ b` equals
`meetPoint hab`. -/
theorem eq_meetPoint_of_mem {a b p : ℙ K (Fin 3 → K)} (hab : a ≠ b)
    (ha : p ∈ dualLine a) (hb : p ∈ dualLine b) :
    p = meetPoint hab :=
  eq_joinLine_of_mem hab (mem_dualLine_comm.mp ha) (mem_dualLine_comm.mp hb)

/-- Every projective line `a` in `ℙ K (Fin 3 → K)` is the join of two distinct points represented
by linearly independent vectors `u, v`. -/
theorem exists_joinLine_eq (a : ℙ K (Fin 3 → K)) :
    ∃ (u v : Fin 3 → K) (hu : u ≠ 0) (hv : v ≠ 0)
      (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv),
      a = joinLine huv := by
  let b := Module.finBasisOfFinrankEq K (dualLine a).submodule (finrank_submodule_dualLine a)
  let u : Fin 3 → K := b 0
  let v : Fin 3 → K := b 1
  have hli_sub : LinearIndependent K (b ∘ ![0, 1]) :=
    b.linearIndependent.comp ![0, 1] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)
  have hli : LinearIndependent K ![u, v] := by
    have := hli_sub.map' (dualLine a).submodule.subtype (Submodule.ker_subtype _)
    convert this using 1
    ext i
    fin_cases i <;> rfl
  have hu : u ≠ 0 := hli.ne_zero 0
  have hv : v ≠ 0 := hli.ne_zero 1
  have huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv := by
    rw [ne_eq, Projectivization.mk_eq_mk_iff']
    rintro ⟨c, hc⟩
    exact hli.ne_zero 0 (by
      have h0 : (1 : K) • u + (-c) • v = 0 := by
        rw [one_smul, ← hc, neg_smul, add_neg_cancel]
      have hg := Fintype.linearIndependent_iff.mp hli ![1, -c] (by
        simpa [Fin.sum_univ_two] using h0) 0
      simp at hg)
  refine ⟨u, v, hu, hv, huv, eq_joinLine_of_mem huv ?_ ?_⟩
  · exact (Projectivization.Subspace.mem_submodule_iff (dualLine a) hu).mp (b 0).2
  · exact (Projectivization.Subspace.mem_submodule_iff (dualLine a) hv).mp (b 1).2

/-- Any two lines in `ℙ K (Fin 3 → K)` are concurrent. -/
theorem isConcurrent_pair (a b : ℙ K (Fin 3 → K)) :
    IsConcurrent ({a, b} : Set (ℙ K (Fin 3 → K))) := by
  by_cases hab : a = b
  · subst hab
    obtain ⟨u, _, hu, _, _, rfl⟩ := exists_joinLine_eq a
    exact ⟨Projectivization.mk K u hu, fun l hl ↦ by
      simp only [Set.pair_eq_singleton, Set.mem_singleton_iff] at hl
      subst hl
      exact left_mem_dualLine_joinLine _⟩
  · refine ⟨meetPoint hab, fun l hl ↦ ?_⟩
    rcases hl with rfl | rfl
    · exact meetPoint_mem_left hab
    · exact meetPoint_mem_right hab

/-- Three non-concurrent lines `a, b, c` are pairwise distinct. -/
theorem pairwise_ne_of_not_isConcurrent {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨?_, ?_, ?_⟩
  · intro hab
    subst hab
    obtain ⟨p, hp⟩ := isConcurrent_pair a c
    exact hnc ⟨p, fun l hl ↦ by
      rcases hl with rfl | rfl | rfl
      · exact hp _ (Set.mem_insert _ _)
      · exact hp _ (Set.mem_insert _ _)
      · exact hp _ (Set.mem_insert_of_mem _ rfl)⟩
  · intro hbc
    subst hbc
    obtain ⟨p, hp⟩ := isConcurrent_pair a b
    exact hnc ⟨p, fun l hl ↦ by
      rcases hl with rfl | rfl | rfl
      · exact hp _ (Set.mem_insert _ _)
      · exact hp _ (Set.mem_insert_of_mem _ rfl)
      · exact hp _ (Set.mem_insert_of_mem _ rfl)⟩
  · intro hca
    subst hca
    obtain ⟨p, hp⟩ := isConcurrent_pair c b
    exact hnc ⟨p, fun l hl ↦ by
      rcases hl with rfl | rfl | rfl
      · exact hp _ (Set.mem_insert _ _)
      · exact hp _ (Set.mem_insert_of_mem _ rfl)
      · exact hp _ (Set.mem_insert _ _)⟩

/-- For three non-concurrent lines `a, b, c`, the vertex `u = <c, a>` does not lie on `b`,
`v = <a, b>` does not lie on `c`, and `w = <b, c>` does not lie on `a`. -/
theorem triangle_vertices_notMem_opposite {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) :
    let hne := pairwise_ne_of_not_isConcurrent hnc
    meetPoint hne.2.2 ∉ dualLine b ∧
      meetPoint hne.1 ∉ dualLine c ∧
      meetPoint hne.2.1 ∉ dualLine a := by
  intro hne
  refine ⟨fun hub ↦ hnc ⟨meetPoint hne.2.2, fun l hl ↦ ?_⟩,
    fun hvc ↦ hnc ⟨meetPoint hne.1, fun l hl ↦ ?_⟩,
    fun hwa ↦ hnc ⟨meetPoint hne.2.1, fun l hl ↦ ?_⟩⟩
  · rcases hl with rfl | rfl | rfl
    · exact meetPoint_mem_right hne.2.2
    · exact hub
    · exact meetPoint_mem_left hne.2.2
  · rcases hl with rfl | rfl | rfl
    · exact meetPoint_mem_left hne.1
    · exact meetPoint_mem_right hne.1
    · exact hvc
  · rcases hl with rfl | rfl | rfl
    · exact hwa
    · exact meetPoint_mem_left hne.2.1
    · exact meetPoint_mem_right hne.2.1

/-- For three non-concurrent lines `a, b, c`, the triangle vertices `u = <c, a>`, `v = <a, b>`,
`w = <b, c>` are pairwise distinct. -/
theorem triangle_vertices_pairwise_ne {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) :
    let hne := pairwise_ne_of_not_isConcurrent hnc
    meetPoint hne.2.2 ≠ meetPoint hne.1 ∧
      meetPoint hne.1 ≠ meetPoint hne.2.1 ∧
      meetPoint hne.2.1 ≠ meetPoint hne.2.2 := by
  intro hne
  obtain ⟨hub, hvc, hwa⟩ := triangle_vertices_notMem_opposite hnc
  exact ⟨fun h ↦ hub (h ▸ meetPoint_mem_right hne.1),
    fun h ↦ hvc (h ▸ meetPoint_mem_right hne.2.1),
    fun h ↦ hwa (h ▸ meetPoint_mem_right hne.2.2)⟩

/-- For three non-concurrent lines `a, b, c` with vertices `u = <c, a>`, `v = <a, b>`,
`w = <b, c>`, the sides are recovered as `a = (u, v)`, `b = (v, w)`, `c = (w, u)` and the vertices
are non-collinear with linearly independent representatives. -/
theorem triangle_joinLines_and_not_isCollinear {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) :
    let hne := pairwise_ne_of_not_isConcurrent hnc
    let hvne := triangle_vertices_pairwise_ne hnc
    let u := meetPoint hne.2.2
    let v := meetPoint hne.1
    let w := meetPoint hne.2.1
    a = joinLine hvne.1 ∧
      b = joinLine hvne.2.1 ∧
      c = joinLine hvne.2.2 ∧
      ¬ Projectivization.IsCollinear ({u, v, w} : Set (ℙ K (Fin 3 → K))) ∧
      LinearIndependent K ![u.rep, v.rep, w.rep] := by
  intro hne hvne u v w
  have ha : a = joinLine hvne.1 :=
    eq_joinLine_of_mem hvne.1 (meetPoint_mem_right hne.2.2) (meetPoint_mem_left hne.1)
  have hb : b = joinLine hvne.2.1 :=
    eq_joinLine_of_mem hvne.2.1 (meetPoint_mem_right hne.1) (meetPoint_mem_left hne.2.1)
  have hc : c = joinLine hvne.2.2 :=
    eq_joinLine_of_mem hvne.2.2 (meetPoint_mem_right hne.2.1) (meetPoint_mem_left hne.2.2)
  have hncol : ¬ Projectivization.IsCollinear ({u, v, w} : Set (ℙ K (Fin 3 → K))) := by
    rw [← mem_dualLine_joinLine_iff_isCollinear hvne.1, ← ha]
    exact (triangle_vertices_notMem_opposite hnc).2.2
  have hli : LinearIndependent K ![u.rep, v.rep, w.rep] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra! hg0
    obtain ⟨i, hi⟩ := hg0
    have hdet : Matrix.det (Matrix.of ![u.rep, v.rep, w.rep]) = 0 := by
      rw [← Matrix.exists_vecMul_eq_zero_iff]
      refine ⟨g, fun h ↦ hi (congrFun h i), funext fun j ↦ ?_⟩
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hg j
    exact hncol (isCollinear_triple_iff_det_eq_zero.mpr hdet)
  exact ⟨ha, hb, hc, hncol, hli⟩

/-- Any nonzero vector `v` in `p.submodule` represents `p` in `ℙ K (Fin 3 → K)`. -/
theorem mk_eq_of_mem_submodule {p : ℙ K (Fin 3 → K)} {v : Fin 3 → K} (hv : v ≠ 0)
    (hmem : v ∈ p.submodule) :
    Projectivization.mk K v hv = p := by
  rw [p.submodule_eq, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, rfl⟩ := hmem
  conv_rhs => rw [← p.mk_rep]
  exact (Projectivization.mk_eq_mk_iff' K _ _ hv p.rep_ne_zero).mpr ⟨c, rfl⟩

/-- Any nonzero representative vectors `u₀, v₀, w₀` of the vertices `u = <c, a>`, `v = <a, b>`,
`w = <b, c>` of three non-concurrent lines form a linearly independent basis of `Fin 3 → K`. -/
theorem linearIndependent_reps_of_not_isConcurrent {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    LinearIndependent K ![u₀, v₀, w₀] := by
  have hncol := (triangle_joinLines_and_not_isCollinear hnc).2.2.2.1
  have hu_eq := mk_eq_of_mem_submodule hu₀ hu₀_mem
  have hv_eq := mk_eq_of_mem_submodule hv₀ hv₀_mem
  have hw_eq := mk_eq_of_mem_submodule hw₀ hw₀_mem
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra! hg0
  obtain ⟨i, hi⟩ := hg0
  have hdet : Matrix.det (Matrix.of ![u₀, v₀, w₀]) = 0 := by
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨g, fun h ↦ hi (congrFun h i), funext fun j ↦ ?_⟩
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hg j
  have hcol : Projectivization.IsCollinear
      ({Projectivization.mk K u₀ hu₀, Projectivization.mk K v₀ hv₀,
        Projectivization.mk K w₀ hw₀} : Set (ℙ K (Fin 3 → K))) :=
    (isCollinear_triple_mk_iff hu₀ hv₀ hw₀).mpr hdet
  rw [hu_eq, hv_eq, hw_eq] at hcol
  exact hncol hcol

end ProjectiveDuality

/-- A planar projective figure consisting of a set of points and a set of lines in
`ℙ K (Fin 3 → K)`. -/
@[ext]
structure PlanarFigure (K : Type*) [Field K] where
  /-- The points of the planar figure. -/
  points : Set (ℙ K (Fin 3 → K))
  /-- The lines of the planar figure (in dual homogeneous coordinates). -/
  lines : Set (ℙ K (Fin 3 → K))

section PlanarFigure

variable {K : Type*} [Field K]

/-- The dual planar figure `Δ^*`, obtained by swapping points and lines under projective duality. -/
def PlanarFigure.dual (Δ : PlanarFigure K) : PlanarFigure K :=
  ⟨Δ.lines, Δ.points⟩

/-- Unfolding equation for `PlanarFigure.dual`. -/
theorem PlanarFigure.dual_def (Δ : PlanarFigure K) :
    Δ.dual = ⟨Δ.lines, Δ.points⟩ := by
  rfl

/-- The points of `Δ.dual` are the lines of `Δ`. -/
@[simp, grind =]
theorem PlanarFigure.dual_points (Δ : PlanarFigure K) : Δ.dual.points = Δ.lines := by
  rfl

/-- The lines of `Δ.dual` are the points of `Δ`. -/
@[simp, grind =]
theorem PlanarFigure.dual_lines (Δ : PlanarFigure K) : Δ.dual.lines = Δ.points := by
  rfl

/-- Projective figure duality is an involution: `Δ.dual.dual = Δ`. -/
@[simp, grind =]
theorem PlanarFigure.dual_dual (Δ : PlanarFigure K) : Δ.dual.dual = Δ := by
  rfl

/-- Incidence between a point `p ∈ Δ.points` and a line `l ∈ Δ.lines` in a planar figure `Δ`. -/
def PlanarFigure.Incident (Δ : PlanarFigure K) (p l : ℙ K (Fin 3 → K)) : Prop :=
  p ∈ Δ.points ∧ l ∈ Δ.lines ∧ p ∈ dualLine l

/-- Unfolding equation for `PlanarFigure.Incident`. -/
theorem PlanarFigure.incident_def (Δ : PlanarFigure K) (p l : ℙ K (Fin 3 → K)) :
    Δ.Incident p l = (p ∈ Δ.points ∧ l ∈ Δ.lines ∧ p ∈ dualLine l) := by
  rfl

/-- Equivalence unfolding `PlanarFigure.Incident`. -/
@[grind =]
theorem PlanarFigure.incident_iff {Δ : PlanarFigure K} {p l : ℙ K (Fin 3 → K)} :
    Δ.Incident p l ↔ p ∈ Δ.points ∧ l ∈ Δ.lines ∧ p ∈ dualLine l :=
  Iff.rfl

/-- Incidence in `Δ.dual` between `l` and `p` is equivalent to incidence in `Δ` between `p` and
`l`. -/
theorem PlanarFigure.incident_dual_iff {Δ : PlanarFigure K} {p l : ℙ K (Fin 3 → K)} :
    Δ.dual.Incident l p ↔ Δ.Incident p l := by
  simp only [incident_iff, dual_points, dual_lines, mem_dualLine_comm]
  tauto

/-- Three points of `Δ` are collinear if and only if the corresponding three lines of `Δ.dual` are
concurrent. -/
theorem PlanarFigure.collinear_points_iff_concurrent_dual_lines {Δ : PlanarFigure K}
    {u v w : ℙ K (Fin 3 → K)} :
    (u ∈ Δ.points ∧ v ∈ Δ.points ∧ w ∈ Δ.points ∧
      Projectivization.IsCollinear ({u, v, w} : Set (ℙ K (Fin 3 → K)))) ↔
    (u ∈ Δ.dual.lines ∧ v ∈ Δ.dual.lines ∧ w ∈ Δ.dual.lines ∧
      IsConcurrent ({u, v, w} : Set (ℙ K (Fin 3 → K)))) := by
  rw [dual_lines, isCollinear_triple_iff_isConcurrent_triple]

/-- The non-degenerate triangle planar figure determined by three non-concurrent lines `a, b, c`
and their three pairwise intersection vertices `<c, a>`, `<a, b>`, `<b, c>`. -/
noncomputable def PlanarFigure.ofTriangle {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) : PlanarFigure K where
  points :=
    let hne := pairwise_ne_of_not_isConcurrent hnc
    {meetPoint hne.2.2, meetPoint hne.1, meetPoint hne.2.1}
  lines := {a, b, c}

/-- The three vertices of `PlanarFigure.ofTriangle hnc` are non-collinear, and its three side lines
are non-concurrent. -/
theorem PlanarFigure.ofTriangle_nondegenerate {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) :
    ¬ Projectivization.IsCollinear (PlanarFigure.ofTriangle hnc).points ∧
      ¬ IsConcurrent (PlanarFigure.ofTriangle hnc).lines :=
  ⟨(triangle_joinLines_and_not_isCollinear hnc).2.2.2.1, hnc⟩

/-- The `i`-th standard coordinate point/line `[e_i]` in `ℙ K (Fin 3 → K)`. -/
@[expose] def coordPoint (i : Fin 3) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K (Pi.single i 1) (by
    intro h
    have hi := congrFun h i
    simp at hi)

/-- Unfolding equation for `coordPoint`. -/
theorem coordPoint_def (i : Fin 3) :
    coordPoint (K := K) i = Projectivization.mk K (Pi.single i 1) (by
      intro h; have hi := congrFun h i; simp at hi) := by
  rfl

/-- The three standard coordinate lines in `ℙ K (Fin 3 → K)` are non-concurrent over any field `K`.
-/
theorem not_isConcurrent_coordPoints :
    ¬ IsConcurrent ({coordPoint (K := K) 0, coordPoint 1, coordPoint 2} : Set (ℙ K (Fin 3 → K))) :=
  fun ⟨p, hp⟩ ↦ p.rep_ne_zero <| funext fun i ↦ by
    have hmem : p ∈ dualLine (coordPoint (K := K) i) := by
      fin_cases i
      · exact hp _ (by simp)
      · exact hp _ (by simp)
      · exact hp _ (by simp)
    rw [coordPoint, mem_dualLine_mk_iff] at hmem
    simpa using hmem

/-- Canonical non-degenerate coordinate triangle planar figure over `K`. -/
noncomputable def PlanarFigure.coordTriangle : PlanarFigure K :=
  PlanarFigure.ofTriangle (not_isConcurrent_coordPoints (K := K))

end PlanarFigure

section PlaneCurvesAndIntersections

variable {K : Type*} [Field K]

/-- Projective zero locus of a plane polynomial `F : MvPolynomial (Fin 3) K` in `ℙ K (Fin 3 → K)`,
consisting of all projective points on whose entire 1-dimensional subspace `F` vanishes. -/
def curveZeroLocus (F : MvPolynomial (Fin 3) K) : Set (ℙ K (Fin 3 → K)) :=
  {p | ∀ v ∈ p.submodule, MvPolynomial.eval v F = 0}

/-- Unfolding equation for `curveZeroLocus`. -/
theorem curveZeroLocus_def (F : MvPolynomial (Fin 3) K) :
    curveZeroLocus F = {p | ∀ v ∈ p.submodule, MvPolynomial.eval v F = 0} := by
  rfl

/-- Membership in `curveZeroLocus F` unfolds to vanishing on every vector in `p.submodule`. -/
@[grind =]
theorem mem_curveZeroLocus_iff {F : MvPolynomial (Fin 3) K} {p : ℙ K (Fin 3 → K)} :
    p ∈ curveZeroLocus F ↔ ∀ v ∈ p.submodule, MvPolynomial.eval v F = 0 :=
  Iff.rfl

/-- For a homogeneous polynomial `F`, `mk K v hv ∈ curveZeroLocus F` if and only if
`MvPolynomial.eval v F = 0`. -/
theorem mem_curveZeroLocus_mk_iff {F : MvPolynomial (Fin 3) K} {n : ℕ}
    (hF : F.IsHomogeneous n) {v : Fin 3 → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ curveZeroLocus F ↔ MvPolynomial.eval v F = 0 := by
  rw [mem_curveZeroLocus_iff, Projectivization.submodule_mk]
  refine ⟨fun h ↦ h v (Submodule.mem_span_singleton_self v), fun h w hw ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [hF.eval_smul, h, mul_zero]

/-- For a homogeneous polynomial `F`, `p ∈ curveZeroLocus F` if and only if
`MvPolynomial.eval p.rep F = 0`. -/
theorem mem_curveZeroLocus_iff_eval_rep {F : MvPolynomial (Fin 3) K} {n : ℕ}
    (hF : F.IsHomogeneous n) {p : ℙ K (Fin 3 → K)} :
    p ∈ curveZeroLocus F ↔ MvPolynomial.eval p.rep F = 0 := by
  conv_lhs => rw [← p.mk_rep]
  exact mem_curveZeroLocus_mk_iff hF p.rep_ne_zero

/-- The projective zero locus of a product of homogeneous polynomials is the union of their zero
loci. -/
theorem curveZeroLocus_mul {F G : MvPolynomial (Fin 3) K} {m n : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    curveZeroLocus (F * G) = curveZeroLocus F ∪ curveZeroLocus G := by
  ext p
  rw [Set.mem_union, mem_curveZeroLocus_iff_eval_rep (hF.mul hG),
    mem_curveZeroLocus_iff_eval_rep hF, mem_curveZeroLocus_iff_eval_rep hG, map_mul, mul_eq_zero]

/-- Scaling a polynomial by a nonzero constant preserves its projective zero locus. -/
theorem curveZeroLocus_C_mul (F : MvPolynomial (Fin 3) K) {c : K} (hc : c ≠ 0) :
    curveZeroLocus (MvPolynomial.C c * F) = curveZeroLocus F := by
  ext p
  simp [mem_curveZeroLocus_iff, hc]

/-- Over `ℂ`, `curveZeroLocus F` coincides with `TauCeti.complexProjectiveZeroLocus` on the
singleton family `fun _ : Unit ↦ F`. -/
theorem curveZeroLocus_eq_complexProjectiveZeroLocus (F : MvPolynomial (Fin 3) ℂ) :
    curveZeroLocus F = TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F) := by
  ext p
  simp [mem_curveZeroLocus_iff, TauCeti.mem_complexProjectiveZeroLocus]

/-- Linear form defining the dual line `a : ℙ K (Fin 3 → K)` in homogeneous coordinates. -/
noncomputable def linePoly (a : ℙ K (Fin 3 → K)) : MvPolynomial (Fin 3) K :=
  ∑ j : Fin 3, MvPolynomial.C (a.rep j) * MvPolynomial.X j

/-- Unfolding equation for `linePoly`. -/
theorem linePoly_def (a : ℙ K (Fin 3 → K)) :
    linePoly a = ∑ j : Fin 3, MvPolynomial.C (a.rep j) * MvPolynomial.X j := by
  rfl

/-- Evaluation of `linePoly a` at `v` equals `dotProduct a.rep v`. -/
@[simp, grind =]
theorem eval_linePoly (a : ℙ K (Fin 3 → K)) (v : Fin 3 → K) :
    MvPolynomial.eval v (linePoly a) = dotProduct a.rep v := by
  simp [linePoly_def, dotProduct]

/-- Every `linePoly a` is homogeneous of degree `1`. -/
theorem isHomogeneous_linePoly (a : ℙ K (Fin 3 → K)) : (linePoly a).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
    MvPolynomial.isHomogeneous_C_mul_X (a.rep j) j

/-- Every `linePoly a` is nonzero. -/
theorem linePoly_ne_zero (a : ℙ K (Fin 3 → K)) : linePoly a ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp a.rep_ne_zero
  intro h
  have h0 := congrArg (MvPolynomial.eval (Pi.single j (1 : K))) h
  rw [eval_linePoly, map_zero, dotProduct_single, mul_one] at h0
  exact hj h0

/-- The projective zero locus of `linePoly a` is precisely `dualLine a`. -/
theorem curveZeroLocus_linePoly (a : ℙ K (Fin 3 → K)) :
    curveZeroLocus (linePoly a) = (dualLine a : Set (ℙ K (Fin 3 → K))) := by
  ext p
  rw [mem_curveZeroLocus_iff_eval_rep (isHomogeneous_linePoly a), eval_linePoly,
    SetLike.mem_coe, ← mem_dualLine_iff]

/-- Predicate expressing that line `a` is a component of the plane curve `F`, i.e., `linePoly a`
divides `F`. -/
@[expose] def IsLineComponent (a : ℙ K (Fin 3 → K)) (F : MvPolynomial (Fin 3) K) : Prop :=
  linePoly a ∣ F

/-- Unfolding equation for `IsLineComponent`. -/
theorem isLineComponent_def (a : ℙ K (Fin 3 → K)) (F : MvPolynomial (Fin 3) K) :
    IsLineComponent a F = (linePoly a ∣ F) := by
  rfl

/-- Equivalence unfolding `IsLineComponent`. -/
@[simp, grind =]
theorem isLineComponent_iff {a : ℙ K (Fin 3 → K)} {F : MvPolynomial (Fin 3) K} :
    IsLineComponent a F ↔ linePoly a ∣ F :=
  Iff.rfl

/-- `IsLineComponent` is invariant under nonzero scalar multiples of `F`. -/
theorem isLineComponent_C_mul_iff {a : ℙ K (Fin 3 → K)} {F : MvPolynomial (Fin 3) K}
    {c : K} (hc : c ≠ 0) :
    IsLineComponent a (MvPolynomial.C c * F) ↔ IsLineComponent a F := by
  simp only [isLineComponent_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_left _⟩
  have h1 : linePoly a ∣ MvPolynomial.C c⁻¹ * (MvPolynomial.C c * F) := h.mul_left _
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h1

/-- `IsLineComponent a F` holds if and only if the linear form `∑ j, w j * X j` divides `F` for
any nonzero vector `w` in `a.submodule`. -/
theorem isLineComponent_iff_linearForm_dvd {a : ℙ K (Fin 3 → K)} {F : MvPolynomial (Fin 3) K}
    {w : Fin 3 → K} (hw : w ≠ 0) (hw_mem : w ∈ a.submodule) :
    IsLineComponent a F ↔ (∑ j : Fin 3, MvPolynomial.C (w j) * MvPolynomial.X j) ∣ F := by
  rw [a.submodule_eq, Submodule.mem_span_singleton] at hw_mem
  obtain ⟨c, rfl⟩ := hw_mem
  have hc : c ≠ 0 := fun h ↦ hw (by simp [h])
  have hpoly : (∑ j : Fin 3, MvPolynomial.C ((c • a.rep) j) * MvPolynomial.X j) =
      MvPolynomial.C c * linePoly a := by
    simp only [linePoly_def, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  rw [isLineComponent_iff, hpoly]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨MvPolynomial.C c⁻¹ * q, ?_⟩,
    fun ⟨q, hq⟩ ↦ ⟨MvPolynomial.C c * q, by rw [hq]; ring⟩⟩
  calc F = linePoly a * q := hq
    _ = 1 * linePoly a * q := by rw [one_mul]
    _ = MvPolynomial.C (c * c⁻¹) * linePoly a * q := by rw [mul_inv_cancel₀ hc, map_one]
    _ = MvPolynomial.C c * linePoly a * (MvPolynomial.C c⁻¹ * q) := by rw [map_mul]; ring

/-- Restriction of a trivariate polynomial `F : MvPolynomial (Fin 3) K` along the 2-parameter
linear parameterization `(s, t) ↦ s • u + t • v`. -/
noncomputable def restrictToLine (u v : Fin 3 → K) (F : MvPolynomial (Fin 3) K) :
    MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval (fun j : Fin 3 ↦
    MvPolynomial.C (u j) * MvPolynomial.X 0 + MvPolynomial.C (v j) * MvPolynomial.X 1) F

/-- Unfolding equation for `restrictToLine`. -/
theorem restrictToLine_def (u v : Fin 3 → K) (F : MvPolynomial (Fin 3) K) :
    restrictToLine u v F = MvPolynomial.aeval (fun j : Fin 3 ↦
      MvPolynomial.C (u j) * MvPolynomial.X 0 + MvPolynomial.C (v j) * MvPolynomial.X 1) F := by
  rfl

/-- `restrictToLine` commutes with polynomial multiplication. -/
@[simp]
theorem restrictToLine_mul (u v : Fin 3 → K) (F G : MvPolynomial (Fin 3) K) :
    restrictToLine u v (F * G) = restrictToLine u v F * restrictToLine u v G :=
  map_mul _ _ _

/-- `restrictToLine` preserves constant polynomials. -/
@[simp]
theorem restrictToLine_C (u v : Fin 3 → K) (c : K) :
    restrictToLine u v (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.aeval_C _ _

/-- `restrictToLine` preserves homogeneity of degree `n`. -/
theorem isHomogeneous_restrictToLine {u v : Fin 3 → K} {F : MvPolynomial (Fin 3) K} {n : ℕ}
    (hF : F.IsHomogeneous n) : (restrictToLine u v F).IsHomogeneous n := by
  rw [restrictToLine_def, ← one_mul n]
  refine hF.aeval _ fun j ↦ ?_
  exact (MvPolynomial.isHomogeneous_C_mul_X (u j) 0).add
    (MvPolynomial.isHomogeneous_C_mul_X (v j) 1)

/-- Evaluating `restrictToLine u v F` at `![s, t]` equals evaluating `F` at `s • u + t • v`. -/
@[simp, grind =]
theorem eval_restrictToLine (u v : Fin 3 → K) (F : MvPolynomial (Fin 3) K) (s t : K) :
    MvPolynomial.eval ![s, t] (restrictToLine u v F) = MvPolynomial.eval (s • u + t • v) F := by
  simp only [← MvPolynomial.aeval_eq_eval, restrictToLine_def]
  have hcomp : (MvPolynomial.aeval ![s, t] : MvPolynomial (Fin 2) K →ₐ[K] K).comp
      (MvPolynomial.aeval (fun j : Fin 3 ↦
        MvPolynomial.C (u j) * MvPolynomial.X 0 + MvPolynomial.C (v j) * MvPolynomial.X 1)) =
      MvPolynomial.aeval (s • u + t • v) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact AlgHom.congr_fun hcomp F

/-- In degree `n`, the coefficient of `X 0 ^ n` in `restrictToLine u v F` is `eval u F`. -/
theorem coeff_X0_pow_restrictToLine {u v : Fin 3 → K} {F : MvPolynomial (Fin 3) K} {n : ℕ}
    (hF : F.IsHomogeneous n) :
    (restrictToLine u v F).coeff (Finsupp.single 0 n) = MvPolynomial.eval u F := by
  have h10 : (Pi.single 0 (1 : K) : Fin 2 → K) = ![1, 0] := by ext i; fin_cases i <;> simp
  rw [(isHomogeneous_restrictToLine hF).coeff_single_eq_eval 0, h10,
    eval_restrictToLine, one_smul, zero_smul, add_zero]

/-- In degree `n`, the coefficient of `X 1 ^ n` in `restrictToLine u v F` is `eval v F`. -/
theorem coeff_X1_pow_restrictToLine {u v : Fin 3 → K} {F : MvPolynomial (Fin 3) K} {n : ℕ}
    (hF : F.IsHomogeneous n) :
    (restrictToLine u v F).coeff (Finsupp.single 1 n) = MvPolynomial.eval v F := by
  have h01 : (Pi.single 1 (1 : K) : Fin 2 → K) = ![0, 1] := by ext i; fin_cases i <;> simp
  rw [(isHomogeneous_restrictToLine hF).coeff_single_eq_eval 1, h01,
    eval_restrictToLine, zero_smul, one_smul, zero_add]

/-- A line restriction `restrictToLine u v F` vanishes identically if and only if the line joining
`[u]` and `[v]` is a component of `F`. -/
theorem restrictToLine_eq_zero_iff_isLineComponent {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    (F : MvPolynomial (Fin 3) K) :
    restrictToLine u v F = 0 ↔ IsLineComponent (joinLine huv) F := by
  let a := joinLine huv
  have hli2 : LinearIndependent K ![u, v] := by
    rw [LinearIndependent.pair_iff' hu]
    intro c hc
    apply huv
    rw [eq_comm, Projectivization.mk_eq_mk_iff']
    exact ⟨c, hc⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.mp a.rep_ne_zero
  let w : Fin 3 → K := Pi.single k 1
  have hwa : dotProduct a.rep w = a.rep k := by simp [w]
  have hw0 : dotProduct a.rep w ≠ 0 := hwa ▸ hk
  have hua : dotProduct u a.rep = 0 := by
    rw [dotProduct_comm, ← mk_mem_dualLine_iff hu]
    exact left_mem_dualLine_joinLine huv
  have hva : dotProduct v a.rep = 0 := by
    rw [dotProduct_comm, ← mk_mem_dualLine_iff hv]
    exact right_mem_dualLine_joinLine huv
  have hdet_ne : Matrix.det (Matrix.of ![u, v, w]) ≠ 0 := by
    intro hdet
    obtain ⟨g, hg0, hmul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    have hg2 : g 2 = 0 := by
      have hdot : dotProduct (g 0 • u + g 1 • v + g 2 • w) a.rep = 0 := by
        have hv0 : g 0 • u + g 1 • v + g 2 • w = 0 := funext fun j ↦ by
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, add_assoc] using congrFun hmul j
        rw [hv0, zero_dotProduct]
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hua, hva, mul_zero, zero_add] at hdot
      rw [dotProduct_comm] at hw0
      exact (mul_eq_zero.mp hdot).resolve_right hw0
    have hli0 : g 0 = 0 ∧ g 1 = 0 := by
      have huv0 : g 0 • u + g 1 • v = 0 := funext fun j ↦ by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hg2] using congrFun hmul j
      have h2 := Fintype.linearIndependent_iff.mp hli2 ![g 0, g 1] (by
        simpa [Fin.sum_univ_two] using huv0)
      exact ⟨h2 0, h2 1⟩
    exact hg0 (funext fun i ↦ by fin_cases i <;> [exact hli0.1; exact hli0.2; exact hg2])
  let M : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![u, v, w])ᵀ
  have hMdet : M.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet_ne
  let Minv : Matrix (Fin 3) (Fin 3) K := M⁻¹
  have hMM : M * Minv = 1 := Matrix.mul_nonsing_inv M hMdet.isUnit
  let φ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K := MvPolynomial.linearSubst M
  let ψ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K := MvPolynomial.linearSubst Minv
  have hψφ : ∀ p, ψ (φ p) = p := fun p ↦ by
    simp only [φ, ψ, ← MvPolynomial.linearSubst_mul_apply, hMM, MvPolynomial.linearSubst_one,
      AlgHom.id_apply]
  have hφ_line : φ (linePoly a) = MvPolynomial.C (a.rep k) * MvPolynomial.X 2 := by
    have hua' : dotProduct a.rep u = 0 := by rw [dotProduct_comm]; exact hua
    have hva' : dotProduct a.rep v = 0 := by rw [dotProduct_comm]; exact hva
    simp only [φ, linePoly_def, map_sum, map_mul, MvPolynomial.algHom_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.linearSubst_X, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoeff : ∀ m : Fin 3,
        (∑ j : Fin 3, MvPolynomial.C (a.rep j) * (MvPolynomial.C (M j m) * MvPolynomial.X m)) =
          MvPolynomial.C (dotProduct a.rep (Matrix.of ![u, v, w] m)) * MvPolynomial.X m := by
      intro m
      simp only [M, Matrix.transpose_apply, Matrix.of_apply, ← mul_assoc, ← map_mul,
        ← Finset.sum_mul, ← map_sum, dotProduct]
    simp_rw [hcoeff, Fin.sum_univ_three]
    change MvPolynomial.C (dotProduct a.rep u) * MvPolynomial.X 0 +
      MvPolynomial.C (dotProduct a.rep v) * MvPolynomial.X 1 +
      MvPolynomial.C (dotProduct a.rep w) * MvPolynomial.X 2 =
      MvPolynomial.C (a.rep k) * MvPolynomial.X 2
    rw [hua', hva', hwa]
    simp
  let π : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0]
  have hπφ : π.comp φ = MvPolynomial.aeval (fun j : Fin 3 ↦
      MvPolynomial.C (u j) * MvPolynomial.X 0 + MvPolynomial.C (v j) * MvPolynomial.X 1) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    simp [AlgHom.comp_apply, φ, π, M, Fin.sum_univ_three]
  have hπ_ker (p : MvPolynomial (Fin 3) K) : π p = 0 ↔ MvPolynomial.X 2 ∣ p := by
    constructor
    · intro h0
      have hπ_mon : ∀ s : Fin 3 →₀ ℕ,
          π (MvPolynomial.monomial s (p.coeff s)) =
            if s 2 = 0 then MvPolynomial.monomial
              (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)) (p.coeff s) else 0 := by
        intro s
        dsimp only [π]
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          s.prod_fintype _ (by simp), Fin.prod_univ_three]
        split_ifs with hs2
        · simp only [hs2, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one]
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one]
        · have h2 : (![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) K)] :
              Fin 3 → MvPolynomial (Fin 2) K) 2 = 0 := rfl
          rw [h2, zero_pow hs2, mul_zero, mul_zero]
      have hcoeff0 : ∀ s : Fin 3 →₀ ℕ, s 2 = 0 → p.coeff s = 0 := by
        intro s hs2
        let t : Fin 2 →₀ ℕ := Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)
        have hc : (π p).coeff t = 0 := by simp [h0]
        conv_lhs at hc => rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
        simp_rw [hπ_mon] at hc
        have hsum : (∑ d ∈ p.support, (if d 2 = 0 then MvPolynomial.monomial
            (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)) (p.coeff d) else 0).coeff t) =
            p.coeff s := by
          rw [Finset.sum_eq_single s]
          · simp [hs2, t]
          · intro d _ hds
            split_ifs with hd2
            · rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
              intro ht
              exfalso
              apply hds
              ext i
              fin_cases i
              · simpa [t] using DFunLike.congr_fun ht 0
              · simpa [t] using DFunLike.congr_fun ht 1
              · exact hd2.trans hs2.symm
            · simp
          · intro hs_not
            simp [hs2, t, MvPolynomial.notMem_support_iff.mp hs_not]
        rwa [hsum] at hc
      have hp_sum : p = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) := p.as_sum
      rw [hp_sum]
      refine Finset.dvd_sum fun s hs ↦ ?_
      have hs2 : s 2 ≠ 0 := fun h ↦ MvPolynomial.mem_support_iff.mp hs (hcoeff0 s h)
      have hle : Finsupp.single (2 : Fin 3) 1 ≤ s := by
        intro i
        fin_cases i
        · simp
        · simp
        · simp; omega
      refine ⟨MvPolynomial.monomial (s - Finsupp.single (2 : Fin 3) 1) (p.coeff s), ?_⟩
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
    · rintro ⟨q, rfl⟩
      simp [π]
  rw [restrictToLine_def, ← hπφ, AlgHom.comp_apply, hπ_ker]
  change (MvPolynomial.X 2 ∣ φ F) ↔ linePoly a ∣ F
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨MvPolynomial.C (a.rep k)⁻¹ * ψ q, ?_⟩
    calc F = ψ (φ F) := (hψφ F).symm
      _ = ψ (MvPolynomial.X 2 * q) := by rw [hq]
      _ = ψ (MvPolynomial.C (a.rep k)⁻¹ * (MvPolynomial.C (a.rep k) * MvPolynomial.X 2) * q) := by
          congr 1; simp [← mul_assoc, ← map_mul, inv_mul_cancel₀ hk]
      _ = linePoly a * (MvPolynomial.C (a.rep k)⁻¹ * ψ q) := by
          rw [← hφ_line, map_mul, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
            hψφ]; ring
  · rintro ⟨q, hq⟩
    refine ⟨MvPolynomial.C (a.rep k) * φ q, ?_⟩
    rw [hq, map_mul, hφ_line]
    ring

end PlaneCurvesAndIntersections

end Papers.arxiv_1201_1344
