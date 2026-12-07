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

public import PaperLib.NumericalAnalysis.SimplexSpline.Bivariate
public import PaperLib.NumericalAnalysis.SimplexSpline.MacroElement
public import PaperLib.NumericalAnalysis.SimplexSpline.SmoothingCofactor
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Bivariate Spline Spaces, Smoothing Cofactors, and Morgan-Scott Singularity

This module formalizes under standard Lean axioms the bivariate spline theory and Morgan-Scott
singularity criteria from the appendix of Zhongxuan Luo, *"An Invariant of Algebraic Curves from
the Pascal Theorem"* (`arXiv:1201.1344v1`).

## Main declarations

- Analytic gluing & bivariate spline spaces:
  - `contDiffOn_interior_iUnion_of_iteratedFDeriv_eq`: finite closed-cover $C^m$ gluing theorem.
  - `cellDomain`, `polygonalSplineSpace`, `bivariateSplineSpace`: analytic $C^\mu$ piecewise
    polynomial spline spaces $S_k^\mu(\Delta)$ over general polygonal cell partitions and over
    planar triangulations.
- Wang's smoothing cofactor & conformality theorem:
  - `existsUnique_cell_poly_of_mem_polygonalSplineSpace`,
    `existsUnique_cell_poly_of_mem_bivariateSplineSpace`,
    `existsUnique_edge_cofactor_of_mem_spline`, `existsUnique_edge_cofactor_of_shared_edge`,
    `sum_edge_cofactors_cycle_eq_zero`, `mem_polygonalSplineSpace_of_edge_cofactors`: uniqueness of
    cell polynomials, unique degree-$\le k - (\mu + 1)$ interior-edge smoothing cofactors, closed
    cycle / interior-vertex conformality identities, and global $C^\mu$ reconstruction.
  - `homogeneousPolygonalSplineSpace`, `polygonalSplineBaseEquiv`,
    `finrank_polygonalSplineSpace_eq_choose_add`, `finrank_bivariateSplineSpace_eq_choose_add`:
    exact linear equivalence with $\mathbb{P}_k \times \mathcal{C}$ and dimension formula
    $\binom{k + 2}{2} + \tau$.
- Generalized Morgan-Scott conformality & apolarity dichotomy (all $\mu \ge 0$):
  - `linearIndependent_uvw_poly`, `uvwAlgHom`, `uvwAlgHom_injective_on_homogeneous`: basis and
    homogeneous injectivity of the three-side polynomial evaluation map $H(U, V, W) \mapsto
    H(u, v, w)$ for non-collinear triangle sides.
  - `msConformalitySpace`, `msGlobalSyzygySpace`, `msConformalityToGlobalSyzygyEquiv`: vertex
    conformality space, global degree-$(\mu + 1)$ power-syzygy space, and Luo's linear isomorphism
    between them.
  - `finrank_msConformalitySpace_eq_one_iff`, `finrank_msConformalitySpace_eq_one_iff_inv`,
    `finrank_msConformalitySpace_eq_zero_iff`: exact apolarity / Vandermonde dimension dichotomy
    ($1$ vs $0$) for all $\mu \ge 0$.

## Source correspondence

- Definition 5.1 (`Invariant_Luo_Final.tex`, lines 741–750): `bivariateSplineSpace`,
  `polygonalSplineSpace`.
- Theorem 5.2 & dimension formula (`Invariant_Luo_Final.tex`, lines 754–785):
  `existsUnique_edge_cofactor_of_mem_spline`, `existsUnique_edge_cofactor_of_shared_edge`,
  `sum_edge_cofactors_cycle_eq_zero`, `mem_polygonalSplineSpace_of_edge_cofactors`,
  `polygonalSplineBaseEquiv`, `finrank_bivariateSplineSpace_eq_choose_add`.
- Equations (5.2), (5.5)–(5.9) & $\psi$ bijection (`Invariant_Luo_Final.tex`, lines 832–842,
  916–936, 1002–1041): `msConformalitySpace`, `msGlobalSyzygySpace`,
  `msConformalityToGlobalSyzygyEquiv`, `finrank_msConformalitySpace_eq_one_iff`,
  `finrank_msConformalitySpace_eq_one_iff_inv`, `finrank_msConformalitySpace_eq_zero_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1201_1344

open Finset Set SimplexSpline
open scoped Polynomial Topology

/-! ### 1. Finite Closed-Cover $C^m$ Gluing and Analytic Bivariate Spline Spaces -/

section AnalyticGluing

universe u

private theorem continuousOn_iUnion_of_isClosed {ι : Type*} [Finite ι] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {A : ι → Set X} (hA : ∀ t, IsClosed (A t))
    {f : X → Y} (hf : ∀ t, ContinuousOn f (A t)) :
    ContinuousOn f (⋃ t, A t) := by
  classical
  let _ := Fintype.ofFinite ι
  have hS : ∀ s : Finset ι, ContinuousOn f (⋃ t ∈ s, A t) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (⋃ t ∈ insert a s, A t) = A a ∪ (⋃ t ∈ s, A t) := by simp
      rw [heq]
      exact (hf a).union_of_isClosed ih (hA a) (isClosed_biUnion_finset fun t _ ↦ hA t)
  simpa using hS Finset.univ

private theorem hasFDerivAt_iUnion_closed {ι : Type*} [Finite ι] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ι → Set E} (hA : ∀ t, IsClosed (A t)) {f : E → F} {f_cell : ι → E → F}
    (hf_diff : ∀ t, Differentiable ℝ (f_cell t)) (hagree : ∀ t, ∀ x ∈ A t, f x = f_cell t x)
    {x : E} {L : E →L[ℝ] F} (hL : ∀ t, x ∈ A t → L = fderiv ℝ (f_cell t) x)
    (hx : x ∈ interior (⋃ t, A t)) : HasFDerivAt f L x := by
  classical
  let _ := Fintype.ofFinite ι
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let S : Finset ι := Finset.univ.filter fun t ↦ x ∈ A t
  let C : Set E := ⋃ t ∈ Finset.univ.filter (fun t ↦ x ∉ A t), A t
  have hC_closed : IsClosed C := isClosed_biUnion_finset fun t _ ↦ hA t
  have hxC : x ∉ C := by
    intro hmem
    simp only [C, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨t, hnot, hxA⟩ := hmem
    exact hnot hxA
  have hU_open : IsOpen (interior (⋃ t, A t) \ C) := isOpen_interior.sdiff hC_closed
  have hxU : x + 0 ∈ interior (⋃ t, A t) \ C := by simpa using ⟨hx, hxC⟩
  have hnhdsU : ((fun h ↦ x + h) ⁻¹' (interior (⋃ t, A t) \ C)) ∈ 𝓝 (0 : E) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hxU)
  have hcell : ∀ t ∈ S, ∀ᶠ h in 𝓝 (0 : E),
      ‖f_cell t (x + h) - f_cell t x - L h‖ ≤ c * ‖h‖ := fun t ht ↦ by
    have hd : HasFDerivAt (f_cell t) L x :=
      (hL t (Finset.mem_filter.mp ht).2).symm ▸ (hf_diff t x).hasFDerivAt
    exact (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).bound hc
  have hall : ∀ᶠ h in 𝓝 (0 : E), ∀ t ∈ S,
      ‖f_cell t (x + h) - f_cell t x - L h‖ ≤ c * ‖h‖ :=
    (Filter.eventually_all_finset S).mpr hcell
  filter_upwards [hnhdsU, hall] with h hh hbound
  obtain ⟨t, hxhA⟩ := Set.mem_iUnion.mp (interior_subset hh.1)
  have hxtA : x ∈ A t := by
    by_contra hnot
    exact hh.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnot⟩) hxhA)
  have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hxtA⟩
  rw [hagree t (x + h) hxhA, hagree t x hxtA]
  exact hbound t htS

/-- **Finite closed-cover $C^m$ gluing theorem**: if a function `f` agrees on each closed set
`A t` of a finite family with a `C^m` function `f_cell t`, and the iterated Fréchet derivatives of
`f_cell t₁` and `f_cell t₂` up to order `m` coincide on `A t₁ ∩ A t₂`, then `f` is `C^m` on
`interior (⋃ t, A t)`. -/
theorem contDiffOn_interior_iUnion_of_iteratedFDeriv_eq {ι : Type*} [Finite ι] {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ι → Set E} (hA : ∀ t, IsClosed (A t)) :
    ∀ (m : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : E → F} {f_cell : ι → E → F},
      (∀ t, ContDiff ℝ m (f_cell t)) →
      (∀ t, ∀ x ∈ A t, f x = f_cell t x) →
      (∀ t₁ t₂, ∀ j ≤ m, ∀ x ∈ A t₁ ∩ A t₂,
        iteratedFDeriv ℝ j (f_cell t₁) x = iteratedFDeriv ℝ j (f_cell t₂) x) →
      ContDiffOn ℝ m f (interior (⋃ t, A t))
  | 0, _, _, _, f, f_cell, hf_cell, hagree, _ => by
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (continuousOn_iUnion_of_isClosed hA fun t ↦
      (hf_cell t).continuous.continuousOn.congr (hagree t)).mono interior_subset
  | m + 1, F, _, _, f, f_cell, hf_cell, hagree, hmatch => by
    classical
    let g : E → E →L[ℝ] F := fun x ↦
      if h : ∃ t, x ∈ A t then fderiv ℝ (f_cell (Classical.choose h)) x else 0
    have hg_agree : ∀ t, ∀ x ∈ A t, g x = fderiv ℝ (f_cell t) x := fun t x hx ↦ by
      have hex : ∃ t', x ∈ A t' := ⟨t, hx⟩
      simp only [g, hex, ↓reduceDIte]
      ext v
      simpa [iteratedFDeriv_one_apply] using congrArg (fun L ↦ L fun _ : Fin 1 ↦ v)
        (hmatch (Classical.choose hex) t 1 (by omega) x ⟨Classical.choose_spec hex, hx⟩)
    have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
    have hhas : ∀ x ∈ interior (⋃ t, A t), HasFDerivAt f (g x) x := fun x hx ↦
      hasFDerivAt_iUnion_closed hA (fun t ↦ (hf_cell t).differentiable (by simp))
        hagree (fun t hxt ↦ hg_agree t x hxt) hx
    rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior]
    refine ⟨fun x hx ↦ (hhas x hx).differentiableAt.differentiableWithinAt,
      fun hω ↦ absurd hω (by simp), ?_⟩
    exact (contDiffOn_interior_iUnion_of_iteratedFDeriv_eq hA m
      (fun t ↦ (contDiff_succ_iff_fderiv.mp (hcast ▸ hf_cell t)).2.2) hg_agree
      (fun t₁ t₂ j hj x hx ↦
        (continuousMultilinearCurryRightEquiv' ℝ j E F).symm.injective <| by
          simpa [iteratedFDeriv_succ_eq_comp_right] using
            hmatch t₁ t₂ (j + 1) (by omega) x hx)).congr fun x hx ↦ (hhas x hx).fderiv

end AnalyticGluing

/-! ### 2. Bivariate Spline Spaces & Wang's Smoothing Cofactor Theorem -/

section SplineSpaces

/-- The union domain $\Omega = \bigcup_t K_t$ of a family of planar cells. -/
@[expose] def cellDomain {ι : Type*} (K : ι → Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ t, K t

/-- Definitional unfolding of `cellDomain`. -/
theorem cellDomain_def {ι : Type*} (K : ι → Set (EuclideanSpace ℝ (Fin 2))) :
    cellDomain K = ⋃ t, K t := by rfl

@[simp, grind =]
theorem mem_cellDomain_iff {ι : Type*} {K : ι → Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cellDomain K ↔ ∃ t, x ∈ K t := Set.mem_iUnion

/-- The bivariate spline space $S_k^\mu(\Delta)$ over a family of planar cells `K`: functions
`s : cellDomain K → ℝ` whose restriction to each cell `K t` is a bivariate polynomial of total
degree at most `k` and which admit an extension `F : ℝ² → ℝ` that is $C^\mu$ on
`interior (cellDomain K)`. -/
@[expose] noncomputable def polygonalSplineSpace {ι : Type*}
    (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (k μ : ℕ) :
    Submodule ℝ (cellDomain K → ℝ) where
  carrier := {s |
    (∀ t : ι, ∃ p ∈ SimplexSpline.polyFun2 k,
      ∀ x (hx : x ∈ K t), s ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ = p x) ∧
    (∃ F : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ x : cellDomain K, F x.1 = s x) ∧ ContDiffOn ℝ μ F (interior (cellDomain K)))}
  zero_mem' := ⟨fun _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩,
    0, fun _ ↦ rfl, contDiffOn_const⟩
  add_mem' {s₁ s₂} hs₁ hs₂ := by
    refine ⟨fun t ↦ ?_, ?_⟩
    · obtain ⟨p₁, hp₁, heq₁⟩ := hs₁.1 t
      obtain ⟨p₂, hp₂, heq₂⟩ := hs₂.1 t
      exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, fun x hx ↦ by
        simp [heq₁ x hx, heq₂ x hx]⟩
    · obtain ⟨F₁, hF₁, hc₁⟩ := hs₁.2
      obtain ⟨F₂, hF₂, hc₂⟩ := hs₂.2
      exact ⟨F₁ + F₂, fun x ↦ by simp [hF₁ x, hF₂ x], hc₁.add hc₂⟩
  smul_mem' c {s} hs := by
    refine ⟨fun t ↦ ?_, ?_⟩
    · obtain ⟨p, hp, heq⟩ := hs.1 t
      exact ⟨c • p, Submodule.smul_mem _ c hp, fun x hx ↦ by simp [heq x hx]⟩
    · obtain ⟨F, hF, hc⟩ := hs.2
      exact ⟨c • F, fun x ↦ by simp [hF x], hc.const_smul c⟩

@[grind =]
theorem mem_polygonalSplineSpace_iff {ι : Type*}
    {K : ι → Set (EuclideanSpace ℝ (Fin 2))} {k μ : ℕ} {s : cellDomain K → ℝ} :
    s ∈ polygonalSplineSpace K k μ ↔
      (∀ t : ι, ∃ p ∈ SimplexSpline.polyFun2 k,
        ∀ x (hx : x ∈ K t), s ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ = p x) ∧
      (∃ F : EuclideanSpace ℝ (Fin 2) → ℝ,
        (∀ x : cellDomain K, F x.1 = s x) ∧ ContDiffOn ℝ μ F (interior (cellDomain K))) :=
  Iff.rfl

/-- The bivariate spline space $S_k^\mu(\Delta)$ over a planar triangle family
`T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`. -/
@[expose] noncomputable def bivariateSplineSpace {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k μ : ℕ) :
    Submodule ℝ (SimplexSpline.triDomain T → ℝ) :=
  polygonalSplineSpace (fun t ↦ (T t).closedSimplex) k μ

/-- Definitional unfolding of `bivariateSplineSpace`. -/
theorem bivariateSplineSpace_def {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k μ : ℕ) :
    bivariateSplineSpace T k μ = polygonalSplineSpace (fun t ↦ (T t).closedSimplex) k μ := by
  rfl

@[grind =]
theorem mem_bivariateSplineSpace_iff {ι : Type*}
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {k μ : ℕ}
    {s : SimplexSpline.triDomain T → ℝ} :
    s ∈ bivariateSplineSpace T k μ ↔
      (∀ t : ι, ∃ p ∈ SimplexSpline.polyFun2 k,
        ∀ x (hx : x ∈ (T t).closedSimplex), s ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ = p x) ∧
      (∃ F : EuclideanSpace ℝ (Fin 2) → ℝ,
        (∀ x : SimplexSpline.triDomain T, F x.1 = s x) ∧
        ContDiffOn ℝ μ F (interior (SimplexSpline.triDomain T))) :=
  Iff.rfl

/-- **Uniqueness of cell polynomials**: if a cell `K t` has nonempty interior, every spline
`s ∈ polygonalSplineSpace K k μ` determines a unique polynomial `P ∈ restrictTotalDegree 2 ℝ k`
agreeing with `s` on `K t`. -/
theorem existsUnique_cell_poly_of_mem_polygonalSplineSpace {ι : Type*}
    {K : ι → Set (EuclideanSpace ℝ (Fin 2))} {k μ : ℕ} {s : cellDomain K → ℝ}
    (hs : s ∈ polygonalSplineSpace K k μ) {t : ι} (hne : (interior (K t)).Nonempty) :
    ∃! P : MvPolynomial (Fin 2) ℝ,
      P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k ∧
      ∀ x (hx : x ∈ K t), s ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ = SimplexSpline.polyEval2 P x := by
  obtain ⟨p, hp, heq⟩ := hs.1 t
  obtain ⟨P, hP, rfl⟩ := SimplexSpline.mem_polyFun2_iff.mp hp
  refine ⟨P, ⟨hP, heq⟩, fun Q ⟨_, hQ⟩ ↦ ?_⟩
  exact sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
    isOpen_interior hne fun x hx ↦ by
      rw [map_sub, Pi.sub_apply, sub_eq_zero, ← hQ x (interior_subset hx),
        ← heq x (interior_subset hx)]

/-- For any triangle `T t`, every spline `s ∈ bivariateSplineSpace T k μ` determines a unique
polynomial `P ∈ restrictTotalDegree (Fin 2) ℝ k` agreeing with `s` on `(T t).closedSimplex`. -/
theorem existsUnique_cell_poly_of_mem_bivariateSplineSpace {ι : Type*}
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {k μ : ℕ}
    {s : SimplexSpline.triDomain T → ℝ} (hs : s ∈ bivariateSplineSpace T k μ) (t : ι) :
    ∃! P : MvPolynomial (Fin 2) ℝ,
      P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k ∧
      ∀ x (hx : x ∈ (T t).closedSimplex),
        s ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ = SimplexSpline.polyEval2 P x :=
  existsUnique_cell_poly_of_mem_polygonalSplineSpace hs (T t).openSimplex_nonempty

/-- **Wang's interior-edge smoothing cofactor theorem**: if an open neighborhood `U` of a point
`x₀` on `ℓ = 0` (`ℓ.linear ≠ 0`) satisfies `{x ∈ U | 0 ≤ ℓ x} ⊆ K t₁` and
`{x ∈ U | ℓ x < 0} ⊆ K t₂`, then for `μ < k` and any `s ∈ polygonalSplineSpace K k μ` represented
by `P₁, P₂ ∈ restrictTotalDegree (Fin 2) ℝ k` on `K t₁, K t₂`, there exists a unique smoothing
cofactor `q ∈ restrictTotalDegree (Fin 2) ℝ (k - (μ + 1))` such that
`P₁ - P₂ = q * (affineToMvPoly ℓ) ^ (μ + 1)`. -/
theorem existsUnique_edge_cofactor_of_mem_spline {ι : Type*}
    {K : ι → Set (EuclideanSpace ℝ (Fin 2))} {k μ : ℕ} (hμk : μ < k)
    {s : cellDomain K → ℝ} (hs : s ∈ polygonalSplineSpace K k μ) {t₁ t₂ : ι}
    {P₁ P₂ : MvPolynomial (Fin 2) ℝ}
    (hP₁ : P₁ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k)
    (hP₂ : P₂ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k)
    (hs₁ : ∀ x (hx : x ∈ K t₁), s ⟨x, Set.mem_iUnion.mpr ⟨t₁, hx⟩⟩ = SimplexSpline.polyEval2 P₁ x)
    (hs₂ : ∀ x (hx : x ∈ K t₂), s ⟨x, Set.mem_iUnion.mpr ⟨t₂, hx⟩⟩ = SimplexSpline.polyEval2 P₂ x)
    {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U) (hx₀ : ∃ x₀ ∈ U, ℓ x₀ = 0)
    (hpos : ∀ x ∈ U, 0 ≤ ℓ x → x ∈ K t₁) (hneg : ∀ x ∈ U, ℓ x < 0 → x ∈ K t₂) :
    ∃! q : MvPolynomial (Fin 2) ℝ,
      q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (k - (μ + 1)) ∧
      P₁ - P₂ = q * SimplexSpline.affineToMvPoly ℓ ^ (μ + 1) := by
  obtain ⟨F, hF, hF_diff⟩ := hs.2
  have hU_dom : U ⊆ interior (cellDomain K) :=
    interior_maximal (fun x hxU ↦ by
      by_cases h0 : 0 ≤ ℓ x
      · exact Set.mem_iUnion.mpr ⟨t₁, hpos x hxU h0⟩
      · exact Set.mem_iUnion.mpr ⟨t₂, hneg x hxU (not_le.mp h0)⟩) hU_open
  have hpiece : ContDiffOn ℝ μ
      (fun x ↦ if 0 ≤ ℓ x then SimplexSpline.polyEval2 (P₁ - P₂) x else 0) U := by
    have hdiff : ContDiffOn ℝ μ (fun x ↦ F x - SimplexSpline.polyEval2 P₂ x) U :=
      (hF_diff.mono hU_dom).sub
        (((SimplexSpline.contDiff_polyEval2 P₂).of_le le_top).contDiffOn)
    refine hdiff.congr fun x hxU ↦ ?_
    by_cases h0 : 0 ≤ ℓ x
    · have hx₁ := hpos x hxU h0
      have hFx : F x = SimplexSpline.polyEval2 P₁ x :=
        (hF ⟨x, Set.mem_iUnion.mpr ⟨t₁, hx₁⟩⟩).trans (hs₁ x hx₁)
      simp [h0, hFx]
    · have hx₂ := hneg x hxU (not_le.mp h0)
      have hFx : F x = SimplexSpline.polyEval2 P₂ x :=
        (hF ⟨x, Set.mem_iUnion.mpr ⟨t₂, hx₂⟩⟩).trans (hs₂ x hx₂)
      simp [h0, hFx]
  have hPsub : P₁ - P₂ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k :=
    Submodule.sub_mem _ hP₁ hP₂
  obtain ⟨q, ⟨hq_deg, hq_eq, _⟩, hq_uniq⟩ :=
    SimplexSpline.existsUnique_cofactor_of_contDiffOn_piecewise_line hμk hℓ hU_open hx₀ hPsub hpiece
  have hsub_eq : k - μ - 1 = k - (μ + 1) := Nat.sub_sub k μ 1
  refine ⟨q, ⟨hsub_eq ▸ hq_deg, hq_eq⟩, fun q' ⟨hq'_deg, hq'_eq⟩ ↦ hq_uniq q'
    ⟨hsub_eq.symm ▸ hq'_deg, hq'_eq, fun x ↦ ?_⟩⟩
  by_cases hx : 0 ≤ ℓ x
  · rw [ite_eq_left hx, SimplexSpline.posPow_of_nonneg hx, hq'_eq,
      SimplexSpline.polyEval2_mul, SimplexSpline.polyEval2_pow,
      SimplexSpline.polyEval2_affineToMvPoly]
  · simp [hx, SimplexSpline.posPow_of_neg (not_le.mp hx)]

/-- The oriented signed-area affine functional $\ell_{u,v}(x) = \mathrm{signedArea}(u, v, x)$
through two planar points `u, v`. -/
@[expose] noncomputable def lineFunctional (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ where
  toFun x := SimplexSpline.signedArea u v x
  linear :=
    { toFun := fun z ↦ ((v 0 - u 0) * z 1 - (v 1 - u 1) * z 0) / 2
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' p z := by
    simp only [vadd_eq_add, SimplexSpline.signedArea_def, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.add_apply]
    ring

@[simp, grind =]
theorem lineFunctional_apply (u v x : EuclideanSpace ℝ (Fin 2)) :
    lineFunctional u v x = SimplexSpline.signedArea u v x := by rfl

theorem lineFunctional_linear_ne_zero {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) :
    (lineFunctional u v).linear ≠ 0 := by
  intro h0
  have he0 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ ↦
    L (EuclideanSpace.single 0 1)) h0
  have he1 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ ↦
    L (EuclideanSpace.single 1 1)) h0
  simp only [lineFunctional, LinearMap.coe_mk, AddHom.coe_mk, PiLp.single_apply, Fin.isValue,
    ↓reduceIte, Fin.zero_ne_one, one_ne_zero, mul_zero, mul_one, zero_sub, sub_zero,
    LinearMap.zero_apply] at he0 he1
  apply huv
  ext i
  fin_cases i
  · change u 0 = v 0; linarith
  · change u 1 = v 1; linarith

private lemma affineMap_apply_add (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (x w : EuclideanSpace ℝ (Fin 2)) :
    ℓ (x + w) = ℓ x + ℓ.linear w := by
  have hm := ℓ.map_vadd x w
  simp only [vadd_eq_add] at hm
  rw [add_comm w x] at hm
  linarith

/-- For two closed cells `K t₁, K t₂` meeting along an interior point `x₀ ∈ interior (K t₁ ∪ K t₂)`
with `K t₁ ⊆ {ℓ ≥ 0}` and `K t₂ ⊆ {ℓ ≤ 0}` (`ℓ x₀ = 0`, `ℓ.linear ≠ 0`), every
`s ∈ polygonalSplineSpace K k μ` (`μ < k`) admits a unique smoothing cofactor `q` across `ℓ`. -/
theorem existsUnique_edge_cofactor_of_shared_edge {ι : Type*}
    {K : ι → Set (EuclideanSpace ℝ (Fin 2))} {k μ : ℕ} (hμk : μ < k)
    {s : cellDomain K → ℝ} (hs : s ∈ polygonalSplineSpace K k μ) {t₁ t₂ : ι}
    (hK₁ : IsClosed (K t₁))
    {P₁ P₂ : MvPolynomial (Fin 2) ℝ}
    (hP₁ : P₁ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k)
    (hP₂ : P₂ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k)
    (hs₁ : ∀ x (hx : x ∈ K t₁), s ⟨x, Set.mem_iUnion.mpr ⟨t₁, hx⟩⟩ = SimplexSpline.polyEval2 P₁ x)
    (hs₂ : ∀ x (hx : x ∈ K t₂), s ⟨x, Set.mem_iUnion.mpr ⟨t₂, hx⟩⟩ = SimplexSpline.polyEval2 P₂ x)
    {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀_int : x₀ ∈ interior (K t₁ ∪ K t₂)) (hx₀0 : ℓ x₀ = 0)
    (hside₁ : ∀ x ∈ K t₁, 0 ≤ ℓ x) (hside₂ : ∀ x ∈ K t₂, ℓ x ≤ 0) :
    ∃! q : MvPolynomial (Fin 2) ℝ,
      q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (k - (μ + 1)) ∧
      P₁ - P₂ = q * SimplexSpline.affineToMvPoly ℓ ^ (μ + 1) := by
  have hpos_in_K₁ : ∀ x ∈ interior (K t₁ ∪ K t₂), 0 ≤ ℓ x → x ∈ K t₁ := fun x hxU hge ↦ by
    rcases lt_or_eq_of_le hge with hgt | heq
    · exact (interior_subset hxU).resolve_right fun hx₂ ↦ not_le.mpr hgt (hside₂ x hx₂)
    · obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), ℓ.linear v ≠ 0 := by
        by_contra! hall; exact hℓ (LinearMap.ext hall)
      let w : EuclideanSpace ℝ (Fin 2) := if 0 < ℓ.linear v then v else -v
      have hw : 0 < ℓ.linear w := by
        dsimp [w]
        split_ifs with hp
        · exact hp
        · simp [lt_of_le_of_ne (not_lt.mp hp) hv]
      have hlim : Filter.Tendsto (fun n : ℕ ↦ x + ((n : ℝ) + 1)⁻¹ • w)
          (Filter.atTop : Filter ℕ) (𝓝 x) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.add (h0.smul_const w)
      refine hK₁.mem_of_tendsto hlim ?_
      filter_upwards [hlim.eventually (isOpen_interior.mem_nhds hxU)] with n hn
      have hpos_n : 0 < ℓ (x + ((n : ℝ) + 1)⁻¹ • w) := by
        rw [affineMap_apply_add, ← heq, zero_add, map_smul, smul_eq_mul]
        exact mul_pos (inv_pos.mpr (by positivity)) hw
      exact (interior_subset hn).resolve_right fun hx₂ ↦ not_le.mpr hpos_n (hside₂ _ hx₂)
  have hneg_in_K₂ : ∀ x ∈ interior (K t₁ ∪ K t₂), ℓ x < 0 → x ∈ K t₂ := fun x hxU hlt ↦
    (interior_subset hxU).resolve_left fun hx₁ ↦ not_lt.mpr (hside₁ x hx₁) hlt
  exact existsUnique_edge_cofactor_of_mem_spline hμk hs hP₁ hP₂ hs₁ hs₂ hℓ isOpen_interior
    ⟨x₀, hx₀_int, hx₀0⟩ hpos_in_K₁ hneg_in_K₂

/-- **Vertex / cycle conformality identity**: along any closed cycle of `m` cells `c : Fin m → ι`
whose consecutive polynomial differences satisfy
`P (c i) - P (c (i + 1)) = q i * (affineToMvPoly (ℓ i)) ^ (μ + 1)`, the sum of
`q i * (affineToMvPoly (ℓ i)) ^ (μ + 1)` vanishes identically in `MvPolynomial (Fin 2) ℝ`. -/
theorem sum_edge_cofactors_cycle_eq_zero {ι : Type*} {m : ℕ} (P : ι → MvPolynomial (Fin 2) ℝ)
    (c : Fin m → ι) (q : Fin m → MvPolynomial (Fin 2) ℝ)
    (ℓ : Fin m → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (μ : ℕ)
    (hstep : ∀ i : Fin m,
      P (c i) - P (c ⟨(i.1 + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩) =
        q i * SimplexSpline.affineToMvPoly (ℓ i) ^ (μ + 1)) :
    ∑ i : Fin m, q i * SimplexSpline.affineToMvPoly (ℓ i) ^ (μ + 1) = 0 := by
  cases m with
  | zero => simp
  | succ n =>
    simp_rw [← hstep, Finset.sum_sub_distrib]
    let σ : Equiv.Perm (Fin (n + 1)) :=
      { toFun := fun i ↦ ⟨(i.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
        invFun := fun i ↦ ⟨(i.1 + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
        left_inv := fun i ↦ by
          ext; dsimp
          have hi := i.2
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
          · have hm1 : (i.1 + 1) % (n + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm1, show i.1 + 1 + n = i.1 + (n + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
        right_inv := fun i ↦ by
          ext; dsimp
          have hi := i.2
          rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
          · rw [h0, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self n), Nat.mod_self]
          · have hm1 : (i.1 - 1) % (n + 1) = i.1 - 1 := Nat.mod_eq_of_lt (by omega)
            rw [show i.1 + n = (i.1 - 1) + (n + 1) by omega, Nat.add_mod_right, hm1,
              show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi] }
    have hperm : (∑ x : Fin (n + 1), P (c (σ x))) = ∑ x : Fin (n + 1), P (c x) :=
      Equiv.sum_comp σ (fun x ↦ P (c x))
    exact sub_eq_zero.mpr hperm.symm

private lemma iteratedFDeriv_affineToMvPoly_pow_eq_zero
    {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} {q : MvPolynomial (Fin 2) ℝ} {μ : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ℓ x = 0) :
    ∀ j ≤ μ, iteratedFDeriv ℝ j (SimplexSpline.polyEval2
      (q * SimplexSpline.affineToMvPoly ℓ ^ (μ + 1))) x = 0 := by
  intro j hj
  by_cases hℓ0 : ℓ.linear = 0
  · have hpoly0 : SimplexSpline.affineToMvPoly ℓ = 0 := by
      apply SimplexSpline.polyEval2_injective
      ext y
      rw [SimplexSpline.polyEval2_affineToMvPoly, map_zero, Pi.zero_apply]
      have hm := affineMap_apply_add ℓ x (y - x)
      rw [add_sub_cancel, hx, hℓ0, LinearMap.zero_apply, zero_add] at hm
      exact hm
    simp [hpoly0, zero_pow (Nat.succ_ne_zero μ)]
  · set R := q * SimplexSpline.affineToMvPoly ℓ ^ (μ + 1)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ SimplexSpline.polyEval2 q y * SimplexSpline.posPow (μ + 1) (ℓ y)
    have hg_smooth : ContDiff ℝ μ g :=
      SimplexSpline.contDiff_mul_posPow_affine
        ((SimplexSpline.contDiff_polyEval2 q).of_le le_top) ℓ
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), ℓ.linear v ≠ 0 := by
      by_contra! hall; exact hℓ0 (LinearMap.ext hall)
    let w : EuclideanSpace ℝ (Fin 2) := if 0 < ℓ.linear v then v else -v
    have hw : 0 < ℓ.linear w := by
      dsimp [w]
      split_ifs with hp
      · exact hp
      · simp [lt_of_le_of_ne (not_lt.mp hp) hv]
    have hseq_pos : Filter.Tendsto (fun n : ℕ ↦ x + ((n : ℝ) + 1)⁻¹ • w)
        (Filter.atTop : Filter ℕ) (𝓝 x) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add (h0.smul_const w)
    have hseq_neg : Filter.Tendsto (fun n : ℕ ↦ x - ((n : ℝ) + 1)⁻¹ • w)
        (Filter.atTop : Filter ℕ) (𝓝 x) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub (h0.smul_const w)
    have hg_x_zero : iteratedFDeriv ℝ j g x = 0 := by
      refine tendsto_nhds_unique
        (((hg_smooth.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousAt).tendsto.comp
          hseq_neg) ?_
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      set yn := x - ((n : ℝ) + 1)⁻¹ • w
      have hyn_neg : ℓ yn < 0 := by
        have hm := affineMap_apply_add ℓ x (-(((n : ℝ) + 1)⁻¹ • w))
        rw [← sub_eq_add_neg, hx, zero_add, map_neg, map_smul, smul_eq_mul] at hm
        dsimp [yn]; rw [hm]
        exact neg_lt_zero.mpr (mul_pos (inv_pos.mpr (by positivity)) hw)
      have heq_zero : g =ᶠ[𝓝 yn] 0 := by
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | ℓ z < 0} :=
          isOpen_lt ((SimplexSpline.contDiff_affineMap ℓ).continuous) continuous_const
        filter_upwards [hopen.mem_nhds hyn_neg] with z hz
        simp [g, SimplexSpline.posPow_of_neg hz]
      simpa using (heq_zero.iteratedFDeriv ℝ j).eq_of_nhds.symm
    refine tendsto_nhds_unique ?_
      (hg_x_zero ▸
        (((hg_smooth.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousAt).tendsto.comp
          hseq_pos))
    refine (((SimplexSpline.contDiff_polyEval2 R).continuous_iteratedFDeriv
      (le_top : (j : WithTop ℕ∞) ≤ ⊤)).continuousAt.tendsto.comp hseq_pos).congr'
      (Filter.Eventually.of_forall fun n ↦ ?_)
    set yn := x + ((n : ℝ) + 1)⁻¹ • w
    have hyn_pos : 0 < ℓ yn := by
      have hm := affineMap_apply_add ℓ x (((n : ℝ) + 1)⁻¹ • w)
      rw [hx, zero_add, map_smul, smul_eq_mul] at hm
      dsimp [yn]; rw [hm]
      exact mul_pos (inv_pos.mpr (by positivity)) hw
    have heq_R : SimplexSpline.polyEval2 R =ᶠ[𝓝 yn] g := by
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < ℓ z} :=
        isOpen_lt continuous_const ((SimplexSpline.contDiff_affineMap ℓ).continuous)
      filter_upwards [hopen.mem_nhds hyn_pos] with z hz
      change SimplexSpline.polyEval2 (q * SimplexSpline.affineToMvPoly ℓ ^ (μ + 1)) z =
        SimplexSpline.polyEval2 q z * SimplexSpline.posPow (μ + 1) (ℓ z)
      rw [SimplexSpline.posPow_of_nonneg hz.le, SimplexSpline.polyEval2_mul,
        SimplexSpline.polyEval2_pow, SimplexSpline.polyEval2_affineToMvPoly]
    exact (heq_R.iteratedFDeriv ℝ j).eq_of_nhds

/-- **Converse of Wang's smoothing cofactor theorem**: if a family of polynomials
`P : ι → MvPolynomial (Fin 2) ℝ` (`P t ∈ restrictTotalDegree (Fin 2) ℝ k`) over a finite closed
cell cover `K` satisfies that any two cells `t₁, t₂` containing a common point `x` are connected by
a chain of cells containing `x` whose consecutive polynomial differences have the smoothing-cofactor
form `q * (affineToMvPoly ℓ) ^ (μ + 1)` with `ℓ x = 0`, then `P` glues to a global spline
`s ∈ polygonalSplineSpace K k μ`. -/
theorem mem_polygonalSplineSpace_of_edge_cofactors {ι : Type*} [Finite ι]
    {K : ι → Set (EuclideanSpace ℝ (Fin 2))} (hK : ∀ t, IsClosed (K t)) {k μ : ℕ}
    (P : ι → MvPolynomial (Fin 2) ℝ)
    (hP : ∀ t, P t ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k)
    (hchain : ∀ t₁ t₂ x, x ∈ K t₁ ∩ K t₂ →
      ∃ (m : ℕ) (c : Fin (m + 1) → ι), c 0 = t₁ ∧ c (Fin.last m) = t₂ ∧
        ∀ i : Fin m, ∃ (q : MvPolynomial (Fin 2) ℝ) (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ),
          ℓ x = 0 ∧
          P (c i.castSucc) - P (c i.succ) = q * SimplexSpline.affineToMvPoly ℓ ^ (μ + 1)) :
    ∃ s ∈ polygonalSplineSpace K k μ,
      ∀ t x (hx : x ∈ K t),
        s ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ = SimplexSpline.polyEval2 (P t) x := by
  classical
  have hmatch : ∀ t₁ t₂, ∀ j ≤ μ, ∀ x ∈ K t₁ ∩ K t₂,
      iteratedFDeriv ℝ j (SimplexSpline.polyEval2 (P t₁)) x =
        iteratedFDeriv ℝ j (SimplexSpline.polyEval2 (P t₂)) x := by
    intro t₁ t₂ j hj x hx
    obtain ⟨m, c, hc0, hcm, hstep⟩ := hchain t₁ t₂ x hx
    rw [← hc0, ← hcm]
    clear hc0 hcm hx
    induction m with
    | zero => rfl
    | succ m ih =>
      have hprev := ih (fun i ↦ c i.castSucc) (fun i ↦ hstep i.castSucc)
      obtain ⟨q, ℓ, hℓx, hdiff⟩ := hstep (Fin.last m)
      have heq_step :
          iteratedFDeriv ℝ j (SimplexSpline.polyEval2 (P (c (Fin.last m).castSucc))) x =
            iteratedFDeriv ℝ j (SimplexSpline.polyEval2 (P (c (Fin.last (m + 1))))) x := by
        have hP_eq : SimplexSpline.polyEval2 (P (c (Fin.last m).castSucc)) =
            SimplexSpline.polyEval2 (P (c (Fin.last m).succ)) +
            SimplexSpline.polyEval2 (q * SimplexSpline.affineToMvPoly ℓ ^ (μ + 1)) := by
          rw [← map_add, ← hdiff, add_sub_cancel]
        rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl] at hP_eq
        rw [hP_eq, iteratedFDeriv_add_apply
          (((SimplexSpline.contDiff_polyEval2 _).of_le le_top).contDiffAt)
          (((SimplexSpline.contDiff_polyEval2 _).of_le le_top).contDiffAt),
          iteratedFDeriv_affineToMvPoly_pow_eq_zero hℓx j hj, add_zero]
      exact hprev.trans heq_step
  have hval_eq : ∀ t₁ t₂ x, x ∈ K t₁ → x ∈ K t₂ →
      SimplexSpline.polyEval2 (P t₁) x = SimplexSpline.polyEval2 (P t₂) x :=
    fun t₁ t₂ x hx₁ hx₂ ↦ by
      simpa [iteratedFDeriv_zero_apply] using
        congrArg (fun L ↦ L (fun i : Fin 0 ↦ Fin.elim0 i))
          (hmatch t₁ t₂ 0 (Nat.zero_le μ) x ⟨hx₁, hx₂⟩)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    if h : ∃ t, x ∈ K t then SimplexSpline.polyEval2 (P (Classical.choose h)) x else 0
  have hF_agree : ∀ t, ∀ x ∈ K t, F x = SimplexSpline.polyEval2 (P t) x := fun t x hx ↦ by
    have hex : ∃ t', x ∈ K t' := ⟨t, hx⟩
    simp only [F, hex, ↓reduceDIte]
    exact hval_eq (Classical.choose hex) t x (Classical.choose_spec hex) hx
  have hF_diff : ContDiffOn ℝ μ F (interior (cellDomain K)) :=
    contDiffOn_interior_iUnion_of_iteratedFDeriv_eq hK μ
      (fun t ↦ (SimplexSpline.contDiff_polyEval2 (P t)).of_le le_top) hF_agree hmatch
  let s : cellDomain K → ℝ := fun x ↦ F x.1
  refine ⟨s, ⟨fun t ↦ ⟨SimplexSpline.polyEval2 (P t),
    SimplexSpline.mem_polyFun2_iff.mpr ⟨P t, hP t, rfl⟩,
    fun x hx ↦ hF_agree t x hx⟩, F, fun _ ↦ rfl, hF_diff⟩,
    fun t x hx ↦ hF_agree t x hx⟩

/-- Given a base cell `t₀ : ι`, `homogeneousPolygonalSplineSpace K k μ t₀` is the submodule of
splines in `polygonalSplineSpace K k μ` vanishing identically on `K t₀` (representing the space of
admissible smoothing-cofactor tuples via $P_t - P_{t_0}$). -/
@[expose] noncomputable def homogeneousPolygonalSplineSpace {ι : Type*}
    (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (k μ : ℕ) (t₀ : ι) :
    Submodule ℝ (cellDomain K → ℝ) where
  carrier := {s ∈ polygonalSplineSpace K k μ |
    ∀ x (hx : x ∈ K t₀), s ⟨x, Set.mem_iUnion.mpr ⟨t₀, hx⟩⟩ = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, fun x hx ↦ by simp [ha.2 x hx, hb.2 x hx]⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ c ha.1, fun x hx ↦ by simp [ha.2 x hx]⟩

/-- **Wang's spline decomposition equivalence**: whenever a base cell `K t₀` has nonempty open
interior, `polygonalSplineSpace K k μ` is linearly isomorphic to
`polyFun2 k × homogeneousPolygonalSplineSpace K k μ t₀`. -/
noncomputable def polygonalSplineBaseEquiv {ι : Type*}
    {K : ι → Set (EuclideanSpace ℝ (Fin 2))} (k μ : ℕ) {t₀ : ι}
    (ht₀ : (interior (K t₀)).Nonempty) :
    polygonalSplineSpace K k μ ≃ₗ[ℝ]
      SimplexSpline.polyFun2 k × homogeneousPolygonalSplineSpace K k μ t₀ := by
  classical
  let basePoly (s : polygonalSplineSpace K k μ) : MvPolynomial (Fin 2) ℝ :=
    Classical.choose (existsUnique_cell_poly_of_mem_polygonalSplineSpace s.2 ht₀)
  have hbasePoly_mem : ∀ s : polygonalSplineSpace K k μ,
      basePoly s ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k := fun s ↦
    (Classical.choose_spec (existsUnique_cell_poly_of_mem_polygonalSplineSpace s.2 ht₀)).1.1
  have hbasePoly_eval : ∀ (s : polygonalSplineSpace K k μ) (x : EuclideanSpace ℝ (Fin 2))
      (hx : x ∈ K t₀),
      s.1 ⟨x, Set.mem_iUnion.mpr ⟨t₀, hx⟩⟩ = SimplexSpline.polyEval2 (basePoly s) x := fun s ↦
    (Classical.choose_spec (existsUnique_cell_poly_of_mem_polygonalSplineSpace s.2 ht₀)).1.2
  have hbase_eq : ∀ (s : polygonalSplineSpace K k μ) (Q : MvPolynomial (Fin 2) ℝ),
      Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k →
      (∀ x (hx : x ∈ K t₀), s.1 ⟨x, Set.mem_iUnion.mpr ⟨t₀, hx⟩⟩ = SimplexSpline.polyEval2 Q x) →
      basePoly s = Q := fun s Q hQ hsQ ↦
    ((Classical.choose_spec (existsUnique_cell_poly_of_mem_polygonalSplineSpace s.2 ht₀)).2 Q
      ⟨hQ, hsQ⟩).symm
  let embedPoly (p : SimplexSpline.polyFun2 k) : polygonalSplineSpace K k μ :=
    ⟨fun x ↦ p.1 x.1,
      ⟨fun _ ↦ ⟨p.1, p.2, fun _ _ ↦ rfl⟩, p.1, fun _ ↦ rfl,
        ((SimplexSpline.contDiff_of_mem_polyFun2 p.2).of_le le_top).contDiffOn⟩⟩
  have hbase_add : ∀ s₁ s₂ : polygonalSplineSpace K k μ,
      basePoly (s₁ + s₂) = basePoly s₁ + basePoly s₂ := fun s₁ s₂ ↦
    hbase_eq (s₁ + s₂) (basePoly s₁ + basePoly s₂)
      (Submodule.add_mem _ (hbasePoly_mem s₁) (hbasePoly_mem s₂)) fun x hx ↦ by
        change s₁.1 ⟨x, _⟩ + s₂.1 ⟨x, _⟩ = SimplexSpline.polyEval2 (basePoly s₁ + basePoly s₂) x
        rw [hbasePoly_eval s₁ x hx, hbasePoly_eval s₂ x hx, map_add, Pi.add_apply]
  have hbase_smul : ∀ (c : ℝ) (s : polygonalSplineSpace K k μ),
      basePoly (c • s) = c • basePoly s := fun c s ↦
    hbase_eq (c • s) (c • basePoly s)
      (Submodule.smul_mem _ c (hbasePoly_mem s)) fun x hx ↦ by
        change c * s.1 ⟨x, _⟩ = SimplexSpline.polyEval2 (c • basePoly s) x
        rw [hbasePoly_eval s x hx, map_smul, Pi.smul_apply, smul_eq_mul]
  exact
    { toFun := fun s ↦
        (⟨SimplexSpline.polyEval2 (basePoly s),
            SimplexSpline.mem_polyFun2_iff.mpr ⟨basePoly s, hbasePoly_mem s, rfl⟩⟩,
         ⟨s.1 - (embedPoly ⟨SimplexSpline.polyEval2 (basePoly s),
            SimplexSpline.mem_polyFun2_iff.mpr ⟨basePoly s, hbasePoly_mem s, rfl⟩⟩).1,
          Submodule.sub_mem _ s.2 (embedPoly _).2,
          fun x hx ↦ sub_eq_zero.mpr (hbasePoly_eval s x hx)⟩)
      map_add' := fun s₁ s₂ ↦ by ext x <;> simp [hbase_add s₁ s₂, embedPoly]; ring
      map_smul' := fun c s ↦ by ext x <;> simp [hbase_smul c s, embedPoly]; ring
      invFun := fun ph ↦ embedPoly ph.1 + ⟨ph.2.1, ph.2.2.1⟩
      left_inv := fun s ↦ by ext x; simp [embedPoly]
      right_inv := fun ⟨p, h⟩ ↦ by
        obtain ⟨Q, hQ, hpQ⟩ := SimplexSpline.mem_polyFun2_iff.mp p.2
        have hbp : basePoly (embedPoly p + ⟨h.1, h.2.1⟩) = Q :=
          hbase_eq _ Q hQ fun x hx ↦ by
            change p.1 x + h.1 ⟨x, Set.mem_iUnion.mpr ⟨t₀, hx⟩⟩ = SimplexSpline.polyEval2 Q x
            rw [h.2.2 x hx, add_zero, hpQ]
        ext x
        · change SimplexSpline.polyEval2 (basePoly (embedPoly p + ⟨h.1, h.2.1⟩)) x = p.1 x
          rw [hbp, hpQ]
        · change (p.1 x.1 + h.1 x) -
            SimplexSpline.polyEval2 (basePoly (embedPoly p + ⟨h.1, h.2.1⟩)) x.1 = h.1 x
          rw [hbp, hpQ]; ring }

/-- **Wang's dimension formula**: for any finite cell partition `K` whose cells have nonempty open
interiors and any base cell `t₀`,
$\dim S_k^\mu(\Delta) = \binom{k + 2}{2} + \dim S_{k,\mathrm{hom}}^\mu(\Delta, t_0)$. -/
theorem finrank_polygonalSplineSpace_eq_choose_add {ι : Type*} [Finite ι]
    {K : ι → Set (EuclideanSpace ℝ (Fin 2))} (hK_int : ∀ t, (interior (K t)).Nonempty)
    (k μ : ℕ) (t₀ : ι) :
    Module.finrank ℝ (polygonalSplineSpace K k μ) =
      (k + 2).choose 2 + Module.finrank ℝ (homogeneousPolygonalSplineSpace K k μ t₀) := by
  classical
  let _ := Fintype.ofFinite ι
  let cP (s : polygonalSplineSpace K k μ) (t : ι) :=
    Classical.choose (existsUnique_cell_poly_of_mem_polygonalSplineSpace s.2 (hK_int t))
  have hcP (s : polygonalSplineSpace K k μ) (t : ι) :=
    Classical.choose_spec (existsUnique_cell_poly_of_mem_polygonalSplineSpace s.2 (hK_int t))
  let cellMap : polygonalSplineSpace K k μ →ₗ[ℝ] (ι → SimplexSpline.polyFun2 k) :=
    { toFun := fun s t ↦ ⟨SimplexSpline.polyEval2 (cP s t),
        SimplexSpline.mem_polyFun2_iff.mpr ⟨cP s t, (hcP s t).1.1, rfl⟩⟩
      map_add' := fun s₁ s₂ ↦ by
        ext t x
        have heq : cP (s₁ + s₂) t = cP s₁ t + cP s₂ t :=
          ((hcP (s₁ + s₂) t).2 _ ⟨Submodule.add_mem _ (hcP s₁ t).1.1 (hcP s₂ t).1.1, fun y hy ↦ by
            change s₁.1 ⟨y, _⟩ + s₂.1 ⟨y, _⟩ = SimplexSpline.polyEval2 _ y
            rw [(hcP s₁ t).1.2 y hy, (hcP s₂ t).1.2 y hy, map_add, Pi.add_apply]⟩).symm
        change SimplexSpline.polyEval2 _ x = _; rw [heq, map_add, Pi.add_apply]; rfl
      map_smul' := fun c s ↦ by
        ext t x
        have heq : cP (c • s) t = c • cP s t :=
          ((hcP (c • s) t).2 _ ⟨Submodule.smul_mem _ c (hcP s t).1.1, fun y hy ↦ by
            change c * s.1 ⟨y, _⟩ = SimplexSpline.polyEval2 _ y
            rw [(hcP s t).1.2 y hy, map_smul, Pi.smul_apply, smul_eq_mul]⟩).symm
        change SimplexSpline.polyEval2 _ x = _; rw [heq, map_smul, Pi.smul_apply]; rfl }
  have hcell_inj : Function.Injective cellMap := fun s₁ s₂ heq ↦ by
    ext ⟨x, hx⟩; obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hx
    exact ((hcP s₁ t).1.2 x hxt).trans
      ((congrArg (fun f : ι → SimplexSpline.polyFun2 k ↦ (f t).1 x) heq).trans
        ((hcP s₂ t).1.2 x hxt).symm)
  have _ : Module.Finite ℝ (polygonalSplineSpace K k μ) :=
    Module.Finite.of_injective cellMap hcell_inj
  let e := polygonalSplineBaseEquiv (K := K) k μ (hK_int t₀)
  have _ : Module.Finite ℝ (homogeneousPolygonalSplineSpace K k μ t₀) :=
    Module.Finite.of_surjective (LinearMap.snd ℝ _ _ ∘ₗ e.toLinearMap)
      (Prod.snd_surjective.comp e.surjective)
  rw [e.finrank_eq, Module.finrank_prod, SimplexSpline.finrank_polyFun2]

/-- **Wang's dimension formula on planar triangulations**: for any finite planar triangle family
`T` and base triangle `t₀`,
$\dim S_k^\mu(T) = \binom{k + 2}{2} + \dim S_{k,\mathrm{hom}}^\mu(T, t_0)$. -/
theorem finrank_bivariateSplineSpace_eq_choose_add {ι : Type*} [Finite ι]
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k μ : ℕ) (t₀ : ι) :
    Module.finrank ℝ (bivariateSplineSpace T k μ) =
      (k + 2).choose 2 +
        Module.finrank ℝ
          (homogeneousPolygonalSplineSpace (fun t ↦ (T t).closedSimplex) k μ t₀) :=
  finrank_polygonalSplineSpace_eq_choose_add (fun t ↦ (T t).openSimplex_nonempty) k μ t₀

end SplineSpaces

/-! ### 3. Three-Side Polynomial Basis, Conformality System & Apolarity Dichotomy -/

section ConformalityApolarity

open MvPolynomial SimplexSpline

/-- If three planar affine functionals `u, v, w` vanish pairwise at three points `c, a, b` where the
remaining functional is nonzero (`u c = 0, v c = 0, w c ≠ 0`, `v a = 0, w a = 0, u a ≠ 0`,
`w b = 0, u b = 0, v b ≠ 0`), then `affineToMvPoly u, affineToMvPoly v, affineToMvPoly w` are
linearly independent over `ℝ`. -/
theorem linearIndependent_uvw_poly {u v w : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (huc : u c = 0) (hvc : v c = 0) (hwc : w c ≠ 0) (hva : v a = 0) (hwa : w a = 0)
    (hua : u a ≠ 0) (hwb : w b = 0) (hub : u b = 0) (hvb : v b ≠ 0) :
    LinearIndependent ℝ ![affineToMvPoly u, affineToMvPoly v, affineToMvPoly w] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have hev (p : EuclideanSpace ℝ (Fin 2)) : g 0 * u p + g 1 * v p + g 2 * w p = 0 := by
    have h := congrArg (fun P ↦ polyEval2 P p) hg; rw [Fin.sum_univ_three] at h
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_add, map_smul, map_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, polyEval2_affineToMvPoly] using h
  fin_cases i
  · exact (mul_eq_zero.mp (by simpa [hva, hwa] using hev a)).resolve_right hua
  · exact (mul_eq_zero.mp (by simpa [hub, hwb] using hev b)).resolve_right hvb
  · exact (mul_eq_zero.mp (by simpa [huc, hvc] using hev c)).resolve_right hwc

/-- The `ℝ`-algebra homomorphism `MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ` sending
`X 0, X 1, X 2` to `affineToMvPoly u, affineToMvPoly v, affineToMvPoly w`. -/
noncomputable def uvwAlgHom (u v w : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  aeval ![affineToMvPoly u, affineToMvPoly v, affineToMvPoly w]

@[simp, grind =]
theorem uvwAlgHom_X_zero (u v w : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    uvwAlgHom u v w (X 0) = affineToMvPoly u := by simp [uvwAlgHom]

@[simp, grind =]
theorem uvwAlgHom_X_one (u v w : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    uvwAlgHom u v w (X 1) = affineToMvPoly v := by simp [uvwAlgHom]

@[simp, grind =]
theorem uvwAlgHom_X_two (u v w : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    uvwAlgHom u v w (X 2) = affineToMvPoly w := by simp [uvwAlgHom]

private lemma isHomogeneous_eval_smul {σ : Type*} {d : ℕ} {H : MvPolynomial σ ℝ}
    (hH : H.IsHomogeneous d) (s : ℝ) (x : σ → ℝ) :
    eval (s • x) H = s ^ d * eval x H := by
  rw [H.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hH (mem_support_iff.mp hm)
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]; ring

/-- **Homogeneous injectivity of `uvwAlgHom`**: if `u, v, w` form the three sides of a
non-degenerate triangle `(a, b, c)` (`u c = v c = 0, w c ≠ 0`, etc.), then for every homogeneous
polynomial `H ∈ MvPolynomial (Fin 3) ℝ` of degree `d`, `uvwAlgHom u v w H = 0` implies `H = 0`. -/
theorem uvwAlgHom_injective_on_homogeneous {u v w : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (huc : u c = 0) (hvc : v c = 0) (hwc : w c ≠ 0) (hva : v a = 0) (hwa : w a = 0)
    (hua : u a ≠ 0) (hwb : w b = 0) (hub : u b = 0) (hvb : v b ≠ 0)
    {d : ℕ} {H : MvPolynomial (Fin 3) ℝ} (hH : H.IsHomogeneous d)
    (hzero : uvwAlgHom u v w H = 0) : H = 0 := by
  have heval_open (r s t : ℝ) (hσ : r / u a + s / v b + t / w c ≠ 0) :
      eval ![r, s, t] H = 0 := by
    set σ := r / u a + s / v b + t / w c
    let α := (r / u a) / σ; let β := (s / v b) / σ
    let p : EuclideanSpace ℝ (Fin 2) := c + (α • (a - c) + β • (b - c))
    have haff (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
        ℓ p = α * ℓ a + β * ℓ b + ((t / w c) / σ) * ℓ c := by
      have hl (y) : ℓ.linear (y - c) = ℓ y - ℓ c := by
        have h := affineMap_apply_add ℓ c (y - c); rw [add_sub_cancel] at h; linarith
      have hγ : 1 - α - β = (t / w c) / σ := by
        have : α + β + (t / w c) / σ = 1 := by dsimp [α, β]; rw [← add_div, ← add_div, div_self hσ]
        linarith
      rw [← hγ, show ℓ p = ℓ c + ℓ.linear (α • (a - c) + β • (b - c)) from
        affineMap_apply_add ℓ c _, map_add, map_smul, map_smul, hl a, hl b, smul_eq_mul,
        smul_eq_mul]; ring
    have hup : u p = r / σ := by
      dsimp [α, β] at haff; rw [haff u, hub, huc]; field_simp [hua, hσ]; ring
    have hvp : v p = s / σ := by
      dsimp [α, β] at haff; rw [haff v, hva, hvc]; field_simp [hvb, hσ]; ring
    have hwp : w p = t / σ := by
      dsimp [α, β] at haff; rw [haff w, hwa, hwb]; field_simp [hwc, hσ]; ring
    have hcomp : (eval (fun i : Fin 2 ↦ p i)).comp (uvwAlgHom u v w).toRingHom =
        eval ![u p, v p, w p] := ringHom_ext (fun _ ↦ by simp) fun i ↦ by
      fin_cases i <;> simpa [uvwAlgHom] using polyEval2_affineToMvPoly _ p
    have hev_p : eval ![u p, v p, w p] H = 0 :=
      (congrArg (fun f : MvPolynomial (Fin 3) ℝ →+* ℝ ↦ f H) hcomp).symm.trans
        (by simpa using congrArg (eval (fun i : Fin 2 ↦ p i)) hzero)
    rw [show ![r, s, t] = σ • ![u p, v p, w p] by
      ext i; fin_cases i <;> simp [hup, hvp, hwp, mul_div_cancel₀ _ hσ],
      isHomogeneous_eval_smul hH, hev_p, mul_zero]
  apply MvPolynomial.funext; intro x
  rw [show x = ![x 0, x 1, x 2] by ext i; fin_cases i <;> rfl]
  by_cases h0 : x 0 / u a + x 1 / v b + x 2 / w c ≠ 0
  · exact heval_open (x 0) (x 1) (x 2) h0
  · push Not at h0
    let q : ℝ[X] := aeval ![Polynomial.C (x 0) + Polynomial.C (u a) * Polynomial.X,
      Polynomial.C (x 1), Polynomial.C (x 2)] H
    have hq_eval (t : ℝ) : q.eval t = eval ![x 0 + u a * t, x 1, x 2] H :=
      congrArg (fun f : MvPolynomial (Fin 3) ℝ →+* ℝ ↦ f H)
        (show (Polynomial.evalRingHom t).comp (aeval
            ![Polynomial.C (x 0) + Polynomial.C (u a) * Polynomial.X,
              Polynomial.C (x 1), Polynomial.C (x 2)]).toRingHom =
            eval ![x 0 + u a * t, x 1, x 2] from
          ringHom_ext (fun _ ↦ by simp) fun i ↦ by fin_cases i <;> simp)
    have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
      ((Set.Ioo_infinite zero_lt_one).mono fun t ht ↦ by
        change q.eval t = 0; rw [hq_eval]; apply heval_open
        rw [add_div, mul_div_cancel_left₀ t hua]
        exact (show x 0 / u a + t + x 1 / v b + x 2 / w c = t by linarith).symm ▸ ht.1.ne')
    simpa [hq0] using (hq_eval 0).symm

/-- The generalized Morgan-Scott vertex conformality space: tuples `(c₁, c₂, c₃, cu, cv, cw)` of
constant smoothing cofactors satisfying the three interior-vertex conformality identities of degree
`μ + 1`. -/
@[expose] noncomputable def msConformalitySpace (μ : ℕ) (u v w : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (l₁ l₂ l₃ : Fin (μ + 1) → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    Submodule ℝ ((Fin (μ + 1) → ℝ) × (Fin (μ + 1) → ℝ) × (Fin (μ + 1) → ℝ) × ℝ × ℝ × ℝ) where
  carrier := {Λ |
    (∑ i, C (Λ.1 i) * affineToMvPoly (l₁ i) ^ (μ + 1)) +
      C Λ.2.2.2.1 * affineToMvPoly u ^ (μ + 1) + C Λ.2.2.2.2.1 * affineToMvPoly v ^ (μ + 1) = 0 ∧
    (∑ j, C (Λ.2.1 j) * affineToMvPoly (l₂ j) ^ (μ + 1)) -
      C Λ.2.2.2.2.1 * affineToMvPoly v ^ (μ + 1) + C Λ.2.2.2.2.2 * affineToMvPoly w ^ (μ + 1) = 0 ∧
    (∑ r, C (Λ.2.2.1 r) * affineToMvPoly (l₃ r) ^ (μ + 1)) -
      C Λ.2.2.2.2.2 * affineToMvPoly w ^ (μ + 1) - C Λ.2.2.2.1 * affineToMvPoly u ^ (μ + 1) = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul,
      Finset.sum_add_distrib] at hx hy ⊢
    exact ⟨by linear_combination hx.1 + hy.1, by linear_combination hx.2.1 + hy.2.1,
      by linear_combination hx.2.2 + hy.2.2⟩
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      map_mul, mul_assoc, ← Finset.mul_sum] at hx ⊢
    exact ⟨by linear_combination (C c : MvPolynomial (Fin 2) ℝ) * hx.1,
      by linear_combination (C c : MvPolynomial (Fin 2) ℝ) * hx.2.1,
      by linear_combination (C c : MvPolynomial (Fin 2) ℝ) * hx.2.2⟩

@[grind =]
theorem mem_msConformalitySpace_iff {μ : ℕ} {u v w : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    {l₁ l₂ l₃ : Fin (μ + 1) → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    {Λ : (Fin (μ + 1) → ℝ) × (Fin (μ + 1) → ℝ) × (Fin (μ + 1) → ℝ) × ℝ × ℝ × ℝ} :
    Λ ∈ msConformalitySpace μ u v w l₁ l₂ l₃ ↔
      (∑ i, C (Λ.1 i) * affineToMvPoly (l₁ i) ^ (μ + 1)) +
        C Λ.2.2.2.1 * affineToMvPoly u ^ (μ + 1) + C Λ.2.2.2.2.1 * affineToMvPoly v ^ (μ + 1) = 0 ∧
      (∑ j, C (Λ.2.1 j) * affineToMvPoly (l₂ j) ^ (μ + 1)) -
        C Λ.2.2.2.2.1 * affineToMvPoly v ^ (μ + 1) +
          C Λ.2.2.2.2.2 * affineToMvPoly w ^ (μ + 1) = 0 ∧
      (∑ r, C (Λ.2.2.1 r) * affineToMvPoly (l₃ r) ^ (μ + 1)) -
        C Λ.2.2.2.2.2 * affineToMvPoly w ^ (μ + 1) - C Λ.2.2.2.1 * affineToMvPoly u ^ (μ + 1) = 0 :=
  Iff.rfl

/-- The global power-syzygy space: outer cofactor triples `(c₁, c₂, c₃)` whose degree-`μ + 1`
powers sum to zero in `MvPolynomial (Fin 2) ℝ`. -/
@[expose] noncomputable def msGlobalSyzygySpace (μ : ℕ)
    (l₁ l₂ l₃ : Fin (μ + 1) → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    Submodule ℝ ((Fin (μ + 1) → ℝ) × (Fin (μ + 1) → ℝ) × (Fin (μ + 1) → ℝ)) where
  carrier := {Λ |
    (∑ i, C (Λ.1 i) * affineToMvPoly (l₁ i) ^ (μ + 1)) +
      (∑ j, C (Λ.2.1 j) * affineToMvPoly (l₂ j) ^ (μ + 1)) +
      (∑ r, C (Λ.2.2 r) * affineToMvPoly (l₃ r) ^ (μ + 1)) = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul,
      Finset.sum_add_distrib] at hx hy ⊢
    linear_combination hx + hy
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      map_mul, mul_assoc, ← Finset.mul_sum] at hx ⊢
    linear_combination (C c : MvPolynomial (Fin 2) ℝ) * hx

@[simp, grind =]
theorem mem_msGlobalSyzygySpace_iff {μ : ℕ}
    {l₁ l₂ l₃ : Fin (μ + 1) → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    {Λ : (Fin (μ + 1) → ℝ) × (Fin (μ + 1) → ℝ) × (Fin (μ + 1) → ℝ)} :
    Λ ∈ msGlobalSyzygySpace μ l₁ l₂ l₃ ↔
      (∑ i, C (Λ.1 i) * affineToMvPoly (l₁ i) ^ (μ + 1)) +
        (∑ j, C (Λ.2.1 j) * affineToMvPoly (l₂ j) ^ (μ + 1)) +
        (∑ r, C (Λ.2.2 r) * affineToMvPoly (l₃ r) ^ (μ + 1)) = 0 := Iff.rfl

private lemma affineToMvPoly_smul_add {u v : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (α β : ℝ) :
    affineToMvPoly (α • u + β • v) = C α * affineToMvPoly u + C β * affineToMvPoly v := by
  apply polyEval2_injective; ext x
  rw [polyEval2_affineToMvPoly, map_add, Pi.add_apply, polyEval2_mul, polyEval2_mul,
    polyEval2_affineToMvPoly, polyEval2_affineToMvPoly]; simp

private noncomputable def pSum {m : ℕ} (c a b : Fin m → ℝ) (p q : Fin 3) : MvPolynomial (Fin 3) ℝ :=
  ∑ i, C (c i) * (C (a i) * X p + C (b i) * X q) ^ m

private lemma pSum_isHomogeneous {m : ℕ} (c a b : Fin m → ℝ) (p q : Fin 3) :
    (pSum c a b p q).IsHomogeneous m :=
  IsHomogeneous.sum _ _ m fun i _ ↦ (by simpa only [one_mul] using
    ((isHomogeneous_C_mul_X (a i) p).add (isHomogeneous_C_mul_X (b i) q)).pow m :
    IsHomogeneous _ m).C_mul (c i)

private lemma aeval_pSum_zero_right {m : ℕ} (c a b : Fin m → ℝ) (p q : Fin 3)
    (g : Fin 3 → MvPolynomial (Fin 3) ℝ) (hq : g q = 0) :
    aeval g (pSum c a b p q) = C (∑ i, c i * a i ^ m) * (g p) ^ m := by
  rw [pSum, map_sum, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [hq, algebraMap_eq, mul_pow, mul_assoc]

private lemma linear_combo_pow_eq_sum_monomial {σ : Type*} (α β : ℝ) (p q : σ) (m : ℕ) :
    (C α * X p + C β * X q : MvPolynomial σ ℝ) ^ m =
      ∑ k ∈ Finset.range (m + 1), monomial (Finsupp.single p k + Finsupp.single q (m - k))
        ((m.choose k : ℝ) * (α ^ k * β ^ (m - k))) := by
  rw [Commute.add_pow (Commute.all _ _)]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast, X_pow_eq_monomial, X_pow_eq_monomial,
    C_mul_monomial, C_mul_monomial, monomial_mul_monomial, mul_comm _ (C _), C_mul_monomial]
  congr 1; ring

private noncomputable def binaryPencilPoly {m : ℕ} (a b : Fin m → ℝ) : ℝ[X] :=
  ∏ i : Fin m, (Polynomial.C (a i) * Polynomial.X - Polynomial.C (b i))

private lemma binaryPencilPoly_natDegree_le {m : ℕ} (a b : Fin m → ℝ) :
    (binaryPencilPoly a b).natDegree ≤ m := by
  rw [binaryPencilPoly]
  have h1 (j : Fin m) :
      (Polynomial.C (a j) * Polynomial.X - Polynomial.C (b j)).natDegree ≤ 1 := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]; exact Polynomial.natDegree_linear_le
  exact (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ h1 j).trans (by simp))

private lemma binaryPencilPoly_coeff_zero {m : ℕ} (a b : Fin m → ℝ) :
    (binaryPencilPoly a b).coeff 0 = (-1 : ℝ) ^ m * ∏ i : Fin m, b i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, binaryPencilPoly, Polynomial.eval_prod]
  simp [Finset.prod_neg]

private lemma binaryPencilPoly_coeff_top {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ i, a i ≠ 0) :
    (binaryPencilPoly a b).coeff m = ∏ i : Fin m, a i := by
  have hdeg (i : Fin m) :
      (Polynomial.C (a i) * Polynomial.X - Polynomial.C (b i)).natDegree = 1 := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]; exact Polynomial.natDegree_linear (ha i)
  have hlead (i : Fin m) :
      (Polynomial.C (a i) * Polynomial.X - Polynomial.C (b i)).leadingCoeff = a i := by
    rw [Polynomial.leadingCoeff, hdeg i, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_of_ne_zero one_ne_zero]; simp
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Polynomial.C (a i) * Polynomial.X - Polynomial.C (b i) ≠ 0 := fun i _ h0 ↦
    ha i (by simpa [h0] using (hlead i).symm)
  rw [show (binaryPencilPoly a b).coeff m = (binaryPencilPoly a b).leadingCoeff by
    rw [Polynomial.leadingCoeff, binaryPencilPoly, Polynomial.natDegree_prod _ _ hne]
    simp [hdeg], binaryPencilPoly, Polynomial.leadingCoeff_prod]; simp [hlead]

private lemma mul_div_pow_eq {α β : ℝ} (hα : α ≠ 0) {m s : ℕ} (hs : s ≤ m) :
    α ^ m * (β / α) ^ s = α ^ (m - s) * β ^ s := by
  have hpow : α ^ m = α ^ (m - s) * α ^ s := by rw [← pow_add, Nat.sub_add_cancel hs]
  have hαs : α ^ s ≠ 0 := pow_ne_zero s hα; rw [div_pow, hpow]; field_simp [hαs]

private lemma apolar_sum_power_eq_zero {m : ℕ} {a b : Fin m → ℝ} (ha : ∀ j, a j ≠ 0) (i : Fin m) :
    (∑ s ∈ Finset.range (m + 1),
      (binaryPencilPoly a b).coeff s * (a i ^ (m - s) * b i ^ s)) = 0 := by
  have hroot : (binaryPencilPoly a b).eval (b i / a i) = 0 := by
    rw [binaryPencilPoly, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mul_div_cancel₀ _ (ha i)])
  have hexp := Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (binaryPencilPoly_natDegree_le a b)) (b i / a i)
  suffices h : (∑ s ∈ Finset.range (m + 1),
      (binaryPencilPoly a b).coeff s * (a i ^ (m - s) * b i ^ s)) =
      a i ^ m * ∑ s ∈ Finset.range (m + 1), (binaryPencilPoly a b).coeff s * (b i / a i) ^ s by
    rw [h, ← hexp, hroot, mul_zero]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s hs ↦ by
    rw [← mul_div_pow_eq (ha i) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]; ring

private lemma vandermonde_power_injective {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, a i ≠ 0) (hdist : Pairwise fun i j ↦ b i / a i ≠ b j / a j) {c : Fin m → ℝ}
    (hsum : ∀ s ∈ Finset.range (m + 1), ∑ i : Fin m, c i * (a i ^ (m - s) * b i ^ s) = 0) :
    c = 0 := by
  funext i₀; by_cases hm : m = 0
  · subst hm; exact Fin.elim0 i₀
  let L : ℝ[X] := ∏ j ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (b j / a j))
  have hL_deg : L.natDegree < m :=
    ((Polynomial.natDegree_prod_le (Finset.univ.erase i₀) _).trans
      (Finset.sum_le_sum fun _ _ ↦ Polynomial.natDegree_X_sub_C_le _)).trans_lt
      (by simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]; omega)
  have hL_root (j : Fin m) (hj : j ≠ i₀) : L.eval (b j / a j) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) (by simp)
  have hL_i₀ : L.eval (b i₀ / a i₀) ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    exact fun j hj ↦ by simp [sub_ne_zero, hdist (Finset.mem_erase.mp hj).1.symm]
  have hpair : ∑ i : Fin m, c i * a i ^ m * L.eval (b i / a i) = 0 := by
    have hexp (i : Fin m) : a i ^ m * L.eval (b i / a i) =
        ∑ s ∈ Finset.range (m + 1), L.coeff s * (a i ^ (m - s) * b i ^ s) := by
      rw [Polynomial.eval_eq_sum_range' (hL_deg.trans (Nat.lt_succ_self m)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun s hs ↦ by
        rw [← mul_div_pow_eq (ha i) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]; ring
    simp_rw [mul_assoc, hexp, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [show (∑ x : Fin m, c x * (L.coeff s * (a x ^ (m - s) * b x ^ s))) =
      L.coeff s * ∑ x : Fin m, c x * (a x ^ (m - s) * b x ^ s) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum s hs, mul_zero]
  rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by rw [hL_root j hji, mul_zero])
    (fun h ↦ (h (Finset.mem_univ i₀)).elim)] at hpair
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp hpair).resolve_right hL_i₀)).resolve_right
    (pow_ne_zero m (ha i₀)))

private lemma coeff_linear_combo_pow_two_vars (a b : ℝ) (m s : ℕ) (hs : s ≤ m) :
    ((C a * X (0 : Fin 2) + C b * X 1 : MvPolynomial (Fin 2) ℝ) ^ m).coeff
      (Finsupp.single 0 (m - s) + Finsupp.single 1 s) =
      (m.choose s : ℝ) * (a ^ (m - s) * b ^ s) := by
  rw [linear_combo_pow_eq_sum_monomial, coeff_sum, Finset.sum_eq_single (m - s)]
  · simp [Nat.sub_sub_self hs, Nat.choose_symm hs]
  · intro k _ hne; rw [coeff_monomial, ite_eq_right_iff]; intro heq
    exact (hne (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq)).elim
  · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim

private noncomputable def pencilSyzygy2 {m : ℕ} (a b c : Fin m → ℝ) (cu cv : ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  (∑ i : Fin m, C (c i) * (C (a i) * X 0 + C (b i) * X 1) ^ m) + C cu * X 0 ^ m + C cv * X 1 ^ m

private lemma pencilSyzygy2_isHomogeneous {m : ℕ} (a b c : Fin m → ℝ) (cu cv : ℝ) :
    (pencilSyzygy2 a b c cu cv).IsHomogeneous m :=
  ((IsHomogeneous.sum _ _ m fun i _ ↦ by
    simpa only [one_mul] using
      (((isHomogeneous_C_mul_X (a i) (0 : Fin 2)).add
        (isHomogeneous_C_mul_X (b i) 1)).pow m).C_mul (c i)).add
    (isHomogeneous_C_mul_X_pow cu 0 m)).add (isHomogeneous_C_mul_X_pow cv 1 m)

private lemma binary_pencil_syzygy {m : ℕ} (hm : 1 ≤ m) {a b : Fin m → ℝ}
    (ha : ∀ i, a i ≠ 0) (hdist : Pairwise fun i j ↦ b i / a i ≠ b j / a j) (cu cv : ℝ) :
    (∀ c₁ c₂, pencilSyzygy2 a b c₁ cu cv = 0 → pencilSyzygy2 a b c₂ cu cv = 0 → c₁ = c₂) ∧
    ((∃ c, pencilSyzygy2 a b c cu cv = 0) ↔
      cu * ((-1 : ℝ) ^ m * ∏ i, b i) + cv * (∏ i, a i) = 0) := by
  have hP_zero_iff (c : Fin m → ℝ) : pencilSyzygy2 a b c cu cv = 0 ↔ ∀ s ∈ Finset.range (m + 1),
      (∑ i : Fin m, c i * ((m.choose s : ℝ) * (a i ^ (m - s) * b i ^ s))) +
        (if s = 0 then cu else 0) + (if s = m then cv else 0) = 0 := by
    have hcoeff_s (s : ℕ) (hs : s ≤ m) :
        (pencilSyzygy2 a b c cu cv).coeff (Finsupp.single 0 (m - s) + Finsupp.single 1 s) =
          (∑ i : Fin m, c i * ((m.choose s : ℝ) * (a i ^ (m - s) * b i ^ s))) +
            (if s = 0 then cu else 0) + (if s = m then cv else 0) := by
      dsimp only [pencilSyzygy2]
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, coeff_sum]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by
            rw [coeff_C_mul, coeff_linear_combo_pow_two_vars (a i) (b i) m s hs]
        · rw [coeff_C_mul, coeff_X_pow]; split_ifs with h1 h2 h2
          · ring
          · exact (h2 (by simpa using (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h1).symm)).elim
          · subst h2; exact (h1 (by simp)).elim
          · ring
      · rw [coeff_C_mul, coeff_X_pow]; split_ifs with h1 h2 h2
        · ring
        · exact (h2 (by simpa using (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h1).symm)).elim
        · subst h2; exact (h1 (by simp)).elim
        · ring
    refine ⟨fun h0 s hs ↦ ?_, fun hall ↦ ?_⟩
    · rw [← hcoeff_s s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)), h0,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · ext d; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hd : d 0 + d 1 = m
      · rw [show d = Finsupp.single 0 (m - d 1) + Finsupp.single 1 (d 1) by
          ext k; fin_cases k <;> simp; omega, hcoeff_s (d 1) (by omega)]
        exact hall (d 1) (Finset.mem_range.mpr (by omega))
      · by_contra hne
        have hdeg : d.degree = m := by
          simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using
            pencilSyzygy2_isHomogeneous a b c cu cv hne
        exact hd (by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hdeg)
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun c s ↦ ∑ i : Fin m, c i * (a i ^ (m - s.1) * b i ^ s.1)
      map_add' := fun _ _ ↦ by ext s; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext s; simp [mul_assoc, ← Finset.mul_sum] }
  have hT_inj : Function.Injective T := fun c₁ c₂ heq ↦ sub_eq_zero.mp <|
    vandermonde_power_injective ha hdist fun s hs ↦
      congrArg (fun f : Fin (m + 1) → ℝ ↦ f ⟨s, Finset.mem_range.mp hs⟩)
        (show T (c₁ - c₂) = 0 by rw [map_sub, heq, sub_self])
  let Φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∑ s : Fin (m + 1), (binaryPencilPoly a b).coeff s.1 * w s
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hΦ_ne : Φ ≠ 0 := fun h0 ↦ Finset.prod_ne_zero_iff.mpr (fun i _ ↦ ha i) (by
    simpa [Φ, Fin.val_last, binaryPencilPoly_coeff_top a b ha] using
      congrArg (fun L : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ ↦ L fun s ↦ if s = Fin.last m then 1 else 0) h0)
  have hrange_eq_ker : LinearMap.range T = LinearMap.ker Φ := by
    refine Submodule.eq_of_le_of_finrank_eq (fun _ ⟨c, hc⟩ ↦ ?_) ?_
    · subst hc; rw [LinearMap.mem_ker]
      change (∑ s : Fin (m + 1), (binaryPencilPoly a b).coeff s.1 *
        ∑ i : Fin m, c i * (a i ^ (m - s.1) * b i ^ s.1)) = 0
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [show (∑ s : Fin (m + 1),
          (binaryPencilPoly a b).coeff s.1 * (c i * (a i ^ (m - s.1) * b i ^ s.1))) =
          c i * ∑ s ∈ Finset.range (m + 1),
            (binaryPencilPoly a b).coeff s * (a i ^ (m - s) * b i ^ s) by
        rw [← Fin.sum_univ_eq_sum_range (fun s ↦
          (binaryPencilPoly a b).coeff s * (a i ^ (m - s) * b i ^ s)) (m + 1), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, apolar_sum_power_eq_zero ha i, mul_zero]
    · have h1 := LinearMap.finrank_range_add_finrank_ker Φ
      have hsurj : Function.Surjective Φ := fun r ↦ by
        obtain ⟨v, hv⟩ : ∃ v, Φ v ≠ 0 := by by_contra! hall; exact hΦ_ne (LinearMap.ext hall)
        exact ⟨(r / Φ v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
      rw [Module.finrank_fin_fun, LinearMap.range_eq_top.mpr hsurj, finrank_top,
        Module.finrank_self] at h1
      rw [LinearMap.finrank_range_of_inj hT_inj, Module.finrank_fin_fun]; omega
  let target : Fin (m + 1) → ℝ := fun s ↦
    -((if s.1 = 0 then cu else 0) + (if s.1 = m then cv else 0)) / (m.choose s.1 : ℝ)
  have hchoose_ne (s : Fin (m + 1)) : (m.choose s.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ s.2)).ne'
  have hT_mul (c : Fin m → ℝ) (s : Fin (m + 1)) :
      (∑ i : Fin m, c i * ((m.choose s.1 : ℝ) * (a i ^ (m - s.1) * b i ^ s.1))) =
        (m.choose s.1 : ℝ) * T c s := by
    dsimp [T]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP_iff_T (c : Fin m → ℝ) : pencilSyzygy2 a b c cu cv = 0 ↔ T c = target := by
    rw [hP_zero_iff]; refine ⟨fun hall ↦ funext fun s ↦ ?_, fun hTc s hs ↦ ?_⟩
    · have hs := hall s.1 (Finset.mem_range.mpr s.2)
      rw [hT_mul] at hs; dsimp [target]; rw [eq_div_iff (hchoose_ne s)]; linarith
    · set s' : Fin (m + 1) := ⟨s, Finset.mem_range.mp hs⟩
      rw [hT_mul c s', congrArg (fun f : Fin (m + 1) → ℝ ↦ f s') hTc]
      dsimp [target, s']; rw [mul_div_cancel₀ _ (hchoose_ne s')]; ring
  have hΦ_target : Φ target = -(cu * ((-1 : ℝ) ^ m * ∏ i, b i) + cv * (∏ i, a i)) := by
    dsimp [Φ, target]
    have hsplit (s : Fin (m + 1)) : (binaryPencilPoly a b).coeff s.1 *
        (-((if s.1 = 0 then cu else 0) + (if s.1 = m then cv else 0)) / (m.choose s.1 : ℝ)) =
        -(if s = 0 then (binaryPencilPoly a b).coeff 0 * cu else 0) -
         (if s = Fin.last m then (binaryPencilPoly a b).coeff m * cv else 0) := by
      rcases eq_or_ne s 0 with rfl | hs0; · simp [show (0 : ℕ) ≠ m by omega, Fin.ext_iff]
      rcases eq_or_ne s (Fin.last m) with rfl | hsm; · simp [show m ≠ 0 by omega, Fin.ext_iff]
      simp [hs0, hsm, show s.1 ≠ 0 from fun h ↦ hs0 (Fin.ext h),
        show s.1 ≠ m from fun h ↦ hsm (Fin.ext h)]
    simp only [hsplit, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      binaryPencilPoly_coeff_zero a b, binaryPencilPoly_coeff_top a b ha]; ring
  refine ⟨fun c₁ c₂ h₁ h₂ ↦ hT_inj (((hP_iff_T c₁).mp h₁).trans ((hP_iff_T c₂).mp h₂).symm),
    ⟨fun ⟨c, hc⟩ ↦ ?_, fun hapolar ↦ ?_⟩⟩
  · have hker : target ∈ LinearMap.ker Φ := hrange_eq_ker ▸ ⟨c, (hP_iff_T c).mp hc⟩
    rwa [LinearMap.mem_ker, hΦ_target, neg_eq_zero] at hker
  · obtain ⟨c, hc⟩ := hrange_eq_ker.symm ▸
      (show target ∈ LinearMap.ker Φ by rw [LinearMap.mem_ker, hΦ_target, hapolar, neg_zero])
    exact ⟨c, (hP_iff_T c).mpr hc⟩

private lemma two_var_to_uvw_syzygy (μ : ℕ)
    {u v w : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} {a b c : EuclideanSpace ℝ (Fin 2)}
    (huc : u c = 0) (hvc : v c = 0) (hwc : w c ≠ 0) (hva : v a = 0) (hwa : w a = 0)
    (hua : u a ≠ 0) (hwb : w b = 0) (hub : u b = 0) (hvb : v b ≠ 0)
    {l : Fin (μ + 1) → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    {α β : Fin (μ + 1) → ℝ} (hl : ∀ i, l i = α i • u + β i • v)
    (cu cv : ℝ) (lam : Fin (μ + 1) → ℝ) :
    ((∑ i, C (lam i) * affineToMvPoly (l i) ^ (μ + 1)) +
      C cu * affineToMvPoly u ^ (μ + 1) + C cv * affineToMvPoly v ^ (μ + 1) = 0) ↔
    pencilSyzygy2 α β lam cu cv = 0 := by
  rw [← show uvwAlgHom u v w (rename Fin.castSucc (pencilSyzygy2 α β lam cu cv)) =
      (∑ i, C (lam i) * affineToMvPoly (l i) ^ (μ + 1)) +
        C cu * affineToMvPoly u ^ (μ + 1) + C cv * affineToMvPoly v ^ (μ + 1) by
    simp [pencilSyzygy2, uvwAlgHom, hl, affineToMvPoly_smul_add]]
  exact ⟨fun h0 ↦ rename_injective _ (Fin.castSucc_injective 2) (by
      rw [map_zero]
      exact uvwAlgHom_injective_on_homogeneous huc hvc hwc hva hwa hua hwb hub hvb
        (pencilSyzygy2_isHomogeneous α β lam cu cv).rename_isHomogeneous h0),
    fun h0 ↦ by rw [h0, map_zero, map_zero]⟩

private def msTripleSpace {m : ℕ} (a₁ b₁ a₂ b₂ a₃ b₃ : Fin m → ℝ) :
    Submodule ℝ (ℝ × ℝ × ℝ) where
  carrier := {t | t.1 * ((-1 : ℝ) ^ m * ∏ i, b₁ i) + t.2.1 * (∏ i, a₁ i) = 0 ∧
    (-t.2.1) * ((-1 : ℝ) ^ m * ∏ j, b₂ j) + t.2.2 * (∏ j, a₂ j) = 0 ∧
    (-t.2.2) * ((-1 : ℝ) ^ m * ∏ r, b₃ r) + (-t.1) * (∏ r, a₃ r) = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := ⟨by dsimp; linear_combination hx.1 + hy.1,
    by dsimp; linear_combination hx.2.1 + hy.2.1, by dsimp; linear_combination hx.2.2 + hy.2.2⟩
  smul_mem' c {x} hx := ⟨by dsimp; linear_combination c * hx.1,
    by dsimp; linear_combination c * hx.2.1, by dsimp; linear_combination c * hx.2.2⟩

private lemma finrank_msTripleSpace {m : ℕ} {a₁ b₁ a₂ b₂ a₃ b₃ : Fin m → ℝ}
    (ha₁ : ∀ i, a₁ i ≠ 0) (hb₁ : ∀ i, b₁ i ≠ 0) (ha₂ : ∀ j, a₂ j ≠ 0) (hb₂ : ∀ j, b₂ j ≠ 0)
    (hb₃ : ∀ r, b₃ r ≠ 0) :
    Module.finrank ℝ (msTripleSpace a₁ b₁ a₂ b₂ a₃ b₃) =
      if ((∏ i, a₁ i) / (∏ i, b₁ i)) * ((∏ j, a₂ j) / (∏ j, b₂ j)) *
          ((∏ r, a₃ r) / (∏ r, b₃ r)) = (-1 : ℝ) ^ m then 1 else 0 := by
  set A₁ := ∏ i, a₁ i; set B₁ := ∏ i, b₁ i; set A₂ := ∏ j, a₂ j; set B₂ := ∏ j, b₂ j
  set A₃ := ∏ r, a₃ r; set B₃ := ∏ r, b₃ r; set ε : ℝ := (-1 : ℝ) ^ m
  have hA₁ : A₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha₁ i
  have hB₁ : B₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb₁ i
  have hA₂ : A₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha₂ j
  have hB₂ : B₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb₂ j
  have hB₃ : B₃ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ hb₃ r
  have hε_sq : ε * ε = 1 := by simp [ε, ← mul_pow]
  let fstMap : msTripleSpace a₁ b₁ a₂ b₂ a₃ b₃ →ₗ[ℝ] ℝ :=
    { toFun := fun t ↦ t.1.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hmem (cu cv cw : ℝ) : (cu, cv, cw) ∈ msTripleSpace a₁ b₁ a₂ b₂ a₃ b₃ ↔
      cv = -(cu * ε * B₁) / A₁ ∧ cw = -(cu * B₁ * B₂) / (A₁ * A₂) ∧
      cu * (ε * (B₁ * B₂ * B₃) - A₁ * A₂ * A₃) = 0 := by
    change cu * (ε * B₁) + cv * A₁ = 0 ∧ (-cv) * (ε * B₂) + cw * A₂ = 0 ∧
      (-cw) * (ε * B₃) + (-cu) * A₃ = 0 ↔ _
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨hcv, hcw, h3⟩ ↦ ?_⟩
    · have hcv : cv = -(cu * ε * B₁) / A₁ := (eq_div_iff hA₁).mpr (by linarith)
      have hcw : cw = -(cu * B₁ * B₂) / (A₁ * A₂) := by
        rw [hcv] at h2; rw [eq_div_iff (mul_ne_zero hA₁ hA₂)]
        have h2' : cu * (ε * ε) * B₁ * B₂ + cw * (A₁ * A₂) = 0 := by
          field_simp [hA₁] at h2; linarith
        rw [hε_sq] at h2'; linarith
      exact ⟨hcv, hcw, by rw [hcw] at h3; field_simp [hA₁, hA₂] at h3; linarith⟩
    · exact ⟨by rw [hcv]; field_simp [hA₁]; ring,
        by rw [hcv, hcw]; field_simp [hA₁, hA₂]; linear_combination cu * B₁ * B₂ * hε_sq,
        by rw [hcw]; field_simp [hA₁, hA₂]; linear_combination h3⟩
  have hinj : Function.Injective fstMap := fun ⟨⟨u₁, v₁, w₁⟩, h₁⟩ ⟨⟨u₂, v₂, w₂⟩, h₂⟩ heq ↦ by
    dsimp [fstMap] at heq; subst heq
    have ⟨hv₁, hw₁, _⟩ := (hmem u₁ v₁ w₁).mp h₁; have ⟨hv₂, hw₂, _⟩ := (hmem u₁ v₂ w₂).mp h₂
    ext : 1; simp [hv₁, hv₂, hw₁, hw₂]
  have hR_iff : (A₁ / B₁) * (A₂ / B₂) * (A₃ / B₃) = ε ↔
      ε * (B₁ * B₂ * B₃) - A₁ * A₂ * A₃ = 0 := by
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (mul_ne_zero (mul_ne_zero hB₁ hB₂) hB₃)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  split_ifs with hR
  · exact (LinearEquiv.ofBijective fstMap ⟨hinj, fun r ↦
      ⟨⟨(r, -(r * ε * B₁) / A₁, -(r * B₁ * B₂) / (A₁ * A₂)),
        (hmem _ _ _).mpr ⟨rfl, rfl, by rw [hR_iff.mp hR, mul_zero]⟩⟩, rfl⟩⟩).finrank_eq.trans
      (Module.finrank_self ℝ)
  · have hdet := mt hR_iff.mpr hR
    have : Subsingleton (msTripleSpace a₁ b₁ a₂ b₂ a₃ b₃) := ⟨fun x y ↦ hinj <|
      ((mul_eq_zero.mp ((hmem _ _ _).mp x.2).2.2).resolve_right hdet).trans
        ((mul_eq_zero.mp ((hmem _ _ _).mp y.2).2.2).resolve_right hdet).symm⟩
    exact Module.finrank_zero_of_subsingleton

section Pencils

variable (μ : ℕ) {u v w : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} {a b c : EuclideanSpace ℝ (Fin 2)}
  (huc : u c = 0) (hvc : v c = 0) (hwc : w c ≠ 0) (hva : v a = 0) (hwa : w a = 0)
  (hua : u a ≠ 0) (hwb : w b = 0) (hub : u b = 0) (hvb : v b ≠ 0)
  {l₁ l₂ l₃ : Fin (μ + 1) → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
  {a₁ b₁ a₂ b₂ a₃ b₃ : Fin (μ + 1) → ℝ}
  (hl₁ : ∀ i, l₁ i = a₁ i • u + b₁ i • v) (hl₂ : ∀ j, l₂ j = a₂ j • v + b₂ j • w)
  (hl₃ : ∀ r, l₃ r = a₃ r • w + b₃ r • u)

/-- **Luo's conformality-to-syzygy isomorphism**: when `u, v, w` are the three sides of a
non-degenerate triangle `(a, b, c)` and `l₁ i = a₁ i • u + b₁ i • v`,
`l₂ j = a₂ j • v + b₂ j • w`, `l₃ r = a₃ r • w + b₃ r • u`, forgetting `(cu, cv, cw)` defines
a linear equivalence `msConformalitySpace ≃ₗ[ℝ] msGlobalSyzygySpace`. -/
noncomputable def msConformalityToGlobalSyzygyEquiv :
    msConformalitySpace μ u v w l₁ l₂ l₃ ≃ₗ[ℝ] msGlobalSyzygySpace μ l₁ l₂ l₃ :=
  let f : msConformalitySpace μ u v w l₁ l₂ l₃ →ₗ[ℝ] msGlobalSyzygySpace μ l₁ l₂ l₃ :=
    { toFun := fun Λ ↦ ⟨(Λ.1.1, Λ.1.2.1, Λ.1.2.2.1), by
        have ⟨h1, h2, h3⟩ := mem_msConformalitySpace_iff.mp Λ.2
        rw [mem_msGlobalSyzygySpace_iff]
        linear_combination h1 + h2 + h3⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  LinearEquiv.ofBijective f
    (by
      refine ⟨fun Λ₁ Λ₂ heq ↦ ?_, fun ⟨⟨c₁, c₂, c₃⟩, hS⟩ ↦ ?_⟩
      · have hc1 : Λ₁.1.1 = Λ₂.1.1 := congrArg (fun x ↦ x.1.1) heq
        have hc2 : Λ₁.1.2.1 = Λ₂.1.2.1 := congrArg (fun x ↦ x.1.2.1) heq
        have hc3 : Λ₁.1.2.2.1 = Λ₂.1.2.2.1 := congrArg (fun x ↦ x.1.2.2) heq
        have ⟨e1₁, e2₁, _⟩ := Λ₁.2; have ⟨e1₂, e2₂, _⟩ := Λ₂.2
        rw [← hc1] at e1₂; rw [← hc2] at e2₂
        have hH1 : C (Λ₁.1.2.2.2.1 - Λ₂.1.2.2.2.1) * (X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^
            (μ + 1) + C (Λ₁.1.2.2.2.2.1 - Λ₂.1.2.2.2.2.1) * X 1 ^ (μ + 1) = 0 :=
          uvwAlgHom_injective_on_homogeneous huc hvc hwc hva hwa hua hwb hub hvb
            ((isHomogeneous_C_mul_X_pow _ 0 _).add (isHomogeneous_C_mul_X_pow _ 1 _))
            (by simp only [uvwAlgHom, map_add, map_mul, map_pow, aeval_C, algebraMap_eq, aeval_X,
                  Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, sub_mul]
                linear_combination e1₁ - e1₂)
        have hH2 : C (Λ₂.1.2.2.2.2.1 - Λ₁.1.2.2.2.2.1) * (X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^
            (μ + 1) + C (Λ₁.1.2.2.2.2.2 - Λ₂.1.2.2.2.2.2) * X 2 ^ (μ + 1) = 0 :=
          uvwAlgHom_injective_on_homogeneous huc hvc hwc hva hwa hua hwb hub hvb
            ((isHomogeneous_C_mul_X_pow _ 1 _).add (isHomogeneous_C_mul_X_pow _ 2 _))
            (by simp only [uvwAlgHom, map_add, map_mul, map_pow, aeval_C, algebraMap_eq, aeval_X,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                  Matrix.tail_cons, map_sub, sub_mul]; linear_combination e2₁ - e2₂)
        have h0 : (0 : ℝ) ^ (μ + 1) = 0 := zero_pow (Nat.succ_ne_zero μ)
        have hcu := sub_eq_zero.mp (by simpa [h0] using congrArg (eval ![1, 0, 0]) hH1)
        have hcv := sub_eq_zero.mp (by simpa [h0] using congrArg (eval ![0, 1, 0]) hH1)
        have hcw := sub_eq_zero.mp (by simpa [h0] using congrArg (eval ![0, 0, 1]) hH2)
        exact Subtype.ext
          (Prod.ext hc1 (Prod.ext hc2 (Prod.ext hc3 (Prod.ext hcu (Prod.ext hcv hcw)))))
      · let F₁ := pSum c₁ a₁ b₁ 0 1; let F₂ := pSum c₂ a₂ b₂ 1 2; let F₃ := pSum c₃ a₃ b₃ 2 0
        have hH0 : F₁ + F₂ + F₃ = 0 :=
          uvwAlgHom_injective_on_homogeneous huc hvc hwc hva hwa hua hwb hub hvb
            (((pSum_isHomogeneous c₁ a₁ b₁ 0 1).add (pSum_isHomogeneous c₂ a₂ b₂ 1 2)).add
              (pSum_isHomogeneous c₃ a₃ b₃ 2 0))
            (by simpa [F₁, F₂, F₃, pSum, hl₁, hl₂, hl₃, affineToMvPoly_smul_add] using hS)
        let cu : ℝ := ∑ r, c₃ r * b₃ r ^ (μ + 1); let cv : ℝ := ∑ j, c₂ j * a₂ j ^ (μ + 1)
        let cw : ℝ := ∑ r, c₃ r * a₃ r ^ (μ + 1)
        let g₁ : Fin 3 → MvPolynomial (Fin 3) ℝ := ![X 0, X 1, 0]
        let g₂ : Fin 3 → MvPolynomial (Fin 3) ℝ := ![0, X 1, X 2]
        have h1_3 : F₁ + C cu * X 0 ^ (μ + 1) + C cv * X 1 ^ (μ + 1) = 0 := by
          have hp := congrArg (aeval g₁) hH0
          have hp1 : aeval g₁ F₁ = F₁ := by simp [F₁, pSum, g₁]
          have hp3 : aeval g₁ F₃ = C cu * X 0 ^ (μ + 1) := by
            simpa [F₃, pSum, cu, g₁, add_comm] using aeval_pSum_zero_right c₃ b₃ a₃ 0 2 g₁ rfl
          rw [map_add, map_add, map_zero, hp1, aeval_pSum_zero_right c₂ a₂ b₂ 1 2 g₁ rfl, hp3] at hp
          dsimp [cv, g₁] at hp ⊢; linear_combination hp
        have hk2 : ∑ i, c₁ i * b₁ i ^ (μ + 1) = -cv := by
          have hev := congrArg (eval ![0, 1, 0]) hH0
          simp only [F₁, F₂, F₃, pSum, map_add, map_sum, map_mul, map_pow, map_zero, eval_C, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, mul_zero, zero_add, add_zero, mul_one, zero_pow (Nat.succ_ne_zero μ),
            Finset.sum_const_zero] at hev; dsimp [cv]; linarith
        have h2_3 : F₂ - C cv * X 1 ^ (μ + 1) + C cw * X 2 ^ (μ + 1) = 0 := by
          have hp := congrArg (aeval g₂) hH0
          have hp1 : aeval g₂ F₁ = C (-cv) * X 1 ^ (μ + 1) := by
            rw [← hk2]
            simpa [F₁, pSum, g₂, add_comm] using aeval_pSum_zero_right c₁ b₁ a₁ 1 0 g₂ rfl
          have hp2 : aeval g₂ F₂ = F₂ := by simp [F₂, pSum, g₂]
          rw [map_add, map_add, map_zero, hp1, hp2, aeval_pSum_zero_right c₃ a₃ b₃ 2 0 g₂ rfl,
            map_neg, neg_mul] at hp; dsimp [cw, g₂] at hp ⊢; linear_combination hp
        have h3_3 : F₃ - C cw * X 2 ^ (μ + 1) - C cu * X 0 ^ (μ + 1) = 0 := by
          linear_combination hH0 - h1_3 - h2_3
        refine ⟨⟨(c₁, c₂, c₃, cu, cv, cw), ?_⟩, rfl⟩; rw [mem_msConformalitySpace_iff]
        exact ⟨by simpa [F₁, pSum, hl₁, affineToMvPoly_smul_add] using
            congrArg (uvwAlgHom u v w) h1_3,
          by simpa [F₂, pSum, hl₂, affineToMvPoly_smul_add] using congrArg (uvwAlgHom u v w) h2_3,
          by simpa [F₃, pSum, hl₃, affineToMvPoly_smul_add] using congrArg (uvwAlgHom u v w) h3_3⟩)

variable (ha₁ : ∀ i, a₁ i ≠ 0) (hb₁ : ∀ i, b₁ i ≠ 0)
  (hd₁ : Pairwise fun i j ↦ b₁ i / a₁ i ≠ b₁ j / a₁ j)
  (ha₂ : ∀ j, a₂ j ≠ 0) (hb₂ : ∀ j, b₂ j ≠ 0)
  (hd₂ : Pairwise fun i j ↦ b₂ i / a₂ i ≠ b₂ j / a₂ j)
  (ha₃ : ∀ r, a₃ r ≠ 0) (hb₃ : ∀ r, b₃ r ≠ 0)
  (hd₃ : Pairwise fun i j ↦ b₃ i / a₃ i ≠ b₃ j / a₃ j)

private noncomputable def msConformalityToTripleEquiv :
    msConformalitySpace μ u v w l₁ l₂ l₃ ≃ₗ[ℝ] msTripleSpace a₁ b₁ a₂ b₂ a₃ b₃ := by
  have hm : 1 ≤ μ + 1 := Nat.succ_pos μ
  have hv1 := fun cu cv ↦ binary_pencil_syzygy hm ha₁ hd₁ cu cv
  have hv2 := fun cv cw ↦ binary_pencil_syzygy hm ha₂ hd₂ (-cv) cw
  have hv3 := fun cw cu ↦ binary_pencil_syzygy hm ha₃ hd₃ (-cw) (-cu)
  have heq1 := fun cu cv lam ↦
    two_var_to_uvw_syzygy μ huc hvc hwc hva hwa hua hwb hub hvb hl₁ cu cv lam
  have heq2 := fun cv cw lam ↦
    two_var_to_uvw_syzygy μ hva hwa hua hwb hub hvb huc hvc hwc hl₂ (-cv) cw lam
  have heq3 := fun cw cu lam ↦
    two_var_to_uvw_syzygy μ hwb hub hvb huc hvc hwc hva hwa hua hl₃ (-cw) (-cu) lam
  have hneg2 (P Q : MvPolynomial (Fin 2) ℝ) (x : ℝ) : P - C x * Q = P + C (-x) * Q := by
    rw [map_neg, neg_mul, sub_eq_add_neg]
  let fwd : msConformalitySpace μ u v w l₁ l₂ l₃ →ₗ[ℝ] msTripleSpace a₁ b₁ a₂ b₂ a₃ b₃ :=
    { toFun := fun Λ ↦ ⟨(Λ.1.2.2.2.1, Λ.1.2.2.2.2.1, Λ.1.2.2.2.2.2), by
        have ⟨h1, h2, h3⟩ := Λ.2; rw [hneg2] at h2; rw [hneg2, hneg2] at h3
        exact ⟨(hv1 _ _).2.mp ⟨Λ.1.1, (heq1 _ _ _).mp h1⟩,
          (hv2 _ _).2.mp ⟨Λ.1.2.1, (heq2 _ _ _).mp h2⟩,
          (hv3 _ _).2.mp ⟨Λ.1.2.2.1, (heq3 _ _ _).mp h3⟩⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective fwd ⟨fun Λ₁ Λ₂ heq ↦ ?_, fun ⟨⟨cu, cv, cw⟩, ht⟩ ↦ ?_⟩
  · have htriple := congrArg Subtype.val heq
    have hcu : Λ₁.1.2.2.2.1 = Λ₂.1.2.2.2.1 := congrArg Prod.fst htriple
    have hcv : Λ₁.1.2.2.2.2.1 = Λ₂.1.2.2.2.2.1 := congrArg (Prod.fst ∘ Prod.snd) htriple
    have hcw : Λ₁.1.2.2.2.2.2 = Λ₂.1.2.2.2.2.2 := congrArg (Prod.snd ∘ Prod.snd) htriple
    have ⟨h1₁, h2₁, h3₁⟩ := Λ₁.2; have ⟨h1₂, h2₂, h3₂⟩ := Λ₂.2
    rw [← hcu, ← hcv] at h1₂; rw [hneg2] at h2₁; rw [← hcv, ← hcw, hneg2] at h2₂
    rw [hneg2, hneg2] at h3₁; rw [← hcu, ← hcw, hneg2, hneg2] at h3₂
    have hc1 := (hv1 _ _).1 _ _ ((heq1 _ _ _).mp h1₁) ((heq1 _ _ _).mp h1₂)
    have hc2 := (hv2 _ _).1 _ _ ((heq2 _ _ _).mp h2₁) ((heq2 _ _ _).mp h2₂)
    have hc3 := (hv3 _ _).1 _ _ ((heq3 _ _ _).mp h3₁) ((heq3 _ _ _).mp h3₂)
    exact Subtype.ext (Prod.ext hc1 (Prod.ext hc2 (Prod.ext hc3 (Prod.ext hcu (Prod.ext hcv hcw)))))
  · obtain ⟨c₁, hc₁⟩ := (hv1 cu cv).2.mpr ht.1
    obtain ⟨c₂, hc₂⟩ := (hv2 cv cw).2.mpr ht.2.1
    obtain ⟨c₃, hc₃⟩ := (hv3 cw cu).2.mpr ht.2.2
    have m1 := (heq1 cu cv c₁).mpr hc₁; have m2 := (heq2 cv cw c₂).mpr hc₂
    have m3 := (heq3 cw cu c₃).mpr hc₃; rw [← hneg2] at m2; rw [← hneg2, ← hneg2] at m3
    exact ⟨⟨(c₁, c₂, c₃, cu, cv, cw), m1, m2, m3⟩, rfl⟩

include huc hvc hwc hva hwa hua hwb hub hvb hl₁ hl₂ hl₃
  ha₁ hb₁ hd₁ ha₂ hb₂ hd₂ ha₃ hb₃ hd₃

/-- **Exact dimension dichotomy of `msConformalitySpace` (singular case, all `μ ≥ 0`)**:
`Module.finrank ℝ (msConformalitySpace μ u v w l₁ l₂ l₃) = 1` if and only if the product of
characteristic ratios `(∏ a) / (∏ b)` across the three inner vertices equals `(-1) ^ (μ + 1)`. -/
theorem finrank_msConformalitySpace_eq_one_iff :
    Module.finrank ℝ (msConformalitySpace μ u v w l₁ l₂ l₃) = 1 ↔
      ((∏ i, a₁ i) / (∏ i, b₁ i)) * ((∏ j, a₂ j) / (∏ j, b₂ j)) *
        ((∏ r, a₃ r) / (∏ r, b₃ r)) = (-1 : ℝ) ^ (μ + 1) := by
  rw [(msConformalityToTripleEquiv μ huc hvc hwc hva hwa hua hwb hub hvb hl₁ hl₂ hl₃
    ha₁ hd₁ ha₂ hd₂ ha₃ hd₃).finrank_eq, finrank_msTripleSpace ha₁ hb₁ ha₂ hb₂ hb₃]
  split_ifs with h <;> simp [h]

/-- **Inverted-ratio form of `finrank_msConformalitySpace_eq_one_iff`**:
`Module.finrank ℝ (msConformalitySpace μ u v w l₁ l₂ l₃) = 1` if and only if the product of
inverted ratios `(∏ b) / (∏ a)` across the three inner vertices equals `(-1) ^ (μ + 1)`. -/
theorem finrank_msConformalitySpace_eq_one_iff_inv :
    Module.finrank ℝ (msConformalitySpace μ u v w l₁ l₂ l₃) = 1 ↔
      ((∏ i, b₁ i) / (∏ i, a₁ i)) * ((∏ j, b₂ j) / (∏ j, a₂ j)) *
        ((∏ r, b₃ r) / (∏ r, a₃ r)) = (-1 : ℝ) ^ (μ + 1) := by
  rw [finrank_msConformalitySpace_eq_one_iff μ huc hvc hwc hva hwa hua hwb hub hvb
    hl₁ hl₂ hl₃ ha₁ hb₁ hd₁ ha₂ hb₂ hd₂ ha₃ hb₃ hd₃]
  have hε : ((-1 : ℝ) ^ (μ + 1))⁻¹ = (-1 : ℝ) ^ (μ + 1) := by rw [← inv_pow, inv_neg, inv_one]
  refine (inv_inj.symm).trans ?_; rw [mul_inv, mul_inv, inv_div, inv_div, inv_div, hε]

/-- **Exact dimension dichotomy of `msConformalitySpace` (generic non-singular case, all `μ ≥ 0`)**:
`Module.finrank ℝ (msConformalitySpace μ u v w l₁ l₂ l₃) = 0` if and only if the product of
characteristic ratios `(∏ a) / (∏ b)` across the three inner vertices is not `(-1) ^ (μ + 1)`. -/
theorem finrank_msConformalitySpace_eq_zero_iff :
    Module.finrank ℝ (msConformalitySpace μ u v w l₁ l₂ l₃) = 0 ↔
      ((∏ i, a₁ i) / (∏ i, b₁ i)) * ((∏ j, a₂ j) / (∏ j, b₂ j)) *
        ((∏ r, a₃ r) / (∏ r, b₃ r)) ≠ (-1 : ℝ) ^ (μ + 1) := by
  rw [(msConformalityToTripleEquiv μ huc hvc hwc hva hwa hua hwb hub hvb hl₁ hl₂ hl₃
    ha₁ hd₁ ha₂ hd₂ ha₃ hd₃).finrank_eq, finrank_msTripleSpace ha₁ hb₁ ha₂ hb₂ hb₃]
  split_ifs with h <;> simp [h]

end Pencils

end ConformalityApolarity

end Papers.arxiv_1201_1344
