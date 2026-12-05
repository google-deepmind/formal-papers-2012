module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fapeng Du and Yifeng Xue,
"Perturbation analysis of $A_{T,S}^{(2)}$ on Hilbert spaces", arXiv:1209.1767 (v1),
https://arxiv.org/abs/1209.1767. Original paper copyright (c) 2012 Fapeng Du and Yifeng Xue,
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Outer Generalized Inverses, Subspace Gaps, and Moore–Penrose Operators on Hilbert Spaces

Foundational definitions, algebraic-analytic characterizations, and operator APIs for the
perturbation analysis of the outer generalized inverse $A_{T,S}^{(2)}$ on complex Hilbert spaces,
following Sections 1 and 2 of Fapeng Du and Yifeng Xue, *Perturbation analysis of $A_{T,S}^{(2)}$
on Hilbert spaces* (`arXiv:1209.1767v1`), built over
`TauCeti.Analysis.InnerProductSpace.Projection.Gap` and
`PaperLib.Analysis.InnerProductSpace.MoorePenrose`.

All paper-specific declarations live in `namespace Papers.arxiv_1209_1767`.

## Main declarations

* **Hilbert orthogonal projection**:
  - `Papers.arxiv_1209_1767.hilbertProj`: bounded orthogonal projection $P_V : H \to H$ onto the
    closure of a complex submodule $V \subseteq H$, coinciding with `Submodule.starProjection`
    whenever $V$ admits an orthogonal projection (in particular for every closed subspace $V$).
  - Projection calculus: `hilbertProj_def`, `hilbertProj_eq_starProjection`,
    `hilbertProj_eq_starProjection_of_isClosed`, `hilbertProj_apply_mem_of_isClosed`,
    `hilbertProj_eq_self_iff_of_isClosed`, `hilbertProj_apply_eq_zero_iff`,
    `sub_hilbertProj_mem_orthogonal`, `hilbertProj_orthogonal`, `hilbertProj_bot`,
    `hilbertProj_top`, `hilbertProj_comp_self`, `adjoint_hilbertProj`, `norm_hilbertProj_le_one`,
    `range_hilbertProj_of_isClosed`, `ker_hilbertProj`, `inner_hilbertProj_left_eq_right`,
    `norm_sq_eq_add_norm_sq_hilbertProj`.
* **Directed sphere gap $\delta(M, N)$ and gap $\hat\delta(M, N)$**:
  - `Papers.arxiv_1209_1767.directedSphereGap`, `Papers.arxiv_1209_1767.sphereGap`,
    `infDist_coe_eq_sInf_norm_sub`, `infDist_coe_le_norm`: unit-sphere distance supremum definition
    of $\delta(M, N)$ and $\hat\delta(M, N)$, together with nonemptiness and boundedness guards
    (`unitSphere_nonempty_of_ne_bot`, `bddAbove_image_infDist_unitSphere`), homogeneous distance
    bounds (`infDist_le_directedSphereGap_mul_norm`, `directedSphereGap_le_iff`), and
    operator-image distance bound `infDist_map_le_opNorm_mul_infDist`.
  - Projection-gap bridges and properties:
    `directedSphereGap_eq_topologicalClosure_directedProjectionGap`,
    `sphereGap_eq_topologicalClosure_projectionGap`, `directedSphereGap_eq_zero_iff`,
    `sphereGap_eq_zero_iff`, `sphereGap_comm`, `directedSphereGap_nonneg`,
    `directedSphereGap_le_one`, `sphereGap_nonneg`, `sphereGap_le_one`,
    `directedSphereGap_le_sphereGap`, `sphereGap_eq_norm_hilbertProj_sub`, `sphereGap_orthogonal`,
    `norm_hilbertProj_orthogonal_sub`, `Papers.arxiv_1209_1767.sphereGap_properties`,
    `eq_bot_of_sphereGap_bot_lt_one`, `eq_top_of_sphereGap_top_lt_one`.
* **Reflexive generalized inverse, Moore–Penrose operator $A^+$, and stable perturbation**:
  - `Papers.arxiv_1209_1767.IsReflexiveInverse`, `IsReflexiveInverse.isClosed_range`.
  - `Papers.arxiv_1209_1767.IsMoorePenroseInverseOp`,
    `Papers.arxiv_1209_1767.IsMoorePenroseInvertible`, `isMoorePenroseInverseOp_iff_linearMap`,
    `Papers.arxiv_1209_1767.moorePenroseOp`, `isMoorePenroseInvertible_iff_isClosed_range`,
    `isMoorePenroseInvertible_iff_exists_isReflexiveInverse`,
    `Papers.arxiv_1209_1767.IsStablePerturbation`.
* **Outer generalized inverse $A_{T,S}^{(2)}$**:
  - `Papers.arxiv_1209_1767.IsOuterInverseWith`, `Papers.arxiv_1209_1767.HasOuterInverseWith`,
    `IsOuterInverseWith.unique`, `existsUnique_isOuterInverseWith_of_hasOuterInverseWith`,
    `Papers.arxiv_1209_1767.hasOuterInverseWith_iff`, `HasOuterInverseWith.isClosed_map`,
    `Papers.arxiv_1209_1767.outerInverseWith` and its range, kernel, idempotent, norm, and
    boundary APIs (`hasOuterInverseWith_bot_top`,
    `HasOuterInverseWith.outerInverseWith_bot_eq_zero`).
* **Neumann-series operator inverse helpers**:
  - `isUnit_one_add_of_norm_lt_one`, `comp_ringInverse_one_add`, `ringInverse_one_add_comp`,
    `norm_ringInverse_one_add_le`, `ringInverse_one_add_comp_comm`.

## Source correspondence

Source file: `main.tex` (`arXiv:1209.1767v1`):
* Section 1: `Papers.arxiv_1209_1767.IsOuterInverseWith`,
  `Papers.arxiv_1209_1767.HasOuterInverseWith`,
  `Papers.arxiv_1209_1767.IsOuterInverseWith.unique`,
  `Papers.arxiv_1209_1767.existsUnique_isOuterInverseWith_of_hasOuterInverseWith`,
  `Papers.arxiv_1209_1767.hasOuterInverseWith_iff`,
  `Papers.arxiv_1209_1767.HasOuterInverseWith.isClosed_map`,
  `Papers.arxiv_1209_1767.outerInverseWith`.
* Section 2: `Papers.arxiv_1209_1767.hilbertProj`,
  `Papers.arxiv_1209_1767.infDist_coe_eq_sInf_norm_sub`,
  `Papers.arxiv_1209_1767.directedSphereGap`, `Papers.arxiv_1209_1767.sphereGap`,
  `Papers.arxiv_1209_1767.directedSphereGap_eq_topologicalClosure_directedProjectionGap`,
  `Papers.arxiv_1209_1767.sphereGap_eq_topologicalClosure_projectionGap`,
  `Papers.arxiv_1209_1767.directedSphereGap_eq_zero_iff`,
  `Papers.arxiv_1209_1767.sphereGap_eq_zero_iff`, `Papers.arxiv_1209_1767.sphereGap_comm`,
  `Papers.arxiv_1209_1767.directedSphereGap_nonneg`,
  `Papers.arxiv_1209_1767.directedSphereGap_le_one`,
  `Papers.arxiv_1209_1767.sphereGap_nonneg`, `Papers.arxiv_1209_1767.sphereGap_le_one`,
  `Papers.arxiv_1209_1767.sphereGap_eq_norm_hilbertProj_sub`,
  `Papers.arxiv_1209_1767.sphereGap_properties`.
* Section 2 (`\label{2eqa}` and stable perturbation):
  `Papers.arxiv_1209_1767.IsReflexiveInverse`,
  `Papers.arxiv_1209_1767.IsReflexiveInverse.isClosed_range`,
  `Papers.arxiv_1209_1767.IsMoorePenroseInverseOp`,
  `Papers.arxiv_1209_1767.IsMoorePenroseInvertible`,
  `Papers.arxiv_1209_1767.moorePenroseOp`,
  `Papers.arxiv_1209_1767.isMoorePenroseInvertible_iff_isClosed_range`,
  `Papers.arxiv_1209_1767.isMoorePenroseInvertible_iff_exists_isReflexiveInverse`,
  `Papers.arxiv_1209_1767.IsStablePerturbation`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_1209_1767

open ContinuousLinearMap

/-! ### Orthogonal projection on a complex Hilbert space -/

section HilbertProj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded orthogonal projection $P_V : H \to H$ onto the topological closure of a submodule $V$
of a complex Hilbert space $H$. When $V$ is closed, $P_V$ projects onto $V$. -/
noncomputable def hilbertProj (V : Submodule ℂ H) : H →L[ℂ] H :=
  V.topologicalClosure.starProjection

/-- Explicit formula for `hilbertProj` via `Submodule.topologicalClosure`. -/
theorem hilbertProj_def (V : Submodule ℂ H) :
    hilbertProj V = V.topologicalClosure.starProjection := rfl

omit [CompleteSpace H] in
private lemma starProjection_congr {U W : Submodule ℂ H}
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] (h : U = W) :
    U.starProjection = W.starProjection := by
  subst h
  rfl

/-- When `V` admits an orthogonal projection, `hilbertProj V` coincides with `V.starProjection`. -/
theorem hilbertProj_eq_starProjection (V : Submodule ℂ H) [V.HasOrthogonalProjection] :
    hilbertProj V = V.starProjection := by
  rw [hilbertProj_def]
  exact starProjection_congr (V.orthogonal_orthogonal_eq_closure.symm.trans V.orthogonal_orthogonal)

/-- For a closed subspace `V`, `hilbertProj V` agrees with `V.starProjection` equipped with the
complete-subspace projection instance. -/
theorem hilbertProj_eq_starProjection_of_isClosed {V : Submodule ℂ H}
    (hV : IsClosed (V : Set H)) :
    hilbertProj V =
      @Submodule.starProjection ℂ H _ _ _ V
        (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ H _ _ _ V hV.completeSpace_coe) := by
  have : CompleteSpace V := hV.completeSpace_coe
  exact hilbertProj_eq_starProjection V

@[simp]
theorem hilbertProj_topologicalClosure (V : Submodule ℂ H) :
    hilbertProj V.topologicalClosure = hilbertProj V := by
  rw [hilbertProj_eq_starProjection, hilbertProj_def]

@[simp]
theorem hilbertProj_apply_mem_topologicalClosure (V : Submodule ℂ H) (x : H) :
    hilbertProj V x ∈ V.topologicalClosure :=
  V.topologicalClosure.starProjection_apply_mem x

/-- For a closed subspace `V`, `hilbertProj V` maps every vector into `V`. -/
theorem hilbertProj_apply_mem_of_isClosed {V : Submodule ℂ H} (hV : IsClosed (V : Set H))
    (x : H) : hilbertProj V x ∈ V := by
  have : CompleteSpace V := hV.completeSpace_coe
  rw [hilbertProj_eq_starProjection]
  exact V.starProjection_apply_mem x

/-- `hilbertProj V` fixes every vector of `V`. -/
theorem hilbertProj_apply_of_mem {V : Submodule ℂ H} {x : H} (hx : x ∈ V) :
    hilbertProj V x = x :=
  V.topologicalClosure.starProjection_eq_self_iff.mpr (V.le_topologicalClosure hx)

/-- For a closed subspace `V`, `hilbertProj V x = x` holds if and only if `x ∈ V`. -/
theorem hilbertProj_eq_self_iff_of_isClosed {V : Submodule ℂ H} (hV : IsClosed (V : Set H))
    {x : H} : hilbertProj V x = x ↔ x ∈ V := by
  have : CompleteSpace V := hV.completeSpace_coe
  rw [hilbertProj_eq_starProjection, V.starProjection_eq_self_iff]

/-- `hilbertProj V x = 0` if and only if `x ∈ Vᗮ`. -/
@[simp, grind =]
theorem hilbertProj_apply_eq_zero_iff (V : Submodule ℂ H) (x : H) :
    hilbertProj V x = 0 ↔ x ∈ Vᗮ := by
  rw [hilbertProj_def, V.topologicalClosure.starProjection_apply_eq_zero_iff, V.orthogonal_closure]

/-- `hilbertProj V` vanishes on `Vᗮ`. -/
theorem hilbertProj_apply_of_mem_orthogonal {V : Submodule ℂ H} {x : H} (hx : x ∈ Vᗮ) :
    hilbertProj V x = 0 :=
  (hilbertProj_apply_eq_zero_iff V x).mpr hx

/-- For every `x : H`, `x - hilbertProj V x` belongs to `Vᗮ`. -/
@[simp]
theorem sub_hilbertProj_mem_orthogonal (V : Submodule ℂ H) (x : H) :
    x - hilbertProj V x ∈ Vᗮ := by
  rw [← V.orthogonal_closure, hilbertProj_def]
  exact V.topologicalClosure.sub_starProjection_mem_orthogonal x

/-- Orthogonal projection onto `Vᗮ` equals `1 - hilbertProj V`. -/
theorem hilbertProj_orthogonal (V : Submodule ℂ H) :
    hilbertProj Vᗮ = 1 - hilbertProj V := by
  rw [hilbertProj_eq_starProjection, starProjection_congr V.orthogonal_closure.symm,
    V.topologicalClosure.starProjection_orthogonal', hilbertProj_def]

@[simp]
theorem hilbertProj_bot : hilbertProj (⊥ : Submodule ℂ H) = 0 := by
  rw [hilbertProj_eq_starProjection, Submodule.starProjection_bot]

@[simp]
theorem hilbertProj_top : hilbertProj (⊤ : Submodule ℂ H) = 1 := by
  rw [hilbertProj_eq_starProjection, Submodule.starProjection_top']

/-- `hilbertProj V` is idempotent under operator composition. -/
@[simp]
theorem hilbertProj_comp_self (V : Submodule ℂ H) :
    hilbertProj V ∘L hilbertProj V = hilbertProj V :=
  V.topologicalClosure.isIdempotentElem_starProjection

@[simp]
theorem hilbertProj_apply_hilbertProj (V : Submodule ℂ H) (x : H) :
    hilbertProj V (hilbertProj V x) = hilbertProj V x :=
  DFunLike.congr_fun (hilbertProj_comp_self V) x

theorem isIdempotentElem_hilbertProj (V : Submodule ℂ H) :
    IsIdempotentElem (hilbertProj V) :=
  hilbertProj_comp_self V

@[simp]
theorem hilbertProj_comp_orthogonal (V : Submodule ℂ H) :
    hilbertProj V ∘L hilbertProj Vᗮ = 0 := by
  rw [hilbertProj_orthogonal, comp_sub, one_def, comp_id, hilbertProj_comp_self, sub_self]

@[simp]
theorem hilbertProj_orthogonal_comp (V : Submodule ℂ H) :
    hilbertProj Vᗮ ∘L hilbertProj V = 0 := by
  rw [hilbertProj_orthogonal, sub_comp, one_def, id_comp, hilbertProj_comp_self, sub_self]

/-- `hilbertProj V` is self-adjoint with respect to the Hilbert-space adjoint. -/
@[simp]
theorem adjoint_hilbertProj (V : Submodule ℂ H) :
    (hilbertProj V).adjoint = hilbertProj V :=
  ((eq_adjoint_iff (hilbertProj V) (hilbertProj V)).mpr
    (V.topologicalClosure.inner_starProjection_left_eq_right)).symm

/-- Symmetry of `hilbertProj V` in the inner product:
`⟪hilbertProj V x, y⟫_ℂ = ⟪x, hilbertProj V y⟫_ℂ`. -/
theorem inner_hilbertProj_left_eq_right (V : Submodule ℂ H) (x y : H) :
    ⟪hilbertProj V x, y⟫_ℂ = ⟪x, hilbertProj V y⟫_ℂ :=
  V.topologicalClosure.inner_starProjection_left_eq_right x y

/-- The operator norm of `hilbertProj V` is at most `1`. -/
theorem norm_hilbertProj_le_one (V : Submodule ℂ H) : ‖hilbertProj V‖ ≤ 1 :=
  V.topologicalClosure.starProjection_norm_le

theorem norm_hilbertProj_apply_le (V : Submodule ℂ H) (x : H) :
    ‖hilbertProj V x‖ ≤ ‖x‖ :=
  V.topologicalClosure.norm_starProjection_apply_le x

@[simp]
theorem range_hilbertProj (V : Submodule ℂ H) :
    (hilbertProj V).range = V.topologicalClosure :=
  V.topologicalClosure.range_starProjection

/-- For a closed subspace `V`, the range of `hilbertProj V` is `V`. -/
theorem range_hilbertProj_of_isClosed {V : Submodule ℂ H} (hV : IsClosed (V : Set H)) :
    (hilbertProj V).range = V := by
  have : CompleteSpace V := hV.completeSpace_coe
  rw [hilbertProj_eq_starProjection, V.range_starProjection]

/-- The kernel of `hilbertProj V` is `Vᗮ`. -/
@[simp]
theorem ker_hilbertProj (V : Submodule ℂ H) :
    (hilbertProj V).ker = Vᗮ := by
  rw [hilbertProj_def, V.topologicalClosure.ker_starProjection, V.orthogonal_closure]

/-- Pythagorean decomposition `‖x‖ ^ 2 = ‖hilbertProj V x‖ ^ 2 + ‖hilbertProj Vᗮ x‖ ^ 2`. -/
theorem norm_sq_eq_add_norm_sq_hilbertProj (V : Submodule ℂ H) (x : H) :
    ‖x‖ ^ 2 = ‖hilbertProj V x‖ ^ 2 + ‖hilbertProj Vᗮ x‖ ^ 2 := by
  have h := V.topologicalClosure.norm_sq_eq_add_norm_sq_starProjection x
  rwa [← hilbertProj_def, starProjection_congr V.orthogonal_closure,
    ← hilbertProj_eq_starProjection Vᗮ] at h

/-- The distance from `x` to a submodule `N` equals `‖hilbertProj Nᗮ x‖`. -/
theorem infDist_coe_eq_norm_hilbertProj_orthogonal (N : Submodule ℂ H) (x : H) :
    Metric.infDist x (N : Set H) = ‖hilbertProj Nᗮ x‖ := by
  rw [← Metric.infDist_closure, ← N.topologicalClosure_coe,
    ← N.topologicalClosure.dist_starProjection_eq_infDist x, dist_eq_norm,
    ← N.topologicalClosure.starProjection_orthogonal_val x,
    starProjection_congr N.orthogonal_closure, ← hilbertProj_eq_starProjection Nᗮ]

end HilbertProj

/-! ### Directed sphere gap $\delta(M, N)$ and gap $\hat\delta(M, N)$ -/

section SphereGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The metric distance from `x` to a submodule `N` equals `inf { ‖x - y‖ | y ∈ N }`. -/
theorem infDist_coe_eq_sInf_norm_sub (N : Submodule ℂ H) (x : H) :
    Metric.infDist x (N : Set H) = sInf ((fun y : H ↦ ‖x - y‖) '' (N : Set H)) := by
  simp only [Metric.infDist_eq_iInf, sInf_image', dist_eq_norm]

/-- The metric distance from `x` to any submodule `N` is at most `‖x‖`. -/
theorem infDist_coe_le_norm (N : Submodule ℂ H) (x : H) :
    Metric.infDist x (N : Set H) ≤ ‖x‖ := by
  simpa only [dist_zero_right] using Metric.infDist_le_dist_of_mem N.zero_mem

/-- Every nontrivial complex submodule contains a vector of norm `1`. -/
theorem unitSphere_nonempty_of_ne_bot {M : Submodule ℂ H} (hM : M ≠ ⊥) :
    {x : H | x ∈ M ∧ ‖x‖ = 1}.Nonempty := by
  obtain ⟨v, hvM, hv0⟩ := M.exists_mem_ne_zero_of_ne_bot hM
  refine ⟨((‖v‖ : ℂ)⁻¹) • v, M.smul_mem _ hvM, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]

/-- Distances from unit vectors in `M` to `N` are bounded above by `1`. -/
theorem bddAbove_image_infDist_unitSphere (M N : Submodule ℂ H) :
    BddAbove ((fun x : H ↦ Metric.infDist x (N : Set H)) '' {x : H | x ∈ M ∧ ‖x‖ = 1}) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (infDist_coe_le_norm N x).trans_eq hx.2

/-- Directed gap $\delta(M, N)$ from `M` to `N`, defined as `0` when `M = ⊥` and as
$\sup \{ \mathrm{dist}(x, N) \mid x \in M,\ \|x\| = 1 \}$ when `M ≠ ⊥`. -/
noncomputable def directedSphereGap (M N : Submodule ℂ H) : ℝ := by
  classical
  exact if M = ⊥ then 0
    else sSup ((fun x : H ↦ Metric.infDist x (N : Set H)) '' {x : H | x ∈ M ∧ ‖x‖ = 1})

/-- Definitional formula for `directedSphereGap`. -/
theorem directedSphereGap_def (M N : Submodule ℂ H) :
    directedSphereGap M N =
      (by
        classical
        exact if M = ⊥ then 0
          else sSup
            ((fun x : H ↦ Metric.infDist x (N : Set H)) '' {x : H | x ∈ M ∧ ‖x‖ = 1})) := rfl

@[simp]
theorem directedSphereGap_bot_left (N : Submodule ℂ H) :
    directedSphereGap (⊥ : Submodule ℂ H) N = 0 := by
  simp [directedSphereGap_def]

theorem directedSphereGap_of_ne_bot {M : Submodule ℂ H} (hM : M ≠ ⊥) (N : Submodule ℂ H) :
    directedSphereGap M N =
      sSup ((fun x : H ↦ Metric.infDist x (N : Set H)) '' {x : H | x ∈ M ∧ ‖x‖ = 1}) := by
  simp [directedSphereGap_def, hM]

/-- Gap $\hat\delta(M, N) = \max\{\delta(M, N), \delta(N, M)\}$ between two submodules. -/
noncomputable def sphereGap (M N : Submodule ℂ H) : ℝ :=
  max (directedSphereGap M N) (directedSphereGap N M)

/-- Definitional formula for `sphereGap`. -/
theorem sphereGap_def (M N : Submodule ℂ H) :
    sphereGap M N = max (directedSphereGap M N) (directedSphereGap N M) := rfl

/-- Symmetry of the subspace gap: $\hat\delta(M, N) = \hat\delta(N, M)$. -/
theorem sphereGap_comm (M N : Submodule ℂ H) :
    sphereGap M N = sphereGap N M :=
  max_comm _ _

/-- Each directed gap is bounded above by the symmetric gap. -/
theorem directedSphereGap_le_sphereGap (M N : Submodule ℂ H) :
    directedSphereGap M N ≤ sphereGap M N :=
  le_max_left _ _

/-- Nonnegativity of the directed gap: $0 \le \delta(M, N)$. -/
theorem directedSphereGap_nonneg (M N : Submodule ℂ H) :
    0 ≤ directedSphereGap M N := by
  by_cases hM : M = ⊥
  · simp [hM]
  · obtain ⟨x, hx⟩ := unitSphere_nonempty_of_ne_bot hM
    rw [directedSphereGap_of_ne_bot hM]
    exact Metric.infDist_nonneg.trans
      (le_csSup (bddAbove_image_infDist_unitSphere M N) (Set.mem_image_of_mem _ hx))

/-- Upper bound $\delta(M, N) \le 1$. -/
theorem directedSphereGap_le_one (M N : Submodule ℂ H) :
    directedSphereGap M N ≤ 1 := by
  by_cases hM : M = ⊥
  · simp [hM]
  · rw [directedSphereGap_of_ne_bot hM]
    refine csSup_le ((unitSphere_nonempty_of_ne_bot hM).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (infDist_coe_le_norm N x).trans_eq hx.2

/-- Nonnegativity of the subspace gap: $0 \le \hat\delta(M, N)$. -/
theorem sphereGap_nonneg (M N : Submodule ℂ H) :
    0 ≤ sphereGap M N :=
  (directedSphereGap_nonneg M N).trans (directedSphereGap_le_sphereGap M N)

/-- Upper bound $\hat\delta(M, N) \le 1$. -/
theorem sphereGap_le_one (M N : Submodule ℂ H) :
    sphereGap M N ≤ 1 :=
  max_le (directedSphereGap_le_one M N) (directedSphereGap_le_one N M)

/-- Homogeneous distance inequality: $\mathrm{dist}(x, N) \le \delta(M, N) \|x\|$ for every
$x \in M$. -/
theorem infDist_le_directedSphereGap_mul_norm {M N : Submodule ℂ H} {x : H} (hx : x ∈ M) :
    Metric.infDist x (N : Set H) ≤ directedSphereGap M N * ‖x‖ := by
  by_cases hx0 : x = 0
  · subst hx0
    simpa only [norm_zero, mul_zero] using infDist_coe_le_norm N 0
  · have hM : M ≠ ⊥ := fun hbot ↦ hx0 ((Submodule.mem_bot ℂ).mp (hbot ▸ hx))
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnorm_ne : ‖x‖ ≠ 0 := hnorm_pos.ne'
    let u : H := ((‖x‖ : ℂ)⁻¹) • x
    have huM : u ∈ M := M.smul_mem _ hx
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hnorm_ne]
    have hu_le : Metric.infDist u (N : Set H) ≤ directedSphereGap M N := by
      rw [directedSphereGap_of_ne_bot hM]
      exact le_csSup (bddAbove_image_infDist_unitSphere M N)
        (Set.mem_image_of_mem _ ⟨huM, hu1⟩)
    have hscale : ‖x‖⁻¹ * Metric.infDist x (N : Set H) ≤ Metric.infDist u (N : Set H) := by
      refine (Metric.le_infDist ⟨0, N.zero_mem⟩).mpr fun y hy ↦ ?_
      have hx_le : Metric.infDist x (N : Set H) ≤ ‖x‖ * dist u y := by
        have hmem : ((‖x‖ : ℂ) • y) ∈ (N : Set H) := N.smul_mem _ hy
        refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
        have hxu : (‖x‖ : ℂ) • u = x := by
          simp only [u, smul_smul]
          rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_ne), one_smul]
        have hnorm_eq : dist x ((‖x‖ : ℂ) • y) = ‖x‖ * dist u y := by
          rw [dist_eq_norm, dist_eq_norm,
            show x - (‖x‖ : ℂ) • y = (‖x‖ : ℂ) • (u - y) by rw [smul_sub, hxu],
            norm_smul, Complex.norm_real, norm_norm]
        exact hnorm_eq.le
      exact (inv_mul_le_iff₀ hnorm_pos).mpr hx_le
    exact ((inv_mul_le_iff₀ hnorm_pos).mp (hscale.trans hu_le)).trans_eq (mul_comm _ _)

/-- For $c \ge 0$, $\delta(M, N) \le c$ if and only if $\mathrm{dist}(x, N) \le c \|x\|$ for all
$x \in M$. -/
theorem directedSphereGap_le_iff {M N : Submodule ℂ H} {c : ℝ} (hc : 0 ≤ c) :
    directedSphereGap M N ≤ c ↔ ∀ x ∈ M, Metric.infDist x (N : Set H) ≤ c * ‖x‖ := by
  refine ⟨fun h x hx ↦ (infDist_le_directedSphereGap_mul_norm hx).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg x)), fun h ↦ ?_⟩
  by_cases hM : M = ⊥
  · simpa only [hM, directedSphereGap_bot_left] using hc
  · rw [directedSphereGap_of_ne_bot hM]
    refine csSup_le ((unitSphere_nonempty_of_ne_bot hM).image _) ?_
    rintro _ ⟨x, ⟨hxM, hx1⟩, rfl⟩
    simpa only [hx1, mul_one] using h x hxM

@[simp]
theorem directedSphereGap_self (M : Submodule ℂ H) :
    directedSphereGap M M = 0 :=
  le_antisymm
    ((directedSphereGap_le_iff le_rfl).mpr fun x hx ↦ by
      rw [zero_mul, Metric.infDist_zero_of_mem hx])
    (directedSphereGap_nonneg M M)

@[simp]
theorem sphereGap_self (M : Submodule ℂ H) :
    sphereGap M M = 0 := by
  rw [sphereGap_def, directedSphereGap_self, max_self]

/-- For a closed subspace `N`, $\delta(M, N) = 0$ if and only if $M \le N$. -/
theorem directedSphereGap_eq_zero_iff {M N : Submodule ℂ H} (hN : IsClosed (N : Set H)) :
    directedSphereGap M N = 0 ↔ M ≤ N := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · have hle := (directedSphereGap_le_iff (M := M) (N := N) le_rfl).mp h.le x hx
    rw [zero_mul] at hle
    have h0 : Metric.infDist x (N : Set H) = 0 := le_antisymm hle Metric.infDist_nonneg
    have hxcl : x ∈ closure (N : Set H) :=
      (Metric.mem_closure_iff_infDist_zero ⟨0, N.zero_mem⟩).mpr h0
    rwa [hN.closure_eq] at hxcl
  · refine le_antisymm ((directedSphereGap_le_iff le_rfl).mpr fun x hx ↦ ?_)
      (directedSphereGap_nonneg M N)
    rw [zero_mul, Metric.infDist_zero_of_mem (h hx)]

/-- For closed subspaces `M` and `N`, $\hat\delta(M, N) = 0$ if and only if $M = N$. -/
theorem sphereGap_eq_zero_iff {M N : Submodule ℂ H} (hM : IsClosed (M : Set H))
    (hN : IsClosed (N : Set H)) : sphereGap M N = 0 ↔ M = N := by
  rw [sphereGap_def, le_antisymm_iff (a := M) (b := N), ← directedSphereGap_eq_zero_iff hN,
    ← directedSphereGap_eq_zero_iff hM]
  refine ⟨fun h ↦ ⟨le_antisymm (h ▸ le_max_left _ _) (directedSphereGap_nonneg M N),
    le_antisymm (h ▸ le_max_right _ _) (directedSphereGap_nonneg N M)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  rw [h₁, h₂, max_self]

/-- If the gap between `⊥` and `T'` is strictly less than `1`, then `T' = ⊥`. -/
theorem eq_bot_of_sphereGap_bot_lt_one {T' : Submodule ℂ H}
    (h : sphereGap (⊥ : Submodule ℂ H) T' < 1) : T' = ⊥ := by
  by_contra hne
  obtain ⟨x, hxT', hx1⟩ := unitSphere_nonempty_of_ne_bot hne
  have hdist : Metric.infDist x ((⊥ : Submodule ℂ H) : Set H) = 1 := by
    rw [Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right, hx1]
  have hle1 : 1 ≤ directedSphereGap T' ⊥ := by
    have hle := infDist_le_directedSphereGap_mul_norm (N := (⊥ : Submodule ℂ H)) hxT'
    rwa [hdist, hx1, mul_one] at hle
  have hle2 : 1 ≤ sphereGap (⊥ : Submodule ℂ H) T' :=
    hle1.trans (sphereGap_comm ⊥ T' ▸ directedSphereGap_le_sphereGap T' ⊥)
  exact h.not_ge hle2

end SphereGap

section CompleteSphereGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma directedProjectionGap_congr {U₁ U₂ V₁ V₂ : Submodule ℂ H}
    [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection]
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]
    (hU : U₁ = U₂) (hV : V₁ = V₂) :
    U₁.directedProjectionGap V₁ = U₂.directedProjectionGap V₂ := by
  subst hU
  subst hV
  rfl

/-- On a complete complex Hilbert space, $\delta(M, N)$ agrees with `TauCeti`'s
`Submodule.directedProjectionGap` on the topological closures of `M` and `N`. -/
theorem directedSphereGap_eq_topologicalClosure_directedProjectionGap (M N : Submodule ℂ H) :
    directedSphereGap M N =
      M.topologicalClosure.directedProjectionGap N.topologicalClosure := by
  refine le_antisymm ?_ ?_
  · set s := M.topologicalClosure.directedProjectionGap N.topologicalClosure
    have hs : 0 ≤ s :=
      Submodule.directedProjectionGap_nonneg M.topologicalClosure N.topologicalClosure
    refine (directedSphereGap_le_iff hs).mpr fun x hx ↦ ?_
    rw [infDist_coe_eq_norm_hilbertProj_orthogonal N x, hilbertProj_eq_starProjection Nᗮ,
      starProjection_congr N.orthogonal_closure.symm]
    exact (Submodule.directedProjectionGap_le_iff M.topologicalClosure N.topologicalClosure hs).mp
      le_rfl x (M.le_topologicalClosure hx)
  · set c := directedSphereGap M N
    have hc : 0 ≤ c := directedSphereGap_nonneg M N
    refine (Submodule.directedProjectionGap_le_iff M.topologicalClosure N.topologicalClosure hc).mpr
      fun u hu ↦ ?_
    have hsub : (M : Set H) ⊆ {v : H | ‖N.topologicalClosureᗮ.starProjection v‖ ≤ c * ‖v‖} := by
      intro x hx
      change ‖N.topologicalClosureᗮ.starProjection x‖ ≤ c * ‖x‖
      rw [starProjection_congr N.orthogonal_closure, ← hilbertProj_eq_starProjection Nᗮ,
        ← infDist_coe_eq_norm_hilbertProj_orthogonal N x]
      exact infDist_le_directedSphereGap_mul_norm hx
    have hclosed : IsClosed {v : H | ‖N.topologicalClosureᗮ.starProjection v‖ ≤ c * ‖v‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hu' : u ∈ closure (M : Set H) := by rwa [← M.topologicalClosure_coe]
    exact closure_minimal hsub hclosed hu'

/-- On a complete complex Hilbert space, $\hat\delta(M, N)$ agrees with `TauCeti`'s
`Submodule.projectionGap` on the topological closures of `M` and `N`. -/
theorem sphereGap_eq_topologicalClosure_projectionGap (M N : Submodule ℂ H) :
    sphereGap M N = M.topologicalClosure.projectionGap N.topologicalClosure := by
  rw [sphereGap_def, directedSphereGap_eq_topologicalClosure_directedProjectionGap,
    directedSphereGap_eq_topologicalClosure_directedProjectionGap, ← Submodule.projectionGap_eq_max]

/-- Operator-norm representation $\delta(M, N) = \|P_{N^\perp} P_M\|$. -/
theorem directedSphereGap_eq_norm_hilbertProj_orthogonal_comp (M N : Submodule ℂ H) :
    directedSphereGap M N = ‖hilbertProj Nᗮ ∘L hilbertProj M‖ := by
  rw [directedSphereGap_eq_topologicalClosure_directedProjectionGap,
    Submodule.directedProjectionGap_def, hilbertProj_def M,
    starProjection_congr N.orthogonal_closure, hilbertProj_eq_starProjection Nᗮ]

/-- Operator-norm identity $\hat\delta(M, N) = \|P_M - P_N\|$. -/
theorem sphereGap_eq_norm_hilbertProj_sub (M N : Submodule ℂ H) :
    sphereGap M N = ‖hilbertProj M - hilbertProj N‖ := by
  rw [sphereGap_eq_topologicalClosure_projectionGap, Submodule.projectionGap_def,
    hilbertProj_def M, hilbertProj_def N]

@[simp]
theorem directedSphereGap_orthogonal (M N : Submodule ℂ H) :
    directedSphereGap Nᗮ Mᗮ = directedSphereGap M N := by
  have hMcl : Mᗮ.topologicalClosure = M.topologicalClosureᗮ := by
    rw [← Mᗮ.orthogonal_orthogonal_eq_closure, Mᗮ.orthogonal_orthogonal, M.orthogonal_closure]
  have hNcl : Nᗮ.topologicalClosure = N.topologicalClosureᗮ := by
    rw [← Nᗮ.orthogonal_orthogonal_eq_closure, Nᗮ.orthogonal_orthogonal, N.orthogonal_closure]
  rw [directedSphereGap_eq_topologicalClosure_directedProjectionGap,
    directedSphereGap_eq_topologicalClosure_directedProjectionGap,
    directedProjectionGap_congr hNcl hMcl, Submodule.directedProjectionGap_orthogonal]

/-- Passing to orthogonal complements preserves the subspace gap:
$\hat\delta(M^\perp, N^\perp) = \hat\delta(M, N)$. -/
@[simp]
theorem sphereGap_orthogonal (M N : Submodule ℂ H) :
    sphereGap Mᗮ Nᗮ = sphereGap M N := by
  rw [sphereGap_eq_norm_hilbertProj_sub, sphereGap_eq_norm_hilbertProj_sub,
    hilbertProj_orthogonal, hilbertProj_orthogonal, sub_sub_sub_cancel_left, norm_sub_rev]

/-- Operator norm of the difference of complementary projections:
$\|P_{M^\perp} - P_{N^\perp}\| = \hat\delta(M, N)$. -/
theorem norm_hilbertProj_orthogonal_sub (M N : Submodule ℂ H) :
    ‖hilbertProj Mᗮ - hilbertProj Nᗮ‖ = sphereGap M N := by
  rw [← sphereGap_eq_norm_hilbertProj_sub, sphereGap_orthogonal]

/-- Bundled five-part characterization of $\delta(M, N)$ and $\hat\delta(M, N)$ for closed
subspaces $M, N$ of a complex Hilbert space $H$:
1. $\delta(M, N) = 0 \iff M \le N$;
2. $\hat\delta(M, N) = 0 \iff M = N$;
3. $\hat\delta(M, N) = \hat\delta(N, M)$;
4. $0 \le \delta(M, N) \le 1$ and $0 \le \hat\delta(M, N) \le 1$;
5. $\hat\delta(M, N) = \|P_M - P_N\|$. -/
theorem sphereGap_properties {M N : Submodule ℂ H} (hM : IsClosed (M : Set H))
    (hN : IsClosed (N : Set H)) :
    (directedSphereGap M N = 0 ↔ M ≤ N) ∧
      (sphereGap M N = 0 ↔ M = N) ∧
      sphereGap M N = sphereGap N M ∧
      ((0 ≤ directedSphereGap M N ∧ directedSphereGap M N ≤ 1) ∧
        0 ≤ sphereGap M N ∧ sphereGap M N ≤ 1) ∧
      sphereGap M N = ‖hilbertProj M - hilbertProj N‖ :=
  ⟨directedSphereGap_eq_zero_iff hN,
    sphereGap_eq_zero_iff hM hN,
    sphereGap_comm M N,
    ⟨⟨directedSphereGap_nonneg M N, directedSphereGap_le_one M N⟩,
      sphereGap_nonneg M N, sphereGap_le_one M N⟩,
    sphereGap_eq_norm_hilbertProj_sub M N⟩

/-- For a closed subspace `S'` of a complete complex Hilbert space, if the gap between `⊤` and `S'`
is strictly less than `1`, then `S' = ⊤`. -/
theorem eq_top_of_sphereGap_top_lt_one {S' : Submodule ℂ H} (hS' : IsClosed (S' : Set H))
    (h : sphereGap (⊤ : Submodule ℂ H) S' < 1) : S' = ⊤ := by
  have : CompleteSpace S' := hS'.completeSpace_coe
  have h' : sphereGap (⊥ : Submodule ℂ H) S'ᗮ < 1 := by
    rwa [← Submodule.top_orthogonal_eq_bot, sphereGap_orthogonal]
  exact S'.orthogonal_eq_bot_iff.mp (eq_bot_of_sphereGap_bot_lt_one h')

end CompleteSphereGap

/-! ### Reflexive generalized inverse, stable perturbation, and metric map helper -/

section PreHilbert

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- Bounded reflexive generalized inverse ($A_{GI}^+$): `C` satisfies `A ∘L C ∘L A = A` and
`C ∘L A ∘L C = C`. -/
def IsReflexiveInverse (A : X →L[ℂ] Y) (C : Y →L[ℂ] X) : Prop :=
  A ∘L C ∘L A = A ∧ C ∘L A ∘L C = C

/-- Definitional formula for `IsReflexiveInverse`. -/
theorem isReflexiveInverse_def (A : X →L[ℂ] Y) (C : Y →L[ℂ] X) :
    IsReflexiveInverse A C = (A ∘L C ∘L A = A ∧ C ∘L A ∘L C = C) := rfl

@[simp, grind =]
theorem isReflexiveInverse_iff {A : X →L[ℂ] Y} {C : Y →L[ℂ] X} :
    IsReflexiveInverse A C ↔ A ∘L C ∘L A = A ∧ C ∘L A ∘L C = C := Iff.rfl

theorem IsReflexiveInverse.symm {A : X →L[ℂ] Y} {C : Y →L[ℂ] X}
    (h : IsReflexiveInverse A C) : IsReflexiveInverse C A :=
  ⟨h.2, h.1⟩

/-- If `A` admits a bounded reflexive generalized inverse `C`, then `A.range` is closed in `Y`,
as the kernel of the continuous idempotent `1 - A ∘L C`. -/
theorem IsReflexiveInverse.isClosed_range {A : X →L[ℂ] Y} {C : Y →L[ℂ] X}
    (h : IsReflexiveInverse A C) : IsClosed (A.range : Set Y) := by
  have hrange : A.range = (ContinuousLinearMap.id ℂ Y - A ∘L C).ker := by
    ext y
    simp only [LinearMap.mem_range, coe_coe, LinearMap.mem_ker, sub_apply, id_apply]
    refine ⟨?_, fun hy ↦ ⟨C y, (sub_eq_zero.mp hy).symm⟩⟩
    rintro ⟨x, rfl⟩
    have hx := DFunLike.congr_fun h.1 x
    simp only [comp_apply] at hx
    exact sub_eq_zero.mpr hx.symm
  rw [hrange]
  exact isClosed_ker (ContinuousLinearMap.id ℂ Y - A ∘L C)

/-- Stable perturbation predicate: `A + δA` is a stable perturbation of `A` when
`R(A + δA) ∩ R(A)ᗮ = {0}`. -/
def IsStablePerturbation (A δA : X →L[ℂ] Y) : Prop :=
  (A + δA).range ⊓ A.rangeᗮ = ⊥

/-- Definitional formula for `IsStablePerturbation`. -/
theorem isStablePerturbation_def (A δA : X →L[ℂ] Y) :
    IsStablePerturbation A δA = ((A + δA).range ⊓ A.rangeᗮ = ⊥) := rfl

@[simp, grind =]
theorem isStablePerturbation_iff {A δA : X →L[ℂ] Y} :
    IsStablePerturbation A δA ↔ (A + δA).range ⊓ A.rangeᗮ = ⊥ := Iff.rfl

/-- Applying a bounded linear operator `A` scales subspace distance by at most `‖A‖`:
$\mathrm{dist}(A x, A N) \le \|A\| \mathrm{dist}(x, N)$. -/
theorem infDist_map_le_opNorm_mul_infDist (A : X →L[ℂ] Y) (N : Submodule ℂ X) (x : X) :
    Metric.infDist (A x) (N.map (A : X →ₗ[ℂ] Y) : Set Y) ≤
      ‖A‖ * Metric.infDist x (N : Set X) := by
  rcases (norm_nonneg A).eq_or_lt with hA0 | hApos
  · have hA : A = 0 := norm_eq_zero.mp hA0.symm
    subst hA
    simp only [zero_apply, norm_zero, zero_mul]
    exact (Metric.infDist_zero_of_mem (zero_mem (N.map ((0 : X →L[ℂ] Y) : X →ₗ[ℂ] Y)))).le
  · have hscale :
        ‖A‖⁻¹ * Metric.infDist (A x) (N.map (A : X →ₗ[ℂ] Y) : Set Y) ≤
          Metric.infDist x (N : Set X) := by
      refine (Metric.le_infDist ⟨0, N.zero_mem⟩).mpr fun z hz ↦ ?_
      have hAz : A z ∈ (N.map (A : X →ₗ[ℂ] Y) : Set Y) := Submodule.mem_map_of_mem hz
      have hle : Metric.infDist (A x) (N.map (A : X →ₗ[ℂ] Y) : Set Y) ≤ ‖A‖ * dist x z := by
        refine (Metric.infDist_le_dist_of_mem hAz).trans ?_
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact A.le_opNorm (x - z)
      exact (inv_mul_le_iff₀ hApos).mpr hle
    exact (inv_mul_le_iff₀ hApos).mp hscale

/-! ### Outer generalized inverse $A_{T,S}^{(2)}$ (pre-completeness algebraic API) -/

/-- `IsOuterInverseWith A T S G` states that `G` is an outer inverse of `A` with prescribed range
`T` and kernel `S`: `G ∘L A ∘L G = G`, `G.range = T`, and `G.ker = S`. -/
def IsOuterInverseWith (A : X →L[ℂ] Y) (T : Submodule ℂ X) (S : Submodule ℂ Y)
    (G : Y →L[ℂ] X) : Prop :=
  G ∘L A ∘L G = G ∧ G.range = T ∧ G.ker = S

/-- Definitional formula for `IsOuterInverseWith`. -/
theorem isOuterInverseWith_def (A : X →L[ℂ] Y) (T : Submodule ℂ X) (S : Submodule ℂ Y)
    (G : Y →L[ℂ] X) :
    IsOuterInverseWith A T S G = (G ∘L A ∘L G = G ∧ G.range = T ∧ G.ker = S) := rfl

@[simp, grind =]
theorem isOuterInverseWith_iff {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S : Submodule ℂ Y}
    {G : Y →L[ℂ] X} :
    IsOuterInverseWith A T S G ↔ G ∘L A ∘L G = G ∧ G.range = T ∧ G.ker = S := Iff.rfl

theorem IsOuterInverseWith.comp_comp_self {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S : Submodule ℂ Y}
    {G : Y →L[ℂ] X} (h : IsOuterInverseWith A T S G) : G ∘L A ∘L G = G := h.1

theorem IsOuterInverseWith.range_eq {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S : Submodule ℂ Y}
    {G : Y →L[ℂ] X} (h : IsOuterInverseWith A T S G) : G.range = T := h.2.1

theorem IsOuterInverseWith.ker_eq {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S : Submodule ℂ Y}
    {G : Y →L[ℂ] X} (h : IsOuterInverseWith A T S G) : G.ker = S := h.2.2

/-- On `T`, an outer inverse `G` with range `T` acts as a left inverse to `A`: `G (A x) = x`. -/
theorem IsOuterInverseWith.comp_apply_of_mem {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} {G : Y →L[ℂ] X} (h : IsOuterInverseWith A T S G) {x : X} (hx : x ∈ T) :
    G (A x) = x := by
  rw [← h.range_eq] at hx
  obtain ⟨y, rfl⟩ := hx
  exact DFunLike.congr_fun h.comp_comp_self y

theorem IsOuterInverseWith.ker_inf_eq_bot {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S : Submodule ℂ Y}
    {G : Y →L[ℂ] X} (h : IsOuterInverseWith A T S G) : A.ker ⊓ T = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rcases Submodule.mem_inf.mp hx with ⟨hxA, hxT⟩
  rw [LinearMap.mem_ker, coe_coe] at hxA
  rw [← h.comp_apply_of_mem hxT, hxA, map_zero]

theorem IsOuterInverseWith.isCompl_map {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S : Submodule ℂ Y}
    {G : Y →L[ℂ] X} (h : IsOuterInverseWith A T S G) :
    IsCompl (T.map (A : X →ₗ[ℂ] Y)) S := by
  refine IsCompl.of_eq ?_ ?_
  · rw [Submodule.eq_bot_iff]
    intro y hy
    rcases Submodule.mem_inf.mp hy with ⟨⟨x, hxT, rfl⟩, hyS⟩
    rw [← h.ker_eq, LinearMap.mem_ker] at hyS
    have hx0 : x = 0 := by
      rw [← h.comp_apply_of_mem hxT]
      exact hyS
    simp [hx0]
  · rw [Submodule.eq_top_iff']
    intro y
    refine Submodule.mem_sup.mpr ⟨A (G y), ?_, y - A (G y), ?_, add_sub_cancel _ _⟩
    · refine ⟨G y, ?_, rfl⟩
      rw [← h.range_eq]
      exact LinearMap.mem_range_self _ y
    · rw [← h.ker_eq, LinearMap.mem_ker, coe_coe, map_sub]
      have hy := DFunLike.congr_fun h.comp_comp_self y
      simp only [comp_apply] at hy
      exact sub_eq_zero.mpr hy.symm

/-- Uniqueness of the outer generalized inverse $A_{T,S}^{(2)}$: at most one bounded operator `G`
satisfies `G ∘L A ∘L G = G`, `G.range = T`, and `G.ker = S`. -/
theorem IsOuterInverseWith.unique {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S : Submodule ℂ Y}
    {G₁ G₂ : Y →L[ℂ] X} (h₁ : IsOuterInverseWith A T S G₁) (h₂ : IsOuterInverseWith A T S G₂) :
    G₁ = G₂ := by
  ext y
  have hmemT : G₁ y ∈ T := by
    rw [← h₁.range_eq]
    exact LinearMap.mem_range_self _ y
  have hmemS : y - A (G₁ y) ∈ S := by
    rw [← h₁.ker_eq, LinearMap.mem_ker, coe_coe, map_sub]
    have hy := DFunLike.congr_fun h₁.comp_comp_self y
    simp only [comp_apply] at hy
    exact sub_eq_zero.mpr hy.symm
  have hG₂S : G₂ (y - A (G₁ y)) = 0 := by
    rwa [← h₂.ker_eq, LinearMap.mem_ker, coe_coe] at hmemS
  have hG₂T : G₂ (A (G₁ y)) = G₁ y := h₂.comp_apply_of_mem hmemT
  rw [map_sub, sub_eq_zero] at hG₂S
  exact (hG₂S.trans hG₂T).symm

/-- Existence predicate for the outer generalized inverse $A_{T,S}^{(2)}$. -/
def HasOuterInverseWith (A : X →L[ℂ] Y) (T : Submodule ℂ X) (S : Submodule ℂ Y) : Prop :=
  ∃ G : Y →L[ℂ] X, IsOuterInverseWith A T S G

/-- Definitional formula for `HasOuterInverseWith`. -/
theorem hasOuterInverseWith_def (A : X →L[ℂ] Y) (T : Submodule ℂ X) (S : Submodule ℂ Y) :
    HasOuterInverseWith A T S = ∃ G : Y →L[ℂ] X, IsOuterInverseWith A T S G := rfl

@[simp, grind =]
theorem hasOuterInverseWith_iff_exists {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S : Submodule ℂ Y} :
    HasOuterInverseWith A T S ↔ ∃ G : Y →L[ℂ] X, IsOuterInverseWith A T S G := Iff.rfl

/-- Whenever $A_{T,S}^{(2)}$ exists, it is unique. -/
theorem existsUnique_isOuterInverseWith_of_hasOuterInverseWith {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) :
    ∃! G : Y →L[ℂ] X, IsOuterInverseWith A T S G := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, hG, fun G' hG' ↦ hG'.unique hG⟩

/-- Existence of $A_{T,S}^{(2)}$ implies that $A T$ is closed in $Y$, as the kernel of the
continuous idempotent `1 - A ∘L G`. -/
theorem HasOuterInverseWith.isClosed_map {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (h : HasOuterInverseWith A T S) :
    IsClosed ((T.map (A : X →ₗ[ℂ] Y) : Submodule ℂ Y) : Set Y) := by
  obtain ⟨G, hG⟩ := h
  have hmap : T.map (A : X →ₗ[ℂ] Y) = (ContinuousLinearMap.id ℂ Y - A ∘L G).ker := by
    ext y
    simp only [Submodule.mem_map, coe_coe, LinearMap.mem_ker, sub_apply, id_apply]
    refine ⟨?_, fun hy ↦ ⟨G y, ?_, (sub_eq_zero.mp hy).symm⟩⟩
    · rintro ⟨x, hxT, rfl⟩
      rw [comp_apply, hG.comp_apply_of_mem hxT, sub_self]
    · rw [← hG.range_eq]
      exact LinearMap.mem_range_self _ y
  rw [hmap]
  exact isClosed_ker (ContinuousLinearMap.id ℂ Y - A ∘L G)

/-- The outer generalized inverse $A_{T,S}^{(2)}$, returning the unique operator `G` satisfying
`IsOuterInverseWith A T S G` when `HasOuterInverseWith A T S` holds and `0` otherwise. -/
noncomputable def outerInverseWith (A : X →L[ℂ] Y) (T : Submodule ℂ X) (S : Submodule ℂ Y) :
    Y →L[ℂ] X := by
  classical
  exact if h : HasOuterInverseWith A T S then h.choose else 0

/-- Definitional formula for `outerInverseWith`. -/
theorem outerInverseWith_def (A : X →L[ℂ] Y) (T : Submodule ℂ X) (S : Submodule ℂ Y) :
    outerInverseWith A T S =
      (by classical exact if h : HasOuterInverseWith A T S then h.choose else 0) := rfl

theorem outerInverseWith_of_not_hasOuterInverseWith {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (h : ¬ HasOuterInverseWith A T S) :
    outerInverseWith A T S = 0 := by
  simp only [outerInverseWith_def, h, ↓reduceDIte]

/-- When `HasOuterInverseWith A T S` holds, `outerInverseWith A T S` satisfies the defining
equations of $A_{T,S}^{(2)}$. -/
theorem HasOuterInverseWith.isOuterInverseWith_outerInverseWith {A : X →L[ℂ] Y}
    {T : Submodule ℂ X} {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) :
    IsOuterInverseWith A T S (outerInverseWith A T S) := by
  have heq : outerInverseWith A T S = h.choose := by
    simp only [outerInverseWith_def, h, ↓reduceDIte]
  rw [heq]
  exact h.choose_spec

theorem HasOuterInverseWith.outerInverseWith_comp_self {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) :
    outerInverseWith A T S ∘L A ∘L outerInverseWith A T S = outerInverseWith A T S :=
  h.isOuterInverseWith_outerInverseWith.comp_comp_self

theorem HasOuterInverseWith.range_outerInverseWith {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) :
    (outerInverseWith A T S).range = T :=
  h.isOuterInverseWith_outerInverseWith.range_eq

theorem HasOuterInverseWith.ker_outerInverseWith {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) :
    (outerInverseWith A T S).ker = S :=
  h.isOuterInverseWith_outerInverseWith.ker_eq

theorem IsOuterInverseWith.outerInverseWith_eq {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} {G : Y →L[ℂ] X} (h : IsOuterInverseWith A T S G) :
    outerInverseWith A T S = G :=
  (HasOuterInverseWith.isOuterInverseWith_outerInverseWith ⟨G, h⟩).unique h

theorem eq_outerInverseWith_iff_isOuterInverseWith {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) {G : Y →L[ℂ] X} :
    G = outerInverseWith A T S ↔ IsOuterInverseWith A T S G :=
  ⟨fun hG ↦ hG ▸ h.isOuterInverseWith_outerInverseWith, fun hG ↦ hG.outerInverseWith_eq.symm⟩

theorem HasOuterInverseWith.outerInverseWith_comp_apply_of_mem {A : X →L[ℂ] Y}
    {T : Submodule ℂ X} {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) {x : X}
    (hx : x ∈ T) : outerInverseWith A T S (A x) = x :=
  h.isOuterInverseWith_outerInverseWith.comp_apply_of_mem hx

theorem HasOuterInverseWith.comp_outerInverseWith_idem {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) :
    (A ∘L outerInverseWith A T S) ∘L (A ∘L outerInverseWith A T S) =
      A ∘L outerInverseWith A T S := by
  ext y
  simp only [comp_apply]
  exact congrArg A (DFunLike.congr_fun h.outerInverseWith_comp_self y)

theorem HasOuterInverseWith.outerInverseWith_comp_idem {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) :
    (outerInverseWith A T S ∘L A) ∘L (outerInverseWith A T S ∘L A) =
      outerInverseWith A T S ∘L A := by
  ext x
  simp only [comp_apply]
  exact DFunLike.congr_fun h.outerInverseWith_comp_self (A x)

theorem HasOuterInverseWith.range_comp_outerInverseWith {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) :
    (A ∘L outerInverseWith A T S).range = T.map (A : X →ₗ[ℂ] Y) := by
  change LinearMap.range ((A : X →ₗ[ℂ] Y) ∘ₗ (outerInverseWith A T S : Y →ₗ[ℂ] X)) = _
  rw [LinearMap.range_comp, h.range_outerInverseWith]

theorem HasOuterInverseWith.ker_comp_outerInverseWith {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) :
    (A ∘L outerInverseWith A T S).ker = S := by
  ext y
  have hmemS : y ∈ (outerInverseWith A T S).ker ↔ outerInverseWith A T S y = 0 := by
    rw [LinearMap.mem_ker, coe_coe]
  rw [h.ker_outerInverseWith] at hmemS
  rw [hmemS, LinearMap.mem_ker, coe_coe, comp_apply]
  refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [hy, map_zero]⟩
  have hcomp := DFunLike.congr_fun h.outerInverseWith_comp_self y
  dsimp only [comp_apply] at hcomp
  rw [hy, map_zero] at hcomp
  exact hcomp.symm

/-- When $T \ne \{0\}$, the nonzero idempotent $A A_{T,S}^{(2)}$ has operator norm at least $1$. -/
theorem HasOuterInverseWith.one_le_norm_comp_outerInverseWith {A : X →L[ℂ] Y}
    {T : Submodule ℂ X} {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) (hTne : T ≠ ⊥) :
    1 ≤ ‖A ∘L outerInverseWith A T S‖ := by
  obtain ⟨x, hxT, hx0⟩ := T.exists_mem_ne_zero_of_ne_bot hTne
  have hy0 : A x ≠ 0 := by
    intro hAx
    apply hx0
    rw [← h.outerInverseWith_comp_apply_of_mem hxT, hAx, map_zero]
  have hypos : 0 < ‖A x‖ := norm_pos_iff.mpr hy0
  have hfix : (A ∘L outerInverseWith A T S) (A x) = A x := by
    rw [comp_apply, h.outerInverseWith_comp_apply_of_mem hxT]
  have hle : ‖A x‖ ≤ ‖A ∘L outerInverseWith A T S‖ * ‖A x‖ := by
    simpa only [hfix] using (A ∘L outerInverseWith A T S).le_opNorm (A x)
  exact (le_mul_iff_one_le_left hypos).mp hle

/-- When $T \ne \{0\}$, the nonzero idempotent $A_{T,S}^{(2)} A$ has operator norm at least $1$. -/
theorem HasOuterInverseWith.one_le_norm_outerInverseWith_comp {A : X →L[ℂ] Y}
    {T : Submodule ℂ X} {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) (hTne : T ≠ ⊥) :
    1 ≤ ‖outerInverseWith A T S ∘L A‖ := by
  obtain ⟨x, hxT, hx0⟩ := T.exists_mem_ne_zero_of_ne_bot hTne
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hfix : (outerInverseWith A T S ∘L A) x = x := by
    rw [comp_apply, h.outerInverseWith_comp_apply_of_mem hxT]
  have hle : ‖x‖ ≤ ‖outerInverseWith A T S ∘L A‖ * ‖x‖ := by
    simpa only [hfix] using (outerInverseWith A T S ∘L A).le_opNorm x
  exact (le_mul_iff_one_le_left hxpos).mp hle

/-- When $T \ne \{0\}$, $1 \le \|A\| \|A_{T,S}^{(2)}\|$. -/
theorem HasOuterInverseWith.one_le_norm_mul_norm_outerInverseWith {A : X →L[ℂ] Y}
    {T : Submodule ℂ X} {S : Submodule ℂ Y} (h : HasOuterInverseWith A T S) (hTne : T ≠ ⊥) :
    1 ≤ ‖A‖ * ‖outerInverseWith A T S‖ :=
  (h.one_le_norm_comp_outerInverseWith hTne).trans (opNorm_comp_le A (outerInverseWith A T S))

/-- Every operator `A` admits `0` as its outer inverse with range `⊥` and kernel `⊤`. -/
theorem hasOuterInverseWith_bot_top (A : X →L[ℂ] Y) :
    HasOuterInverseWith A ⊥ ⊤ :=
  ⟨0, by simp [IsOuterInverseWith]⟩

@[simp]
theorem outerInverseWith_bot_top (A : X →L[ℂ] Y) :
    outerInverseWith A ⊥ ⊤ = 0 :=
  (IsOuterInverseWith.outerInverseWith_eq (A := A) (T := ⊥) (S := ⊤) (G := 0)
    (by simp [IsOuterInverseWith]))

/-- If $A_{\{0\}, S}^{(2)}$ exists, then necessarily $S = \top$ and $A_{\{0\}, S}^{(2)} = 0$. -/
theorem HasOuterInverseWith.outerInverseWith_bot_eq_zero {A : X →L[ℂ] Y} {S : Submodule ℂ Y}
    (h : HasOuterInverseWith A ⊥ S) :
    S = ⊤ ∧ outerInverseWith A ⊥ S = 0 := by
  have hG0 : outerInverseWith A ⊥ S = 0 := by
    ext y
    have hy : outerInverseWith A ⊥ S y ∈ (outerInverseWith A ⊥ S).range :=
      LinearMap.mem_range_self (outerInverseWith A ⊥ S : Y →ₗ[ℂ] X) y
    rw [h.range_outerInverseWith, Submodule.mem_bot] at hy
    exact hy
  refine ⟨?_, hG0⟩
  rw [← h.ker_outerInverseWith, hG0]
  exact LinearMap.ker_zero

/-! ### Algebraic intertwining for `Ring.inverse` of `1 + G ∘L E` and `1 + E ∘L G` -/

/-- Intertwining identity $(1 + G E)^{-1} G = G (1 + E G)^{-1}$ whenever both $1 + G E$ and
$1 + E G$ are invertible bounded operators. -/
theorem ringInverse_one_add_comp_comm (G : Y →L[ℂ] X) (E : X →L[ℂ] Y)
    (hX : IsUnit (1 + G ∘L E)) (hY : IsUnit (1 + E ∘L G)) :
    Ring.inverse (1 + G ∘L E) ∘L G = G ∘L Ring.inverse (1 + E ∘L G) := by
  have hinter : (1 + G ∘L E) ∘L G = G ∘L (1 + E ∘L G) := by
    ext y
    simp [add_apply, comp_apply]
  have hleft : Ring.inverse (1 + G ∘L E) ∘L (1 + G ∘L E) = 1 :=
    Ring.inverse_mul_cancel (1 + G ∘L E) hX
  have hright : (1 + E ∘L G) ∘L Ring.inverse (1 + E ∘L G) = 1 :=
    Ring.mul_inverse_cancel (1 + E ∘L G) hY
  calc Ring.inverse (1 + G ∘L E) ∘L G
      = Ring.inverse (1 + G ∘L E) ∘L G ∘L ((1 + E ∘L G) ∘L Ring.inverse (1 + E ∘L G)) := by
          rw [hright]; rfl
    _ = Ring.inverse (1 + G ∘L E) ∘L ((1 + G ∘L E) ∘L G) ∘L Ring.inverse (1 + E ∘L G) := by
          rw [← comp_assoc G, ← hinter]
    _ = (Ring.inverse (1 + G ∘L E) ∘L (1 + G ∘L E)) ∘L G ∘L Ring.inverse (1 + E ∘L G) := by
          rw [comp_assoc (1 + G ∘L E), ← comp_assoc (Ring.inverse (1 + G ∘L E))]
    _ = G ∘L Ring.inverse (1 + E ∘L G) := by
          rw [hleft]; rfl

end PreHilbert

/-! ### Complete Hilbert-space Moore–Penrose operator $A^+$, outer inverse criterion, and Neumann
series -/

section CompleteSingle

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- In the Banach algebra `X →L[ℂ] X` on a complex Hilbert space `X`, `1 + U` is invertible
whenever `‖U‖ < 1`. -/
theorem isUnit_one_add_of_norm_lt_one {U : X →L[ℂ] X} (hU : ‖U‖ < 1) :
    IsUnit (1 + U) := by
  have hneg : ‖-U‖ < 1 := by rwa [norm_neg]
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hneg

/-- Right inverse identity `(1 + U) ∘L Ring.inverse (1 + U) = 1` when `‖U‖ < 1`. -/
theorem comp_ringInverse_one_add {U : X →L[ℂ] X} (hU : ‖U‖ < 1) :
    (1 + U) ∘L Ring.inverse (1 + U) = 1 :=
  Ring.mul_inverse_cancel (1 + U) (isUnit_one_add_of_norm_lt_one hU)

/-- Left inverse identity `Ring.inverse (1 + U) ∘L (1 + U) = 1` when `‖U‖ < 1`. -/
theorem ringInverse_one_add_comp {U : X →L[ℂ] X} (hU : ‖U‖ < 1) :
    Ring.inverse (1 + U) ∘L (1 + U) = 1 :=
  Ring.inverse_mul_cancel (1 + U) (isUnit_one_add_of_norm_lt_one hU)

/-- Neumann-series norm bound `‖(1 + U)⁻¹‖ ≤ 1 / (1 - ‖U‖)` for `‖U‖ < 1`. -/
theorem norm_ringInverse_one_add_le {U : X →L[ℂ] X} (hU : ‖U‖ < 1) :
    ‖Ring.inverse (1 + U)‖ ≤ 1 / (1 - ‖U‖) := by
  have hmul : (1 + U) * Ring.inverse (1 + U) = 1 :=
    Ring.mul_inverse_cancel (1 + U) (isUnit_one_add_of_norm_lt_one hU)
  have heq : Ring.inverse (1 + U) = 1 - U * Ring.inverse (1 + U) := by
    rw [add_mul, one_mul] at hmul
    exact eq_sub_of_add_eq hmul
  have hle : ‖Ring.inverse (1 + U)‖ ≤ 1 + ‖U‖ * ‖Ring.inverse (1 + U)‖ :=
    calc ‖Ring.inverse (1 + U)‖
        = ‖(1 : X →L[ℂ] X) - U * Ring.inverse (1 + U)‖ := congrArg norm heq
      _ ≤ ‖(1 : X →L[ℂ] X)‖ + ‖U * Ring.inverse (1 + U)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖U‖ * ‖Ring.inverse (1 + U)‖ :=
          add_le_add norm_id_le (norm_mul_le U (Ring.inverse (1 + U)))
  rw [le_div_iff₀' (sub_pos.mpr hU)]
  linarith

end CompleteSingle

section CompletePair

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Operator-level Penrose equations for bounded linear operators between complex Hilbert spaces:
`A B A = A`, `B A B = B`, `(A B)* = A B`, and `(B A)* = B A`. -/
def IsMoorePenroseInverseOp (A : X →L[ℂ] Y) (B : Y →L[ℂ] X) : Prop :=
  A ∘L B ∘L A = A ∧ B ∘L A ∘L B = B ∧ (A ∘L B).adjoint = A ∘L B ∧ (B ∘L A).adjoint = B ∘L A

/-- Definitional formula for `IsMoorePenroseInverseOp`. -/
theorem isMoorePenroseInverseOp_def (A : X →L[ℂ] Y) (B : Y →L[ℂ] X) :
    IsMoorePenroseInverseOp A B =
      (A ∘L B ∘L A = A ∧ B ∘L A ∘L B = B ∧
        (A ∘L B).adjoint = A ∘L B ∧ (B ∘L A).adjoint = B ∘L A) := rfl

@[grind =]
theorem isMoorePenroseInverseOp_iff {A : X →L[ℂ] Y} {B : Y →L[ℂ] X} :
    IsMoorePenroseInverseOp A B ↔
      A ∘L B ∘L A = A ∧ B ∘L A ∘L B = B ∧
        (A ∘L B).adjoint = A ∘L B ∧ (B ∘L A).adjoint = B ∘L A := Iff.rfl

theorem IsMoorePenroseInverseOp.isReflexiveInverse {A : X →L[ℂ] Y} {B : Y →L[ℂ] X}
    (h : IsMoorePenroseInverseOp A B) : IsReflexiveInverse A B :=
  ⟨h.1, h.2.1⟩

theorem IsMoorePenroseInverseOp.isClosed_range {A : X →L[ℂ] Y} {B : Y →L[ℂ] X}
    (h : IsMoorePenroseInverseOp A B) : IsClosed (A.range : Set Y) :=
  h.isReflexiveInverse.isClosed_range

/-- Equivalence between `IsMoorePenroseInverseOp` and `TauCeti`'s algebraic
`LinearMap.IsMoorePenroseInverse` on complete complex Hilbert spaces. -/
theorem isMoorePenroseInverseOp_iff_linearMap {A : X →L[ℂ] Y} {B : Y →L[ℂ] X} :
    IsMoorePenroseInverseOp A B ↔
      LinearMap.IsMoorePenroseInverse (A : X →ₗ[ℂ] Y) (B : Y →ₗ[ℂ] X) := by
  refine ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ?_, fun h ↦ ?_⟩
  · refine
      { comp_comp_self := congrArg ContinuousLinearMap.toLinearMap h₁
        comp_comp_self' := congrArg ContinuousLinearMap.toLinearMap h₂
        isSymmetric_comp := fun u v ↦ (eq_adjoint_iff (A ∘L B) (A ∘L B)).mp h₃.symm u v
        isSymmetric_comp' := fun u v ↦ (eq_adjoint_iff (B ∘L A) (B ∘L A)).mp h₄.symm u v }
  · refine ⟨coe_injective h.comp_comp_self, coe_injective h.comp_comp_self', ?_, ?_⟩
    · exact ((eq_adjoint_iff (A ∘L B) (A ∘L B)).mpr fun u v ↦ h.isSymmetric_comp u v).symm
    · exact ((eq_adjoint_iff (B ∘L A) (B ∘L A)).mpr fun u v ↦ h.isSymmetric_comp' u v).symm

theorem IsMoorePenroseInverseOp.unique {A : X →L[ℂ] Y} {B₁ B₂ : Y →L[ℂ] X}
    (h₁ : IsMoorePenroseInverseOp A B₁) (h₂ : IsMoorePenroseInverseOp A B₂) :
    B₁ = B₂ :=
  coe_injective
    ((isMoorePenroseInverseOp_iff_linearMap.mp h₁).unique
      (isMoorePenroseInverseOp_iff_linearMap.mp h₂))

/-- Bounded Moore–Penrose invertibility predicate: there exists `B : Y →L[ℂ] X` satisfying the
four Penrose equations for `A`. -/
def IsMoorePenroseInvertible (A : X →L[ℂ] Y) : Prop :=
  ∃ B : Y →L[ℂ] X, IsMoorePenroseInverseOp A B

/-- Definitional formula for `IsMoorePenroseInvertible`. -/
theorem isMoorePenroseInvertible_def (A : X →L[ℂ] Y) :
    IsMoorePenroseInvertible A = ∃ B : Y →L[ℂ] X, IsMoorePenroseInverseOp A B := rfl

@[grind =]
theorem isMoorePenroseInvertible_iff {A : X →L[ℂ] Y} :
    IsMoorePenroseInvertible A ↔ ∃ B : Y →L[ℂ] X, IsMoorePenroseInverseOp A B := Iff.rfl

/-- Totalized bounded Moore–Penrose inverse operator $A^+ : Y \to X$, coinciding with
`A.moorePenrose hA` whenever `A.range` is closed in `Y` and returning `0` otherwise. -/
noncomputable def moorePenroseOp (A : X →L[ℂ] Y) : Y →L[ℂ] X := by
  classical
  exact if hA : IsClosed (A.range : Set Y) then A.moorePenrose hA else 0

/-- Definitional formula for `moorePenroseOp`. -/
theorem moorePenroseOp_def (A : X →L[ℂ] Y) :
    moorePenroseOp A =
      (by classical exact if hA : IsClosed (A.range : Set Y) then A.moorePenrose hA else 0) := rfl

theorem moorePenroseOp_eq_moorePenrose {A : X →L[ℂ] Y} (hA : IsClosed (A.range : Set Y)) :
    moorePenroseOp A = A.moorePenrose hA := by
  simp [moorePenroseOp_def, hA]

theorem moorePenroseOp_of_not_isClosed_range {A : X →L[ℂ] Y} (hA : ¬ IsClosed (A.range : Set Y)) :
    moorePenroseOp A = 0 := by
  simp [moorePenroseOp_def, hA]

@[simp]
theorem moorePenroseOp_zero : moorePenroseOp (0 : X →L[ℂ] Y) = 0 := by
  have h0 : IsClosed ((0 : X →L[ℂ] Y).range : Set Y) := by
    rw [show (0 : X →L[ℂ] Y).range = ⊥ from LinearMap.range_zero, Submodule.bot_coe]
    exact isClosed_singleton
  rw [moorePenroseOp_eq_moorePenrose h0]
  exact (((0 : X →L[ℂ] Y).eq_moorePenrose_iff_isMoorePenroseInverse h0 0).mp
    LinearMap.isMoorePenroseInverse_zero).symm

/-- When `A.range` is closed, `moorePenroseOp A` satisfies all four operator Penrose equations. -/
theorem isMoorePenroseInverseOp_moorePenroseOp {A : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) :
    IsMoorePenroseInverseOp A (moorePenroseOp A) := by
  rw [moorePenroseOp_eq_moorePenrose hA, isMoorePenroseInverseOp_iff_linearMap]
  exact A.isMoorePenroseInverse_moorePenrose hA

theorem isReflexiveInverse_moorePenroseOp {A : X →L[ℂ] Y} (hA : IsClosed (A.range : Set Y)) :
    IsReflexiveInverse A (moorePenroseOp A) :=
  (isMoorePenroseInverseOp_moorePenroseOp hA).isReflexiveInverse

/-- When `A.range` is closed, `A ∘L moorePenroseOp A = hilbertProj A.range`. -/
theorem comp_moorePenroseOp_eq_hilbertProj_range {A : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) :
    A ∘L moorePenroseOp A = hilbertProj A.range := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  rw [moorePenroseOp_eq_moorePenrose hA, A.comp_moorePenrose_eq_starProjection_range hA,
    hilbertProj_eq_starProjection A.range]

/-- When `A.range` is closed, `moorePenroseOp A ∘L A = hilbertProj A.kerᗮ`. -/
theorem moorePenroseOp_comp_eq_hilbertProj_ker_orthogonal {A : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) :
    moorePenroseOp A ∘L A = hilbertProj A.kerᗮ := by
  rw [moorePenroseOp_eq_moorePenrose hA, A.moorePenrose_comp_eq_starProjection_ker_orthogonal hA,
    hilbertProj_eq_starProjection A.kerᗮ]

theorem range_moorePenroseOp {A : X →L[ℂ] Y} (hA : IsClosed (A.range : Set Y)) :
    (moorePenroseOp A).range = A.kerᗮ := by
  rw [moorePenroseOp_eq_moorePenrose hA, A.range_moorePenrose hA]

theorem ker_moorePenroseOp {A : X →L[ℂ] Y} (hA : IsClosed (A.range : Set Y)) :
    (moorePenroseOp A).ker = A.rangeᗮ := by
  rw [moorePenroseOp_eq_moorePenrose hA, A.ker_moorePenrose hA]

theorem isClosed_range_moorePenroseOp (A : X →L[ℂ] Y) :
    IsClosed ((moorePenroseOp A).range : Set X) := by
  by_cases hA : IsClosed (A.range : Set Y)
  · rw [moorePenroseOp_eq_moorePenrose hA]
    exact A.isClosed_range_moorePenrose hA
  · rw [moorePenroseOp_of_not_isClosed_range hA, show (0 : Y →L[ℂ] X).range = ⊥ from
      LinearMap.range_zero, Submodule.bot_coe]
    exact isClosed_singleton

@[simp]
theorem moorePenroseOp_adjoint (A : X →L[ℂ] Y) :
    moorePenroseOp A.adjoint = (moorePenroseOp A).adjoint := by
  by_cases hA : IsClosed (A.range : Set Y)
  · rw [moorePenroseOp_eq_moorePenrose (A.isClosed_range_adjoint_of_isClosed_range hA),
      moorePenroseOp_eq_moorePenrose hA, A.moorePenrose_adjoint hA]
  · have hA' : ¬ IsClosed (A.adjoint.range : Set X) := mt A.isClosed_range_adjoint_iff.mp hA
    rw [moorePenroseOp_of_not_isClosed_range hA', moorePenroseOp_of_not_isClosed_range hA,
      map_zero]

theorem moorePenroseOp_moorePenroseOp {A : X →L[ℂ] Y} (hA : IsClosed (A.range : Set Y)) :
    moorePenroseOp (moorePenroseOp A) = A := by
  rw [moorePenroseOp_eq_moorePenrose hA,
    moorePenroseOp_eq_moorePenrose (A.isClosed_range_moorePenrose hA),
    A.moorePenrose_moorePenrose hA]

/-- Any bounded operator `B` satisfying `IsMoorePenroseInverseOp A B` equals `moorePenroseOp A`
(without needing `IsClosed (A.range : Set Y)` separately). -/
theorem IsMoorePenroseInverseOp.moorePenroseOp_eq {A : X →L[ℂ] Y} {B : Y →L[ℂ] X}
    (h : IsMoorePenroseInverseOp A B) : moorePenroseOp A = B :=
  (isMoorePenroseInverseOp_moorePenroseOp h.isClosed_range).unique h

theorem eq_moorePenroseOp_iff_isMoorePenroseInverseOp {A : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) {B : Y →L[ℂ] X} :
    B = moorePenroseOp A ↔ IsMoorePenroseInverseOp A B :=
  ⟨fun h ↦ h ▸ isMoorePenroseInverseOp_moorePenroseOp hA, fun h ↦ h.moorePenroseOp_eq.symm⟩

theorem moorePenroseOp_comp_hilbertProj_range {A : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) :
    moorePenroseOp A ∘L hilbertProj A.range = moorePenroseOp A := by
  rw [← comp_moorePenroseOp_eq_hilbertProj_range hA]
  exact (isMoorePenroseInverseOp_moorePenroseOp hA).2.1

theorem hilbertProj_ker_orthogonal_comp_moorePenroseOp {A : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) :
    hilbertProj A.kerᗮ ∘L moorePenroseOp A = moorePenroseOp A := by
  rw [← moorePenroseOp_comp_eq_hilbertProj_ker_orthogonal hA, comp_assoc]
  exact (isMoorePenroseInverseOp_moorePenroseOp hA).2.1

/-- Closed-range characterization of Moore–Penrose invertibility: `A` admits a bounded
Moore–Penrose inverse if and only if `A.range` is closed in `Y`. -/
theorem isMoorePenroseInvertible_iff_isClosed_range (A : X →L[ℂ] Y) :
    IsMoorePenroseInvertible A ↔ IsClosed (A.range : Set Y) :=
  ⟨fun ⟨_, hB⟩ ↦ hB.isClosed_range,
    fun hA ↦ ⟨moorePenroseOp A, isMoorePenroseInverseOp_moorePenroseOp hA⟩⟩

/-- Reflexive-inverse characterization of Moore–Penrose invertibility: `A` is Moore–Penrose
invertible if and only if `A` admits a bounded reflexive generalized inverse `C`. -/
theorem isMoorePenroseInvertible_iff_exists_isReflexiveInverse (A : X →L[ℂ] Y) :
    IsMoorePenroseInvertible A ↔ ∃ C : Y →L[ℂ] X, IsReflexiveInverse A C := by
  rw [isMoorePenroseInvertible_iff_isClosed_range]
  exact ⟨fun hA ↦ ⟨moorePenroseOp A, isReflexiveInverse_moorePenroseOp hA⟩,
    fun ⟨_, hC⟩ ↦ hC.isClosed_range⟩

/-- Equivalence between existence of the bounded outer generalized inverse $A_{T,S}^{(2)}$ and the
algebraic direct-sum conditions $N(A) \cap T = \{0\}$ and $A T \dotplus S = Y$ for closed subspaces
$T \subseteq X$ and $S \subseteq Y$. -/
theorem hasOuterInverseWith_iff {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y)) :
    HasOuterInverseWith A T S ↔ A.ker ⊓ T = ⊥ ∧ IsCompl (T.map (A : X →ₗ[ℂ] Y)) S := by
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨hG.ker_inf_eq_bot, hG.isCompl_map⟩, ?_⟩
  rintro ⟨hker, hcompl⟩
  have : CompleteSpace T := hT.completeSpace_coe
  have : CompleteSpace S := hS.completeSpace_coe
  let f : T →L[ℂ] Y := A ∘L T.subtypeL
  have hf_range : f.range = T.map (A : X →ₗ[ℂ] Y) := by
    change LinearMap.range ((A : X →ₗ[ℂ] Y) ∘ₗ T.subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hf_ker : f.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    have hx' : (x : X) ∈ A.ker ⊓ T := ⟨hx, x.2⟩
    rwa [hker, Submodule.mem_bot] at hx'
  have hcompl' : IsCompl f.range S := hf_range ▸ hcompl
  let e : (T × S) ≃L[ℂ] Y := f.coprodSubtypeLEquivOfIsCompl hcompl' hf_ker
  have he_apply (t : T) (s : S) : e (t, s) = A (t : X) + (s : Y) := rfl
  let G : Y →L[ℂ] X := T.subtypeL ∘L (ContinuousLinearMap.fst ℂ T S) ∘L e.symm.toContinuousLinearMap
  have hG_apply_pair (t : T) (s : S) : G (A (t : X) + (s : Y)) = (t : X) := by
    change (((e.symm (e (t, s))).1 : T) : X) = (t : X)
    rw [e.symm_apply_apply]
  have hG_apply_left (t : T) : G (A (t : X)) = (t : X) := by
    simpa only [ZeroMemClass.coe_zero, add_zero] using hG_apply_pair t 0
  refine ⟨G, ?_, ?_, ?_⟩
  · ext y
    obtain ⟨⟨t, s⟩, rfl⟩ := e.surjective y
    simp only [comp_apply, he_apply, hG_apply_pair, hG_apply_left]
  · refine le_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨y, rfl⟩
      exact ((e.symm y).1).2
    · exact ⟨A x, hG_apply_left ⟨x, hx⟩⟩
  · ext y
    rw [LinearMap.mem_ker, coe_coe]
    obtain ⟨⟨t, s⟩, rfl⟩ := e.surjective y
    rw [he_apply, hG_apply_pair, ZeroMemClass.coe_eq_zero]
    refine ⟨fun ht ↦ ?_, fun hy ↦ ?_⟩
    · subst ht
      simpa only [ZeroMemClass.coe_zero, map_zero, zero_add] using s.2
    · have hAt : A (t : X) ∈ S := by
        have hsum : A (t : X) + (s : Y) - (s : Y) ∈ S := S.sub_mem hy s.2
        rwa [add_sub_cancel_right] at hsum
      have hAt_bot : A (t : X) ∈ T.map (A : X →ₗ[ℂ] Y) ⊓ S :=
        ⟨⟨(t : X), t.2, rfl⟩, hAt⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hAt_bot
      have ht_bot : (t : X) ∈ A.ker ⊓ T := ⟨hAt_bot, t.2⟩
      rw [hker, Submodule.mem_bot] at ht_bot
      exact Subtype.ext ht_bot

end CompletePair

/-- Projection absorption on the left: if `B.range ≤ V.topologicalClosure`, then
`hilbertProj V ∘L B = B`. -/
theorem hilbertProj_comp_eq_self_of_range_le {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {V : Submodule ℂ X} {B : Y →L[ℂ] X}
    (hB : B.range ≤ V.topologicalClosure) : hilbertProj V ∘L B = B := by
  ext y
  rw [comp_apply, hilbertProj_def]
  exact V.topologicalClosure.starProjection_eq_self_iff.mpr (hB (LinearMap.mem_range_self _ y))

/-- Projection absorption on the right: if `Vᗮ ≤ B.ker`, then `B ∘L hilbertProj V = B`. -/
theorem comp_hilbertProj_eq_self_of_orthogonal_le_ker {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {V : Submodule ℂ Y} {B : Y →L[ℂ] X}
    (hB : Vᗮ ≤ B.ker) : B ∘L hilbertProj V = B := by
  ext y
  rw [comp_apply]
  have hmem : y - hilbertProj V y ∈ B.ker := hB (sub_hilbertProj_mem_orthogonal V y)
  rw [LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero] at hmem
  exact hmem.symm

end Papers.arxiv_1209_1767
