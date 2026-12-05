module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fapeng Du and Yifeng Xue,
"Perturbation analysis of $A_{T,S}^{(2)}$ on Hilbert spaces", arXiv:1209.1767 (v1),
https://arxiv.org/abs/1209.1767. Original paper copyright (c) 2012 Fapeng Du and Yifeng Xue,
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Algebra.Module.Complement
public import Papers.arxiv_1209_1767.Defs
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Preliminary Lemmas on Moore–Penrose Perturbations, Outer Inverses, and Subspace Complements

Preliminary Hilbert-space operator theory for the perturbation analysis of $A_{T,S}^{(2)}$ on
complex Hilbert spaces, following Section 2 of Fapeng Du and Yifeng Xue, *Perturbation analysis of
$A_{T,S}^{(2)}$ on Hilbert spaces* (`arXiv:1209.1767v1`).

All paper-specific declarations live in `namespace Papers.arxiv_1209_1767`.

## Main declarations

* **Moore–Penrose formula from a reflexive generalized inverse**:
  - `Papers.arxiv_1209_1767.moorePenroseOp_eq_hilbertProj_comp_of_isReflexiveInverse`,
    `Papers.arxiv_1209_1767.IsReflexiveInverse.moorePenroseOp_eq`:
    $A^+ = P_{N(A)^\perp} Z P_{R(A)}$ whenever $A$ has closed range and $Z$ satisfies
    $A Z A = A$ and $Z A Z = Z$.
* **Stable perturbations of closed-range operators and Wedin's bound**:
  - Unconditional Neumann-inverse and intertwining helpers for $\|A^+\| \|\delta A\| < 1$:
    `isUnit_one_add_comp_moorePenroseOp`, `isUnit_one_add_moorePenroseOp_comp`,
    `moorePenroseOp_comp_ringInverse_eq`, `range_ringInverse_one_add_moorePenroseOp_comp`,
    `ker_ringInverse_one_add_moorePenroseOp_comp`, `moorePenroseOp_comp_add_comp_ringInverse`,
    `ringInverse_comp_moorePenroseOp_comp_add_comp`,
    `ringInverse_comp_moorePenroseOp_comp_add_comp_moorePenroseOp`.
  - Equivalent characterizations of stable perturbation:
    `Papers.arxiv_1209_1767.stablePerturbation_tfae`,
    `Papers.arxiv_1209_1767.isStablePerturbation_iff_ker_orthogonal_inf_ker_eq_bot`,
    `Papers.arxiv_1209_1767.isStablePerturbation_iff_isReflexiveInverse`.
  - Closedness of perturbed range, representation of $(A + \delta A)^+$, and perturbation bounds
    (including the golden-ratio bound $\frac{1 + \sqrt{5}}{2} \|\bar A^+\| \|A^+\| \|\delta A\|$):
    `Papers.arxiv_1209_1767.IsStablePerturbation.isClosed_range`,
    `Papers.arxiv_1209_1767.IsStablePerturbation.moorePenroseOp_eq`,
    `Papers.arxiv_1209_1767.IsStablePerturbation.norm_moorePenroseOp_le`,
    `Papers.arxiv_1209_1767.IsStablePerturbation.norm_moorePenroseOp_sub_le`,
    `Papers.arxiv_1209_1767.IsStablePerturbation.isClosed_range_and_bounds`.
* **Moore–Penrose representation of the outer generalized inverse $A_{T,S}^{(2)}$**:
  - `Papers.arxiv_1209_1767.isMoorePenroseInverseOp_outerInverseWith`,
    `Papers.arxiv_1209_1767.isClosed_range_hilbertProj_orthogonal_comp_comp`,
    `Papers.arxiv_1209_1767.range_hilbertProj_orthogonal_comp_comp_eq`,
    `Papers.arxiv_1209_1767.ker_hilbertProj_orthogonal_comp_comp_eq`,
    `Papers.arxiv_1209_1767.outerInverseWith_eq_moorePenroseOp`.
* **Stability of subspace complementation under small gap**:
  - `Papers.arxiv_1209_1767.isCompl_range_one_sub_of_sphereGap_lt`,
    `Papers.arxiv_1209_1767.exists_idempotent_of_sphereGap_lt`.

## Source correspondence

Source file: `main.tex` (`arXiv:1209.1767v1`):
* `\label{2L2}`:
  `Papers.arxiv_1209_1767.moorePenroseOp_eq_hilbertProj_comp_of_isReflexiveInverse`,
  `Papers.arxiv_1209_1767.IsReflexiveInverse.moorePenroseOp_eq`.
* `\label{2L1}`: `Papers.arxiv_1209_1767.stablePerturbation_tfae`,
  `Papers.arxiv_1209_1767.isStablePerturbation_iff_ker_orthogonal_inf_ker_eq_bot`,
  `Papers.arxiv_1209_1767.isStablePerturbation_iff_isReflexiveInverse`,
  `Papers.arxiv_1209_1767.IsStablePerturbation.isClosed_range`,
  `Papers.arxiv_1209_1767.IsStablePerturbation.moorePenroseOp_eq`,
  `Papers.arxiv_1209_1767.IsStablePerturbation.norm_moorePenroseOp_le`,
  `Papers.arxiv_1209_1767.IsStablePerturbation.norm_moorePenroseOp_sub_le`,
  `Papers.arxiv_1209_1767.IsStablePerturbation.isClosed_range_and_bounds`.
* `\label{2L3}`, `\label{2eqc}`:
  `Papers.arxiv_1209_1767.isMoorePenroseInverseOp_outerInverseWith`,
  `Papers.arxiv_1209_1767.isClosed_range_hilbertProj_orthogonal_comp_comp`,
  `Papers.arxiv_1209_1767.range_hilbertProj_orthogonal_comp_comp_eq`,
  `Papers.arxiv_1209_1767.ker_hilbertProj_orthogonal_comp_comp_eq`,
  `Papers.arxiv_1209_1767.outerInverseWith_eq_moorePenroseOp`.
* `\label{2L4}`: `Papers.arxiv_1209_1767.isCompl_range_one_sub_of_sphereGap_lt`,
  `Papers.arxiv_1209_1767.exists_idempotent_of_sphereGap_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_1209_1767

open ContinuousLinearMap

section HilbertPair

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-! ### Projection absorption helpers for kernels and ranges -/

omit [CompleteSpace Y] in
private lemma comp_hilbertProj_ker_eq_zero (A : X →L[ℂ] Y) :
    A ∘L hilbertProj A.ker = 0 := by
  ext x
  have hmem : hilbertProj A.ker x ∈ A.ker :=
    hilbertProj_apply_mem_of_isClosed (isClosed_ker A) x
  rw [comp_apply, zero_apply]
  exact LinearMap.mem_ker.mp hmem

omit [CompleteSpace Y] in
private lemma comp_hilbertProj_ker_orthogonal (A : X →L[ℂ] Y) :
    A ∘L hilbertProj A.kerᗮ = A := by
  rw [hilbertProj_orthogonal A.ker, comp_sub, one_def, comp_id,
    comp_hilbertProj_ker_eq_zero, sub_zero]

omit [CompleteSpace X] in
private lemma hilbertProj_range_comp (A : X →L[ℂ] Y) :
    hilbertProj A.range ∘L A = A := by
  ext x
  exact hilbertProj_apply_of_mem (LinearMap.mem_range_self _ x)

omit [CompleteSpace X] in
private lemma hilbertProj_range_orthogonal_comp_eq_zero (A : X →L[ℂ] Y) :
    hilbertProj A.rangeᗮ ∘L A = 0 := by
  rw [hilbertProj_orthogonal A.range, sub_comp, one_def, id_comp,
    hilbertProj_range_comp, sub_self]

/-! ### Moore–Penrose operator from a reflexive generalized inverse -/

/-- For a closed-range bounded linear operator `A : X →L[ℂ] Y` between complex Hilbert spaces, if
`Z : Y →L[ℂ] X` satisfies `A ∘L Z ∘L A = A` and `Z ∘L A ∘L Z = Z`, then the Moore–Penrose inverse
of `A` is given by `hilbertProj A.kerᗮ ∘L Z ∘L hilbertProj A.range`. -/
theorem moorePenroseOp_eq_hilbertProj_comp_of_isReflexiveInverse {A : X →L[ℂ] Y}
    {Z : Y →L[ℂ] X} (hA : IsClosed (A.range : Set Y))
    (hAZA : A ∘L Z ∘L A = A) (hZAZ : Z ∘L A ∘L Z = Z) :
    moorePenroseOp A = hilbertProj A.kerᗮ ∘L Z ∘L hilbertProj A.range := by
  set W : Y →L[ℂ] X := hilbertProj A.kerᗮ ∘L Z ∘L hilbertProj A.range
  have hAW : A ∘L W = hilbertProj A.range := by
    ext y
    obtain ⟨x, hx⟩ := hilbertProj_apply_mem_of_isClosed hA y
    rw [coe_coe] at hx
    have hZAx : A (Z (A x)) = A x := DFunLike.congr_fun hAZA x
    have hPK : A (hilbertProj A.kerᗮ (Z (A x))) = A (Z (A x)) :=
      DFunLike.congr_fun (comp_hilbertProj_ker_orthogonal A) (Z (A x))
    simp only [W, comp_apply, ← hx, hPK, hZAx]
  have hWA : W ∘L A = hilbertProj A.kerᗮ := by
    ext x
    have hPR : hilbertProj A.range (A x) = A x :=
      DFunLike.congr_fun (hilbertProj_range_comp A) x
    have hker : Z (A x) - x ∈ A.ker := by
      rw [LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero]
      exact DFunLike.congr_fun hAZA x
    have horth : hilbertProj A.kerᗮ (Z (A x) - x) = 0 :=
      hilbertProj_apply_of_mem_orthogonal (A.ker.le_orthogonal_orthogonal hker)
    rw [map_sub, sub_eq_zero] at horth
    simp only [W, comp_apply, hPR, horth]
  have hmp : IsMoorePenroseInverseOp A W := by
    rw [isMoorePenroseInverseOp_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← comp_assoc, hAW, hilbertProj_range_comp]
    · calc W ∘L A ∘L W
          = hilbertProj A.kerᗮ ∘L Z ∘L (hilbertProj A.range ∘L A) ∘L
              (hilbertProj A.kerᗮ ∘L Z ∘L hilbertProj A.range) := by
              simp only [W, comp_assoc]
        _ = hilbertProj A.kerᗮ ∘L Z ∘L (A ∘L hilbertProj A.kerᗮ) ∘L Z ∘L
              hilbertProj A.range := by
              rw [hilbertProj_range_comp]
              simp only [comp_assoc]
        _ = hilbertProj A.kerᗮ ∘L (Z ∘L A ∘L Z) ∘L hilbertProj A.range := by
              rw [comp_hilbertProj_ker_orthogonal]
              simp only [comp_assoc]
        _ = W := by rw [hZAZ]
    · rw [hAW, adjoint_hilbertProj]
    · rw [hWA, adjoint_hilbertProj]
  exact hmp.moorePenroseOp_eq

/-- If `Z` is a bounded reflexive generalized inverse of `A`, then
`moorePenroseOp A = hilbertProj A.kerᗮ ∘L Z ∘L hilbertProj A.range`. -/
theorem IsReflexiveInverse.moorePenroseOp_eq {A : X →L[ℂ] Y} {Z : Y →L[ℂ] X}
    (hZ : IsReflexiveInverse A Z) :
    moorePenroseOp A = hilbertProj A.kerᗮ ∘L Z ∘L hilbertProj A.range :=
  moorePenroseOp_eq_hilbertProj_comp_of_isReflexiveInverse hZ.isClosed_range
    (isReflexiveInverse_iff.mp hZ).1 (isReflexiveInverse_iff.mp hZ).2

/-! ### Neumann-series invertibility and intertwining for small perturbations -/

private lemma norm_comp_moorePenroseOp_lt_one {A δA : X →L[ℂ] Y}
    (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1) :
    ‖δA ∘L moorePenroseOp A‖ < 1 :=
  (opNorm_comp_le δA (moorePenroseOp A)).trans_lt ((mul_comm _ _).trans_lt hδ)

private lemma norm_moorePenroseOp_comp_lt_one {A δA : X →L[ℂ] Y}
    (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1) :
    ‖moorePenroseOp A ∘L δA‖ < 1 :=
  (opNorm_comp_le (moorePenroseOp A) δA).trans_lt hδ

/-- When `‖moorePenroseOp A‖ * ‖δA‖ < 1`, the operator `1 + δA ∘L moorePenroseOp A` is invertible
in `Y →L[ℂ] Y`. -/
theorem isUnit_one_add_comp_moorePenroseOp {A δA : X →L[ℂ] Y}
    (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1) :
    IsUnit (1 + δA ∘L moorePenroseOp A) :=
  isUnit_one_add_of_norm_lt_one (norm_comp_moorePenroseOp_lt_one hδ)

/-- When `‖moorePenroseOp A‖ * ‖δA‖ < 1`, the operator `1 + moorePenroseOp A ∘L δA` is invertible
in `X →L[ℂ] X`. -/
theorem isUnit_one_add_moorePenroseOp_comp {A δA : X →L[ℂ] Y}
    (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1) :
    IsUnit (1 + moorePenroseOp A ∘L δA) :=
  isUnit_one_add_of_norm_lt_one (norm_moorePenroseOp_comp_lt_one hδ)

/-- Intertwining identity `A⁺ (1 + δA A⁺)⁻¹ = (1 + A⁺ δA)⁻¹ A⁺` for the Moore–Penrose inverse
under `‖moorePenroseOp A‖ * ‖δA‖ < 1`. -/
theorem moorePenroseOp_comp_ringInverse_eq {A δA : X →L[ℂ] Y}
    (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1) :
    moorePenroseOp A ∘L Ring.inverse (1 + δA ∘L moorePenroseOp A) =
      Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A :=
  (ringInverse_one_add_comp_comm (moorePenroseOp A) δA
    (isUnit_one_add_moorePenroseOp_comp hδ) (isUnit_one_add_comp_moorePenroseOp hδ)).symm

/-- For closed-range `A` and `‖moorePenroseOp A‖ * ‖δA‖ < 1`, the range of
`Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A` equals `A.kerᗮ`. -/
theorem range_ringInverse_one_add_moorePenroseOp_comp {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1) :
    (Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A).range = A.kerᗮ := by
  rw [← moorePenroseOp_comp_ringInverse_eq hδ]
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨y, rfl⟩
    rw [coe_coe, comp_apply, ← range_moorePenroseOp hA]
    exact LinearMap.mem_range_self _ _
  · rw [← range_moorePenroseOp hA] at hx
    obtain ⟨y, rfl⟩ := hx
    refine ⟨(1 + δA ∘L moorePenroseOp A) y, ?_⟩
    have hinv := DFunLike.congr_fun
      (ringInverse_one_add_comp (norm_comp_moorePenroseOp_lt_one hδ)) y
    rw [comp_apply, one_apply_eq_self] at hinv
    rw [coe_coe, coe_coe, comp_apply, hinv]

/-- For closed-range `A` and `‖moorePenroseOp A‖ * ‖δA‖ < 1`, the kernel of
`Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A` equals `A.rangeᗮ`. -/
theorem ker_ringInverse_one_add_moorePenroseOp_comp {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1) :
    (Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A).ker = A.rangeᗮ := by
  ext y
  rw [← ker_moorePenroseOp hA, LinearMap.mem_ker, LinearMap.mem_ker, coe_coe, coe_coe, comp_apply]
  refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [hy, map_zero]⟩
  have hmul := DFunLike.congr_fun
    (comp_ringInverse_one_add (norm_moorePenroseOp_comp_lt_one hδ)) (moorePenroseOp A y)
  rw [comp_apply, one_apply_eq_self, hy, map_zero] at hmul
  exact hmul.symm

/-- Unconditional left cancellation identity
`A⁺ ∘L (A + δA) ∘L ((1 + A⁺ ∘L δA)⁻¹ ∘L A⁺) = A⁺` for closed-range `A` and
`‖moorePenroseOp A‖ * ‖δA‖ < 1`. -/
theorem moorePenroseOp_comp_add_comp_ringInverse {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1) :
    moorePenroseOp A ∘L (A + δA) ∘L
      (Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A) = moorePenroseOp A := by
  set C := Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A
  ext y
  have hCy : C y ∈ A.kerᗮ := by
    rw [← range_ringInverse_one_add_moorePenroseOp_comp hA hδ]
    exact LinearMap.mem_range_self _ y
  have hACy : moorePenroseOp A (A (C y)) = C y := by
    have hcomp := DFunLike.congr_fun (moorePenroseOp_comp_eq_hilbertProj_ker_orthogonal hA) (C y)
    rw [comp_apply, hilbertProj_apply_of_mem hCy] at hcomp
    exact hcomp
  have hinv := DFunLike.congr_fun
    (comp_ringInverse_one_add (norm_moorePenroseOp_comp_lt_one hδ)) (moorePenroseOp A y)
  simp only [comp_apply, add_apply, map_add, hACy]
  simpa only [C, comp_apply, add_apply, one_apply_eq_self] using hinv

/-- Unconditional outer-inverse identity `C ∘L (A + δA) ∘L C = C` for
`C = Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A` when `A` has closed range and
`‖moorePenroseOp A‖ * ‖δA‖ < 1`. -/
theorem ringInverse_comp_moorePenroseOp_comp_add_comp {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1) :
    (Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A) ∘L (A + δA) ∘L
      (Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A) =
      Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A := by
  calc (Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A) ∘L (A + δA) ∘L
          (Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A)
      = Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L
          (moorePenroseOp A ∘L (A + δA) ∘L
            (Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A)) := by
          simp only [comp_assoc]
    _ = Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A := by
          rw [moorePenroseOp_comp_add_comp_ringInverse hA hδ]

/-- Unconditional right cancellation identity
`((1 + A⁺ ∘L δA)⁻¹ ∘L A⁺) ∘L (A + δA) ∘L A⁺ = A⁺` for closed-range `A` and
`‖moorePenroseOp A‖ * ‖δA‖ < 1`. -/
theorem ringInverse_comp_moorePenroseOp_comp_add_comp_moorePenroseOp {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1) :
    (Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A) ∘L (A + δA) ∘L
      moorePenroseOp A = moorePenroseOp A := by
  ext y
  set x := moorePenroseOp A y
  have hx : x ∈ A.kerᗮ := by
    rw [← range_moorePenroseOp hA]
    exact LinearMap.mem_range_self _ y
  have hAx : moorePenroseOp A (A x) = x := by
    have hcomp := DFunLike.congr_fun (moorePenroseOp_comp_eq_hilbertProj_ker_orthogonal hA) x
    rw [comp_apply, hilbertProj_apply_of_mem hx] at hcomp
    exact hcomp
  have hstep : moorePenroseOp A ((A + δA) x) = (1 + moorePenroseOp A ∘L δA) x := by
    simp only [add_apply, map_add, hAx, one_apply_eq_self, comp_apply]
  have hinv := DFunLike.congr_fun
    (ringInverse_one_add_comp (norm_moorePenroseOp_comp_lt_one hδ)) x
  rw [comp_apply, one_apply_eq_self] at hinv
  simp only [comp_apply]
  change Ring.inverse (1 + moorePenroseOp A ∘L δA) (moorePenroseOp A ((A + δA) x)) = x
  rw [hstep, hinv]

/-! ### Equivalent characterizations of stable perturbations -/

private lemma isReflexiveInverse_of_range_inf_orthogonal_eq_bot {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1)
    (h1 : (A + δA).range ⊓ A.rangeᗮ = ⊥) :
    IsReflexiveInverse (A + δA)
      (Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A) := by
  set C := Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A
  rw [isReflexiveInverse_iff]
  refine ⟨?_, ringInverse_comp_moorePenroseOp_comp_add_comp hA hδ⟩
  ext x
  set w : Y := (A + δA) (C ((A + δA) x)) - (A + δA) x
  have hw_range : w ∈ (A + δA).range := by
    rw [show w = (A + δA) (C ((A + δA) x) - x) by rw [map_sub]]
    exact LinearMap.mem_range_self _ _
  have hw_orth : w ∈ A.rangeᗮ := by
    rw [← ker_moorePenroseOp hA, LinearMap.mem_ker, coe_coe]
    have hcomp := DFunLike.congr_fun (moorePenroseOp_comp_add_comp_ringInverse hA hδ) ((A + δA) x)
    simp only [comp_apply] at hcomp
    simp only [w, map_sub, C, comp_apply, hcomp, sub_self]
  have hw0 : w = 0 := by
    have hmem : w ∈ (A + δA).range ⊓ A.rangeᗮ := ⟨hw_range, hw_orth⟩
    rwa [h1, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hw0

private lemma range_inf_orthogonal_eq_bot_of_isReflexiveInverse {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1)
    (hC : IsReflexiveInverse (A + δA)
      (Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A)) :
    (A + δA).range ⊓ A.rangeᗮ = ⊥ := by
  set C := Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A
  rw [Submodule.eq_bot_iff]
  intro y hy
  rcases Submodule.mem_inf.mp hy with ⟨⟨x, rfl⟩, hy_orth⟩
  rw [← ker_ringInverse_one_add_moorePenroseOp_comp hA hδ, LinearMap.mem_ker, coe_coe, coe_coe]
    at hy_orth
  have hx := DFunLike.congr_fun (isReflexiveInverse_iff.mp hC).1 x
  simp only [comp_apply] at hx
  rw [coe_coe, ← hx, hy_orth, map_zero]

private lemma ker_orthogonal_inf_ker_eq_bot_of_isReflexiveInverse {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1)
    (hC : IsReflexiveInverse (A + δA)
      (Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A)) :
    (A + δA).kerᗮ ⊓ A.ker = ⊥ := by
  set C := Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A
  rw [Submodule.eq_bot_iff]
  intro u hu
  rcases Submodule.mem_inf.mp hu with ⟨hu_bar, hu_ker⟩
  have hinner : ⟪u, u⟫_ℂ = 0 := by
    have hsplit : u = C ((A + δA) u) + (u - C ((A + δA) u)) := (add_sub_cancel _ _).symm
    have hmem1 : C ((A + δA) u) ∈ A.kerᗮ := by
      rw [← range_ringInverse_one_add_moorePenroseOp_comp hA hδ]
      exact LinearMap.mem_range_self _ _
    have hmem2 : u - C ((A + δA) u) ∈ (A + δA).ker := by
      rw [LinearMap.mem_ker, coe_coe, map_sub]
      have hx := DFunLike.congr_fun (isReflexiveInverse_iff.mp hC).1 u
      simp only [comp_apply] at hx
      exact sub_eq_zero.mpr hx.symm
    have horth1 : ⟪u, C ((A + δA) u)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal A.ker (C ((A + δA) u))).mp hmem1 u hu_ker
    have horth2 : ⟪u, u - C ((A + δA) u)⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal (A + δA).ker u).mp hu_bar _ hmem2)
    calc ⟪u, u⟫_ℂ
        = ⟪u, C ((A + δA) u) + (u - C ((A + δA) u))⟫_ℂ := by rw [← hsplit]
      _ = ⟪u, C ((A + δA) u)⟫_ℂ + ⟪u, u - C ((A + δA) u)⟫_ℂ := inner_add_right _ _ _
      _ = 0 := by rw [horth1, horth2, add_zero]
  exact inner_self_eq_zero.mp hinner

private lemma isReflexiveInverse_of_ker_orthogonal_inf_ker_eq_bot {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1)
    (h2 : (A + δA).kerᗮ ⊓ A.ker = ⊥) :
    IsReflexiveInverse (A + δA)
      (Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A) := by
  have hA_adj : IsClosed (A.adjoint.range : Set X) :=
    A.isClosed_range_adjoint_of_isClosed_range hA
  have hδ_adj : ‖moorePenroseOp A.adjoint‖ * ‖δA.adjoint‖ < 1 := by
    rw [moorePenroseOp_adjoint, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    exact hδ
  have h1_adj : (A.adjoint + δA.adjoint).range ⊓ A.adjoint.rangeᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hx_range, hx_orth⟩
    rw [← map_add ContinuousLinearMap.adjoint A δA] at hx_range
    obtain ⟨y, rfl⟩ := hx_range
    have hy_ker_orth : (A + δA).adjoint y ∈ (A + δA).kerᗮ :=
      (A + δA).adjoint_apply_mem_orthogonal_ker y
    rw [A.adjoint.orthogonal_range, adjoint_adjoint] at hx_orth
    have hmem : (A + δA).adjoint y ∈ (A + δA).kerᗮ ⊓ A.ker := ⟨hy_ker_orth, hx_orth⟩
    rwa [h2, Submodule.mem_bot] at hmem
  have hrefl_adj := isReflexiveInverse_of_range_inf_orthogonal_eq_bot hA_adj hδ_adj h1_adj
  set C := Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A
  have hC_adj :
      Ring.inverse (1 + moorePenroseOp A.adjoint ∘L δA.adjoint) ∘L moorePenroseOp A.adjoint =
        C.adjoint := by
    rw [← moorePenroseOp_comp_ringInverse_eq hδ_adj, moorePenroseOp_adjoint]
    have hunit : 1 + δA.adjoint ∘L (moorePenroseOp A).adjoint =
        (1 + moorePenroseOp A ∘L δA).adjoint := by
      rw [map_add, one_def, adjoint_id, adjoint_comp]
    rw [hunit, ringInverse_adjoint, ← adjoint_comp]
  rw [hC_adj, ← map_add ContinuousLinearMap.adjoint A δA] at hrefl_adj
  have hACA_adj := (isReflexiveInverse_iff.mp hrefl_adj).1
  have hACA : (A + δA) ∘L C ∘L (A + δA) = A + δA := by
    have hadj := congrArg ContinuousLinearMap.adjoint hACA_adj
    simpa only [adjoint_comp, adjoint_adjoint, comp_assoc] using hadj
  rw [isReflexiveInverse_iff]
  exact ⟨hACA, ringInverse_comp_moorePenroseOp_comp_add_comp hA hδ⟩

/-- Equivalent characterizations of a stable perturbation `A + δA` of a closed-range operator `A`
satisfying `‖moorePenroseOp A‖ * ‖δA‖ < 1`:
1. `R(A + δA) ∩ R(A)ᗮ = {0}`;
2. `N(A + δA)ᗮ ∩ N(A) = {0}`;
3. `R(A + δA)` is closed, `1 + δA A⁺` and `1 + A⁺ δA` are invertible, and
   `A⁺ (1 + δA A⁺)⁻¹ = (1 + A⁺ δA)⁻¹ A⁺` is a bounded reflexive generalized inverse of `A + δA`. -/
theorem stablePerturbation_tfae {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1) :
    [ (A + δA).range ⊓ A.rangeᗮ = ⊥,
      (A + δA).kerᗮ ⊓ A.ker = ⊥,
      IsClosed ((A + δA).range : Set Y) ∧
        IsUnit (1 + δA ∘L moorePenroseOp A) ∧
        IsUnit (1 + moorePenroseOp A ∘L δA) ∧
        moorePenroseOp A ∘L Ring.inverse (1 + δA ∘L moorePenroseOp A) =
          Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A ∧
        IsReflexiveInverse (A + δA)
          (moorePenroseOp A ∘L Ring.inverse (1 + δA ∘L moorePenroseOp A)) ].TFAE := by
  have hcomm := moorePenroseOp_comp_ringInverse_eq hδ
  tfae_have 1 → 3 := fun h1 ↦ by
    have hrefl := isReflexiveInverse_of_range_inf_orthogonal_eq_bot hA hδ h1
    refine ⟨hrefl.isClosed_range, isUnit_one_add_comp_moorePenroseOp hδ,
      isUnit_one_add_moorePenroseOp_comp hδ, hcomm, ?_⟩
    rwa [hcomm]
  tfae_have 3 → 2 := fun h3 ↦ by
    have hrefl := h3.2.2.2.2
    rw [hcomm] at hrefl
    exact ker_orthogonal_inf_ker_eq_bot_of_isReflexiveInverse hA hδ hrefl
  tfae_have 2 → 3 := fun h2 ↦ by
    have hrefl := isReflexiveInverse_of_ker_orthogonal_inf_ker_eq_bot hA hδ h2
    refine ⟨hrefl.isClosed_range, isUnit_one_add_comp_moorePenroseOp hδ,
      isUnit_one_add_moorePenroseOp_comp hδ, hcomm, ?_⟩
    rwa [hcomm]
  tfae_have 3 → 1 := fun h3 ↦ by
    have hrefl := h3.2.2.2.2
    rw [hcomm] at hrefl
    exact range_inf_orthogonal_eq_bot_of_isReflexiveInverse hA hδ hrefl
  tfae_finish

/-- For closed-range `A` and `‖moorePenroseOp A‖ * ‖δA‖ < 1`, `A + δA` is a stable perturbation of
`A` if and only if `(A + δA).kerᗮ ⊓ A.ker = ⊥`. -/
theorem isStablePerturbation_iff_ker_orthogonal_inf_ker_eq_bot {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1) :
    IsStablePerturbation A δA ↔ (A + δA).kerᗮ ⊓ A.ker = ⊥ := by
  rw [isStablePerturbation_iff]
  exact (stablePerturbation_tfae hA hδ).out 1 2

/-- For closed-range `A` and `‖moorePenroseOp A‖ * ‖δA‖ < 1`, `A + δA` is a stable perturbation of
`A` if and only if `(A + δA).range` is closed, `1 + δA A⁺` and `1 + A⁺ δA` are invertible, and
`A⁺ (1 + δA A⁺)⁻¹ = (1 + A⁺ δA)⁻¹ A⁺` is a bounded reflexive generalized inverse of `A + δA`. -/
theorem isStablePerturbation_iff_isReflexiveInverse {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1) :
    IsStablePerturbation A δA ↔
      IsClosed ((A + δA).range : Set Y) ∧
        IsUnit (1 + δA ∘L moorePenroseOp A) ∧
        IsUnit (1 + moorePenroseOp A ∘L δA) ∧
        moorePenroseOp A ∘L Ring.inverse (1 + δA ∘L moorePenroseOp A) =
          Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A ∧
        IsReflexiveInverse (A + δA)
          (moorePenroseOp A ∘L Ring.inverse (1 + δA ∘L moorePenroseOp A)) := by
  rw [isStablePerturbation_iff]
  exact (stablePerturbation_tfae hA hδ).out 1 3

/-! ### Perturbation formula and Wedin's golden-ratio bound for $(A + \delta A)^+$ -/

/-- If `A` has closed range, `‖moorePenroseOp A‖ * ‖δA‖ < 1`, and `A + δA` is a stable perturbation
of `A`, then `(A + δA).range` is closed in `Y`. -/
theorem IsStablePerturbation.isClosed_range {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1)
    (hstab : IsStablePerturbation A δA) :
    IsClosed ((A + δA).range : Set Y) :=
  ((isStablePerturbation_iff_isReflexiveInverse hA hδ).mp hstab).1

/-- Explicit representation of `moorePenroseOp (A + δA)` for a stable perturbation with
`‖moorePenroseOp A‖ * ‖δA‖ < 1`:
`(A + δA)⁺ = P_{N(A + δA)ᗮ} (1 + A⁺ δA)⁻¹ A⁺ P_{R(A + δA)}`. -/
theorem IsStablePerturbation.moorePenroseOp_eq {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1)
    (hstab : IsStablePerturbation A δA) :
    moorePenroseOp (A + δA) =
      hilbertProj (A + δA).kerᗮ ∘L Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L
        moorePenroseOp A ∘L hilbertProj (A + δA).range := by
  have hrefl := ((isStablePerturbation_iff_isReflexiveInverse hA hδ).mp hstab).2.2.2.2
  rw [moorePenroseOp_comp_ringInverse_eq hδ] at hrefl
  simpa only [comp_assoc] using hrefl.moorePenroseOp_eq

/-- Norm bound `‖(A + δA)⁺‖ ≤ ‖A⁺‖ / (1 - ‖A⁺‖ ‖δA‖)` for a stable perturbation of a closed-range
operator `A` with `‖moorePenroseOp A‖ * ‖δA‖ < 1`. -/
theorem IsStablePerturbation.norm_moorePenroseOp_le {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1)
    (hstab : IsStablePerturbation A δA) :
    ‖moorePenroseOp (A + δA)‖ ≤
      ‖moorePenroseOp A‖ / (1 - ‖moorePenroseOp A‖ * ‖δA‖) := by
  rw [hstab.moorePenroseOp_eq hA hδ]
  set P₁ := hilbertProj (A + δA).kerᗮ
  set R := Ring.inverse (1 + moorePenroseOp A ∘L δA)
  set P₂ := hilbertProj (A + δA).range
  have hP₁ : ‖P₁‖ ≤ 1 := norm_hilbertProj_le_one _
  have hP₂ : ‖P₂‖ ≤ 1 := norm_hilbertProj_le_one _
  have hcomp_lt : ‖moorePenroseOp A ∘L δA‖ < 1 := norm_moorePenroseOp_comp_lt_one hδ
  have hR : ‖R‖ ≤ 1 / (1 - ‖moorePenroseOp A ∘L δA‖) := norm_ringInverse_one_add_le hcomp_lt
  have hsub_pos : 0 < 1 - ‖moorePenroseOp A‖ * ‖δA‖ := sub_pos.mpr hδ
  have hsub_le : 1 - ‖moorePenroseOp A‖ * ‖δA‖ ≤ 1 - ‖moorePenroseOp A ∘L δA‖ :=
    sub_le_sub_left (opNorm_comp_le (moorePenroseOp A) δA) 1
  have hdiv_le : 1 / (1 - ‖moorePenroseOp A ∘L δA‖) ≤ 1 / (1 - ‖moorePenroseOp A‖ * ‖δA‖) :=
    one_div_le_one_div_of_le hsub_pos hsub_le
  have hprod : ‖P₁ ∘L R ∘L moorePenroseOp A ∘L P₂‖ ≤ ‖R‖ * ‖moorePenroseOp A‖ := by
    calc ‖P₁ ∘L R ∘L moorePenroseOp A ∘L P₂‖
        ≤ ‖P₁‖ * ‖R ∘L moorePenroseOp A ∘L P₂‖ := opNorm_comp_le _ _
      _ ≤ 1 * ‖R ∘L moorePenroseOp A ∘L P₂‖ :=
          mul_le_mul_of_nonneg_right hP₁ (norm_nonneg _)
      _ = ‖R ∘L moorePenroseOp A ∘L P₂‖ := one_mul _
      _ ≤ ‖R‖ * ‖moorePenroseOp A ∘L P₂‖ := opNorm_comp_le _ _
      _ ≤ ‖R‖ * (‖moorePenroseOp A‖ * ‖P₂‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖R‖ * (‖moorePenroseOp A‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hP₂ (norm_nonneg _)) (norm_nonneg _)
      _ = ‖R‖ * ‖moorePenroseOp A‖ := by rw [mul_one]
  calc ‖P₁ ∘L R ∘L moorePenroseOp A ∘L P₂‖
      ≤ ‖R‖ * ‖moorePenroseOp A‖ := hprod
    _ ≤ (1 / (1 - ‖moorePenroseOp A‖ * ‖δA‖)) * ‖moorePenroseOp A‖ :=
        mul_le_mul_of_nonneg_right (hR.trans hdiv_le) (norm_nonneg _)
    _ = ‖moorePenroseOp A‖ / (1 - ‖moorePenroseOp A‖ * ‖δA‖) := by
        rw [one_div_mul_eq_div]

private lemma forall_norm_sq_adjoint_ge_of_equiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃L[ℂ] F) {k : ℝ} (he : ∀ x : E, k * ‖x‖ ^ 2 ≤ ‖e x‖ ^ 2) (y : F) :
    k * ‖y‖ ^ 2 ≤ ‖((e : E →L[ℂ] F).adjoint) y‖ ^ 2 := by
  rcases le_or_gt k 0 with hk | hk
  · exact (mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _)).trans (sq_nonneg _)
  · set s : ℝ := (Real.sqrt k)⁻¹
    have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have hs_nonneg : 0 ≤ s := inv_nonneg.mpr hsqrt_pos.le
    have hs_sq : k * s ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt hk.le, mul_inv_cancel₀ hk.ne']
    have hsymm_bound : ∀ z : F, ‖(e.symm : F →L[ℂ] E) z‖ ≤ s * ‖z‖ := fun z ↦ by
      have hz := he (e.symm z)
      rw [e.apply_symm_apply] at hz
      have hsq : ‖e.symm z‖ ^ 2 ≤ (s * ‖z‖) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hz (sq_nonneg s)
        have hlhs : s ^ 2 * (k * ‖e.symm z‖ ^ 2) = ‖e.symm z‖ ^ 2 := by
          calc s ^ 2 * (k * ‖e.symm z‖ ^ 2)
              = (k * s ^ 2) * ‖e.symm z‖ ^ 2 := by ring
            _ = ‖e.symm z‖ ^ 2 := by rw [hs_sq, one_mul]
        rw [hlhs] at hmul
        exact hmul.trans_eq (by ring)
      change ‖e.symm z‖ ≤ s * ‖z‖
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hs_nonneg (norm_nonneg z))
        two_ne_zero).mp hsq
    have hnorm_symm : ‖(e.symm : F →L[ℂ] E)‖ ≤ s :=
      opNorm_le_bound _ hs_nonneg hsymm_bound
    have hnorm_adj : ‖(e.symm : F →L[ℂ] E).adjoint‖ ≤ s := by
      rwa [LinearIsometryEquiv.norm_map]
    have hy_eq : (e.symm : F →L[ℂ] E).adjoint ((e : E →L[ℂ] F).adjoint y) = y :=
      ContinuousLinearEquiv.adjoint_symm_adjoint_apply e y
    have hy_le : ‖y‖ ≤ s * ‖(e : E →L[ℂ] F).adjoint y‖ := by
      calc ‖y‖ = ‖(e.symm : F →L[ℂ] E).adjoint ((e : E →L[ℂ] F).adjoint y)‖ := by rw [hy_eq]
        _ ≤ ‖(e.symm : F →L[ℂ] E).adjoint‖ * ‖(e : E →L[ℂ] F).adjoint y‖ := le_opNorm _ _
        _ ≤ s * ‖(e : E →L[ℂ] F).adjoint y‖ :=
            mul_le_mul_of_nonneg_right hnorm_adj (norm_nonneg _)
    have hy_sq : ‖y‖ ^ 2 ≤ s ^ 2 * ‖(e : E →L[ℂ] F).adjoint y‖ ^ 2 := by
      calc ‖y‖ ^ 2 ≤ (s * ‖(e : E →L[ℂ] F).adjoint y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hy_le 2
        _ = s ^ 2 * ‖(e : E →L[ℂ] F).adjoint y‖ ^ 2 := mul_pow _ _ 2
    calc k * ‖y‖ ^ 2
        ≤ k * (s ^ 2 * ‖(e : E →L[ℂ] F).adjoint y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hy_sq hk.le
      _ = (k * s ^ 2) * ‖(e : E →L[ℂ] F).adjoint y‖ ^ 2 := by ring
      _ = ‖(e : E →L[ℂ] F).adjoint y‖ ^ 2 := by rw [hs_sq, one_mul]

private lemma directedSphereGap_comm_of_isCompl_orthogonal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M₁ M₂ : Submodule ℂ H} (hM₁ : IsClosed (M₁ : Set H)) (hM₂ : IsClosed (M₂ : Set H))
    (hcompl : IsCompl M₁ M₂ᗮ) :
    ‖hilbertProj M₂ᗮ ∘L hilbertProj M₁‖ = ‖hilbertProj M₁ᗮ ∘L hilbertProj M₂‖ := by
  have : CompleteSpace M₁ := hM₁.completeSpace_coe
  have : CompleteSpace M₂ := hM₂.completeSpace_coe
  let S : M₁ →L[ℂ] M₂ := M₂.orthogonalProjectionOnto.comp M₁.subtypeL
  have hS_ker : S.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, coe_coe] at hx
    have hval : M₂.starProjection (x : H) = 0 := by
      simpa only [S, comp_apply, Submodule.subtypeL_apply,
        Submodule.coe_orthogonalProjectionOnto_apply, ZeroMemClass.coe_zero] using
        congrArg Subtype.val hx
    have horth : (x : H) ∈ M₂ᗮ := M₂.starProjection_apply_eq_zero_iff.mp hval
    have hmem : (x : H) ∈ M₁ ⊓ M₂ᗮ := ⟨x.2, horth⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hS_range : S.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    have htop : (y : H) ∈ M₁ ⊔ M₂ᗮ := by
      rw [hcompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp htop
    refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
    change M₂.starProjection u = (y : H)
    have hw0 : M₂.starProjection w = 0 := M₂.starProjection_apply_eq_zero_iff.mpr hw
    have hy : M₂.starProjection (y : H) = (y : H) := M₂.starProjection_eq_self_iff.mpr y.2
    calc M₂.starProjection u
        = M₂.starProjection u + M₂.starProjection w := by rw [hw0, add_zero]
      _ = M₂.starProjection (u + w) := (map_add _ _ _).symm
      _ = (y : H) := by rw [huw, hy]
  let e : M₁ ≃L[ℂ] M₂ := ContinuousLinearEquiv.ofBijective S hS_ker hS_range
  have he_coe : (e : M₁ →L[ℂ] M₂) = S := ContinuousLinearEquiv.coe_ofBijective S hS_ker hS_range
  have he_adj : (e : M₁ →L[ℂ] M₂).adjoint = M₁.orthogonalProjectionOnto.comp M₂.subtypeL := by
    rw [he_coe]
    refine ((eq_adjoint_iff (M₁.orthogonalProjectionOnto.comp M₂.subtypeL) S).mpr
      fun y x ↦ ?_).symm
    simp only [S, comp_apply, Submodule.subtypeL_apply, Submodule.coe_inner,
      Submodule.coe_orthogonalProjectionOnto_apply]
    rw [M₁.inner_starProjection_left_eq_right, M₁.starProjection_eq_self_iff.mpr x.2,
      ← M₂.inner_starProjection_left_eq_right, M₂.starProjection_eq_self_iff.mpr y.2]
  have hbound_transfer :
      ∀ (U V : Submodule ℂ H) [CompleteSpace U] [CompleteSpace V] (f : U ≃L[ℂ] V),
        (∀ u : U, ‖(f u : H)‖ = ‖hilbertProj V (u : H)‖) →
        (∀ v : V, ‖((f : U →L[ℂ] V).adjoint v : H)‖ = ‖hilbertProj U (v : H)‖) →
        ‖hilbertProj Uᗮ ∘L hilbertProj V‖ ≤ ‖hilbertProj Vᗮ ∘L hilbertProj U‖ := by
    intro U V _ _ f hf hf_adj
    set α := ‖hilbertProj Vᗮ ∘L hilbertProj U‖
    have hα : 0 ≤ α := norm_nonneg _
    have hcos : ∀ u : U, (1 - α ^ 2) * ‖u‖ ^ 2 ≤ ‖f u‖ ^ 2 := fun u ↦ by
      have hu_fix : hilbertProj U (u : H) = (u : H) := hilbertProj_apply_of_mem u.2
      have hsin : ‖hilbertProj Vᗮ (u : H)‖ ≤ α * ‖(u : H)‖ := by
        calc ‖hilbertProj Vᗮ (u : H)‖
            = ‖(hilbertProj Vᗮ ∘L hilbertProj U) (u : H)‖ := by rw [comp_apply, hu_fix]
          _ ≤ α * ‖(u : H)‖ := le_opNorm _ _
      have hsin_sq : ‖hilbertProj Vᗮ (u : H)‖ ^ 2 ≤ α ^ 2 * ‖(u : H)‖ ^ 2 := by
        calc ‖hilbertProj Vᗮ (u : H)‖ ^ 2 ≤ (α * ‖(u : H)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hsin 2
          _ = α ^ 2 * ‖(u : H)‖ ^ 2 := mul_pow _ _ 2
      have hpyth := norm_sq_eq_add_norm_sq_hilbertProj V (u : H)
      change (1 - α ^ 2) * ‖(u : H)‖ ^ 2 ≤ ‖(f u : H)‖ ^ 2
      rw [hf u]
      linarith
    refine opNorm_le_bound _ hα fun z ↦ ?_
    set v : V :=
      ⟨hilbertProj V z, hilbertProj_eq_starProjection V ▸ V.starProjection_apply_mem z⟩
    have hv_cos := forall_norm_sq_adjoint_ge_of_equiv f hcos v
    change (1 - α ^ 2) * ‖(v : H)‖ ^ 2 ≤ ‖((f : U →L[ℂ] V).adjoint v : H)‖ ^ 2 at hv_cos
    rw [hf_adj v] at hv_cos
    have hpyth := norm_sq_eq_add_norm_sq_hilbertProj U (v : H)
    have hsin_sq : ‖hilbertProj Uᗮ (v : H)‖ ^ 2 ≤ (α * ‖(v : H)‖) ^ 2 := by
      have : ‖hilbertProj Uᗮ (v : H)‖ ^ 2 ≤ α ^ 2 * ‖(v : H)‖ ^ 2 := by linarith
      exact this.trans_eq (mul_pow _ _ 2).symm
    have hsin : ‖hilbertProj Uᗮ (v : H)‖ ≤ α * ‖(v : H)‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hα (norm_nonneg _)) two_ne_zero).mp hsin_sq
    calc ‖(hilbertProj Uᗮ ∘L hilbertProj V) z‖
        = ‖hilbertProj Uᗮ (v : H)‖ := rfl
      _ ≤ α * ‖hilbertProj V z‖ := hsin
      _ ≤ α * ‖z‖ := mul_le_mul_of_nonneg_left (norm_hilbertProj_apply_le V z) hα
  have he_norm : ∀ u : M₁, ‖(e u : H)‖ = ‖hilbertProj M₂ (u : H)‖ := fun u ↦ by
    change ‖((e : M₁ →L[ℂ] M₂) u : H)‖ = ‖hilbertProj M₂ (u : H)‖
    rw [he_coe, hilbertProj_eq_starProjection M₂]
    rfl
  have headj_norm : ∀ v : M₂, ‖((e : M₁ →L[ℂ] M₂).adjoint v : H)‖ = ‖hilbertProj M₁ (v : H)‖ :=
    fun v ↦ by
      rw [he_adj, hilbertProj_eq_starProjection M₁]
      rfl
  refine le_antisymm ?_ (hbound_transfer M₁ M₂ e he_norm headj_norm)
  let e' : M₂ ≃L[ℂ] M₁ := e.adjointEquiv
  have he'_coe : (e' : M₂ →L[ℂ] M₁) = (e : M₁ →L[ℂ] M₂).adjoint := by
    ext v
    exact congrArg Subtype.val (e.adjointEquiv_apply v)
  have he'_adj : (e' : M₂ →L[ℂ] M₁).adjoint = (e : M₁ →L[ℂ] M₂) := by
    rw [he'_coe, adjoint_adjoint]
  exact hbound_transfer M₂ M₁ e'
    (fun v ↦ by
      change ‖((e' : M₂ →L[ℂ] M₁) v : H)‖ = ‖hilbertProj M₁ (v : H)‖
      rw [he'_coe]
      exact headj_norm v)
    (fun u ↦ by
      rw [he'_adj]
      exact he_norm u)

private lemma norm_hilbertProj_comp_comm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U V : Submodule ℂ H) :
    ‖hilbertProj U ∘L hilbertProj V‖ = ‖hilbertProj V ∘L hilbertProj U‖ := by
  calc ‖hilbertProj U ∘L hilbertProj V‖
      = ‖(hilbertProj U ∘L hilbertProj V).adjoint‖ :=
        (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _).symm
    _ = ‖hilbertProj V ∘L hilbertProj U‖ := by
        rw [adjoint_comp, adjoint_hilbertProj U, adjoint_hilbertProj V]

private lemma golden_ratio_sq_bound (a b : ℝ) :
    (a + b) ^ 2 + a ^ 2 ≤ ((1 + Real.sqrt 5) / 2) ^ 2 * (a ^ 2 + b ^ 2) := by
  set s := Real.sqrt 5
  have hs_sq : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_ge : 2 ≤ s := by
    have h4 : (2 : ℝ) ^ 2 ≤ s ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg 5]
  have hpoly :
      ((1 + s) / 2) ^ 2 * (a ^ 2 + b ^ 2) - ((a + b) ^ 2 + a ^ 2) -
          (s - 1) / 2 * (a - (1 + s) / 2 * b) ^ 2 =
        (s ^ 2 - 5) * (a ^ 2 / 4 + a * b / 2 - (s - 1) / 8 * b ^ 2) := by
    ring
  rw [hs_sq, sub_self, zero_mul] at hpoly
  have hnonneg : 0 ≤ (s - 1) / 2 * (a - (1 + s) / 2 * b) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Wedin's golden-ratio perturbation bound for the Moore–Penrose inverse under a stable
perturbation: if `A` has closed range, `‖moorePenroseOp A‖ * ‖δA‖ < 1`, and `A + δA` is a stable
perturbation of `A`, then
`‖(A + δA)⁺ - A⁺‖ ≤ ((1 + √5) / 2) ‖(A + δA)⁺‖ ‖A⁺‖ ‖δA‖`. -/
theorem IsStablePerturbation.norm_moorePenroseOp_sub_le {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1)
    (hstab : IsStablePerturbation A δA) :
    ‖moorePenroseOp (A + δA) - moorePenroseOp A‖ ≤
      (1 + Real.sqrt 5) / 2 * ‖moorePenroseOp (A + δA)‖ * ‖moorePenroseOp A‖ * ‖δA‖ := by
  set B := A + δA
  have hB : IsClosed (B.range : Set Y) := hstab.isClosed_range hA hδ
  set C := Ring.inverse (1 + moorePenroseOp A ∘L δA) ∘L moorePenroseOp A
  have hrefl : IsReflexiveInverse B C := by
    have h := ((isStablePerturbation_iff_isReflexiveInverse hA hδ).mp hstab).2.2.2.2
    rwa [moorePenroseOp_comp_ringInverse_eq hδ] at h
  have hBCB : B ∘L C ∘L B = B := (isReflexiveInverse_iff.mp hrefl).1
  have hCBC : C ∘L B ∘L C = C := (isReflexiveInverse_iff.mp hrefl).2
  -- Step 1: `IsCompl A.kerᗮ (B.kerᗮ)ᗮ` via the idempotent `C ∘L B`, bounding `‖P_{N(B)} A⁺‖`.
  have hP₁_idem : IsIdempotentElem (C ∘L B : X →L[ℂ] X) := by
    change (C ∘L B) ∘L (C ∘L B) = C ∘L B
    rw [comp_assoc C B (C ∘L B), hBCB]
  have hP₁_range : (C ∘L B).range = A.kerᗮ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [coe_coe, comp_apply, ← range_ringInverse_one_add_moorePenroseOp_comp hA hδ]
      exact LinearMap.mem_range_self _ _
    · rw [← range_moorePenroseOp hA]
      rintro _ ⟨y, rfl⟩
      refine ⟨moorePenroseOp A y, ?_⟩
      rw [coe_coe, coe_coe]
      exact DFunLike.congr_fun
        (ringInverse_comp_moorePenroseOp_comp_add_comp_moorePenroseOp hA hδ) y
  have hP₁_ker : (C ∘L B).ker = B.ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, coe_coe, coe_coe, comp_apply]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
    have hbx := DFunLike.congr_fun hBCB x
    simp only [comp_apply] at hbx
    rw [← hbx, hx, map_zero]
  have hBker_closed : IsClosed (B.ker : Set X) := isClosed_ker B
  have hBker_orth : B.kerᗮᗮ = B.ker := by
    have : CompleteSpace B.ker := hBker_closed.completeSpace_coe
    exact B.ker.orthogonal_orthogonal
  have hAker_closed : IsClosed (A.ker : Set X) := isClosed_ker A
  have hAker_orth : A.kerᗮᗮ = A.ker := by
    have : CompleteSpace A.ker := hAker_closed.completeSpace_coe
    exact A.ker.orthogonal_orthogonal
  have hcompl_ker : IsCompl A.kerᗮ B.kerᗮᗮ := by
    rw [hBker_orth, ← hP₁_range, ← hP₁_ker]
    exact (ContinuousLinearMap.IsIdempotentElem.isTopCompl hP₁_idem).isCompl
  have hgap_ker : ‖hilbertProj B.ker ∘L hilbertProj A.kerᗮ‖ ≤
      ‖moorePenroseOp B‖ * ‖δA‖ := by
    have hcomm := directedSphereGap_comm_of_isCompl_orthogonal
      A.ker.isClosed_orthogonal B.ker.isClosed_orthogonal hcompl_ker
    rw [hBker_orth, hAker_orth, norm_hilbertProj_comp_comm A.ker B.kerᗮ] at hcomm
    rw [hcomm]
    have hrewrite : hilbertProj B.kerᗮ ∘L hilbertProj A.ker =
        moorePenroseOp B ∘L δA ∘L hilbertProj A.ker := by
      rw [← moorePenroseOp_comp_eq_hilbertProj_ker_orthogonal hB, comp_assoc]
      congr 1
      rw [show B = A + δA from rfl, add_comp, comp_hilbertProj_ker_eq_zero, zero_add]
    rw [hrewrite]
    calc ‖moorePenroseOp B ∘L δA ∘L hilbertProj A.ker‖
        ≤ ‖moorePenroseOp B‖ * ‖δA ∘L hilbertProj A.ker‖ := opNorm_comp_le _ _
      _ ≤ ‖moorePenroseOp B‖ * (‖δA‖ * ‖hilbertProj A.ker‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖moorePenroseOp B‖ * (‖δA‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_hilbertProj_le_one A.ker) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖moorePenroseOp B‖ * ‖δA‖ := by rw [mul_one]
  set M := ‖moorePenroseOp B‖ * ‖moorePenroseOp A‖ * ‖δA‖
  have hM_nonneg : 0 ≤ M := by positivity
  have hker_bound : ‖hilbertProj B.ker ∘L moorePenroseOp A‖ ≤ M := by
    rw [← hilbertProj_ker_orthogonal_comp_moorePenroseOp hA, ← comp_assoc]
    calc ‖(hilbertProj B.ker ∘L hilbertProj A.kerᗮ) ∘L moorePenroseOp A‖
        ≤ ‖hilbertProj B.ker ∘L hilbertProj A.kerᗮ‖ * ‖moorePenroseOp A‖ := opNorm_comp_le _ _
      _ ≤ (‖moorePenroseOp B‖ * ‖δA‖) * ‖moorePenroseOp A‖ :=
          mul_le_mul_of_nonneg_right hgap_ker (norm_nonneg _)
      _ = M := by ring
  -- Step 2: `IsCompl B.range A.rangeᗮ` via the idempotent `B ∘L C`, bounding `‖B⁺ P_{R(A)ᗮ}‖`.
  have hP₂_idem : IsIdempotentElem (B ∘L C : Y →L[ℂ] Y) := by
    change (B ∘L C) ∘L (B ∘L C) = B ∘L C
    rw [comp_assoc, hCBC]
  have hP₂_range : (B ∘L C).range = B.range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rw [coe_coe, comp_apply]
      exact LinearMap.mem_range_self (B : X →ₗ[ℂ] Y) (C y)
    · rintro _ ⟨x, rfl⟩
      refine ⟨B x, ?_⟩
      rw [coe_coe, coe_coe]
      exact DFunLike.congr_fun hBCB x
  have hP₂_ker : (B ∘L C).ker = A.rangeᗮ := by
    rw [← ker_ringInverse_one_add_moorePenroseOp_comp hA hδ]
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_ker, coe_coe, coe_coe, comp_apply]
    refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [hy, map_zero]⟩
    have hcy := DFunLike.congr_fun hCBC y
    simp only [comp_apply] at hcy
    rw [← hcy, hy, map_zero]
  have hcompl_range : IsCompl B.range A.rangeᗮ := by
    rw [← hP₂_range, ← hP₂_ker]
    exact (ContinuousLinearMap.IsIdempotentElem.isTopCompl hP₂_idem).isCompl
  have hgap_range : ‖hilbertProj B.range ∘L hilbertProj A.rangeᗮ‖ ≤
      ‖δA‖ * ‖moorePenroseOp A‖ := by
    have hcomm := directedSphereGap_comm_of_isCompl_orthogonal hB hA hcompl_range
    rw [norm_hilbertProj_comp_comm A.rangeᗮ B.range] at hcomm
    rw [hcomm]
    have hrewrite : hilbertProj B.rangeᗮ ∘L hilbertProj A.range =
        -(hilbertProj B.rangeᗮ ∘L δA ∘L moorePenroseOp A) := by
      have hBA : hilbertProj B.rangeᗮ ∘L A = -(hilbertProj B.rangeᗮ ∘L δA) := by
        rw [show A = B - δA by simp [B], comp_sub, hilbertProj_range_orthogonal_comp_eq_zero,
          zero_sub]
      rw [← comp_moorePenroseOp_eq_hilbertProj_range hA, ← comp_assoc, hBA, neg_comp, comp_assoc]
    rw [hrewrite, norm_neg]
    calc ‖hilbertProj B.rangeᗮ ∘L δA ∘L moorePenroseOp A‖
        ≤ ‖hilbertProj B.rangeᗮ‖ * ‖δA ∘L moorePenroseOp A‖ := opNorm_comp_le _ _
      _ ≤ 1 * (‖δA‖ * ‖moorePenroseOp A‖) :=
          mul_le_mul (norm_hilbertProj_le_one B.rangeᗮ) (opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
      _ = ‖δA‖ * ‖moorePenroseOp A‖ := one_mul _
  have hrange_bound : ‖moorePenroseOp B ∘L hilbertProj A.rangeᗮ‖ ≤ M := by
    rw [← moorePenroseOp_comp_hilbertProj_range hB, comp_assoc]
    calc ‖moorePenroseOp B ∘L (hilbertProj B.range ∘L hilbertProj A.rangeᗮ)‖
        ≤ ‖moorePenroseOp B‖ * ‖hilbertProj B.range ∘L hilbertProj A.rangeᗮ‖ := opNorm_comp_le _ _
      _ ≤ ‖moorePenroseOp B‖ * (‖δA‖ * ‖moorePenroseOp A‖) :=
          mul_le_mul_of_nonneg_left hgap_range (norm_nonneg _)
      _ = M := by ring
  -- Step 3: Orthogonal split of `(B⁺ - A⁺) y` along `B.kerᗮ ⊕ B.ker` and golden-ratio bound.
  set φ := (1 + Real.sqrt 5) / 2
  have hφ_nonneg : 0 ≤ φ := by positivity
  have hφM_nonneg : 0 ≤ φ * M := mul_nonneg hφ_nonneg hM_nonneg
  have hbound : ‖moorePenroseOp B - moorePenroseOp A‖ ≤ φ * M := by
    refine opNorm_le_bound _ hφM_nonneg fun y ↦ ?_
    set y₁ := hilbertProj A.range y
    set y₂ := hilbertProj A.rangeᗮ y
    have hy_sum : y₁ + y₂ = y := by
      simp only [y₁, y₂, hilbertProj_orthogonal A.range, sub_apply, one_apply_eq_self,
        add_sub_cancel]
    have hy_pyth : ‖y‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 :=
      norm_sq_eq_add_norm_sq_hilbertProj A.range y
    set u : X := moorePenroseOp B y₂ - (moorePenroseOp B ∘L δA ∘L moorePenroseOp A) y₁
    set v : X := -((hilbertProj B.ker ∘L moorePenroseOp A) y₁)
    have hsplit : (moorePenroseOp B - moorePenroseOp A) y = u + v := by
      have hAy₁ : moorePenroseOp A y = moorePenroseOp A y₁ := by
        simpa only [comp_apply, y₁] using
          (DFunLike.congr_fun (moorePenroseOp_comp_hilbertProj_range hA) y).symm
      have hAAy₁ : A (moorePenroseOp A y₁) = y₁ := by
        have hcomp := DFunLike.congr_fun (comp_moorePenroseOp_eq_hilbertProj_range hA) y₁
        simpa only [comp_apply, y₁, hilbertProj_apply_hilbertProj] using hcomp
      have hBy₁ : hilbertProj B.kerᗮ (moorePenroseOp A y₁) =
          moorePenroseOp B y₁ + (moorePenroseOp B ∘L δA ∘L moorePenroseOp A) y₁ := by
        have hcomp := DFunLike.congr_fun (moorePenroseOp_comp_eq_hilbertProj_ker_orthogonal hB)
          (moorePenroseOp A y₁)
        rw [comp_apply, show B (moorePenroseOp A y₁) =
            A (moorePenroseOp A y₁) + δA (moorePenroseOp A y₁) from rfl,
          hAAy₁, map_add] at hcomp
        exact hcomp.symm
      have hproj_sum : moorePenroseOp A y₁ =
          hilbertProj B.kerᗮ (moorePenroseOp A y₁) + hilbertProj B.ker (moorePenroseOp A y₁) := by
        rw [hilbertProj_orthogonal B.ker, sub_apply, one_apply_eq_self, sub_add_cancel]
      rw [sub_apply, hAy₁, ← hy_sum, map_add, hproj_sum, hBy₁]
      simp only [u, v, comp_apply]
      abel
    have hu_mem : u ∈ B.kerᗮ := by
      rw [← range_moorePenroseOp hB]
      exact Submodule.sub_mem _ (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
    have hv_mem : v ∈ B.ker :=
      Submodule.neg_mem _ (hilbertProj_apply_mem_of_isClosed hBker_closed _)
    have horth : ⟪u, v⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal B.ker u).mp hu_mem v hv_mem)
    have hnorm_By₂ : ‖moorePenroseOp B y₂‖ ≤ M * ‖y₂‖ := by
      have hy₂_idem : hilbertProj A.rangeᗮ y₂ = y₂ := hilbertProj_apply_hilbertProj _ _
      calc ‖moorePenroseOp B y₂‖
          = ‖(moorePenroseOp B ∘L hilbertProj A.rangeᗮ) y₂‖ := by rw [comp_apply, hy₂_idem]
        _ ≤ ‖moorePenroseOp B ∘L hilbertProj A.rangeᗮ‖ * ‖y₂‖ := le_opNorm _ _
        _ ≤ M * ‖y₂‖ := mul_le_mul_of_nonneg_right hrange_bound (norm_nonneg _)
    have hnorm_mid : ‖(moorePenroseOp B ∘L δA ∘L moorePenroseOp A) y₁‖ ≤ M * ‖y₁‖ := by
      have hop : ‖moorePenroseOp B ∘L δA ∘L moorePenroseOp A‖ ≤ M := by
        calc ‖moorePenroseOp B ∘L δA ∘L moorePenroseOp A‖
            ≤ ‖moorePenroseOp B‖ * ‖δA ∘L moorePenroseOp A‖ := opNorm_comp_le _ _
          _ ≤ ‖moorePenroseOp B‖ * (‖δA‖ * ‖moorePenroseOp A‖) :=
              mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
          _ = M := by ring
      exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
    have hu_le : ‖u‖ ≤ M * (‖y₁‖ + ‖y₂‖) := by
      calc ‖u‖ ≤ ‖moorePenroseOp B y₂‖ + ‖(moorePenroseOp B ∘L δA ∘L moorePenroseOp A) y₁‖ :=
            norm_sub_le _ _
        _ ≤ M * ‖y₂‖ + M * ‖y₁‖ := add_le_add hnorm_By₂ hnorm_mid
        _ = M * (‖y₁‖ + ‖y₂‖) := by ring
    have hv_le : ‖v‖ ≤ M * ‖y₁‖ := by
      rw [norm_neg]
      exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hker_bound (norm_nonneg _))
    have hsq : ‖(moorePenroseOp B - moorePenroseOp A) y‖ ^ 2 ≤ ((φ * M) * ‖y‖) ^ 2 := by
      have hpyth_uv : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v horth
      calc ‖(moorePenroseOp B - moorePenroseOp A) y‖ ^ 2
          = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by rw [hsplit, hpyth_uv]
        _ ≤ (M * (‖y₁‖ + ‖y₂‖)) ^ 2 + (M * ‖y₁‖) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu_le 2)
              (pow_le_pow_left₀ (norm_nonneg _) hv_le 2)
        _ = M ^ 2 * ((‖y₁‖ + ‖y₂‖) ^ 2 + ‖y₁‖ ^ 2) := by ring
        _ ≤ M ^ 2 * (φ ^ 2 * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (golden_ratio_sq_bound ‖y₁‖ ‖y₂‖) (sq_nonneg M)
        _ = ((φ * M) * ‖y‖) ^ 2 := by rw [← hy_pyth]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hφM_nonneg (norm_nonneg y))
      two_ne_zero).mp hsq
  exact hbound.trans_eq (by simp only [φ, M]; ring)

/-- Bundled stability and perturbation bounds for the Moore–Penrose inverse: if `A` has closed
range, `‖moorePenroseOp A‖ * ‖δA‖ < 1`, and `A + δA` is a stable perturbation of `A`, then
`A + δA` has closed range, `‖(A + δA)⁺‖ ≤ ‖A⁺‖ / (1 - ‖A⁺‖ ‖δA‖)`, and
`‖(A + δA)⁺ - A⁺‖ ≤ ((1 + √5) / 2) ‖(A + δA)⁺‖ ‖A⁺‖ ‖δA‖`. -/
theorem IsStablePerturbation.isClosed_range_and_bounds {A δA : X →L[ℂ] Y}
    (hA : IsClosed (A.range : Set Y)) (hδ : ‖moorePenroseOp A‖ * ‖δA‖ < 1)
    (hstab : IsStablePerturbation A δA) :
    IsClosed ((A + δA).range : Set Y) ∧
      ‖moorePenroseOp (A + δA)‖ ≤
        ‖moorePenroseOp A‖ / (1 - ‖moorePenroseOp A‖ * ‖δA‖) ∧
      ‖moorePenroseOp (A + δA) - moorePenroseOp A‖ ≤
        (1 + Real.sqrt 5) / 2 * ‖moorePenroseOp (A + δA)‖ * ‖moorePenroseOp A‖ * ‖δA‖ :=
  ⟨hstab.isClosed_range hA hδ,
    hstab.norm_moorePenroseOp_le hA hδ,
    hstab.norm_moorePenroseOp_sub_le hA hδ⟩

/-! ### Moore–Penrose representation of the outer generalized inverse $A_{T,S}^{(2)}$ -/

/-- For closed subspaces `T ⊆ X` and `S ⊆ Y`, whenever the outer generalized inverse
`outerInverseWith A T S` exists, it satisfies all four operator Penrose equations for the
compressed operator `hilbertProj Sᗮ ∘L A ∘L hilbertProj T`. -/
theorem isMoorePenroseInverseOp_outerInverseWith {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) :
    IsMoorePenroseInverseOp (hilbertProj Sᗮ ∘L A ∘L hilbertProj T) (outerInverseWith A T S) := by
  set G := outerInverseWith A T S
  set B := hilbertProj Sᗮ ∘L A ∘L hilbertProj T
  have hTG : hilbertProj T ∘L G = G := by
    ext y
    have hGy : G y ∈ T := by
      rw [← hEx.range_outerInverseWith]
      exact LinearMap.mem_range_self _ y
    exact hilbertProj_apply_of_mem hGy
  have hGS : G ∘L hilbertProj Sᗮ = G := by
    ext y
    have hSy : G (hilbertProj S y) = 0 := by
      have hmem : hilbertProj S y ∈ G.ker := by
        rw [hEx.ker_outerInverseWith]
        exact hilbertProj_apply_mem_of_isClosed hS y
      exact LinearMap.mem_ker.mp hmem
    rw [comp_apply, hilbertProj_orthogonal S, sub_apply, one_apply_eq_self, map_sub, hSy, sub_zero]
  have hBG : B ∘L G = hilbertProj Sᗮ := by
    ext y
    have hPT : hilbertProj T (G y) = G y := DFunLike.congr_fun hTG y
    have hmemS : y - A (G y) ∈ S := by
      rw [← hEx.ker_outerInverseWith, LinearMap.mem_ker, coe_coe, map_sub]
      have hy := DFunLike.congr_fun hEx.outerInverseWith_comp_self y
      simp only [comp_apply] at hy
      exact sub_eq_zero.mpr hy.symm
    have horth : hilbertProj Sᗮ (y - A (G y)) = 0 :=
      hilbertProj_apply_of_mem_orthogonal (S.le_orthogonal_orthogonal hmemS)
    rw [map_sub, sub_eq_zero] at horth
    simp only [B, comp_apply, hPT, horth]
  have hGB : G ∘L B = hilbertProj T := by
    ext x
    have hxT : hilbertProj T x ∈ T := hilbertProj_apply_mem_of_isClosed hT x
    have hPS : G (hilbertProj Sᗮ (A (hilbertProj T x))) = G (A (hilbertProj T x)) :=
      DFunLike.congr_fun hGS (A (hilbertProj T x))
    simp only [B, comp_apply, hPS]
    exact hEx.outerInverseWith_comp_apply_of_mem hxT
  rw [isMoorePenroseInverseOp_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc B ∘L G ∘L B
        = (B ∘L G) ∘L B := (comp_assoc B G B).symm
      _ = (hilbertProj Sᗮ ∘L hilbertProj Sᗮ) ∘L A ∘L hilbertProj T := by
          rw [hBG]
          simp only [B, comp_assoc]
      _ = B := by rw [hilbertProj_comp_self Sᗮ]
  · rw [← comp_assoc, hGB, hTG]
  · rw [hBG, adjoint_hilbertProj]
  · rw [hGB, adjoint_hilbertProj]

/-- For closed subspaces `T ⊆ X` and `S ⊆ Y`, existence of `outerInverseWith A T S` implies that
`hilbertProj Sᗮ ∘L A ∘L hilbertProj T` has closed range in `Y`. -/
theorem isClosed_range_hilbertProj_orthogonal_comp_comp {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) :
    IsClosed ((hilbertProj Sᗮ ∘L A ∘L hilbertProj T).range : Set Y) :=
  (isMoorePenroseInverseOp_outerInverseWith hT hS hEx).isClosed_range

/-- For closed subspaces `T ⊆ X` and `S ⊆ Y`, whenever `outerInverseWith A T S` exists, the range
of `hilbertProj Sᗮ ∘L A ∘L hilbertProj T` equals `Sᗮ`. -/
theorem range_hilbertProj_orthogonal_comp_comp_eq {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) :
    (hilbertProj Sᗮ ∘L A ∘L hilbertProj T).range = Sᗮ := by
  set B := hilbertProj Sᗮ ∘L A ∘L hilbertProj T
  have hmp := isMoorePenroseInverseOp_outerInverseWith hT hS hEx
  have hB : IsClosed (B.range : Set Y) := hmp.isClosed_range
  have : CompleteSpace B.range := hB.completeSpace_coe
  have hker : B.rangeᗮ = S := by
    rw [← ker_moorePenroseOp hB, hmp.moorePenroseOp_eq, hEx.ker_outerInverseWith]
  rw [← B.range.orthogonal_orthogonal, hker]

/-- For closed subspaces `T ⊆ X` and `S ⊆ Y`, whenever `outerInverseWith A T S` exists, the kernel
of `hilbertProj Sᗮ ∘L A ∘L hilbertProj T` equals `Tᗮ`. -/
theorem ker_hilbertProj_orthogonal_comp_comp_eq {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) :
    (hilbertProj Sᗮ ∘L A ∘L hilbertProj T).ker = Tᗮ := by
  set B := hilbertProj Sᗮ ∘L A ∘L hilbertProj T
  have hmp := isMoorePenroseInverseOp_outerInverseWith hT hS hEx
  have hB : IsClosed (B.range : Set Y) := hmp.isClosed_range
  have : CompleteSpace B.ker := (isClosed_ker B).completeSpace_coe
  have hrange : B.kerᗮ = T := by
    rw [← range_moorePenroseOp hB, hmp.moorePenroseOp_eq, hEx.range_outerInverseWith]
  rw [← B.ker.orthogonal_orthogonal, hrange]

/-- Moore–Penrose representation of the outer generalized inverse $A_{T,S}^{(2)}$: for closed
subspaces `T ⊆ X` and `S ⊆ Y`, if `HasOuterInverseWith A T S` holds, then
`hilbertProj Sᗮ ∘L A ∘L hilbertProj T` has closed range and
`outerInverseWith A T S = moorePenroseOp (hilbertProj Sᗮ ∘L A ∘L hilbertProj T)`, with range `T`
and kernel `S`. -/
theorem outerInverseWith_eq_moorePenroseOp {A : X →L[ℂ] Y} {T : Submodule ℂ X}
    {S : Submodule ℂ Y} (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) :
    IsClosed ((hilbertProj Sᗮ ∘L A ∘L hilbertProj T).range : Set Y) ∧
      outerInverseWith A T S =
        moorePenroseOp (hilbertProj Sᗮ ∘L A ∘L hilbertProj T) ∧
      (outerInverseWith A T S).range = T ∧
      (outerInverseWith A T S).ker = S :=
  ⟨isClosed_range_hilbertProj_orthogonal_comp_comp hT hS hEx,
    (isMoorePenroseInverseOp_outerInverseWith hT hS hEx).moorePenroseOp_eq.symm,
    hEx.range_outerInverseWith,
    hEx.ker_outerInverseWith⟩

end HilbertPair

section GapComplement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma range_one_sub_eq_ker_of_isIdempotentElem {P : H →L[ℂ] H}
    (hP : IsIdempotentElem P) : (1 - P).range = P.ker := by
  have hP_comp : P ∘L P = P := hP
  ext x
  simp only [LinearMap.mem_range, coe_coe, LinearMap.mem_ker, sub_apply, one_apply_eq_self]
  refine ⟨?_, fun hx ↦ ⟨x, by rw [hx, sub_zero]⟩⟩
  rintro ⟨z, rfl⟩
  have hPz : P (P z) = P z := DFunLike.congr_fun hP_comp z
  rw [map_sub, hPz, sub_self]

/-- If `P : H →L[ℂ] H` is a bounded idempotent with range `M` and `M'` is a closed subspace of `H`
satisfying `sphereGap M M' < 1 / (1 + ‖P‖)`, then `H = R(1 - P) ⊕ M'` algebraically and
topologically; in particular `IsCompl (1 - P).range M'` and `M'` is closed-complemented in `H`. -/
theorem isCompl_range_one_sub_of_sphereGap_lt {M M' : Submodule ℂ H} {P : H →L[ℂ] H}
    (hP : IsIdempotentElem P) (hPM : P.range = M) (hM' : IsClosed (M' : Set H))
    (hgap : sphereGap M M' < 1 / (1 + ‖P‖)) :
    IsCompl (1 - P).range M' ∧ M'.ClosedComplemented := by
  have hP_comp : P ∘L P = P := hP
  have h1P_range : (1 - P).range = P.ker := range_one_sub_eq_ker_of_isIdempotentElem hP
  have hP_range_ker : M = (1 - P).ker := by
    rw [← hPM]
    ext x
    simp only [LinearMap.mem_range, coe_coe, LinearMap.mem_ker, sub_apply, one_apply_eq_self]
    refine ⟨?_, fun hx ↦ ⟨x, (sub_eq_zero.mp hx).symm⟩⟩
    rintro ⟨z, rfl⟩
    have hPz : P (P z) = P z := DFunLike.congr_fun hP_comp z
    rw [hPz, sub_self]
  have hM_closed : IsClosed (M : Set H) := by
    rw [hP_range_ker]
    exact isClosed_ker (1 - P)
  have hMP : hilbertProj M ∘L P = P := by
    ext x
    have hPx : P x ∈ M := by
      rw [← hPM]
      exact LinearMap.mem_range_self _ x
    exact hilbertProj_apply_of_mem hPx
  have hPM_proj : P ∘L hilbertProj M = hilbertProj M := by
    ext x
    have hxM : hilbertProj M x ∈ P.range := by
      rw [hPM]
      exact hilbertProj_apply_mem_of_isClosed hM_closed x
    obtain ⟨z, hz⟩ := hxM
    rw [coe_coe] at hz
    have hPz : P (P z) = P z := DFunLike.congr_fun hP_comp z
    rw [comp_apply, ← hz, hPz]
  have hdenom_pos : 0 < 1 + ‖P‖ := by positivity
  have hmul_lt : (1 + ‖P‖) * sphereGap M M' < 1 := (lt_div_iff₀' hdenom_pos).mp hgap
  have hdisj : (1 - P).range ⊓ M' = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hx_ker, hx_M'⟩
    rw [h1P_range, LinearMap.mem_ker, coe_coe] at hx_ker
    have hx_proj : hilbertProj M' x = x := hilbertProj_apply_of_mem hx_M'
    have hMx_eq : hilbertProj M x = P ((hilbertProj M - hilbertProj M') x) := by
      calc hilbertProj M x
          = P (hilbertProj M x) := (DFunLike.congr_fun hPM_proj x).symm
        _ = P (hilbertProj M x - x) := by rw [map_sub, hx_ker, sub_zero]
        _ = P ((hilbertProj M - hilbertProj M') x) := by
            rw [sub_apply, hx_proj]
    have hdiff_le : ‖(hilbertProj M - hilbertProj M') x‖ ≤ sphereGap M M' * ‖x‖ := by
      rw [sphereGap_eq_norm_hilbertProj_sub]
      exact le_opNorm _ x
    have hMx_le : ‖hilbertProj M x‖ ≤ ‖P‖ * (sphereGap M M' * ‖x‖) := by
      rw [hMx_eq]
      exact (le_opNorm P _).trans
        (mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg P))
    have hsub_le : ‖x - hilbertProj M x‖ ≤ sphereGap M M' * ‖x‖ := by
      have heq : x - hilbertProj M x = -((hilbertProj M - hilbertProj M') x) := by
        rw [sub_apply, hx_proj, neg_sub]
      rw [heq, norm_neg]
      exact hdiff_le
    have hx_le : ‖x‖ ≤ ((1 + ‖P‖) * sphereGap M M') * ‖x‖ := by
      calc ‖x‖ = ‖(x - hilbertProj M x) + hilbertProj M x‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - hilbertProj M x‖ + ‖hilbertProj M x‖ := norm_add_le _ _
        _ ≤ sphereGap M M' * ‖x‖ + ‖P‖ * (sphereGap M M' * ‖x‖) := add_le_add hsub_le hMx_le
        _ = ((1 + ‖P‖) * sphereGap M M') * ‖x‖ := by ring
    by_contra hx0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hstrict : ((1 + ‖P‖) * sphereGap M M') * ‖x‖ < 1 * ‖x‖ :=
      mul_lt_mul_of_pos_right hmul_lt hx_pos
    linarith
  have hsup : (1 - P).range ⊔ M' = ⊤ := by
    set U : H →L[ℂ] H := (hilbertProj M' - hilbertProj M) ∘L P
    have hU_lt : ‖U‖ < 1 := by
      have hdiff_norm : ‖hilbertProj M' - hilbertProj M‖ = sphereGap M M' := by
        rw [← sphereGap_eq_norm_hilbertProj_sub, sphereGap_comm]
      calc ‖U‖ ≤ ‖hilbertProj M' - hilbertProj M‖ * ‖P‖ := opNorm_comp_le _ _
        _ = sphereGap M M' * ‖P‖ := by rw [hdiff_norm]
        _ ≤ (1 / (1 + ‖P‖)) * ‖P‖ := mul_le_mul_of_nonneg_right hgap.le (norm_nonneg P)
        _ = ‖P‖ / (1 + ‖P‖) := one_div_mul_eq_div _ _
        _ < 1 := (div_lt_one hdenom_pos).mpr (by linarith)
    rw [Submodule.eq_top_iff']
    intro y
    set x := Ring.inverse (1 + U) y
    have hVx : (1 + U) x = y :=
      DFunLike.congr_fun (comp_ringInverse_one_add hU_lt) y
    have hdecomp : (1 + U) x = (1 - P) x + hilbertProj M' (P x) := by
      have hMPx : hilbertProj M (P x) = P x := DFunLike.congr_fun hMP x
      simp only [U, add_apply, one_apply_eq_self, comp_apply, sub_apply, hMPx]
      abel
    rw [← hVx, hdecomp]
    exact Submodule.mem_sup.mpr ⟨(1 - P) x, LinearMap.mem_range_self _ x,
      hilbertProj M' (P x), hilbertProj_apply_mem_of_isClosed hM' (P x), rfl⟩
  have hcompl : IsCompl (1 - P).range M' := IsCompl.of_eq hdisj hsup
  refine ⟨hcompl, ?_⟩
  have hN_closed : IsClosed (((1 - P).range : Submodule ℂ H) : Set H) := by
    rw [h1P_range]
    exact isClosed_ker P
  have : CompleteSpace M' := hM'.completeSpace_coe
  have : CompleteSpace (1 - P).range := hN_closed.completeSpace_coe
  let f : M' →L[ℂ] H := M'.subtypeL
  have hf_compl : IsCompl f.range (1 - P).range := by
    change IsCompl M'.subtype.range (1 - P).range
    rw [M'.range_subtype]
    exact hcompl.symm
  have hf_ker : f.ker = ⊥ := M'.ker_subtype
  let e : (M' × (1 - P).range) ≃L[ℂ] H := f.coprodSubtypeLEquivOfIsCompl hf_compl hf_ker
  refine ⟨(ContinuousLinearMap.fst ℂ M' (1 - P).range).comp e.symm.toContinuousLinearMap,
    fun m ↦ ?_⟩
  have hm : e (m, 0) = (m : H) := by
    change (m : H) + ((0 : (1 - P).range) : H) = (m : H)
    simp
  change (e.symm (m : H)).1 = m
  rw [← hm, e.symm_apply_apply]

/-- Under the hypotheses of `isCompl_range_one_sub_of_sphereGap_lt`, there exists a bounded
idempotent `Q : H →L[ℂ] H` onto `M'` along `(1 - P).range`
(satisfying `(1 - Q).range = (1 - P).range`). -/
theorem exists_idempotent_of_sphereGap_lt {M M' : Submodule ℂ H} {P : H →L[ℂ] H}
    (hP : IsIdempotentElem P) (hPM : P.range = M) (hM' : IsClosed (M' : Set H))
    (hgap : sphereGap M M' < 1 / (1 + ‖P‖)) :
    ∃ Q : H →L[ℂ] H,
      IsIdempotentElem Q ∧ Q.range = M' ∧ (1 - Q).range = (1 - P).range := by
  have hcompl := (isCompl_range_one_sub_of_sphereGap_lt hP hPM hM' hgap).1
  have h1P_closed : IsClosed (((1 - P).range : Submodule ℂ H) : Set H) := by
    rw [range_one_sub_eq_ker_of_isIdempotentElem hP]
    exact isClosed_ker P
  have : CompleteSpace M' := hM'.completeSpace_coe
  have : CompleteSpace (1 - P).range := h1P_closed.completeSpace_coe
  let f : M' →L[ℂ] H := M'.subtypeL
  have hf_compl : IsCompl f.range (1 - P).range := by
    change IsCompl M'.subtype.range (1 - P).range
    rw [M'.range_subtype]
    exact hcompl.symm
  let e : (M' × (1 - P).range) ≃L[ℂ] H :=
    f.coprodSubtypeLEquivOfIsCompl hf_compl M'.ker_subtype
  let Q : H →L[ℂ] H :=
    M'.subtypeL ∘L (ContinuousLinearMap.fst ℂ M' (1 - P).range) ∘L e.symm.toContinuousLinearMap
  have he_apply (m : M') (n : (1 - P).range) : e (m, n) = (m : H) + (n : H) := rfl
  have hQ_pair (m : M') (n : (1 - P).range) : Q ((m : H) + (n : H)) = (m : H) := by
    change (((e.symm (e (m, n))).1 : M') : H) = (m : H)
    rw [e.symm_apply_apply]
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext y
    obtain ⟨⟨m, n⟩, rfl⟩ := e.surjective y
    change Q (Q (e (m, n))) = Q (e (m, n))
    rw [he_apply, hQ_pair, show (m : H) = (m : H) + ((0 : (1 - P).range) : H) by simp, hQ_pair]
    simp
  · refine le_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨y, rfl⟩
      exact ((e.symm y).1).2
    · refine ⟨x, ?_⟩
      rw [coe_coe]
      simpa only [ZeroMemClass.coe_zero, add_zero] using hQ_pair ⟨x, hx⟩ 0
  · refine le_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨y, rfl⟩
      obtain ⟨⟨m, n⟩, rfl⟩ := e.surjective y
      rw [coe_coe, sub_apply, one_apply_eq_self, he_apply, hQ_pair, add_sub_cancel_left]
      exact n.2
    · refine ⟨x, ?_⟩
      rw [coe_coe, sub_apply, one_apply_eq_self]
      have hQx : Q x = 0 := by
        simpa only [ZeroMemClass.coe_zero, zero_add] using hQ_pair 0 ⟨x, hx⟩
      rw [hQx, sub_zero]

end GapComplement

end Papers.arxiv_1209_1767
