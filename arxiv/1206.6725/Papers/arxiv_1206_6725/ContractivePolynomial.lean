module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Raghupathi, "A Note on the Norm and
   Spectrum of a Foguel Operator", arXiv:1206.6725, https://arxiv.org/abs/1206.6725. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OperatorDilation.AndoDilation
public import PaperLib.Analysis.OperatorDilation.CharacteristicFunction
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_1206_6725.Basic

import Mathlib.Algebra.Polynomial.Derivative

/-!
# Contraction-Symbol Foguel Operators, Polynomial Norm Bounds, and Errata Witnesses

Formalization of the second half of Section 2 of Mrinal Raghupathi, *"A Note on the Norm and
Spectrum of a Foguel Operator"* (`arXiv:1206.6725`, `main.tex:245-303`), together with compiling
counterexamples for the three statement/proof discrepancies in that section.

## Main declarations

* `Papers.arxiv_1206_6725.contractionFoguelOp`: the `2 × 2` block operator
  `[[A.adjoint, T], [0, A]]` for a contraction `A` and symbol `T`.
* `Papers.arxiv_1206_6725.szNagyUnitaryDilation`: the Halmos–Sz.-Nagy unitary dilation
  `[[A, D_{A*}], [D_A, -A*]]` on `WithLp 2 (H × H)` and its unitarity / isometry proofs.
* `Papers.arxiv_1206_6725.compression_foguelOp_szNagyUnitaryDilation`: compression of
  `foguelOp (szNagyUnitaryDilation A) (blockOp T 0 0 0)` to `contractionFoguelOp A T`.
* `Papers.arxiv_1206_6725.opNorm_contractionFoguelOp_le`: the norm estimate
  `‖contractionFoguelOp A T‖ ≤ foguelNormBound ‖T‖` for contractions `‖A‖ ≤ 1`.
* `Papers.arxiv_1206_6725.opNorm_aeval_le_unitDiskSup`: one-variable von Neumann's inequality
  deduced from Ando's bidisc inequality (`OperatorDilation.ando_mvPolynomial_norm_le`).
* `Papers.arxiv_1206_6725.opNorm_aeval_contractionFoguelOp_le_unnormalized`,
  `Papers.arxiv_1206_6725.opNorm_aeval_contractionFoguelOp_le`,
  `Papers.arxiv_1206_6725.opNorm_foguelOp_pow_le`: polynomial and power norm bounds.
* `Papers.arxiv_1206_6725.exists_counterexample_corollary_without_unit_bound`,
  `Papers.arxiv_1206_6725.exists_counterexample_foguelOp_norm_subsingleton`,
  `Papers.arxiv_1206_6725.exists_not_isometry_szNagy_plus_sign`: errata counterexamples.

## Source correspondence

* Section 2 (`main.tex:248-266`): `contractionFoguelOp`,
  `szNagyUnitaryDilation`, `szNagyUnitaryDilation_mem_unitary`,
  `compression_foguelOp_szNagyUnitaryDilation`, `opNorm_contractionFoguelOp_le`.
* Section 2 (`main.tex:268-297`, polynomial corollary): `iteratedOffDiag`,
  `contractionFoguelOp_pow`, `aeval_contractionFoguelOp`, `unitDiskSup`, `unitDiskDerivAbsSup`,
  `opNorm_aeval_contractionFoguelOp_le_unnormalized`, `opNorm_aeval_contractionFoguelOp_le`.
* Section 2 (`main.tex:299-303`, power bound): `opNorm_foguelOp_pow_le`.

## Formalization Notes

* `main.tex:255-260`: the dilation matrix is written with `+A*` instead of `-A*` in the `(2, 2)`
  entry (and compressed to rows/columns `1, 4` with `T` in `(1, 2)` of `T_tilde`), which fails to
  be an isometry (`exists_not_isometry_szNagy_plus_sign`); using `-A*` and compressing to
  rows/columns `1, 3` with `T` in `(1, 1)` of `T_tilde` restores the proof.
* `main.tex:268-276`: the polynomial corollary omits `‖p‖_∞ ≤ 1` in its statement while assuming
  it at the start of the proof (`exists_counterexample_corollary_without_unit_bound`).
* `main.tex:90, 119-125`: the norm equality `‖R_T‖ = foguelNormBound ‖T‖` requires `Nontrivial H`
  (`exists_counterexample_foguelOp_norm_subsingleton`).
-/

@[expose] public section
noncomputable section

open scoped ENNReal InnerProductSpace
open ContinuousLinearMap (blockOp blockEntry11_blockOp blockEntry12_blockOp blockEntry22_blockOp
  opNorm_blockOp_le opNorm_blockEntry11_le opNorm_blockEntry12_le)

namespace Papers.arxiv_1206_6725

section ContractiveFoguelAndDilation

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The **contraction-symbol Foguel operator** `[[A.adjoint, T], [0, A]]` on `WithLp 2 (H × H)`
associated to bounded operators `A, T : H →L[𝕜] H`. -/
def contractionFoguelOp (A T : H →L[𝕜] H) : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) :=
  blockOp A.adjoint T 0 A

/-- Definitional unfolding of `contractionFoguelOp`. -/
theorem contractionFoguelOp_def (A T : H →L[𝕜] H) :
    contractionFoguelOp A T = blockOp A.adjoint T 0 A := rfl

/-- Pointwise evaluation of `contractionFoguelOp A T`. -/
@[simp, grind =]
theorem contractionFoguelOp_apply (A T : H →L[𝕜] H) (x : WithLp 2 (H × H)) :
    contractionFoguelOp A T x = WithLp.toLp 2 (A.adjoint x.fst + T x.snd, A x.snd) := by
  simp [contractionFoguelOp_def]

/-- Adjoint of `contractionFoguelOp A T`. -/
@[simp, grind =]
theorem adjoint_contractionFoguelOp (A T : H →L[𝕜] H) :
    (contractionFoguelOp A T).adjoint = blockOp A 0 T.adjoint A.adjoint := by
  simp [contractionFoguelOp_def, ContinuousLinearMap.adjoint_blockOp]

/-- The **Halmos–Sz.-Nagy unitary dilation**
`[[A, D_{A†}], [D_A, -A†]] : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)` of an operator `A`. -/
def szNagyUnitaryDilation (A : H →L[𝕜] H) : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) :=
  blockOp A (A.adjoint.contractionDefect) (A.contractionDefect) (-A.adjoint)

/-- Definitional unfolding of `szNagyUnitaryDilation`. -/
theorem szNagyUnitaryDilation_def (A : H →L[𝕜] H) :
    szNagyUnitaryDilation A =
      blockOp A (A.adjoint.contractionDefect) (A.contractionDefect) (-A.adjoint) := rfl

/-- Adjoint of `szNagyUnitaryDilation A`. -/
@[simp, grind =]
theorem adjoint_szNagyUnitaryDilation (A : H →L[𝕜] H) :
    (szNagyUnitaryDilation A).adjoint =
      blockOp A.adjoint (A.contractionDefect) (A.adjoint.contractionDefect) (-A) := by
  simp [szNagyUnitaryDilation_def, ContinuousLinearMap.adjoint_blockOp,
    ContinuousLinearMap.adjoint_contractionDefect]

/-- For every contraction `‖A‖ ≤ 1`, `szNagyUnitaryDilation A` is unitary on `WithLp 2 (H × H)`. -/
theorem szNagyUnitaryDilation_mem_unitary {A : H →L[𝕜] H} (hA : ‖A‖ ≤ 1) :
    szNagyUnitaryDilation A ∈ unitary (WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) := by
  have hAadj : ‖A.adjoint‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hA
  have hD₁ : A.contractionDefect ∘L A.contractionDefect = 1 - A.adjoint ∘L A :=
    ContinuousLinearMap.contractionDefect_comp_contractionDefect hA
  have hD₂ : A.adjoint.contractionDefect ∘L A.adjoint.contractionDefect = 1 - A ∘L A.adjoint := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      ContinuousLinearMap.contractionDefect_comp_contractionDefect hAadj
  have hint₁ : A ∘L A.contractionDefect = A.adjoint.contractionDefect ∘L A :=
    ContinuousLinearMap.comp_contractionDefect hA
  have hint₂ : A.adjoint ∘L A.adjoint.contractionDefect = A.contractionDefect ∘L A.adjoint :=
    ContinuousLinearMap.adjoint_comp_contractionDefect_adjoint hA
  rw [Unitary.mem_iff]
  change (szNagyUnitaryDilation A).adjoint ∘L szNagyUnitaryDilation A = 1 ∧
    szNagyUnitaryDilation A ∘L (szNagyUnitaryDilation A).adjoint = 1
  rw [adjoint_szNagyUnitaryDilation, szNagyUnitaryDilation_def,
    ContinuousLinearMap.blockOp_comp_blockOp, ContinuousLinearMap.blockOp_comp_blockOp,
    ← ContinuousLinearMap.blockOp_one, ContinuousLinearMap.blockOp_eq_iff,
    ContinuousLinearMap.blockOp_eq_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hD₁, add_sub_cancel]
  · rw [ContinuousLinearMap.comp_neg, hint₂, add_neg_cancel]
  · rw [ContinuousLinearMap.neg_comp, hint₁, add_neg_cancel]
  · rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg, hD₂, sub_add_cancel]
  · rw [hD₂, add_sub_cancel]
  · rw [ContinuousLinearMap.comp_neg, hint₁, add_neg_cancel]
  · rw [ContinuousLinearMap.neg_comp, hint₂, add_neg_cancel]
  · rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg, hD₁, sub_add_cancel]

/-- For every contraction `‖A‖ ≤ 1`, `szNagyUnitaryDilation A` is an isometry. -/
theorem isometry_szNagyUnitaryDilation {A : H →L[𝕜] H} (hA : ‖A‖ ≤ 1) :
    Isometry (szNagyUnitaryDilation A) := by
  have hunit := (szNagyUnitaryDilation_mem_unitary hA).1
  change (szNagyUnitaryDilation A).adjoint ∘L szNagyUnitaryDilation A = 1 at hunit
  refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_
  have hsq : ‖szNagyUnitaryDilation A x‖ ^ 2 = ‖x‖ ^ 2 := by
    calc ‖szNagyUnitaryDilation A x‖ ^ 2
        = RCLike.re ⟪szNagyUnitaryDilation A x, szNagyUnitaryDilation A x⟫_𝕜 :=
          InnerProductSpace.norm_sq_eq_re_inner _
      _ = RCLike.re ⟪((szNagyUnitaryDilation A).adjoint ∘L szNagyUnitaryDilation A) x, x⟫_𝕜 := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
      _ = RCLike.re ⟪x, x⟫_𝕜 := by rw [hunit]; rfl
      _ = ‖x‖ ^ 2 := (InnerProductSpace.norm_sq_eq_re_inner x).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [CompleteSpace H] in
/-- Isometric embedding `(x, y) ↦ ((x, 0), (y, 0))` of `WithLp 2 (H × H)` into the first and
third coordinates of `WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H))`. -/
def szNagyCompressionIsometry :
    WithLp 2 (H × H) →ₗᵢ[𝕜] WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) where
  toLinearMap :=
    (blockOp (WithLp.inlL 2 𝕜 H H) (0 : H →L[𝕜] WithLp 2 (H × H))
      (0 : H →L[𝕜] WithLp 2 (H × H)) (WithLp.inlL 2 𝕜 H H)).toLinearMap
  norm_map' x := by
    let j := blockOp (WithLp.inlL 2 𝕜 H H) (0 : H →L[𝕜] WithLp 2 (H × H))
      (0 : H →L[𝕜] WithLp 2 (H × H)) (WithLp.inlL 2 𝕜 H H)
    have hx_sq : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
      simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (WithLp.ofLp x))
    have hsq : ‖j x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2 (j x), hx_sq]
      simp [j]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [CompleteSpace H] in
/-- Underlying continuous linear map of `szNagyCompressionIsometry`. -/
theorem toContinuousLinearMap_szNagyCompressionIsometry :
    (szNagyCompressionIsometry (𝕜 := 𝕜) (H := H)).toContinuousLinearMap =
      blockOp (WithLp.inlL 2 𝕜 H H) (0 : H →L[𝕜] WithLp 2 (H × H))
        (0 : H →L[𝕜] WithLp 2 (H × H)) (WithLp.inlL 2 𝕜 H H) := rfl

/-- Adjoint of `szNagyCompressionIsometry`. -/
theorem adjoint_toContinuousLinearMap_szNagyCompressionIsometry :
    (szNagyCompressionIsometry (𝕜 := 𝕜) (H := H)).toContinuousLinearMap.adjoint =
      blockOp (WithLp.fstL 2 𝕜 H H) (0 : WithLp 2 (H × H) →L[𝕜] H)
        (0 : WithLp 2 (H × H) →L[𝕜] H) (WithLp.fstL 2 𝕜 H H) := by
  rw [toContinuousLinearMap_szNagyCompressionIsometry, ContinuousLinearMap.adjoint_blockOp,
    WithLp.adjoint_inlL, map_zero]

omit [CompleteSpace H] in
/-- Embedding `T : H →L[𝕜] H` in the `(1, 1)` entry of `blockOp T 0 0 0` preserves operator
norm. -/
theorem opNorm_blockOp_topLeft_zero (T : H →L[𝕜] H) :
    ‖blockOp T (0 : H →L[𝕜] H) (0 : H →L[𝕜] H) (0 : H →L[𝕜] H)‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · calc ‖blockOp T (0 : H →L[𝕜] H) (0 : H →L[𝕜] H) (0 : H →L[𝕜] H)‖
        ≤ ‖T‖ + ‖(0 : H →L[𝕜] H)‖ + ‖(0 : H →L[𝕜] H)‖ + ‖(0 : H →L[𝕜] H)‖ :=
          opNorm_blockOp_le T (0 : H →L[𝕜] H) (0 : H →L[𝕜] H) (0 : H →L[𝕜] H)
      _ = ‖T‖ := by simp
  · simpa only [blockEntry11_blockOp] using
      opNorm_blockEntry11_le (blockOp T (0 : H →L[𝕜] H) (0 : H →L[𝕜] H) (0 : H →L[𝕜] H))

/-- Compressing `foguelOp (szNagyUnitaryDilation A) (blockOp T 0 0 0)` via
`szNagyCompressionIsometry` recovers `contractionFoguelOp A T`. -/
theorem compression_foguelOp_szNagyUnitaryDilation (A T : H →L[𝕜] H) :
    (szNagyCompressionIsometry (𝕜 := 𝕜) (H := H)).toContinuousLinearMap.adjoint ∘L
      foguelOp (szNagyUnitaryDilation A)
        (blockOp T (0 : H →L[𝕜] H) (0 : H →L[𝕜] H) (0 : H →L[𝕜] H)) ∘L
      (szNagyCompressionIsometry (𝕜 := 𝕜) (H := H)).toContinuousLinearMap =
      contractionFoguelOp A T := by
  rw [adjoint_toContinuousLinearMap_szNagyCompressionIsometry,
    toContinuousLinearMap_szNagyCompressionIsometry,
    foguelOp_def, ContinuousLinearMap.blockOp_comp_blockOp,
    ContinuousLinearMap.blockOp_comp_blockOp, contractionFoguelOp_def,
    ContinuousLinearMap.blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp [szNagyUnitaryDilation_def]

end ContractiveFoguelAndDilation

section ContractionNormBounds

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma norm_add_sq_le_weighted {E : Type*} [SeminormedAddCommGroup E] (u v : E)
    {α : ℝ} (hα : 0 < α) :
    ‖u + v‖ ^ 2 ≤ (1 + α) * ‖u‖ ^ 2 + (1 + α⁻¹) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    gcongr
    exact norm_add_le u v
  have hquad : (‖u‖ + ‖v‖) ^ 2 ≤ (1 + α) * ‖u‖ ^ 2 + (1 + α⁻¹) * ‖v‖ ^ 2 := by
    have hsq : 0 ≤ α⁻¹ * (α * ‖u‖ - ‖v‖) ^ 2 := by positivity
    have hid : (1 + α) * ‖u‖ ^ 2 + (1 + α⁻¹) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2 =
        α⁻¹ * (α * ‖u‖ - ‖v‖) ^ 2 := by
      field_simp [hα.ne']
      ring
    linarith
  exact htri.trans hquad

/-- Upper norm bound `‖foguelOp V T‖ ≤ foguelNormBound ‖T‖` for every isometry `V : H →L[𝕜] H`
and symbol `T : H →L[𝕜] H`, valid on both trivial and nontrivial Hilbert spaces. -/
theorem opNorm_foguelOp_le_of_isometry {V T : H →L[𝕜] H} (hV : Isometry V) :
    ‖foguelOp V T‖ ≤ foguelNormBound ‖T‖ := by
  have hV_le : ‖V‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [hV.norm_map_of_map_zero (map_zero V), one_mul]
  have hVadj_le : ‖V.adjoint‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hV_le
  set M : ℝ := foguelNormBound ‖T‖
  have hM_nonneg : 0 ≤ M := (foguelNormBound_pos (norm_nonneg T)).le
  refine ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun x ↦ ?_
  have hsq : ‖foguelOp V T x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    have hx_sq : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
      simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (WithLp.ofLp x))
    rw [WithLp.prod_norm_sq_eq_of_L2 (foguelOp V T x), mul_pow, hx_sq]
    rw [foguelOp_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    have hVx : ‖V x.snd‖ ^ 2 = ‖x.snd‖ ^ 2 := by
      rw [hV.norm_map_of_map_zero (map_zero V)]
    have hVadjx : ‖V.adjoint x.fst‖ ^ 2 ≤ ‖x.fst‖ ^ 2 := by
      have h1 : ‖V.adjoint x.fst‖ ≤ ‖x.fst‖ :=
        (ContinuousLinearMap.le_opNorm V.adjoint x.fst).trans
          (mul_le_of_le_one_left (norm_nonneg _) hVadj_le)
      gcongr
    by_cases hT0 : T = 0
    · subst hT0
      have hM1 : M = 1 := by simp [M]
      rw [hM1]
      simp only [zero_apply, add_zero, one_pow, one_mul, WithLp.toLp_snd]
      change ‖V.adjoint x.fst‖ ^ 2 + ‖V x.snd‖ ^ 2 ≤ ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2
      linarith
    · have ht_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
      have hM_pos : 0 < M := foguelNormBound_pos ht_pos.le
      have hMeq : M ^ 2 - 1 = ‖T‖ * M :=
        (div_eq_iff hM_pos.ne').mp (sq_sub_one_div_foguelNormBound ht_pos.le)
      set α : ℝ := ‖T‖ * M
      have hα_pos : 0 < α := mul_pos ht_pos hM_pos
      have hc1 : 1 + α = M ^ 2 := by dsimp [α]; linarith
      have hc2 : 1 + (1 + α⁻¹) * ‖T‖ ^ 2 = M ^ 2 := by
        have hmul : (1 + (1 + α⁻¹) * ‖T‖ ^ 2) * M = M ^ 2 * M := by
          dsimp [α]
          field_simp [ht_pos.ne', hM_pos.ne']
          nlinarith
        exact mul_right_cancel₀ hM_pos.ne' hmul
      have hTx : ‖T x.snd‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖x.snd‖ ^ 2 := by
        have h1 : ‖T x.snd‖ ≤ ‖T‖ * ‖x.snd‖ := ContinuousLinearMap.le_opNorm T x.snd
        nlinarith [norm_nonneg (T x.snd), norm_nonneg T, norm_nonneg x.snd]
      have hcs := norm_add_sq_le_weighted (V.adjoint x.fst) (T x.snd) hα_pos
      have h1 : (1 + α) * ‖V.adjoint x.fst‖ ^ 2 ≤ (1 + α) * ‖x.fst‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hVadjx (by positivity)
      have h2 : (1 + α⁻¹) * ‖T x.snd‖ ^ 2 ≤ (1 + α⁻¹) * (‖T‖ ^ 2 * ‖x.snd‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hTx (by positivity)
      calc ‖V.adjoint x.fst + T x.snd‖ ^ 2 + ‖V x.snd‖ ^ 2
          ≤ (1 + α) * ‖x.fst‖ ^ 2 + (1 + (1 + α⁻¹) * ‖T‖ ^ 2) * ‖x.snd‖ ^ 2 := by linarith
        _ = M ^ 2 * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) := by rw [hc1, hc2]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg _))).mp hsq

/-- For every contraction `‖A‖ ≤ 1` and operator `T : H →L[𝕜] H`, the upper-triangular block
operator `contractionFoguelOp A T = [[A.adjoint, T], [0, A]]` satisfies
`‖contractionFoguelOp A T‖ ≤ foguelNormBound ‖T‖`. -/
theorem opNorm_contractionFoguelOp_le {A T : H →L[𝕜] H} (hA : ‖A‖ ≤ 1) :
    ‖contractionFoguelOp A T‖ ≤ foguelNormBound ‖T‖ := by
  let ι := (szNagyCompressionIsometry (𝕜 := 𝕜) (H := H)).toContinuousLinearMap
  have hι_le : ‖ι‖ ≤ 1 :=
    (szNagyCompressionIsometry (𝕜 := 𝕜) (H := H)).norm_toContinuousLinearMap_le
  have hιadj_le : ‖ι.adjoint‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hι_le
  rw [← compression_foguelOp_szNagyUnitaryDilation A T]
  let W := foguelOp (szNagyUnitaryDilation A)
    (blockOp T (0 : H →L[𝕜] H) (0 : H →L[𝕜] H) (0 : H →L[𝕜] H))
  have hcomp : ‖ι.adjoint ∘L W ∘L ι‖ ≤ ‖W‖ := by
    calc ‖ι.adjoint ∘L W ∘L ι‖
        ≤ ‖ι.adjoint‖ * ‖W ∘L ι‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖W‖ * ‖ι‖) :=
          mul_le_mul hιadj_le (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖W‖ * 1) := by gcongr
      _ = ‖W‖ := by ring
  exact hcomp.trans <| (opNorm_foguelOp_le_of_isometry (isometry_szNagyUnitaryDilation hA)).trans_eq
    (by rw [opNorm_blockOp_topLeft_zero])

/-- Norm bound `‖blockOp B₁.adjoint Y 0 B₂‖ ≤ foguelNormBound ‖Y‖` for any two contractions
`‖B₁‖ ≤ 1` and `‖B₂‖ ≤ 1`. -/
theorem opNorm_blockOp_upper_le_of_contractions {B₁ B₂ Y : H →L[𝕜] H}
    (hB₁ : ‖B₁‖ ≤ 1) (hB₂ : ‖B₂‖ ≤ 1) :
    ‖blockOp B₁.adjoint Y 0 B₂‖ ≤ foguelNormBound ‖Y‖ := by
  let B : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) := blockOp B₁ 0 0 B₂
  let Y_tilde : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) := blockOp 0 Y 0 0
  have hB : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hsq : ‖B x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
      have hx_sq : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (WithLp.ofLp x))
      rw [WithLp.prod_norm_sq_eq_of_L2 (B x), mul_pow, hx_sq]
      have h1 : ‖B₁ x.fst‖ ^ 2 ≤ ‖x.fst‖ ^ 2 := by
        have hle := (ContinuousLinearMap.le_opNorm B₁ x.fst).trans
          (mul_le_of_le_one_left (norm_nonneg _) hB₁)
        gcongr
      have h2 : ‖B₂ x.snd‖ ^ 2 ≤ ‖x.snd‖ ^ 2 := by
        have hle := (ContinuousLinearMap.le_opNorm B₂ x.snd).trans
          (mul_le_of_le_one_left (norm_nonneg _) hB₂)
        gcongr
      simp only [B, ContinuousLinearMap.blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        zero_apply, add_zero, zero_add, one_pow, one_mul]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp hsq
  have hY_norm : ‖Y_tilde‖ = ‖Y‖ := by
    refine le_antisymm ?_ ?_
    · calc ‖Y_tilde‖
          ≤ ‖(0 : H →L[𝕜] H)‖ + ‖Y‖ + ‖(0 : H →L[𝕜] H)‖ + ‖(0 : H →L[𝕜] H)‖ :=
            opNorm_blockOp_le (0 : H →L[𝕜] H) Y (0 : H →L[𝕜] H) (0 : H →L[𝕜] H)
        _ = ‖Y‖ := by simp
    · simpa only [Y_tilde, blockEntry12_blockOp] using opNorm_blockEntry12_le Y_tilde
  let j : WithLp 2 (H × H) →L[𝕜] WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) :=
    blockOp (WithLp.inlL 2 𝕜 H H) 0 0 (WithLp.inrL 2 𝕜 H H)
  have hj_le : ‖j‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hsq : ‖j x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
      have hx_sq : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (WithLp.ofLp x))
      rw [WithLp.prod_norm_sq_eq_of_L2 (j x), mul_pow, hx_sq]
      simp [j]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp hsq
  have hjadj_le : ‖j.adjoint‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hj_le
  have hcomp_eq : j.adjoint ∘L contractionFoguelOp B Y_tilde ∘L j = blockOp B₁.adjoint Y 0 B₂ := by
    have hjadj : j.adjoint = blockOp (WithLp.fstL 2 𝕜 H H) 0 0 (WithLp.sndL 2 𝕜 H H) := by
      simp [j, ContinuousLinearMap.adjoint_blockOp]
    rw [hjadj, contractionFoguelOp_def, ContinuousLinearMap.blockOp_comp_blockOp,
      ContinuousLinearMap.blockOp_comp_blockOp, ContinuousLinearMap.blockOp_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp [B, Y_tilde, ContinuousLinearMap.adjoint_blockOp]
  rw [← hcomp_eq]
  have hcomp : ‖j.adjoint ∘L contractionFoguelOp B Y_tilde ∘L j‖ ≤
      ‖contractionFoguelOp B Y_tilde‖ := by
    calc ‖j.adjoint ∘L contractionFoguelOp B Y_tilde ∘L j‖
        ≤ ‖j.adjoint‖ * ‖contractionFoguelOp B Y_tilde ∘L j‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖contractionFoguelOp B Y_tilde‖ * ‖j‖) :=
          mul_le_mul hjadj_le (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖contractionFoguelOp B Y_tilde‖ * 1) := by gcongr
      _ = ‖contractionFoguelOp B Y_tilde‖ := by ring
  exact hcomp.trans <| (opNorm_contractionFoguelOp_le hB).trans_eq (by rw [hY_norm])

end ContractionNormBounds

section PolynomialCalculusAndBounds

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Upper-right `(1, 2)` block
`D_n(A, T) = ∑ j ∈ Finset.range n, (A.adjoint ^ j) ∘L T ∘L (A ^ (n - 1 - j))`
appearing in `(contractionFoguelOp A T) ^ n`. -/
def iteratedOffDiag (A T : H →L[𝕜] H) (n : ℕ) : H →L[𝕜] H :=
  ∑ j ∈ Finset.range n, (A.adjoint ^ j) ∘L T ∘L (A ^ (n - 1 - j))

/-- For `n = 0`, `iteratedOffDiag A T 0 = 0`. -/
@[simp]
theorem iteratedOffDiag_zero (A T : H →L[𝕜] H) : iteratedOffDiag A T 0 = 0 := by
  simp [iteratedOffDiag]

omit [CompleteSpace H] in
private lemma finset_sum_comp {ι : Type*} (s : Finset ι) (f : ι → H →L[𝕜] H) (B : H →L[𝕜] H) :
    (∑ i ∈ s, f i) ∘L B = ∑ i ∈ s, (f i ∘L B) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    ext x
    simp

/-- Recurrence
`iteratedOffDiag A T (n + 1) = (A.adjoint ^ n) ∘L T + iteratedOffDiag A T n ∘L A`. -/
theorem iteratedOffDiag_succ (A T : H →L[𝕜] H) (n : ℕ) :
    iteratedOffDiag A T (n + 1) = (A.adjoint ^ n) ∘L T + iteratedOffDiag A T n ∘L A := by
  rw [iteratedOffDiag, Finset.sum_range_succ, add_comm, iteratedOffDiag, finset_sum_comp]
  have hlast : (A.adjoint ^ n) ∘L T ∘L (A ^ (n + 1 - 1 - n)) = (A.adjoint ^ n) ∘L T := by
    ext x
    simp
  rw [hlast]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  have hsub : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
  rw [hsub, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc]

/-- Exact block formula for powers `(contractionFoguelOp A T) ^ n`. -/
theorem contractionFoguelOp_pow (A T : H →L[𝕜] H) (n : ℕ) :
    (contractionFoguelOp A T) ^ n =
      blockOp (A.adjoint ^ n) (iteratedOffDiag A T n) 0 (A ^ n) := by
  induction n with
  | zero => simp [ContinuousLinearMap.blockOp_one]
  | succ n ih =>
    rw [pow_succ, ih, contractionFoguelOp_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.blockOp_comp_blockOp, ContinuousLinearMap.blockOp_eq_iff]
    refine ⟨?_, ?_, by simp, ?_⟩
    · rw [ContinuousLinearMap.comp_zero, add_zero, ← ContinuousLinearMap.mul_def, ← pow_succ]
    · rw [iteratedOffDiag_succ]
    · rw [ContinuousLinearMap.zero_comp, zero_add, ← ContinuousLinearMap.mul_def, ← pow_succ]

/-- Operator norm estimate `‖iteratedOffDiag A T n‖ ≤ n * ‖T‖` when `‖A‖ ≤ 1`. -/
theorem opNorm_iteratedOffDiag_le {A T : H →L[𝕜] H} (hA : ‖A‖ ≤ 1) (n : ℕ) :
    ‖iteratedOffDiag A T n‖ ≤ (n : ℝ) * ‖T‖ := by
  have pow_le : ∀ (B : H →L[𝕜] H), ‖B‖ ≤ 1 → ∀ k : ℕ, ‖B ^ k‖ ≤ 1 := fun B hB k ↦ by
    induction k with
    | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ _ ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg B])
  have hAadj : ‖A.adjoint‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hA
  rw [iteratedOffDiag]
  calc ‖∑ j ∈ Finset.range n, (A.adjoint ^ j) ∘L T ∘L (A ^ (n - 1 - j))‖
      ≤ ∑ j ∈ Finset.range n, ‖(A.adjoint ^ j) ∘L T ∘L (A ^ (n - 1 - j))‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range n, ‖T‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc ‖(A.adjoint ^ j) ∘L T ∘L (A ^ (n - 1 - j))‖
            ≤ ‖A.adjoint ^ j‖ * ‖T ∘L (A ^ (n - 1 - j))‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * (‖T‖ * ‖A ^ (n - 1 - j)‖) :=
              mul_le_mul (pow_le A.adjoint hAadj j) (ContinuousLinearMap.opNorm_comp_le _ _)
                (norm_nonneg _) zero_le_one
          _ ≤ 1 * (‖T‖ * 1) := by
              have hpow := pow_le A hA (n - 1 - j)
              gcongr
          _ = ‖T‖ := by ring
    _ = (n : ℝ) * ‖T‖ := by simp

omit [CompleteSpace H] in
private lemma sum_blockOp {ι : Type*} (s : Finset ι) (a b c d : ι → H →L[𝕜] H) :
    (∑ i ∈ s, blockOp (a i) (b i) (c i) (d i)) =
      blockOp (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← ContinuousLinearMap.blockOp_add, Finset.sum_insert hi,
      Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]

end PolynomialCalculusAndBounds

section ComplexPolynomialCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_smul_clm (z : ℂ) (B : H →L[ℂ] H) :
    (z • B).adjoint = starRingEnd ℂ z • B.adjoint := by
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  simp [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, inner_smul_right]

/-- Polynomial functional calculus formula for `contractionFoguelOp A T` over `ℂ`. -/
theorem aeval_contractionFoguelOp (A T : H →L[ℂ] H) (p : Polynomial ℂ) :
    Polynomial.aeval (contractionFoguelOp A T) p =
      blockOp (Polynomial.aeval A (p.map (starRingEnd ℂ))).adjoint
        (∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n • iteratedOffDiag A T n)
        0 (Polynomial.aeval A p) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  have hterm : (∑ n ∈ Finset.range (p.natDegree + 1),
      algebraMap ℂ (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (p.coeff n) *
        contractionFoguelOp A T ^ n) =
      ∑ n ∈ Finset.range (p.natDegree + 1),
        blockOp (p.coeff n • A.adjoint ^ n) (p.coeff n • iteratedOffDiag A T n)
          (0 : H →L[ℂ] H) (p.coeff n • A ^ n) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, contractionFoguelOp_pow,
      ← ContinuousLinearMap.blockOp_smul, smul_zero]
  rw [hterm, sum_blockOp]
  have h11 : (∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n • A.adjoint ^ n) =
      (Polynomial.aeval A (p.map (starRingEnd ℂ))).adjoint := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective _), map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.coeff_map, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      adjoint_smul_clm, starRingEnd_self_apply, ← ContinuousLinearMap.star_eq_adjoint,
      ← star_pow, ContinuousLinearMap.star_eq_adjoint]
  have h22 : (∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n • A ^ n) = Polynomial.aeval A p := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [h11, h22]
  simp

/-- Supremum `‖p‖_∞ = sup_{z ∈ 𝔻} ‖p(z)‖` of a complex polynomial on the open unit disk. -/
def unitDiskSup (p : Polynomial ℂ) : ℝ :=
  sSup {‖p.eval z‖ | z ∈ Metric.ball (0 : ℂ) 1}

private lemma bddAbove_unitDisk_image (p : Polynomial ℂ) :
    BddAbove {‖p.eval z‖ | z ∈ Metric.ball (0 : ℂ) 1} := by
  refine ⟨∑ n ∈ Finset.range (p.natDegree + 1), ‖p.coeff n‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : ‖z‖ ≤ 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hz).le
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n * z ^ n‖
      ≤ ∑ n ∈ Finset.range (p.natDegree + 1), ‖p.coeff n * z ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (p.natDegree + 1), ‖p.coeff n‖ := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1)

/-- `unitDiskSup p` is always nonnegative. -/
theorem unitDiskSup_nonneg (p : Polynomial ℂ) : 0 ≤ unitDiskSup p :=
  le_csSup_of_le (bddAbove_unitDisk_image p) ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
    (norm_nonneg _)

/-- Pointwise bound `‖p.eval z‖ ≤ unitDiskSup p` on the open unit disk. -/
theorem norm_eval_le_unitDiskSup (p : Polynomial ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖p.eval z‖ ≤ unitDiskSup p :=
  le_csSup (bddAbove_unitDisk_image p) ⟨z, hz, rfl⟩

private lemma mvEval_aeval_X0 (p : Polynomial ℂ) (w : Fin 2 → Circle) :
    MvPolynomial.eval (fun i ↦ (w i : ℂ)) (Polynomial.aeval (MvPolynomial.X 0) p) =
      p.eval (w 0 : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add, map_add, Polynomial.eval_add, hq, hr]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ← MvPolynomial.C_mul', map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Polynomial.eval_monomial]

/-- **One-variable von Neumann inequality**: for every complex Hilbert-space contraction `‖A‖ ≤ 1`
and polynomial `p : Polynomial ℂ`, `‖Polynomial.aeval A p‖ ≤ unitDiskSup p`. -/
theorem opNorm_aeval_le_unitDiskSup {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) (p : Polynomial ℂ) :
    ‖Polynomial.aeval A p‖ ≤ unitDiskSup p := by
  have hevalPair : OperatorDilation.evalPair A A (Polynomial.aeval (MvPolynomial.X 0) p) =
      Polynomial.aeval A p := by
    induction p using Polynomial.induction_on' with
    | add q r hq hr =>
      rw [map_add, OperatorDilation.evalPair_add, map_add, hq, hr]
    | monomial n c =>
      have hX : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ n =
          MvPolynomial.monomial (Finsupp.single 0 n) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      have hcomp1 : (A ^ n) ∘L (1 : H →L[ℂ] H) = A ^ n := by ext x; simp
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        hX, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        OperatorDilation.evalPair_monomial, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide), pow_zero, hcomp1,
        Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hcircle_le : ∀ w : Fin 2 → Circle, ‖p.eval (w 0 : ℂ)‖ ≤ unitDiskSup p := by
    intro w
    have hcont : Continuous (fun r : ℝ ↦ ‖p.eval ((r : ℂ) * (w 0 : ℂ))‖) :=
      (p.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).norm
    refine le_of_tendsto (x := nhdsWithin (1 : ℝ) (Set.Iio 1)) (by
      rw [show ‖p.eval (w 0 : ℂ)‖ = ‖p.eval (((1 : ℝ) : ℂ) * (w 0 : ℂ))‖ by simp]
      exact (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    refine norm_eval_le_unitDiskSup p ?_
    simp [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hr.1.le, hr.2]
  rw [← hevalPair]
  refine (OperatorDilation.ando_mvPolynomial_norm_le A A hA hA rfl
    (Polynomial.aeval (MvPolynomial.X 0) p)).trans ?_
  refine ciSup_le fun w ↦ ?_
  rw [mvEval_aeval_X0 p w]
  exact hcircle_le w

/-- Coefficient-modulus polynomial `p̃(z) = ∑ j, ‖p.coeff j‖ * z ^ j` associated to `p`. -/
def coeffNormPoly (p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j (‖p.coeff j‖ : ℂ)

/-- Supremum `‖p̃'‖_∞` on the open unit disk of the derivative of `coeffNormPoly p`. -/
def unitDiskDerivAbsSup (p : Polynomial ℂ) : ℝ :=
  unitDiskSup (Polynomial.derivative (coeffNormPoly p))

/-- Closed-form sum formula
`unitDiskDerivAbsSup p = ∑ j ∈ Finset.range (p.natDegree + 1), j * ‖p.coeff j‖`. -/
theorem unitDiskDerivAbsSup_eq_sum (p : Polynomial ℂ) :
    unitDiskDerivAbsSup p = ∑ j ∈ Finset.range (p.natDegree + 1), (j : ℝ) * ‖p.coeff j‖ := by
  let q := Polynomial.derivative (coeffNormPoly p)
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℂ) (k : ℕ),
      (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
    classical
    intro s f k
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih => rw [Finset.sum_insert hj, Polynomial.coeff_add, ih, Finset.sum_insert hj]
  have hcoeff : ∀ k : ℕ, (coeffNormPoly p).coeff k = (‖p.coeff k‖ : ℂ) := by
    intro k
    rw [coeffNormPoly, hsum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k < p.natDegree + 1
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
        (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr hk)))]
      simp
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        have hjk : j ≠ k := by
          have := Finset.mem_range.mp hj
          omega
        simp [hjk],
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, Complex.ofReal_zero]
  have hdeg_base : (coeffNormPoly p).natDegree ≤ p.natDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff N, Polynomial.coeff_eq_zero_of_natDegree_lt hN, norm_zero, Complex.ofReal_zero]
  have hdeg : q.natDegree ≤ p.natDegree :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans hdeg_base)
  have hsum_eval : ∀ z : ℂ, q.eval z =
      ∑ j ∈ Finset.range (p.natDegree + 1), ((j : ℂ) * (‖p.coeff j‖ : ℂ)) * z ^ (j - 1) := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ,
      Finset.sum_range_succ']
    have htop : q.coeff p.natDegree = 0 := by
      simp [q, Polynomial.coeff_derivative, hcoeff (p.natDegree + 1),
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self p.natDegree)]
    simp only [htop, zero_mul, add_zero, Nat.cast_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [q, Polynomial.coeff_derivative, hcoeff (k + 1), Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel]
    ring
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨‖q.eval 0‖, ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ ≤ 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hz).le
    rw [hsum_eval z]
    calc ‖∑ j ∈ Finset.range (p.natDegree + 1), ((j : ℂ) * (‖p.coeff j‖ : ℂ)) * z ^ (j - 1)‖
        ≤ ∑ j ∈ Finset.range (p.natDegree + 1),
            ‖((j : ℂ) * (‖p.coeff j‖ : ℂ)) * z ^ (j - 1)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1), (j : ℝ) * ‖p.coeff j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), norm_pow]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz1)
  · have hcont : Continuous (fun r : ℝ ↦ ‖q.eval (r : ℂ)‖) :=
      (q.continuous.comp Complex.continuous_ofReal).norm
    have hval1 : ‖q.eval ((1 : ℝ) : ℂ)‖ =
        ∑ j ∈ Finset.range (p.natDegree + 1), (j : ℝ) * ‖p.coeff j‖ := by
      rw [hsum_eval ((1 : ℝ) : ℂ), Complex.ofReal_one]
      have hcast : (∑ j ∈ Finset.range (p.natDegree + 1),
          ((j : ℂ) * (‖p.coeff j‖ : ℂ)) * (1 : ℂ) ^ (j - 1)) =
          ((∑ j ∈ Finset.range (p.natDegree + 1), (j : ℝ) * ‖p.coeff j‖ : ℝ) : ℂ) := by
        push_cast
        simp
      rw [hcast, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    rw [← hval1]
    refine le_of_tendsto (x := nhdsWithin (1 : ℝ) (Set.Iio 1))
      ((hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    refine norm_eval_le_unitDiskSup q ?_
    simp [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hr.1.le, hr.2]

/-- `unitDiskDerivAbsSup p` is always nonnegative. -/
theorem unitDiskDerivAbsSup_nonneg (p : Polynomial ℂ) : 0 ≤ unitDiskDerivAbsSup p := by
  rw [unitDiskDerivAbsSup_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma unitDiskSup_map_conj (p : Polynomial ℂ) :
    unitDiskSup (p.map (starRingEnd ℂ)) = unitDiskSup p := by
  have heval_conj : ∀ z : ℂ, (p.map (starRingEnd ℂ)).eval z =
      starRingEnd ℂ (p.eval (starRingEnd ℂ z)) := by
    intro z
    rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂ p (RingHom.id ℂ)
      (starRingEnd ℂ) (starRingEnd ℂ z)]
    simp
  have heq : {‖(p.map (starRingEnd ℂ)).eval z‖ | z ∈ Metric.ball (0 : ℂ) 1} =
      {‖p.eval z‖ | z ∈ Metric.ball (0 : ℂ) 1} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨starRingEnd ℂ z, ?_, ?_⟩
      · simpa [Metric.mem_ball, dist_zero_right] using hz
      · rw [heval_conj, Complex.norm_conj]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨starRingEnd ℂ z, ?_, ?_⟩
      · simpa [Metric.mem_ball, dist_zero_right] using hz
      · rw [heval_conj, starRingEnd_self_apply, Complex.norm_conj]
  rw [unitDiskSup, unitDiskSup, heq]

/-- Unnormalized polynomial norm estimate for `contractionFoguelOp A T` valid for every complex
polynomial `p` and every contraction `‖A‖ ≤ 1`. -/
theorem opNorm_aeval_contractionFoguelOp_le_unnormalized {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1)
    (T : H →L[ℂ] H) (p : Polynomial ℂ) :
    ‖Polynomial.aeval (contractionFoguelOp A T) p‖ ≤
      (unitDiskDerivAbsSup p * ‖T‖ +
        Real.sqrt ((unitDiskDerivAbsSup p * ‖T‖) ^ 2 + 4 * unitDiskSup p ^ 2)) / 2 := by
  set Y : H →L[ℂ] H := ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n • iteratedOffDiag A T n
  set c : ℝ := unitDiskSup p
  set d : ℝ := unitDiskDerivAbsSup p * ‖T‖
  have hc0 : 0 ≤ c := unitDiskSup_nonneg p
  have hd0 : 0 ≤ d := mul_nonneg (unitDiskDerivAbsSup_nonneg p) (norm_nonneg T)
  have hY_le : ‖Y‖ ≤ d := by
    calc ‖Y‖
        ≤ ∑ n ∈ Finset.range (p.natDegree + 1), ‖p.coeff n • iteratedOffDiag A T n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range (p.natDegree + 1), ‖p.coeff n‖ * ((n : ℝ) * ‖T‖) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (opNorm_iteratedOffDiag_le hA n) (norm_nonneg _)
      _ = (∑ n ∈ Finset.range (p.natDegree + 1), (n : ℝ) * ‖p.coeff n‖) * ‖T‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ = d := by rw [← unitDiskDerivAbsSup_eq_sum]
  have hpA : ‖Polynomial.aeval A p‖ ≤ c := opNorm_aeval_le_unitDiskSup hA p
  have hpAconj : ‖Polynomial.aeval A (p.map (starRingEnd ℂ))‖ ≤ c := by
    simpa only [c, unitDiskSup_map_conj] using
      opNorm_aeval_le_unitDiskSup hA (p.map (starRingEnd ℂ))
  rw [aeval_contractionFoguelOp]
  rcases eq_or_lt_of_le hc0 with hc_zero | hc_pos
  · have hpA0 : Polynomial.aeval A p = 0 :=
      norm_le_zero_iff.mp (hpA.trans hc_zero.symm.le)
    have hpAconj0 : Polynomial.aeval A (p.map (starRingEnd ℂ)) = 0 :=
      norm_le_zero_iff.mp (hpAconj.trans hc_zero.symm.le)
    rw [hpA0, hpAconj0, map_zero, ← hc_zero]
    have hnormY : ‖blockOp (0 : H →L[ℂ] H) Y (0 : H →L[ℂ] H) (0 : H →L[ℂ] H)‖ = ‖Y‖ := by
      refine le_antisymm ?_ ?_
      · calc ‖blockOp (0 : H →L[ℂ] H) Y (0 : H →L[ℂ] H) (0 : H →L[ℂ] H)‖
            ≤ ‖(0 : H →L[ℂ] H)‖ + ‖Y‖ + ‖(0 : H →L[ℂ] H)‖ + ‖(0 : H →L[ℂ] H)‖ :=
              opNorm_blockOp_le (0 : H →L[ℂ] H) Y (0 : H →L[ℂ] H) (0 : H →L[ℂ] H)
          _ = ‖Y‖ := by simp
      · simpa only [blockEntry12_blockOp] using
          opNorm_blockEntry12_le (blockOp (0 : H →L[ℂ] H) Y (0 : H →L[ℂ] H) (0 : H →L[ℂ] H))
    rw [hnormY, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq hd0]
    linarith
  · let B₁ : H →L[ℂ] H := ((c⁻¹ : ℝ) : ℂ) • Polynomial.aeval A (p.map (starRingEnd ℂ))
    let B₂ : H →L[ℂ] H := ((c⁻¹ : ℝ) : ℂ) • Polynomial.aeval A p
    let Y' : H →L[ℂ] H := ((c⁻¹ : ℝ) : ℂ) • Y
    have hB₁ : ‖B₁‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc0)]
      exact (mul_le_mul_of_nonneg_left hpAconj (inv_nonneg.mpr hc0)).trans_eq
        (inv_mul_cancel₀ hc_pos.ne')
    have hB₂ : ‖B₂‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc0)]
      exact (mul_le_mul_of_nonneg_left hpA (inv_nonneg.mpr hc0)).trans_eq
        (inv_mul_cancel₀ hc_pos.ne')
    have hY' : ‖Y'‖ ≤ d / c := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc0), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hY_le (inv_nonneg.mpr hc0)
    have hscale : blockOp (Polynomial.aeval A (p.map (starRingEnd ℂ))).adjoint Y 0
        (Polynomial.aeval A p) = (c : ℂ) • blockOp B₁.adjoint Y' 0 B₂ := by
      rw [← ContinuousLinearMap.blockOp_smul]
      congr 1
      · rw [show B₁ = ((c⁻¹ : ℝ) : ℂ) • Polynomial.aeval A (p.map (starRingEnd ℂ)) from rfl,
          adjoint_smul_clm, Complex.conj_ofReal, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul]
      · dsimp [Y']
        rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
      · simp
      · dsimp [B₂]
        rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0]
    have hb := (opNorm_blockOp_upper_le_of_contractions hB₁ hB₂).trans
      (foguelNormBound_mono (norm_nonneg Y') hY')
    have hmul := mul_le_mul_of_nonneg_left hb hc0
    have hsqrt_id : c * Real.sqrt ((d / c) ^ 2 + 4) = Real.sqrt (d ^ 2 + 4 * c ^ 2) := by
      calc c * Real.sqrt ((d / c) ^ 2 + 4)
          = Real.sqrt (c ^ 2) * Real.sqrt ((d / c) ^ 2 + 4) := by rw [Real.sqrt_sq hc0]
        _ = Real.sqrt (c ^ 2 * ((d / c) ^ 2 + 4)) := (Real.sqrt_mul (sq_nonneg c) _).symm
        _ = Real.sqrt (d ^ 2 + 4 * c ^ 2) := by
            congr 1
            field_simp [hc_pos.ne']
    calc c * ‖blockOp B₁.adjoint Y' 0 B₂‖
        ≤ c * foguelNormBound (d / c) := hmul
      _ = (c * (d / c) + c * Real.sqrt ((d / c) ^ 2 + 4)) / 2 := by
          rw [foguelNormBound_def]; ring
      _ = (d + Real.sqrt (d ^ 2 + 4 * c ^ 2)) / 2 := by
          rw [mul_div_cancel₀ d hc_pos.ne', hsqrt_id]

/-- Polynomial norm estimate for `contractionFoguelOp A T` under the unit-supremum hypothesis
`unitDiskSup p ≤ 1`. -/
theorem opNorm_aeval_contractionFoguelOp_le {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1)
    (T : H →L[ℂ] H) {p : Polynomial ℂ} (hp : unitDiskSup p ≤ 1) :
    ‖Polynomial.aeval (contractionFoguelOp A T) p‖ ≤
      foguelNormBound (unitDiskDerivAbsSup p * ‖T‖) := by
  refine (opNorm_aeval_contractionFoguelOp_le_unnormalized hA T p).trans ?_
  rw [foguelNormBound_def]
  have hc_sq : unitDiskSup p ^ 2 ≤ 1 := by nlinarith [unitDiskSup_nonneg p]
  have hsqrt : Real.sqrt ((unitDiskDerivAbsSup p * ‖T‖) ^ 2 + 4 * unitDiskSup p ^ 2) ≤
      Real.sqrt ((unitDiskDerivAbsSup p * ‖T‖) ^ 2 + 4) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Power norm estimate `‖(foguelOp V T) ^ n‖ ≤ foguelNormBound (n * ‖T‖)` for every isometry
`V : H →L[ℂ] H` and integer `1 ≤ n`. -/
theorem opNorm_foguelOp_pow_le {V : H →L[ℂ] H} (hV : Isometry V) (T : H →L[ℂ] H)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖(foguelOp V T) ^ n‖ ≤ foguelNormBound ((n : ℝ) * ‖T‖) := by
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hV_le : ‖V‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [hV.norm_map_of_map_zero (map_zero V), one_mul]
  let p : Polynomial ℂ := Polynomial.X ^ n
  have hp_sup : unitDiskSup p ≤ 1 := by
    refine csSup_le ⟨‖p.eval 0‖, ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ ≤ 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hz).le
    simp only [p, Polynomial.eval_pow, Polynomial.eval_X, norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz1
  have hp_deriv : unitDiskDerivAbsSup p = (n : ℝ) := by
    rw [unitDiskDerivAbsSup_eq_sum]
    have hdeg : p.natDegree = n := Polynomial.natDegree_X_pow n
    rw [hdeg, Finset.sum_eq_single n]
    · simp [p]
    · intro j _ hjn
      simp [p, hjn]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  have haeval : Polynomial.aeval (contractionFoguelOp V T) p = (foguelOp V T) ^ n := by
    simp [p, foguelOp_def, contractionFoguelOp_def]
  have harg_nonneg : 0 ≤ (n : ℝ) * ‖T‖ := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    positivity
  rw [← haeval, ← hp_deriv]
  rw [← hp_deriv] at harg_nonneg
  exact (opNorm_aeval_contractionFoguelOp_le hV_le T hp_sup).trans
    (foguelNormBound_mono harg_nonneg le_rfl)

end ComplexPolynomialCalculus

section ErrataCounterexamples

/-- Counterexample showing that the polynomial corollary fails without the unit-supremum
hypothesis `unitDiskSup p ≤ 1` (`p = Polynomial.C 2`, `A = 0`, `T = 0` on `ℂ`). -/
theorem exists_counterexample_corollary_without_unit_bound :
    ∃ (p : Polynomial ℂ) (A T : ℂ →L[ℂ] ℂ),
      ‖A‖ ≤ 1 ∧
      foguelNormBound (unitDiskDerivAbsSup p * ‖T‖) <
        ‖Polynomial.aeval (contractionFoguelOp A T) p‖ := by
  refine ⟨Polynomial.C (2 : ℂ), 0, 0, by simp, ?_⟩
  have hnorm :
      ‖Polynomial.aeval (contractionFoguelOp (0 : ℂ →L[ℂ] ℂ) 0) (Polynomial.C (2 : ℂ))‖ = 2 := by
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
    norm_num
  rw [hnorm, norm_zero, mul_zero, foguelNormBound_zero]
  norm_num

/-- Counterexample showing that the exact norm identity `‖foguelOp V T‖ = foguelNormBound ‖T‖`
fails on the zero Hilbert space `H = PUnit`. -/
theorem exists_counterexample_foguelOp_norm_subsingleton :
    ∃ (V T : PUnit →L[ℂ] PUnit),
      Isometry V ∧ ‖foguelOp V T‖ ≠ foguelNormBound ‖T‖ := by
  refine ⟨0, 0, ?_, ?_⟩
  · intro x y
    simp [Subsingleton.elim x y]
  · have hfog0 : foguelOp (0 : PUnit →L[ℂ] PUnit) 0 = 0 := by
      ext x
      exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
    rw [hfog0, norm_zero, norm_zero, foguelNormBound_zero]
    norm_num

/-- Counterexample showing that the plus-sign dilation matrix
`blockOp A (A.adjoint.contractionDefect) (A.contractionDefect) A.adjoint` fails to be an isometry
for `A = (1 / 2 : ℂ) • 1` on `ℂ`. -/
theorem exists_not_isometry_szNagy_plus_sign :
    ∃ A : ℂ →L[ℂ] ℂ,
      ‖A‖ ≤ 1 ∧
      ¬ Isometry (blockOp A (A.adjoint.contractionDefect) (A.contractionDefect) A.adjoint) := by
  let A : ℂ →L[ℂ] ℂ := (1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  have hA : ‖A‖ ≤ 1 := by
    rw [norm_smul, norm_one, mul_one]
    norm_num
  refine ⟨A, hA, fun hiso ↦ ?_⟩
  let D : ℂ →L[ℂ] ℂ := A.contractionDefect
  let U : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
    blockOp A (A.adjoint.contractionDefect) (A.contractionDefect) A.adjoint
  let x : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 ((1 : ℂ), (1 : ℂ))
  have hD_sq : ‖D 1‖ ^ 2 = 3 / 4 := by
    have h := ContinuousLinearMap.norm_contractionDefect_apply_sq hA (1 : ℂ)
    have hA1 : ‖A 1‖ ^ 2 = 1 / 4 := by
      simp [A]
      norm_num
    rw [norm_one, one_pow, hA1] at h
    linarith
  have hD_im : (D 1).im = 0 := by
    have hsa : IsSelfAdjoint D := ContinuousLinearMap.isSelfAdjoint_contractionDefect A
    have hsym := hsa.isSymmetric (1 : ℂ) (1 : ℂ)
    simp only [RCLike.inner_apply, map_one, one_mul, mul_one] at hsym
    have him : -(D 1).im = (D 1).im := congrArg Complex.im hsym
    linarith
  have hD_re_nonneg : 0 ≤ (D 1).re := by
    have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (ContinuousLinearMap.contractionDefect_nonneg A)).re_inner_nonneg_right (1 : ℂ)
    simpa [RCLike.inner_apply] using hpos
  have hD_re_pos : 0 < (D 1).re := by
    refine lt_of_le_of_ne hD_re_nonneg fun h0 ↦ ?_
    have hD0 : D 1 = 0 := Complex.ext h0.symm hD_im
    rw [hD0, norm_zero] at hD_sq
    norm_num at hD_sq
  have hadj : A.adjoint = A := by
    refine ((ContinuousLinearMap.eq_adjoint_iff A A).mpr fun u v ↦ ?_).symm
    have h1u : (1 : ℂ →L[ℂ] ℂ) u = u := rfl
    have h1v : (1 : ℂ →L[ℂ] ℂ) v = v := rfl
    simp only [A, RCLike.inner_apply, smul_apply, h1u, h1v, smul_eq_mul,
      map_mul, map_div₀, map_one, Complex.conj_ofNat]
    ring
  have hUx_sq : ‖U x‖ ^ 2 = 2 * ‖A 1 + D 1‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 (U x)]
    simp only [U, x, D, hadj, ContinuousLinearMap.blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      add_comm]
    ring
  have hsum_sq : ‖A 1 + D 1‖ ^ 2 = 1 + (D 1).re := by
    have hA1_eq : A 1 = (1 / 2 : ℂ) := by simp [A]
    have hD1_eq : D 1 = ((D 1).re : ℂ) := Complex.ext rfl hD_im
    have hre : ((1 / 2 : ℂ) + ((D 1).re : ℂ)) = (((1 / 2 + (D 1).re : ℝ)) : ℂ) := by
      push_cast; ring
    have hD_re_sq : (D 1).re ^ 2 = 3 / 4 := by
      have hn : ‖((D 1).re : ℂ)‖ ^ 2 = 3 / 4 := by rwa [← hD1_eq]
      rwa [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hn
    rw [hA1_eq, hD1_eq, hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [Complex.ofReal_re]
    nlinarith
  have hx_sq : ‖x‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 x]
    simp [x]
    norm_num
  have hnorm_eq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [hiso.norm_map_of_map_zero (map_zero U)]
  linarith

end ErrataCounterexamples

end Papers.arxiv_1206_6725
