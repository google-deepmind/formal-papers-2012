module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Raghupathi, "A Note on the Norm and
   Spectrum of a Foguel Operator", arXiv:1206.6725, https://arxiv.org/abs/1206.6725. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1206_6725.Basic

/-!
# Spectrum and Operator Norm of a Foguel Operator

Formalization of the spectral correspondence, operator norm formula, and boundary invertibility
criteria for Foguel operators `R_T = [[V.adjoint, T], [0, V]]` from Section 2 of Mrinal
Raghupathi, *"A Note on the Norm and Spectrum of a Foguel Operator"* (`arXiv:1206.6725`).

## Main declarations

* `Papers.arxiv_1206_6725.spectrum_foguelOp_comp_adjoint_iff`: for an isometry `V`, `0 < l`,
  and `l ≠ 1`, `(l : 𝕜) ∈ spectrum 𝕜 (foguelOp V T ∘L (foguelOp V T).adjoint)` if and only if
  `(((l - 1) ^ 2 / l : ℝ) : 𝕜) ∈ spectrum 𝕜 (T ∘L T.adjoint)`.
* `Papers.arxiv_1206_6725.opNorm_foguelOp_eq`: on a nontrivial Hilbert space, for every isometry
  `V`, `‖foguelOp V T‖ = foguelNormBound ‖T‖`.
* `Papers.arxiv_1206_6725.isUnit_foguelOp_comp_adjoint_iff`: for an isometry `V`,
  `IsUnit (foguelOp V T ∘L (foguelOp V T).adjoint)` if and only if `V ∈ unitary (H →L[𝕜] H)`.
* `Papers.arxiv_1206_6725.isUnit_foguelOp_comp_adjoint_sub_one_iff`: for an isometry `V`,
  `IsUnit (foguelOp V T ∘L (foguelOp V T).adjoint - 1)` if and only if `IsUnit T`.

## Source correspondence

* Section 2, Theorem 1 (`mainthm`, `main.tex:119-214`): `spectrum_foguelOp_comp_adjoint_iff`,
  `opNorm_foguelOp_eq`.
* Section 2, Proposition 2 (`main.tex:219-243`): `isUnit_foguelOp_comp_adjoint_iff`,
  `isUnit_foguelOp_comp_adjoint_sub_one_iff`.

## Formalization Notes

* In `main.tex:170` (`eq4`), the scalar factor in `(T T^* - λ⁻¹ (λ - 1)² I)⁻¹` is written as
  `λ / (λ - 1)` rather than `(λ - 1) / λ` (which follows from line 164
  `(λ T T^* - (λ - 1)² I) A = (λ - 1) I`). In `main.tex:184` (`eq3`), the `(2, 2)` block of the
  candidate right inverse is written as `(λ - 1)⁻¹ (V T^* X - V V^*)`, which omits the orthogonal
  complement term `-λ⁻¹ (I - V V^*)` needed when `V` is a non-unitary isometry (`V V^* ≠ I`).
* In `main.tex:230` (Proposition 2 proof), the matrix `[[V, -V T V^*], [0, V^*]]` is the inverse
  of `R_T` rather than of `R_T R_T^*`; invertibility of `R_T` immediately yields invertibility of
  `R_T R_T^*`.
-/

@[expose] public section
noncomputable section

open scoped ENNReal InnerProductSpace
open ContinuousLinearMap

namespace Papers.arxiv_1206_6725

section SpectralCorrespondence

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma one_comp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : E →L[𝕜] E) : (1 : E →L[𝕜] E) ∘L f = f :=
  id_comp f

private lemma comp_one_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : E →L[𝕜] E) : f ∘L (1 : E →L[𝕜] E) = f :=
  comp_id f

private lemma adjoint_ofReal_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (r : ℝ) (f : E →L[𝕜] E) :
    ((r : 𝕜) • f).adjoint = (r : 𝕜) • f.adjoint := by
  rw [← star_eq_adjoint, star_smul, star_eq_adjoint, RCLike.star_def, RCLike.conj_ofReal]

private lemma isSelfAdjoint_ofReal_smul_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (r : ℝ) :
    IsSelfAdjoint ((r : 𝕜) • (1 : E →L[𝕜] E)) := by
  rw [isSelfAdjoint_iff', adjoint_ofReal_smul, adjoint_one]

private lemma isSelfAdjoint_self_comp_adjoint_sub_ofReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (M : E →L[𝕜] E) (r : ℝ) :
    IsSelfAdjoint (M ∘L M.adjoint - (r : 𝕜) • (1 : E →L[𝕜] E)) :=
  (isPositive_self_comp_adjoint M).isSelfAdjoint.sub (isSelfAdjoint_ofReal_smul_one r)

private lemma notMem_spectrum_iff_isUnit_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (M : E →L[𝕜] E) (z : 𝕜) :
    z ∉ spectrum 𝕜 M ↔ IsUnit (M - z • (1 : E →L[𝕜] E)) := by
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one, ← neg_sub, IsUnit.neg_iff]

private lemma isSelfAdjoint_right_inv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {R S : E →L[𝕜] E}
    (hR : IsSelfAdjoint R) (hRS : R ∘L S = 1) : IsSelfAdjoint S := by
  have hSR : S.adjoint ∘L R = 1 := by
    have h := congrArg ContinuousLinearMap.adjoint hRS
    rw [adjoint_comp, hR.adjoint_eq, adjoint_one] at h
    exact h
  rw [isSelfAdjoint_iff']
  calc S.adjoint = S.adjoint ∘L (R ∘L S) := by rw [hRS, comp_one_clm]
    _ = (S.adjoint ∘L R) ∘L S := (comp_assoc _ _ _).symm
    _ = S := by rw [hSR, one_comp_clm]

private lemma forward_block_reduction {V T A X : H →L[𝕜] H} (hV : Isometry V)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≠ 1)
    (haa : (1 + T ∘L T.adjoint - (l : 𝕜) • 1) ∘L A + (T ∘L V.adjoint) ∘L X.adjoint = 1)
    (hba : (V ∘L T.adjoint) ∘L A + (V ∘L V.adjoint - (l : 𝕜) • 1) ∘L X.adjoint = 0) :
    (T ∘L T.adjoint - (((l - 1) ^ 2 / l : ℝ) : 𝕜) • 1) ∘L
      (((l / (l - 1) : ℝ) : 𝕜) • A) = 1 := by
  have hVadjV : V.adjoint ∘L V = 1 := adjoint_comp_self_of_isometry hV
  have hl_ne : l ≠ 0 := hl0.ne'
  have hl1_ne : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  have heq1 : T.adjoint ∘L A = ((l - 1 : ℝ) : 𝕜) • (V.adjoint ∘L X.adjoint) := by
    have h1 := congrArg (fun M ↦ V.adjoint ∘L M) hba
    simp only [comp_add, comp_zero, comp_sub, sub_comp, comp_smul, smul_comp, one_comp_clm,
      comp_assoc] at h1
    rw [← comp_assoc V.adjoint V, hVadjV, one_comp_clm,
      ← comp_assoc V.adjoint V, hVadjV, one_comp_clm] at h1
    have h2 : T.adjoint ∘L A + (1 - (l : 𝕜)) • (V.adjoint ∘L X.adjoint) = 0 := by
      rw [sub_smul, one_smul]
      exact h1
    have h3 := eq_neg_of_add_eq_zero_left h2
    rw [h3, ← neg_smul, neg_sub, RCLike.ofReal_sub, RCLike.ofReal_one]
  have haa' := congrArg (fun M ↦ ((l - 1 : ℝ) : 𝕜) • M) haa
  rw [smul_add] at haa'
  have hTVX : ((l - 1 : ℝ) : 𝕜) • ((T ∘L V.adjoint) ∘L X.adjoint) = (T ∘L T.adjoint) ∘L A := by
    calc ((l - 1 : ℝ) : 𝕜) • ((T ∘L V.adjoint) ∘L X.adjoint)
        = T ∘L (((l - 1 : ℝ) : 𝕜) • (V.adjoint ∘L X.adjoint)) := by
            rw [comp_assoc, comp_smul]
      _ = (T ∘L T.adjoint) ∘L A := by rw [← heq1, comp_assoc]
  rw [hTVX] at haa'
  have hcomb : ((l : 𝕜) • (T ∘L T.adjoint) - (((l - 1) ^ 2 : ℝ) : 𝕜) • 1) ∘L A =
      ((l - 1 : ℝ) : 𝕜) • 1 := by
    have h1 : (((l - 1 : ℝ) : 𝕜) * (1 - (l : 𝕜))) • A +
        (((l - 1 : ℝ) : 𝕜) + 1) • ((T ∘L T.adjoint) ∘L A) = ((l - 1 : ℝ) : 𝕜) • 1 := by
      have hexp : ((l - 1 : ℝ) : 𝕜) • ((1 + T ∘L T.adjoint - (l : 𝕜) • 1) ∘L A) =
          (((l - 1 : ℝ) : 𝕜) * (1 - (l : 𝕜))) • A +
            ((l - 1 : ℝ) : 𝕜) • ((T ∘L T.adjoint) ∘L A) := by
        have hsub : 1 + T ∘L T.adjoint - (l : 𝕜) • (1 : H →L[𝕜] H) =
            (1 - (l : 𝕜)) • 1 + T ∘L T.adjoint := by
          rw [sub_smul, one_smul]
          abel
        rw [hsub, add_comp, smul_add, smul_comp, one_comp_clm, smul_smul]
      rw [hexp] at haa'
      rw [add_smul, one_smul, ← add_assoc]
      exact haa'
    have hc1 : ((l - 1 : ℝ) : 𝕜) * (1 - (l : 𝕜)) = -(((l - 1) ^ 2 : ℝ) : 𝕜) := by
      push_cast
      ring
    have hc2 : ((l - 1 : ℝ) : 𝕜) + 1 = (l : 𝕜) := by
      push_cast
      ring
    rw [hc1, hc2, neg_smul, add_comm, ← sub_eq_add_neg] at h1
    simpa only [sub_comp, smul_comp, one_comp_clm] using h1
  have hcomb' := congrArg (fun N ↦ ((1 / (l - 1) : ℝ) : 𝕜) • N) hcomb
  simp only [smul_smul] at hcomb'
  have hc_rhs : ((1 / (l - 1) : ℝ) : 𝕜) * ((l - 1 : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_mul, one_div_mul_cancel hl1_ne, RCLike.ofReal_one]
  rw [hc_rhs, one_smul] at hcomb'
  have hs1 : ((1 / (l - 1) : ℝ) : 𝕜) * (l : 𝕜) = ((l / (l - 1) : ℝ) : 𝕜) := by
    rw [← RCLike.ofReal_mul]
    congr 1
    field_simp [hl1_ne]
  have hs2 : ((1 / (l - 1) : ℝ) : 𝕜) * (((l - 1) ^ 2 : ℝ) : 𝕜) =
      (((l - 1) ^ 2 / l : ℝ) : 𝕜) * ((l / (l - 1) : ℝ) : 𝕜) := by
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
    congr 1
    field_simp [hl_ne, hl1_ne]
  have hfactor : ((1 / (l - 1) : ℝ) : 𝕜) •
      (((l : 𝕜) • (T ∘L T.adjoint) - (((l - 1) ^ 2 : ℝ) : 𝕜) • 1) ∘L A) =
      (T ∘L T.adjoint - (((l - 1) ^ 2 / l : ℝ) : 𝕜) • 1) ∘L
        (((l / (l - 1) : ℝ) : 𝕜) • A) := by
    simp only [sub_comp, smul_comp, comp_smul, one_comp_clm, smul_sub, smul_smul, hs1, hs2]
    rw [mul_comm]
  rwa [← hfactor]

private lemma backward_block_linA {T M : H →L[𝕜] H} {l : ℝ} (hl0 : 0 < l) (hl1 : l ≠ 1)
    (hTM : (T ∘L T.adjoint - (((l - 1) ^ 2 / l : ℝ) : 𝕜) • 1) ∘L M = 1) :
    let A : H →L[𝕜] H := (((l - 1) / l : ℝ) : 𝕜) • M
    ((1 - l : ℝ) : 𝕜) • A + ((l / (l - 1) : ℝ) : 𝕜) • (T ∘L T.adjoint ∘L A) = 1 := by
  intro A
  have hl_ne : l ≠ 0 := hl0.ne'
  have hl1_ne : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  have hTTM : T ∘L T.adjoint ∘L M - (((l - 1) ^ 2 / l : ℝ) : 𝕜) • M = 1 := by
    simpa only [sub_comp, smul_comp, one_comp_clm, comp_assoc] using hTM
  have h1 : ((1 - l : ℝ) : 𝕜) • A = -((((l - 1) ^ 2 / l : ℝ) : 𝕜) • M) := by
    dsimp only [A]
    rw [smul_smul, ← neg_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_neg]
    congr 2
    field_simp [hl_ne]
    ring
  have h2 : ((l / (l - 1) : ℝ) : 𝕜) • (T ∘L T.adjoint ∘L A) = T ∘L T.adjoint ∘L M := by
    dsimp only [A]
    rw [comp_smul, comp_smul, smul_smul, ← RCLike.ofReal_mul]
    have hc : (l / (l - 1)) * ((l - 1) / l) = 1 := by
      rw [div_mul_div_cancel₀ hl1_ne, div_self hl_ne]
    rw [hc, RCLike.ofReal_one, one_smul]
  rw [h1, h2, neg_add_eq_sub]
  exact hTTM

omit [CompleteSpace H] in
private lemma one_add_sub_ofReal_smul_one (M : H →L[𝕜] H) (l : ℝ) :
    1 + M - (l : 𝕜) • (1 : H →L[𝕜] H) = ((1 - l : ℝ) : 𝕜) • 1 + M := by
  rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
  abel

private lemma one_add_inv_sub_one {l : ℝ} (hl1 : l ≠ 1) :
    (1 : 𝕜) + ((1 / (l - 1) : ℝ) : 𝕜) = ((l / (l - 1) : ℝ) : 𝕜) := by
  have hl1_ne : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  rw [← RCLike.ofReal_one, ← RCLike.ofReal_add]
  congr 1
  field_simp [hl1_ne]
  ring

private lemma backward_block_11 {V T A X : H →L[𝕜] H} (hV : Isometry V)
    {l : ℝ} (hl1 : l ≠ 1)
    (hXadj : X.adjoint = ((1 / (l - 1) : ℝ) : 𝕜) • (V ∘L T.adjoint ∘L A))
    (hlinA : ((1 - l : ℝ) : 𝕜) • A + ((l / (l - 1) : ℝ) : 𝕜) • (T ∘L T.adjoint ∘L A) = 1) :
    (1 + T ∘L T.adjoint - (l : 𝕜) • 1) ∘L A + (T ∘L V.adjoint) ∘L X.adjoint = 1 := by
  have hVadjV : V.adjoint ∘L V = 1 := adjoint_comp_self_of_isometry hV
  have hTVX : (T ∘L V.adjoint) ∘L X.adjoint =
      ((1 / (l - 1) : ℝ) : 𝕜) • (T ∘L T.adjoint ∘L A) := by
    rw [hXadj, comp_smul, comp_assoc, ← comp_assoc V.adjoint V, hVadjV, one_comp_clm]
  rw [one_add_sub_ofReal_smul_one, add_comp, smul_comp, one_comp_clm, hTVX, comp_assoc, add_assoc]
  conv_lhs =>
    rhs
    lhs
    rw [← one_smul 𝕜 (T ∘L T.adjoint ∘L A)]
  rw [← add_smul, one_add_inv_sub_one hl1]
  exact hlinA

private lemma backward_block_12 {V T A : H →L[𝕜] H} (hV : Isometry V)
    {l : ℝ} (hl1 : l ≠ 1)
    (hlinA : ((1 - l : ℝ) : 𝕜) • A + ((l / (l - 1) : ℝ) : 𝕜) • (T ∘L T.adjoint ∘L A) = 1) :
    let X : H →L[𝕜] H := ((1 / (l - 1) : ℝ) : 𝕜) • (A ∘L T ∘L V.adjoint)
    let B : H →L[𝕜] H :=
      ((1 / (l - 1) : ℝ) : 𝕜) • (V ∘L T.adjoint ∘L X - V ∘L V.adjoint) -
        ((1 / l : ℝ) : 𝕜) • (1 - V ∘L V.adjoint)
    (1 + T ∘L T.adjoint - (l : 𝕜) • 1) ∘L X + (T ∘L V.adjoint) ∘L B = 0 := by
  intro X B
  have hVadjV : V.adjoint ∘L V = 1 := adjoint_comp_self_of_isometry hV
  have hVB : V.adjoint ∘L B = ((1 / (l - 1) : ℝ) : 𝕜) • (T.adjoint ∘L X - V.adjoint) := by
    dsimp only [B]
    simp only [comp_sub, comp_smul, comp_one_clm, ← comp_assoc V.adjoint V, hVadjV,
      one_comp_clm, sub_self, smul_zero, sub_zero]
  have hTVB : (T ∘L V.adjoint) ∘L B =
      ((1 / (l - 1) : ℝ) : 𝕜) • ((T ∘L T.adjoint) ∘L X - T ∘L V.adjoint) := by
    rw [comp_assoc, hVB]
    simp only [comp_smul, comp_sub, comp_assoc]
  rw [one_add_sub_ofReal_smul_one, add_comp, smul_comp, one_comp_clm, hTVB]
  have hX1 : ((1 - l : ℝ) : 𝕜) • X =
      ((1 / (l - 1) : ℝ) : 𝕜) • ((((1 - l : ℝ) : 𝕜) • A) ∘L T ∘L V.adjoint) := by
    dsimp only [X]
    simp only [smul_smul, smul_comp, mul_comm]
  have hX2 : (T ∘L T.adjoint) ∘L X +
      ((1 / (l - 1) : ℝ) : 𝕜) • ((T ∘L T.adjoint) ∘L X) =
      ((1 / (l - 1) : ℝ) : 𝕜) •
        ((((l / (l - 1) : ℝ) : 𝕜) • (T ∘L T.adjoint ∘L A)) ∘L T ∘L V.adjoint) := by
    conv_lhs =>
      lhs
      rw [← one_smul 𝕜 ((T ∘L T.adjoint) ∘L X)]
    rw [← add_smul, one_add_inv_sub_one hl1]
    dsimp only [X]
    simp only [comp_smul, smul_smul, mul_comm, smul_comp, comp_assoc]
  calc ((1 - l : ℝ) : 𝕜) • X + (T ∘L T.adjoint) ∘L X +
        ((1 / (l - 1) : ℝ) : 𝕜) • ((T ∘L T.adjoint) ∘L X - T ∘L V.adjoint)
      = ((1 - l : ℝ) : 𝕜) • X + ((T ∘L T.adjoint) ∘L X +
          ((1 / (l - 1) : ℝ) : 𝕜) • ((T ∘L T.adjoint) ∘L X)) -
          ((1 / (l - 1) : ℝ) : 𝕜) • ((1 : H →L[𝕜] H) ∘L T ∘L V.adjoint) := by
        rw [smul_sub, one_comp_clm]
        abel
    _ = ((1 / (l - 1) : ℝ) : 𝕜) •
          ((((1 - l : ℝ) : 𝕜) • A + ((l / (l - 1) : ℝ) : 𝕜) • (T ∘L T.adjoint ∘L A) - 1) ∘L
            T ∘L V.adjoint) := by
        rw [hX1, hX2, ← smul_add, ← smul_sub, ← add_comp, ← sub_comp]
    _ = 0 := by rw [hlinA, sub_self, zero_comp, smul_zero]

private lemma backward_block_21_22 {V T A X : H →L[𝕜] H} (hV : Isometry V)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≠ 1)
    (hXadj : X.adjoint = ((1 / (l - 1) : ℝ) : 𝕜) • (V ∘L T.adjoint ∘L A)) :
    let B : H →L[𝕜] H :=
      ((1 / (l - 1) : ℝ) : 𝕜) • (V ∘L T.adjoint ∘L X - V ∘L V.adjoint) -
        ((1 / l : ℝ) : 𝕜) • (1 - V ∘L V.adjoint)
    (V ∘L T.adjoint) ∘L A + (V ∘L V.adjoint - (l : 𝕜) • 1) ∘L X.adjoint = 0 ∧
      (V ∘L T.adjoint) ∘L X + (V ∘L V.adjoint - (l : 𝕜) • 1) ∘L B = 1 := by
  intro B
  have hVadjV : V.adjoint ∘L V = 1 := adjoint_comp_self_of_isometry hV
  have hl_ne : l ≠ 0 := hl0.ne'
  have hl1_ne : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  have hP_left : ∀ Z : H →L[𝕜] H,
      (V ∘L V.adjoint - (l : 𝕜) • 1) ∘L (V ∘L Z) = ((1 - l : ℝ) : 𝕜) • (V ∘L Z) := fun Z ↦ by
    rw [sub_comp, comp_assoc V, ← comp_assoc V.adjoint V, hVadjV, one_comp_clm, smul_comp,
      one_comp_clm, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
  have hc1 : (1 / (l - 1)) * (1 - l) = -1 := by field_simp [hl1_ne]; ring
  refine ⟨?_, ?_⟩
  · rw [hXadj]
    simp only [comp_smul, hP_left (T.adjoint ∘L A), smul_smul, ← RCLike.ofReal_mul]
    rw [hc1, RCLike.ofReal_neg, RCLike.ofReal_one, neg_one_smul]
    simp only [comp_assoc, add_neg_cancel]
  · have hP3 : (V ∘L V.adjoint - (l : 𝕜) • 1) ∘L (1 - V ∘L V.adjoint) =
        -(l : 𝕜) • (1 - V ∘L V.adjoint) := by
      simp only [comp_sub, sub_comp, comp_one_clm, one_comp_clm, smul_comp, comp_assoc,
        ← comp_assoc V.adjoint V, hVadjV, smul_sub, neg_smul]
      abel
    have hc2 : ((1 / l : ℝ) : 𝕜) * -(l : 𝕜) = -1 := by
      rw [← RCLike.ofReal_neg, ← RCLike.ofReal_mul]
      have : (1 / l) * -l = -1 := by field_simp [hl_ne]
      rw [this, RCLike.ofReal_neg, RCLike.ofReal_one]
    dsimp only [B]
    rw [comp_sub (V ∘L V.adjoint - (l : 𝕜) • 1), comp_smul, comp_smul,
      comp_sub (V ∘L V.adjoint - (l : 𝕜) • 1), hP_left (T.adjoint ∘L X), hP_left V.adjoint, hP3]
    simp only [smul_sub, smul_smul, ← RCLike.ofReal_mul]
    rw [hc1, hc2, RCLike.ofReal_neg, RCLike.ofReal_one]
    simp only [comp_assoc]
    norm_num

private lemma backward_block_identity {V T M : H →L[𝕜] H} (hV : Isometry V)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≠ 1) (hMsa : IsSelfAdjoint M)
    (hTM : (T ∘L T.adjoint - (((l - 1) ^ 2 / l : ℝ) : 𝕜) • 1) ∘L M = 1) :
    let A : H →L[𝕜] H := (((l - 1) / l : ℝ) : 𝕜) • M
    let X : H →L[𝕜] H := ((1 / (l - 1) : ℝ) : 𝕜) • (A ∘L T ∘L V.adjoint)
    let B : H →L[𝕜] H :=
      ((1 / (l - 1) : ℝ) : 𝕜) • (V ∘L T.adjoint ∘L X - V ∘L V.adjoint) -
        ((1 / l : ℝ) : 𝕜) • (1 - V ∘L V.adjoint)
    (foguelOp V T ∘L (foguelOp V T).adjoint - (l : 𝕜) • 1) ∘L blockOp A X (X.adjoint) B = 1 := by
  intro A X B
  have hAsa : IsSelfAdjoint A := by
    rw [isSelfAdjoint_iff', adjoint_ofReal_smul, hMsa.adjoint_eq]
  have hXadj : X.adjoint = ((1 / (l - 1) : ℝ) : 𝕜) • (V ∘L T.adjoint ∘L A) := by
    dsimp only [X]
    rw [adjoint_ofReal_smul, adjoint_comp, adjoint_comp, adjoint_adjoint, hAsa.adjoint_eq,
      comp_assoc]
  have hlinA := backward_block_linA hl0 hl1 hTM
  have h21_22 := backward_block_21_22 (T := T) (A := A) (X := X) hV hl0 hl1 hXadj
  rw [foguelOp_comp_adjoint_of_isometry hV T, ← blockOp_one, ← blockOp_smul, ← blockOp_sub,
    blockOp_comp_blockOp, blockOp_eq_iff]
  simp only [smul_zero, sub_zero]
  exact ⟨backward_block_11 hV hl1 hXadj hlinA, backward_block_12 hV hl1 hlinA,
    h21_22.1, h21_22.2⟩

/-- **Spectral correspondence for Foguel operators (Theorem 1, part 1).** For an isometry
`V : H →L[𝕜] H`, symbol `T : H →L[𝕜] H`, and real scalar `l > 0` with `l ≠ 1`, `l` belongs to the
spectrum of `foguelOp V T ∘L (foguelOp V T).adjoint` if and only if `(l - 1) ^ 2 / l` belongs to
the spectrum of `T ∘L T.adjoint`. -/
theorem spectrum_foguelOp_comp_adjoint_iff {V : H →L[𝕜] H} (hV : Isometry V)
    (T : H →L[𝕜] H) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≠ 1) :
    (l : 𝕜) ∈ spectrum 𝕜 (foguelOp V T ∘L (foguelOp V T).adjoint) ↔
      (((l - 1) ^ 2 / l : ℝ) : 𝕜) ∈ spectrum 𝕜 (T ∘L T.adjoint) := by
  rw [← not_iff_not, notMem_spectrum_iff_isUnit_sub, notMem_spectrum_iff_isUnit_sub]
  constructor
  · intro hu
    let S : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) := ↑hu.unit⁻¹
    have hRS : (foguelOp V T ∘L (foguelOp V T).adjoint - (l : 𝕜) • 1) ∘L S = 1 := by
      rw [← hu.unit_spec]
      exact hu.unit.mul_inv
    have hSsa : IsSelfAdjoint S :=
      isSelfAdjoint_right_inv (isSelfAdjoint_self_comp_adjoint_sub_ofReal (foguelOp V T) l) hRS
    have hSblock :
        S = blockOp S.blockEntry11 S.blockEntry12 S.blockEntry12.adjoint S.blockEntry22 := by
      have hentries := blockOp_blockEntries S
      rw [← hentries] at hSsa
      conv_lhs => rw [← hentries]
      rw [(isSelfAdjoint_blockOp_iff.mp hSsa).2.2, adjoint_adjoint]
    rw [hSblock, foguelOp_comp_adjoint_of_isometry hV T, ← blockOp_one, ← blockOp_smul,
      ← blockOp_sub, blockOp_comp_blockOp, blockOp_eq_iff] at hRS
    simp only [smul_zero, sub_zero] at hRS
    have hinv := forward_block_reduction hV hl0 hl1 hRS.1 hRS.2.2.1
    exact isUnit_of_comp_eq_one_of_isSelfAdjoint
      (isSelfAdjoint_self_comp_adjoint_sub_ofReal T ((l - 1) ^ 2 / l)) hinv
  · intro hu
    let M : H →L[𝕜] H := ↑hu.unit⁻¹
    have hTM : (T ∘L T.adjoint - (((l - 1) ^ 2 / l : ℝ) : 𝕜) • 1) ∘L M = 1 := by
      rw [← hu.unit_spec]
      exact hu.unit.mul_inv
    have hMsa : IsSelfAdjoint M :=
      isSelfAdjoint_right_inv (isSelfAdjoint_self_comp_adjoint_sub_ofReal T ((l - 1) ^ 2 / l)) hTM
    exact isUnit_of_comp_eq_one_of_isSelfAdjoint
      (isSelfAdjoint_self_comp_adjoint_sub_ofReal (foguelOp V T) l)
      (backward_block_identity hV hl0 hl1 hMsa hTM)

end SpectralCorrespondence

section OperatorNorm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma opNorm_self_comp_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (M : E →L[𝕜] E) :
    ‖M ∘L M.adjoint‖ = ‖M‖ ^ 2 := by
  have h := norm_adjoint_comp_self M.adjoint
  rw [adjoint_adjoint, ← sq, LinearIsometryEquiv.norm_map] at h
  exact h

private instance instNontrivialWithLpProd [Nontrivial H] : Nontrivial (WithLp 2 (H × H)) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  refine ⟨⟨WithLp.toLp 2 (x, 0), 0, fun h ↦ hx ?_⟩⟩
  exact congrArg (fun z : WithLp 2 (H × H) ↦ z.fst) h

/-- **Operator norm of a Foguel operator (Theorem 1, part 2).** On a nontrivial Hilbert space `H`,
for every isometry `V : H →L[𝕜] H` and operator `T : H →L[𝕜] H`,
`‖foguelOp V T‖ = (‖T‖ + √(‖T‖ ^ 2 + 4)) / 2`. -/
theorem opNorm_foguelOp_eq [Nontrivial H] {V : H →L[𝕜] H} (hV : Isometry V) (T : H →L[𝕜] H) :
    ‖foguelOp V T‖ = foguelNormBound ‖T‖ := by
  set r : ℝ := ‖foguelOp V T‖
  set t : ℝ := ‖T‖
  have hr1 : 1 ≤ r := one_le_opNorm_foguelOp hV T
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hnum_nonneg : 0 ≤ (r ^ 2 - 1) / r := div_nonneg (by nlinarith) hr0.le
  have ht0 : 0 ≤ t := norm_nonneg T
  have hupper : (r ^ 2 - 1) ^ 2 / r ^ 2 ≤ t ^ 2 := by
    rcases eq_or_lt_of_le hr1 with hr_eq | hr_gt
    · rw [← hr_eq]
      norm_num
      exact sq_nonneg t
    · have hr2_gt : 1 < r ^ 2 := by nlinarith
      have hr2_pos : 0 < r ^ 2 := zero_lt_one.trans hr2_gt
      have hspecR : ((r ^ 2 : ℝ) : 𝕜) ∈ spectrum 𝕜 (foguelOp V T ∘L (foguelOp V T).adjoint) :=
        opNorm_sq_mem_spectrum_self_comp_adjoint (foguelOp V T)
      have hspecT : (((r ^ 2 - 1) ^ 2 / r ^ 2 : ℝ) : 𝕜) ∈ spectrum 𝕜 (T ∘L T.adjoint) :=
        (spectrum_foguelOp_comp_adjoint_iff hV T hr2_pos hr2_gt.ne').mp hspecR
      have hnonnegT : 0 ≤ T ∘L T.adjoint :=
        nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint T)
      have hb := (spectrum_real_bounds_of_nonneg hnonnegT hspecT).2
      rwa [opNorm_self_comp_adjoint T] at hb
  have hlower : t ^ 2 ≤ (r ^ 2 - 1) ^ 2 / r ^ 2 := by
    by_cases hT0 : T = 0
    · have ht_zero : t = 0 := by simp [t, hT0]
      rw [ht_zero, zero_pow two_ne_zero]
      exact div_nonneg (sq_nonneg (r ^ 2 - 1)) (sq_nonneg r)
    · have ht_pos : 0 < t := norm_pos_iff.mpr hT0
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      obtain ⟨l, hl1, hl_eq⟩ := exists_gt_one_sq_sub_one_div_eq ht2_pos
      have hl0 : 0 < l := zero_lt_one.trans hl1
      have hspecT : ((t ^ 2 : ℝ) : 𝕜) ∈ spectrum 𝕜 (T ∘L T.adjoint) :=
        opNorm_sq_mem_spectrum_self_comp_adjoint T
      rw [← hl_eq] at hspecT
      have hspecR : ((l : ℝ) : 𝕜) ∈ spectrum 𝕜 (foguelOp V T ∘L (foguelOp V T).adjoint) :=
        (spectrum_foguelOp_comp_adjoint_iff hV T hl0 hl1.ne').mpr hspecT
      have hnonnegR : 0 ≤ foguelOp V T ∘L (foguelOp V T).adjoint :=
        nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint (foguelOp V T))
      have hb := (spectrum_real_bounds_of_nonneg hnonnegR hspecR).2
      rw [opNorm_self_comp_adjoint (foguelOp V T)] at hb
      have hr2_ge : 1 ≤ r ^ 2 := by nlinarith
      rw [← hl_eq]
      exact sq_sub_one_div_strictMonoOn.monotoneOn hl1.le hr2_ge hb
  have hsq_eq : ((r ^ 2 - 1) / r) ^ 2 = t ^ 2 := by
    have hdiv : ((r ^ 2 - 1) / r) ^ 2 = (r ^ 2 - 1) ^ 2 / r ^ 2 := by ring
    rw [hdiv]
    exact le_antisymm hupper hlower
  have hratio : (r ^ 2 - 1) / r = t := (sq_eq_sq₀ hnum_nonneg ht0).mp hsq_eq
  exact (eq_foguelNormBound_iff hr1 ht0).mp hratio

end OperatorNorm

section InvertibilityAtZeroAndOne

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Invertibility at `0` (Proposition 2, part 1).** For an isometry `V : H →L[𝕜] H` and any
operator `T : H →L[𝕜] H`, `foguelOp V T ∘L (foguelOp V T).adjoint` is invertible if and only if
`V` is unitary. -/
theorem isUnit_foguelOp_comp_adjoint_iff {V : H →L[𝕜] H} (hV : Isometry V) (T : H →L[𝕜] H) :
    IsUnit (foguelOp V T ∘L (foguelOp V T).adjoint) ↔ V ∈ unitary (H →L[𝕜] H) := by
  have hVadjV : V.adjoint ∘L V = 1 := adjoint_comp_self_of_isometry hV
  constructor
  · intro hu
    let S : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) := ↑hu.unit⁻¹
    have hRS : (foguelOp V T ∘L (foguelOp V T).adjoint) ∘L S = 1 := by
      rw [← hu.unit_spec]
      exact hu.unit.mul_inv
    rw [foguelOp_comp_adjoint_of_isometry hV T, ← blockOp_blockEntries S, blockOp_comp_blockOp,
      ← blockOp_one, blockOp_eq_iff] at hRS
    let Y : H →L[𝕜] H := T.adjoint ∘L S.blockEntry12 + V.adjoint ∘L S.blockEntry22
    have hVY : V ∘L Y = 1 := by
      dsimp only [Y]
      rw [comp_add, ← comp_assoc, ← comp_assoc]
      exact hRS.2.2.2
    have hYVadj : Y = V.adjoint := by
      calc Y = (V.adjoint ∘L V) ∘L Y := by rw [hVadjV, one_comp_clm]
        _ = V.adjoint ∘L (V ∘L Y) := (comp_assoc _ _ _).symm
        _ = V.adjoint := by rw [hVY, comp_one_clm]
    have hVVadj : V ∘L V.adjoint = 1 := by rwa [← hYVadj]
    rw [Unitary.mem_iff, star_eq_adjoint, mul_def, mul_def]
    exact ⟨hVadjV, hVVadj⟩
  · intro hVu
    rw [Unitary.mem_iff, star_eq_adjoint, mul_def, mul_def] at hVu
    let Rinv := blockOp V (-(V ∘L T ∘L V.adjoint)) 0 V.adjoint
    have hR_right : foguelOp V T ∘L Rinv = 1 := by
      rw [foguelOp_def]
      dsimp only [Rinv]
      rw [blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff]
      simp only [comp_zero, add_zero, zero_comp, zero_add, hVadjV, hVu.2, true_and, and_true]
      rw [comp_neg, ← comp_assoc, ← comp_assoc, hVadjV, one_comp_clm, neg_add_cancel]
    have hR_left : Rinv ∘L foguelOp V T = 1 := by
      rw [foguelOp_def]
      dsimp only [Rinv]
      rw [blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff]
      simp only [comp_zero, add_zero, zero_comp, zero_add, hVu.2, hVadjV, true_and, and_true]
      rw [neg_comp, comp_assoc, comp_assoc, hVadjV, comp_one_clm, add_neg_cancel]
    have huR : IsUnit (foguelOp V T) := isUnit_iff_exists.mpr ⟨Rinv, hR_right, hR_left⟩
    rw [← star_eq_adjoint, ← mul_def]
    exact huR.mul huR.star

/-- **Invertibility at `1` (Proposition 2, part 2).** For an isometry `V : H →L[𝕜] H` and any
operator `T : H →L[𝕜] H`, `foguelOp V T ∘L (foguelOp V T).adjoint - 1` is invertible if and only if
`T` is invertible. -/
theorem isUnit_foguelOp_comp_adjoint_sub_one_iff {V : H →L[𝕜] H} (hV : Isometry V)
    (T : H →L[𝕜] H) :
    IsUnit (foguelOp V T ∘L (foguelOp V T).adjoint - 1) ↔ IsUnit T := by
  have hVadjV : V.adjoint ∘L V = 1 := adjoint_comp_self_of_isometry hV
  constructor
  · intro hu
    let S : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) := ↑hu.unit⁻¹
    have hRS : (foguelOp V T ∘L (foguelOp V T).adjoint - 1) ∘L S = 1 := by
      rw [← hu.unit_spec]
      exact hu.unit.mul_inv
    rw [foguelOp_comp_adjoint_of_isometry hV T, ← blockOp_one, ← blockOp_sub,
      ← blockOp_blockEntries S, blockOp_comp_blockOp, blockOp_eq_iff] at hRS
    simp only [sub_zero, add_sub_cancel_left] at hRS
    let Y : H →L[𝕜] H := T.adjoint ∘L S.blockEntry11 + V.adjoint ∘L S.blockEntry21
    have hright : T ∘L Y = 1 := by
      dsimp only [Y]
      rw [comp_add, ← comp_assoc, ← comp_assoc]
      exact hRS.1
    have hTX : T.adjoint ∘L S.blockEntry12 = V.adjoint := by
      have h1 := congrArg (fun M ↦ V.adjoint ∘L M) hRS.2.2.2
      simp only [comp_add, comp_sub, sub_comp, one_comp_clm, comp_one_clm, comp_assoc,
        ← comp_assoc V.adjoint V, hVadjV, sub_self, add_zero] at h1
      exact h1
    have hleft : (S.blockEntry12 ∘L V).adjoint ∘L T = 1 := by
      have h1 : T.adjoint ∘L (S.blockEntry12 ∘L V) = 1 := by
        rw [← comp_assoc, hTX, hVadjV]
      have h2 := congrArg ContinuousLinearMap.adjoint h1
      rwa [adjoint_comp, adjoint_adjoint, adjoint_one] at h2
    have hY_eq : (S.blockEntry12 ∘L V).adjoint = Y :=
      left_inv_eq_right_inv (by simpa only [mul_def] using hleft)
        (by simpa only [mul_def] using hright)
    exact isUnit_iff_exists.mpr ⟨Y, hright, hY_eq ▸ hleft⟩
  · intro huT
    let Z : H →L[𝕜] H := ↑huT.unit⁻¹
    have hTZ : T ∘L Z = 1 := by
      rw [← huT.unit_spec]
      exact huT.unit.mul_inv
    have hZT : Z ∘L T = 1 := by
      rw [← huT.unit_spec]
      exact huT.unit.inv_mul
    have hTadjZadj : T.adjoint ∘L Z.adjoint = 1 := by
      have h := congrArg ContinuousLinearMap.adjoint hZT
      rwa [adjoint_comp, adjoint_one] at h
    let X : H →L[𝕜] H := Z.adjoint ∘L V.adjoint
    have hXadj : X.adjoint = V ∘L Z := by
      simp only [X, adjoint_comp, adjoint_adjoint]
    have hcomp :
        (foguelOp V T ∘L (foguelOp V T).adjoint - 1) ∘L blockOp 0 X (X.adjoint) (-1) = 1 := by
      rw [foguelOp_comp_adjoint_of_isometry hV T, ← blockOp_one, ← blockOp_sub,
        blockOp_comp_blockOp, blockOp_eq_iff]
      simp only [sub_zero, add_sub_cancel_left, comp_zero, zero_add, comp_neg, comp_one_clm,
        comp_assoc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hXadj, ← comp_assoc V.adjoint V, hVadjV, one_comp_clm, hTZ]
      · dsimp only [X]
        rw [← comp_assoc T.adjoint Z.adjoint, hTadjZadj, one_comp_clm, add_neg_cancel]
      · rw [hXadj, sub_comp, one_comp_clm, comp_assoc V, ← comp_assoc V.adjoint V, hVadjV,
          one_comp_clm, sub_self]
      · dsimp only [X]
        rw [← comp_assoc T.adjoint Z.adjoint, hTadjZadj, one_comp_clm]
        abel
    have hsa : IsSelfAdjoint (foguelOp V T ∘L (foguelOp V T).adjoint - 1) := by
      simpa only [RCLike.ofReal_one, one_smul] using
        isSelfAdjoint_self_comp_adjoint_sub_ofReal (foguelOp V T) 1
    exact isUnit_of_comp_eq_one_of_isSelfAdjoint hsa hcomp

end InvertibilityAtZeroAndOne

end Papers.arxiv_1206_6725
