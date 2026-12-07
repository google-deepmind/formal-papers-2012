module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fapeng Du and Yifeng Xue,
"Perturbation analysis of $A_{T,S}^{(2)}$ on Hilbert spaces", arXiv:1209.1767 (v2),
https://arxiv.org/abs/1209.1767. Original paper copyright (c) 2012 Fapeng Du and Yifeng Xue,
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1209_1767.Preliminaries
public import Papers.arxiv_1209_1767.OperatorPerturbation

/-!
# Subspace Perturbation Analysis of $A_{T,S}^{(2)}$ on Hilbert Spaces

Perturbation existence theorems, explicit operator representations, and golden-ratio norm bounds
for the outer generalized inverse $A_{T,S}^{(2)}$ on complex Hilbert spaces under small gap
perturbations of the prescribed range subspace $T$, the prescribed kernel subspace $S$, and both
subspaces simultaneously, following Section 3 of Fapeng Du and Yifeng Xue, *Perturbation analysis
of $A_{T,S}^{(2)}$ on Hilbert spaces* (`arXiv:1209.1767v2`).

All paper-specific declarations live in `namespace Papers.arxiv_1209_1767`.

## Main declarations

* **Denominator positivity guards**:
  - `Papers.arxiv_1209_1767.pos_one_sub_norm_mul_sphereGap_left`:
    $0 < 1 - \|A_{T,S}^{(2)}\| \|A\| \hat\delta(T, T')$ whenever
    $\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$.
  - `Papers.arxiv_1209_1767.pos_one_sub_norm_mul_sphereGap_right`:
    $0 < 1 - \|A_{T,S}^{(2)}\| \|A\| \hat\delta(S, S')$ whenever
    $\hat\delta(S, S') < (2 + \|A\| \|A_{T,S}^{(2)}\|)^{-1}$.
  - `Papers.arxiv_1209_1767.pos_one_sub_norm_mul_add_sphereGap`:
    $0 < 1 - \|A_{T,S}^{(2)}\| \|A\| (\hat\delta(T, T') + \hat\delta(S, S'))$ whenever
    $\max\{\hat\delta(T, T'), \hat\delta(S, S')\} < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$.
* **Range-subspace perturbation from $T$ to $T'$**:
  - `Papers.arxiv_1209_1767.isUnit_one_add_perturb_left`,
    `Papers.arxiv_1209_1767.hasOuterInverseWith_of_sphereGap_left_lt`,
    `Papers.arxiv_1209_1767.outerInverseWith_perturb_left_eq`,
    `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_left_le`,
    `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_left_le_mul`,
    `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_left_lt_mul`,
    `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_left_sub_le`,
    `Papers.arxiv_1209_1767.hasOuterInverseWith_perturb_left`:
    existence, explicit Neumann-type formula, norm upper bounds, and perturbation error bound for
    $A_{T',S}^{(2)}$ when $\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$.
* **Kernel-subspace perturbation from $S$ to $S'$**:
  - `Papers.arxiv_1209_1767.isUnit_one_add_perturb_right`,
    `Papers.arxiv_1209_1767.hasOuterInverseWith_of_sphereGap_right_lt`,
    `Papers.arxiv_1209_1767.outerInverseWith_perturb_right_eq`,
    `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_right_le`,
    `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_right_sub_le`,
    `Papers.arxiv_1209_1767.hasOuterInverseWith_perturb_right`:
    existence, explicit Neumann-type formula, norm upper bound, and perturbation error bound for
    $A_{T,S'}^{(2)}$ when $\hat\delta(S, S') < (2 + \|A\| \|A_{T,S}^{(2)}\|)^{-1}$.
* **Simultaneous perturbation of $(T, S)$ to $(T', S')$**:
  - `Papers.arxiv_1209_1767.isUnit_inner_perturb_both`,
    `Papers.arxiv_1209_1767.isUnit_outer_perturb_both`,
    `Papers.arxiv_1209_1767.hasOuterInverseWith_of_max_sphereGap_lt`,
    `Papers.arxiv_1209_1767.outerInverseWith_perturb_both_eq`,
    `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_both_le`,
    `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_both_sub_le`,
    `Papers.arxiv_1209_1767.hasOuterInverseWith_perturb_subspaces`:
    existence, nested operator inverse representation, norm upper bound, and perturbation error
    bound for $A_{T',S'}^{(2)}$ when
    $\max\{\hat\delta(T, T'), \hat\delta(S, S')\} < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$.

## Source correspondence

Source file: `main.tex` (`arXiv:1209.1767v2`):
* Section 3: `Papers.arxiv_1209_1767.pos_one_sub_norm_mul_sphereGap_left`,
  `Papers.arxiv_1209_1767.isUnit_one_add_perturb_left`,
  `Papers.arxiv_1209_1767.hasOuterInverseWith_of_sphereGap_left_lt`,
  `Papers.arxiv_1209_1767.outerInverseWith_perturb_left_eq`,
  `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_left_le`,
  `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_left_sub_le`,
  `Papers.arxiv_1209_1767.hasOuterInverseWith_perturb_left`.
* Section 3: `Papers.arxiv_1209_1767.pos_one_sub_norm_mul_sphereGap_right`,
  `Papers.arxiv_1209_1767.isUnit_one_add_perturb_right`,
  `Papers.arxiv_1209_1767.hasOuterInverseWith_of_sphereGap_right_lt`,
  `Papers.arxiv_1209_1767.outerInverseWith_perturb_right_eq`,
  `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_right_le`,
  `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_right_sub_le`,
  `Papers.arxiv_1209_1767.hasOuterInverseWith_perturb_right`.
* Section 3: `Papers.arxiv_1209_1767.outerInverseWith_perturb_left_eq`.
* Section 3: `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_left_le`,
  `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_left_le_mul`,
  `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_left_lt_mul`.
* Section 3: `Papers.arxiv_1209_1767.pos_one_sub_norm_mul_add_sphereGap`,
  `Papers.arxiv_1209_1767.isUnit_inner_perturb_both`,
  `Papers.arxiv_1209_1767.isUnit_outer_perturb_both`,
  `Papers.arxiv_1209_1767.hasOuterInverseWith_of_max_sphereGap_lt`,
  `Papers.arxiv_1209_1767.outerInverseWith_perturb_both_eq`,
  `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_both_le`,
  `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_both_sub_le`,
  `Papers.arxiv_1209_1767.hasOuterInverseWith_perturb_subspaces`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1209_1767

open ContinuousLinearMap

/-! ### Denominator positivity guards under subspace-gap hypotheses -/

section DenomGuards

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- When $\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$, the denominator
$1 - \|A_{T,S}^{(2)}\| \|A\| \hat\delta(T, T')$ is strictly positive. -/
theorem pos_one_sub_norm_mul_sphereGap_left
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    0 < 1 - ‖outerInverseWith A T S‖ * ‖A‖ * sphereGap T T' := by
  set c := ‖A‖ * ‖outerInverseWith A T S‖
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq_pos : 0 < (1 + c) ^ 2 := by positivity
  have hmul : (1 + c) ^ 2 * sphereGap T T' < 1 := (lt_div_iff₀' hsq_pos).mp hgap
  have hd : 0 ≤ sphereGap T T' := sphereGap_nonneg T T'
  nlinarith [sq_nonneg c]

/-- When $\hat\delta(S, S') < (2 + \|A\| \|A_{T,S}^{(2)}\|)^{-1}$, the denominator
$1 - \|A_{T,S}^{(2)}\| \|A\| \hat\delta(S, S')$ is strictly positive. -/
theorem pos_one_sub_norm_mul_sphereGap_right
    {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hgap : sphereGap S S' < 1 / (2 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    0 < 1 - ‖outerInverseWith A T S‖ * ‖A‖ * sphereGap S S' := by
  set c := ‖A‖ * ‖outerInverseWith A T S‖
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hden_pos : 0 < 2 + c := by positivity
  have hmul : (2 + c) * sphereGap S S' < 1 := (lt_div_iff₀' hden_pos).mp hgap
  have hd : 0 ≤ sphereGap S S' := sphereGap_nonneg S S'
  nlinarith

/-- When $\max\{\hat\delta(T, T'), \hat\delta(S, S')\} < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$, the
combined denominator $1 - \|A_{T,S}^{(2)}\| \|A\| (\hat\delta(T, T') + \hat\delta(S, S'))$ is
strictly positive. -/
theorem pos_one_sub_norm_mul_add_sphereGap
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    0 < 1 - ‖outerInverseWith A T S‖ * ‖A‖ * (sphereGap T T' + sphereGap S S') := by
  set c := ‖A‖ * ‖outerInverseWith A T S‖
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq_pos : 0 < (1 + c) ^ 2 := by positivity
  have hT_lt : (1 + c) ^ 2 * sphereGap T T' < 1 :=
    (lt_div_iff₀' hsq_pos).mp ((le_max_left _ _).trans_lt hgap)
  have hS_lt : (1 + c) ^ 2 * sphereGap S S' < 1 :=
    (lt_div_iff₀' hsq_pos).mp ((le_max_right _ _).trans_lt hgap)
  have hd_nonneg : 0 ≤ sphereGap T T' + sphereGap S S' :=
    add_nonneg (sphereGap_nonneg T T') (sphereGap_nonneg S S')
  have hsum_lt : (1 + c) ^ 2 * (sphereGap T T' + sphereGap S S') < 2 := by linarith
  have hexpand :
      (1 + c) ^ 2 * (sphereGap T T' + sphereGap S S') =
        (1 + c ^ 2) * (sphereGap T T' + sphereGap S S') +
          2 * (‖outerInverseWith A T S‖ * ‖A‖ * (sphereGap T T' + sphereGap S S')) := by
    simp only [c]
    ring
  have hextra : 0 ≤ (1 + c ^ 2) * (sphereGap T T' + sphereGap S S') :=
    mul_nonneg (by positivity) hd_nonneg
  linarith

private lemma range_one_sub_eq_ker_of_idem {P : Y →L[ℂ] Y} (hP : IsIdempotentElem P) :
    (1 - P).range = P.ker := by
  have hP_comp : P ∘L P = P := hP
  ext y
  simp only [LinearMap.mem_range, coe_coe, LinearMap.mem_ker, sub_apply, one_apply_eq_self]
  refine ⟨?_, fun hy ↦ ⟨y, by rw [hy, sub_zero]⟩⟩
  rintro ⟨z, rfl⟩
  have hPz : P (P z) = P z := DFunLike.congr_fun hP_comp z
  rw [map_sub, hPz, sub_self]

private lemma sphereGap_lt_inv_one_add_of_lt_sq
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) := by
  set c := ‖A‖ * ‖outerInverseWith A T S‖
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1c_pos : 0 < 1 + c := by positivity
  have hle : 1 + c ≤ (1 + c) ^ 2 := by nlinarith
  exact hgap.trans_le (one_div_le_one_div_of_le h1c_pos hle)

end DenomGuards

section HilbertSubspacePerturbation

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-! ### Shared helper for Moore–Penrose stable perturbations -/

private lemma stablePerturbation_outer_bounds
    {A B δB : X →L[ℂ] Y} {G G' : Y →L[ℂ] X} {d : ℝ}
    (hB : IsClosed (B.range : Set Y))
    (hBmp : moorePenroseOp B = G)
    (hB'mp : moorePenroseOp (B + δB) = G')
    (hδB : ‖δB‖ ≤ ‖A‖ * d)
    (hpos : 0 < 1 - ‖G‖ * ‖A‖ * d)
    (hstab : IsStablePerturbation B δB) :
    G' =
        hilbertProj (B + δB).kerᗮ ∘L Ring.inverse (1 + G ∘L δB) ∘L
          G ∘L hilbertProj (B + δB).range ∧
      ‖G'‖ ≤ ‖G‖ / (1 - ‖G‖ * ‖A‖ * d) ∧
      ‖G' - G‖ ≤ (1 + Real.sqrt 5) / 2 * ‖G'‖ * ‖G‖ * ‖A‖ * d := by
  have hGδB_le : ‖moorePenroseOp B‖ * ‖δB‖ ≤ ‖G‖ * ‖A‖ * d := by
    rw [hBmp, mul_assoc]
    exact mul_le_mul_of_nonneg_left hδB (norm_nonneg G)
  have hδ : ‖moorePenroseOp B‖ * ‖δB‖ < 1 := by linarith
  have heq : G' =
      hilbertProj (B + δB).kerᗮ ∘L Ring.inverse (1 + G ∘L δB) ∘L
        G ∘L hilbertProj (B + δB).range := by
    have h := hstab.moorePenroseOp_eq hB hδ
    rwa [hB'mp, hBmp] at h
  have hnorm : ‖G'‖ ≤ ‖G‖ / (1 - ‖G‖ * ‖A‖ * d) := by
    have h := hstab.norm_moorePenroseOp_le hB hδ
    rw [hB'mp, hBmp] at h
    refine h.trans ?_
    exact div_le_div_of_nonneg_left (norm_nonneg G) hpos (by linarith [hBmp ▸ hGδB_le])
  have hsub : ‖G' - G‖ ≤ (1 + Real.sqrt 5) / 2 * ‖G'‖ * ‖G‖ * ‖A‖ * d := by
    have h := hstab.norm_moorePenroseOp_sub_le hB hδ
    rw [hB'mp, hBmp] at h
    have hcoef : 0 ≤ (1 + Real.sqrt 5) / 2 * ‖G'‖ * ‖G‖ := by positivity
    refine h.trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hδB hcoef
  exact ⟨heq, hnorm, hsub⟩

/-! ### Perturbation of the range subspace $T \leadsto T'$ -/

private lemma norm_perturb_left_op_le
    (A : X →L[ℂ] Y) (T T' : Submodule ℂ X) (S : Submodule ℂ Y) :
    ‖hilbertProj Sᗮ ∘L A ∘L (hilbertProj T' - hilbertProj T)‖ ≤ ‖A‖ * sphereGap T T' := by
  have hnorm_diff : ‖hilbertProj T' - hilbertProj T‖ = sphereGap T T' := by
    rw [← sphereGap_eq_norm_hilbertProj_sub, sphereGap_comm]
  calc ‖hilbertProj Sᗮ ∘L A ∘L (hilbertProj T' - hilbertProj T)‖
      ≤ ‖hilbertProj Sᗮ‖ * ‖A ∘L (hilbertProj T' - hilbertProj T)‖ := opNorm_comp_le _ _
    _ ≤ 1 * (‖A‖ * ‖hilbertProj T' - hilbertProj T‖) :=
        mul_le_mul (norm_hilbertProj_le_one Sᗮ) (opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ = ‖A‖ * sphereGap T T' := by rw [one_mul, hnorm_diff]

private lemma norm_comp_perturb_left_lt_one
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    ‖outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L (hilbertProj T' - hilbertProj T)‖ < 1 := by
  have hpos := pos_one_sub_norm_mul_sphereGap_left hgap
  have hle :
      ‖outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L (hilbertProj T' - hilbertProj T)‖ ≤
        ‖outerInverseWith A T S‖ * (‖A‖ * sphereGap T T') :=
    (opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_perturb_left_op_le A T T' S) (norm_nonneg _))
  linarith

/-- When $\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$, the operator
$I_X + A_{T,S}^{(2)} P_{S^\perp} A (P_{T'} - P_T)$ is invertible in `X →L[ℂ] X`. -/
theorem isUnit_one_add_perturb_left
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    IsUnit
      (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
        (hilbertProj T' - hilbertProj T)) :=
  isUnit_one_add_of_norm_lt_one (norm_comp_perturb_left_lt_one hgap)

/-- Range-subspace perturbation existence: for closed subspaces $S \subseteq Y$ and
$T' \subseteq X$, if $A_{T,S}^{(2)}$ exists and
$\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$, then $A_{T',S}^{(2)}$ exists. -/
theorem hasOuterInverseWith_of_sphereGap_left_lt
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hS : IsClosed (S : Set Y)) (hEx : HasOuterInverseWith A T S)
    (hT' : IsClosed (T' : Set X))
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    HasOuterInverseWith A T' S := by
  set G := outerInverseWith A T S
  set P : Y →L[ℂ] Y := A ∘L G
  have hgap1 : sphereGap T T' < 1 / (1 + ‖A‖ * ‖G‖) := sphereGap_lt_inv_one_add_of_lt_sq hgap
  have hker : A.ker ⊓ T' = ⊥ := ker_inf_eq_bot_of_sphereGap_lt A hEx hgap1
  have hAT'_closed : IsClosed ((T'.map (A : X →ₗ[ℂ] Y) : Submodule ℂ Y) : Set Y) :=
    isClosed_map_of_sphereGap_lt A hEx hT' hgap1
  have hP_idem : IsIdempotentElem P := hEx.comp_outerInverseWith_idem
  have hP_range : P.range = T.map (A : X →ₗ[ℂ] Y) := hEx.range_comp_outerInverseWith
  have h1P_range : (1 - P).range = S :=
    (range_one_sub_eq_ker_of_idem hP_idem).trans hEx.ker_comp_outerInverseWith
  set c := ‖A‖ * ‖G‖
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1c_pos : 0 < 1 + c := by positivity
  have hsq_pos : 0 < (1 + c) ^ 2 := by positivity
  have hmul_sq : (1 + c) ^ 2 * sphereGap T T' < 1 := (lt_div_iff₀' hsq_pos).mp hgap
  have hden_pos : 0 < 1 - (1 + c) * sphereGap T T' := by
    have hmul1 : (1 + c) * sphereGap T T' < 1 := (lt_div_iff₀' h1c_pos).mp hgap1
    linarith
  have hfrac_lt :
      c * sphereGap T T' / (1 - (1 + c) * sphereGap T T') < 1 / (1 + c) := by
    rw [div_lt_div_iff₀ hden_pos h1c_pos]
    nlinarith
  have hP_le : 1 + ‖P‖ ≤ 1 + c := add_le_add_right (opNorm_comp_le A G) 1
  have h1P_pos : 0 < 1 + ‖P‖ := by positivity
  have hmap_gap :
      sphereGap (T.map (A : X →ₗ[ℂ] Y)) (T'.map (A : X →ₗ[ℂ] Y)) < 1 / (1 + ‖P‖) :=
    (sphereGap_map_le A hEx hgap1).trans_lt
      (hfrac_lt.trans_le (one_div_le_one_div_of_le h1P_pos hP_le))
  have hcompl_S : IsCompl (1 - P).range (T'.map (A : X →ₗ[ℂ] Y)) :=
    (isCompl_range_one_sub_of_sphereGap_lt hP_idem hP_range hAT'_closed hmap_gap).1
  rw [h1P_range] at hcompl_S
  exact (hasOuterInverseWith_iff hT' hS).mpr ⟨hker, hcompl_S.symm⟩

private lemma perturb_left_core
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) (hT' : IsClosed (T' : Set X))
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    outerInverseWith A T' S =
        hilbertProj T' ∘L
          Ring.inverse
            (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
              (hilbertProj T' - hilbertProj T)) ∘L
          outerInverseWith A T S ∘L hilbertProj Sᗮ ∧
      ‖outerInverseWith A T' S‖ ≤
        ‖outerInverseWith A T S‖ / (1 - ‖outerInverseWith A T S‖ * ‖A‖ * sphereGap T T') ∧
      ‖outerInverseWith A T' S - outerInverseWith A T S‖ ≤
        (1 + Real.sqrt 5) / 2 * ‖outerInverseWith A T' S‖ * ‖outerInverseWith A T S‖ * ‖A‖ *
          sphereGap T T' := by
  have hEx' : HasOuterInverseWith A T' S :=
    hasOuterInverseWith_of_sphereGap_left_lt hS hEx hT' hgap
  set B : X →L[ℂ] Y := hilbertProj Sᗮ ∘L A ∘L hilbertProj T
  set δB : X →L[ℂ] Y := hilbertProj Sᗮ ∘L A ∘L (hilbertProj T' - hilbertProj T)
  have hB_add : B + δB = hilbertProj Sᗮ ∘L A ∘L hilbertProj T' := by
    ext x
    simp only [B, δB, add_apply, comp_apply, sub_apply, map_sub, add_sub_cancel]
  have hB_closed : IsClosed (B.range : Set Y) :=
    isClosed_range_hilbertProj_orthogonal_comp_comp hT hS hEx
  have hBmp : moorePenroseOp B = outerInverseWith A T S :=
    (isMoorePenroseInverseOp_outerInverseWith hT hS hEx).moorePenroseOp_eq
  have hB_range : B.range = Sᗮ := range_hilbertProj_orthogonal_comp_comp_eq hT hS hEx
  have hB'mp : moorePenroseOp (B + δB) = outerInverseWith A T' S := by
    rw [hB_add]
    exact (isMoorePenroseInverseOp_outerInverseWith hT' hS hEx').moorePenroseOp_eq
  have hB'_range : (B + δB).range = Sᗮ := by
    rw [hB_add]
    exact range_hilbertProj_orthogonal_comp_comp_eq hT' hS hEx'
  have hB'_ker_orth : (B + δB).kerᗮ = T' := by
    have : CompleteSpace T' := hT'.completeSpace_coe
    rw [hB_add, ker_hilbertProj_orthogonal_comp_comp_eq hT' hS hEx', T'.orthogonal_orthogonal]
  have hstab : IsStablePerturbation B δB := by
    rw [isStablePerturbation_iff, hB'_range, hB_range]
    exact Sᗮ.inf_orthogonal_eq_bot
  obtain ⟨heq, hnorm, hsub⟩ :=
    stablePerturbation_outer_bounds hB_closed hBmp hB'mp
      (norm_perturb_left_op_le A T T' S)
      (pos_one_sub_norm_mul_sphereGap_left hgap) hstab
  rw [hB'_ker_orth, hB'_range] at heq
  exact ⟨heq, hnorm, hsub⟩

/-- Explicit formula for $A_{T',S}^{(2)}$ under perturbation of the range subspace $T$ to $T'$:
for closed subspaces $T, T' \subseteq X$ and $S \subseteq Y$ such that $A_{T,S}^{(2)}$ exists and
$\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$,
$A_{T',S}^{(2)} = P_{T'} (I_X + A_{T,S}^{(2)} P_{S^\perp} A (P_{T'} - P_T))^{-1}
A_{T,S}^{(2)} P_{S^\perp}$. -/
theorem outerInverseWith_perturb_left_eq
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) (hT' : IsClosed (T' : Set X))
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    outerInverseWith A T' S =
      hilbertProj T' ∘L
        Ring.inverse
          (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
            (hilbertProj T' - hilbertProj T)) ∘L
        outerInverseWith A T S ∘L hilbertProj Sᗮ :=
  (perturb_left_core hT hS hEx hT' hgap).1

/-- Norm upper bound for $A_{T',S}^{(2)}$ under perturbation of the range subspace $T$ to $T'$:
$\|A_{T',S}^{(2)}\| \le \|A_{T,S}^{(2)}\| / (1 - \|A_{T,S}^{(2)}\| \|A\| \hat\delta(T, T'))$. -/
theorem norm_outerInverseWith_perturb_left_le
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) (hT' : IsClosed (T' : Set X))
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    ‖outerInverseWith A T' S‖ ≤
      ‖outerInverseWith A T S‖ / (1 - ‖outerInverseWith A T S‖ * ‖A‖ * sphereGap T T') :=
  (perturb_left_core hT hS hEx hT' hgap).2.1

/-- Multiplier norm bound for $A_{T',S}^{(2)}$ under $\hat\delta(T, T') <
(1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$:
$\|A_{T',S}^{(2)}\| \le \|A_{T,S}^{(2)}\| (1 + \|A\| \|A_{T,S}^{(2)}\|)$. -/
theorem norm_outerInverseWith_perturb_left_le_mul
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) (hT' : IsClosed (T' : Set X))
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    ‖outerInverseWith A T' S‖ ≤
      ‖outerInverseWith A T S‖ * (1 + ‖A‖ * ‖outerInverseWith A T S‖) := by
  set G := outerInverseWith A T S
  set c := ‖A‖ * ‖G‖
  have hgap1 : sphereGap T T' < 1 / (1 + c) := sphereGap_lt_inv_one_add_of_lt_sq hgap
  have hpos : 0 < 1 - ‖G‖ * ‖A‖ * sphereGap T T' := pos_one_sub_norm_mul_sphereGap_left hgap
  have h1c_pos : 0 < 1 + c := by positivity
  have hmul : (1 + c) * sphereGap T T' ≤ 1 := ((lt_div_iff₀' h1c_pos).mp hgap1).le
  have hinv : 1 / (1 + c) ≤ 1 - ‖G‖ * ‖A‖ * sphereGap T T' := by
    rw [div_le_iff₀ h1c_pos]
    have hc_nonneg : 0 ≤ c := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hd_nonneg : 0 ≤ sphereGap T T' := sphereGap_nonneg T T'
    have heq : ‖G‖ * ‖A‖ = c := mul_comm _ _
    rw [heq]
    nlinarith
  refine (norm_outerInverseWith_perturb_left_le hT hS hEx hT' hgap).trans ?_
  rw [div_le_iff₀ hpos]
  have hprod : 1 ≤ (1 + c) * (1 - ‖G‖ * ‖A‖ * sphereGap T T') := (div_le_iff₀' h1c_pos).mp hinv
  have hG_nonneg : 0 ≤ ‖G‖ := norm_nonneg G
  nlinarith

/-- Strict multiplier norm bound for $A_{T',S}^{(2)}$ when $T \ne \{0\}$ and
$\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$:
$\|A_{T',S}^{(2)}\| < \|A_{T,S}^{(2)}\| (1 + \|A\| \|A_{T,S}^{(2)}\|)$. -/
theorem norm_outerInverseWith_perturb_left_lt_mul
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) (hT' : IsClosed (T' : Set X))
    (hTne : T ≠ ⊥)
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    ‖outerInverseWith A T' S‖ <
      ‖outerInverseWith A T S‖ * (1 + ‖A‖ * ‖outerInverseWith A T S‖) := by
  set G := outerInverseWith A T S
  set c := ‖A‖ * ‖G‖
  have hc1 : 1 ≤ c := hEx.one_le_norm_mul_norm_outerInverseWith hTne
  have hG_pos : 0 < ‖G‖ := by
    by_contra hle
    have hG0 : ‖G‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg G)
    have hc0 : c = 0 := by simp [c, hG0]
    linarith
  have hgap1 : sphereGap T T' < 1 / (1 + c) := sphereGap_lt_inv_one_add_of_lt_sq hgap
  have hpos : 0 < 1 - ‖G‖ * ‖A‖ * sphereGap T T' := pos_one_sub_norm_mul_sphereGap_left hgap
  have h1c_pos : 0 < 1 + c := by positivity
  have hmul : (1 + c) * sphereGap T T' < 1 := (lt_div_iff₀' h1c_pos).mp hgap1
  have hprod : 1 < (1 + c) * (1 - ‖G‖ * ‖A‖ * sphereGap T T') := by
    have heq : ‖G‖ * ‖A‖ = c := mul_comm _ _
    rw [heq]
    have hd_nonneg : 0 ≤ sphereGap T T' := sphereGap_nonneg T T'
    nlinarith
  refine (norm_outerInverseWith_perturb_left_le hT hS hEx hT' hgap).trans_lt ?_
  rw [div_lt_iff₀ hpos]
  nlinarith

/-- Golden-ratio perturbation bound for $A_{T',S}^{(2)} - A_{T,S}^{(2)}$ under perturbation of $T$
to $T'$:
$\|A_{T',S}^{(2)} - A_{T,S}^{(2)}\| \le \frac{1 + \sqrt{5}}{2} \|A_{T',S}^{(2)}\|
\|A_{T,S}^{(2)}\| \|A\| \hat\delta(T, T')$. -/
theorem norm_outerInverseWith_perturb_left_sub_le
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) (hT' : IsClosed (T' : Set X))
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    ‖outerInverseWith A T' S - outerInverseWith A T S‖ ≤
      (1 + Real.sqrt 5) / 2 * ‖outerInverseWith A T' S‖ * ‖outerInverseWith A T S‖ * ‖A‖ *
        sphereGap T T' :=
  (perturb_left_core hT hS hEx hT' hgap).2.2

/-- Bundled range-subspace perturbation theorem for $A_{T,S}^{(2)}$: for closed subspaces
$T, T' \subseteq X$ and $S \subseteq Y$ such that $A_{T,S}^{(2)}$ exists and
$\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$, $A_{T',S}^{(2)}$ exists,
$I_X + A_{T,S}^{(2)} P_{S^\perp} A (P_{T'} - P_T)$ is invertible,
$1 - \|A_{T,S}^{(2)}\| \|A\| \hat\delta(T, T') > 0$, and $A_{T',S}^{(2)}$ satisfies the explicit
formula and norm bounds. -/
theorem hasOuterInverseWith_perturb_left
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) (hT' : IsClosed (T' : Set X))
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    HasOuterInverseWith A T' S ∧
      IsUnit
        (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
          (hilbertProj T' - hilbertProj T)) ∧
      outerInverseWith A T' S =
        hilbertProj T' ∘L
          Ring.inverse
            (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
              (hilbertProj T' - hilbertProj T)) ∘L
          outerInverseWith A T S ∘L hilbertProj Sᗮ ∧
      0 < 1 - ‖outerInverseWith A T S‖ * ‖A‖ * sphereGap T T' ∧
      ‖outerInverseWith A T' S‖ ≤
        ‖outerInverseWith A T S‖ / (1 - ‖outerInverseWith A T S‖ * ‖A‖ * sphereGap T T') ∧
      ‖outerInverseWith A T' S - outerInverseWith A T S‖ ≤
        (1 + Real.sqrt 5) / 2 * ‖outerInverseWith A T' S‖ * ‖outerInverseWith A T S‖ * ‖A‖ *
          sphereGap T T' := by
  obtain ⟨heq, hnorm, hsub⟩ := perturb_left_core hT hS hEx hT' hgap
  exact ⟨hasOuterInverseWith_of_sphereGap_left_lt hS hEx hT' hgap,
    isUnit_one_add_perturb_left hgap, heq,
    pos_one_sub_norm_mul_sphereGap_left hgap, hnorm, hsub⟩

/-! ### Perturbation of the kernel subspace $S \leadsto S'$ -/

private lemma norm_perturb_right_op_le
    (A : X →L[ℂ] Y) (T : Submodule ℂ X) (S S' : Submodule ℂ Y) :
    ‖(hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T‖ ≤ ‖A‖ * sphereGap S S' := by
  have hnorm_diff : ‖hilbertProj S'ᗮ - hilbertProj Sᗮ‖ = sphereGap S S' := by
    rw [norm_hilbertProj_orthogonal_sub, sphereGap_comm]
  calc ‖(hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T‖
      ≤ ‖hilbertProj S'ᗮ - hilbertProj Sᗮ‖ * ‖A ∘L hilbertProj T‖ := opNorm_comp_le _ _
    _ ≤ sphereGap S S' * (‖A‖ * ‖hilbertProj T‖) := by
        rw [hnorm_diff]
        exact mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (sphereGap_nonneg S S')
    _ ≤ sphereGap S S' * (‖A‖ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_hilbertProj_le_one T) (norm_nonneg _))
          (sphereGap_nonneg S S')
    _ = ‖A‖ * sphereGap S S' := by ring

private lemma norm_comp_perturb_right_lt_one
    {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hgap : sphereGap S S' < 1 / (2 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    ‖outerInverseWith A T S ∘L (hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T‖ < 1 := by
  have hpos := pos_one_sub_norm_mul_sphereGap_right hgap
  have hle :
      ‖outerInverseWith A T S ∘L (hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T‖ ≤
        ‖outerInverseWith A T S‖ * (‖A‖ * sphereGap S S') :=
    (opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_perturb_right_op_le A T S S') (norm_nonneg _))
  linarith

/-- When $\hat\delta(S, S') < (2 + \|A\| \|A_{T,S}^{(2)}\|)^{-1}$, the operator
$I_X + A_{T,S}^{(2)} (P_{(S')^\perp} - P_{S^\perp}) A P_T$ is invertible in `X →L[ℂ] X`. -/
theorem isUnit_one_add_perturb_right
    {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hgap : sphereGap S S' < 1 / (2 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    IsUnit
      (1 + outerInverseWith A T S ∘L (hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L
        hilbertProj T) :=
  isUnit_one_add_of_norm_lt_one (norm_comp_perturb_right_lt_one hgap)

/-- Kernel-subspace perturbation existence: for closed subspaces $T \subseteq X$ and
$S' \subseteq Y$, if $A_{T,S}^{(2)}$ exists and
$\hat\delta(S, S') < (2 + \|A\| \|A_{T,S}^{(2)}\|)^{-1}$, then $A_{T,S'}^{(2)}$ exists. -/
theorem hasOuterInverseWith_of_sphereGap_right_lt
    {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hEx : HasOuterInverseWith A T S)
    (hS' : IsClosed (S' : Set Y))
    (hgap : sphereGap S S' < 1 / (2 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    HasOuterInverseWith A T S' := by
  set G := outerInverseWith A T S
  set P : Y →L[ℂ] Y := A ∘L G
  set Q : Y →L[ℂ] Y := 1 - P
  have hP_idem : IsIdempotentElem P := hEx.comp_outerInverseWith_idem
  have hQ_idem : IsIdempotentElem Q := hP_idem.one_sub
  have hQ_range : Q.range = S :=
    (range_one_sub_eq_ker_of_idem hP_idem).trans hEx.ker_comp_outerInverseWith
  have h1Q_range : (1 - Q).range = T.map (A : X →ₗ[ℂ] Y) := by
    rw [show 1 - Q = P from sub_sub_self 1 P]
    exact hEx.range_comp_outerInverseWith
  have hQ_norm : 1 + ‖Q‖ ≤ 2 + ‖A‖ * ‖G‖ := by
    have h1 : ‖Q‖ ≤ 1 + ‖A‖ * ‖G‖ :=
      (norm_sub_le (1 : Y →L[ℂ] Y) P).trans (add_le_add norm_id_le (opNorm_comp_le A G))
    linarith
  have h1Q_pos : 0 < 1 + ‖Q‖ := by positivity
  have hgapQ : sphereGap S S' < 1 / (1 + ‖Q‖) :=
    hgap.trans_le (one_div_le_one_div_of_le h1Q_pos hQ_norm)
  have hcompl : IsCompl (1 - Q).range S' :=
    (isCompl_range_one_sub_of_sphereGap_lt hQ_idem hQ_range hS' hgapQ).1
  rw [h1Q_range] at hcompl
  exact (hasOuterInverseWith_iff hT hS').mpr
    ⟨hEx.isOuterInverseWith_outerInverseWith.ker_inf_eq_bot, hcompl⟩

private lemma perturb_right_core
    {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) (hS' : IsClosed (S' : Set Y))
    (hgap : sphereGap S S' < 1 / (2 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    outerInverseWith A T S' =
        hilbertProj T ∘L
          Ring.inverse
            (1 + outerInverseWith A T S ∘L (hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L
              hilbertProj T) ∘L
          outerInverseWith A T S ∘L hilbertProj S'ᗮ ∧
      ‖outerInverseWith A T S'‖ ≤
        ‖outerInverseWith A T S‖ / (1 - ‖outerInverseWith A T S‖ * ‖A‖ * sphereGap S S') ∧
      ‖outerInverseWith A T S' - outerInverseWith A T S‖ ≤
        (1 + Real.sqrt 5) / 2 * ‖outerInverseWith A T S'‖ * ‖outerInverseWith A T S‖ * ‖A‖ *
          sphereGap S S' := by
  have hEx' : HasOuterInverseWith A T S' :=
    hasOuterInverseWith_of_sphereGap_right_lt hT hEx hS' hgap
  set B : X →L[ℂ] Y := hilbertProj Sᗮ ∘L A ∘L hilbertProj T
  set δB : X →L[ℂ] Y := (hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T
  have hB_add : B + δB = hilbertProj S'ᗮ ∘L A ∘L hilbertProj T := by
    ext x
    simp only [B, δB, add_apply, comp_apply, sub_apply, add_sub_cancel]
  have hB_closed : IsClosed (B.range : Set Y) :=
    isClosed_range_hilbertProj_orthogonal_comp_comp hT hS hEx
  have hBmp : moorePenroseOp B = outerInverseWith A T S :=
    (isMoorePenroseInverseOp_outerInverseWith hT hS hEx).moorePenroseOp_eq
  have hB_ker : B.ker = Tᗮ := ker_hilbertProj_orthogonal_comp_comp_eq hT hS hEx
  have hB'mp : moorePenroseOp (B + δB) = outerInverseWith A T S' := by
    rw [hB_add]
    exact (isMoorePenroseInverseOp_outerInverseWith hT hS' hEx').moorePenroseOp_eq
  have hB'_range : (B + δB).range = S'ᗮ := by
    rw [hB_add]
    exact range_hilbertProj_orthogonal_comp_comp_eq hT hS' hEx'
  have hB'_ker_orth : (B + δB).kerᗮ = T := by
    have : CompleteSpace T := hT.completeSpace_coe
    rw [hB_add, ker_hilbertProj_orthogonal_comp_comp_eq hT hS' hEx', T.orthogonal_orthogonal]
  have hpos : 0 < 1 - ‖outerInverseWith A T S‖ * ‖A‖ * sphereGap S S' :=
    pos_one_sub_norm_mul_sphereGap_right hgap
  have hδ : ‖moorePenroseOp B‖ * ‖δB‖ < 1 := by
    have hle : ‖moorePenroseOp B‖ * ‖δB‖ ≤ ‖outerInverseWith A T S‖ * (‖A‖ * sphereGap S S') := by
      rw [hBmp]
      exact mul_le_mul_of_nonneg_left (norm_perturb_right_op_le A T S S') (norm_nonneg _)
    linarith
  have hstab : IsStablePerturbation B δB := by
    rw [isStablePerturbation_iff_ker_orthogonal_inf_ker_eq_bot hB_closed hδ, hB'_ker_orth, hB_ker]
    exact T.inf_orthogonal_eq_bot
  obtain ⟨heq, hnorm, hsub⟩ :=
    stablePerturbation_outer_bounds hB_closed hBmp hB'mp
      (norm_perturb_right_op_le A T S S') hpos hstab
  rw [hB'_ker_orth, hB'_range] at heq
  exact ⟨heq, hnorm, hsub⟩

/-- Explicit formula for $A_{T,S'}^{(2)}$ under perturbation of the kernel subspace $S$ to $S'$:
for closed subspaces $T \subseteq X$ and $S, S' \subseteq Y$ such that $A_{T,S}^{(2)}$ exists and
$\hat\delta(S, S') < (2 + \|A\| \|A_{T,S}^{(2)}\|)^{-1}$,
$A_{T,S'}^{(2)} = P_T (I_X + A_{T,S}^{(2)} (P_{(S')^\perp} - P_{S^\perp}) A P_T)^{-1}
A_{T,S}^{(2)} P_{(S')^\perp}$. -/
theorem outerInverseWith_perturb_right_eq
    {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) (hS' : IsClosed (S' : Set Y))
    (hgap : sphereGap S S' < 1 / (2 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    outerInverseWith A T S' =
      hilbertProj T ∘L
        Ring.inverse
          (1 + outerInverseWith A T S ∘L (hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L
            hilbertProj T) ∘L
        outerInverseWith A T S ∘L hilbertProj S'ᗮ :=
  (perturb_right_core hT hS hEx hS' hgap).1

/-- Norm upper bound for $A_{T,S'}^{(2)}$ under perturbation of the kernel subspace $S$ to $S'$:
$\|A_{T,S'}^{(2)}\| \le \|A_{T,S}^{(2)}\| / (1 - \|A_{T,S}^{(2)}\| \|A\| \hat\delta(S, S'))$. -/
theorem norm_outerInverseWith_perturb_right_le
    {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) (hS' : IsClosed (S' : Set Y))
    (hgap : sphereGap S S' < 1 / (2 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    ‖outerInverseWith A T S'‖ ≤
      ‖outerInverseWith A T S‖ / (1 - ‖outerInverseWith A T S‖ * ‖A‖ * sphereGap S S') :=
  (perturb_right_core hT hS hEx hS' hgap).2.1

/-- Golden-ratio perturbation bound for $A_{T,S'}^{(2)} - A_{T,S}^{(2)}$ under perturbation of $S$
to $S'$:
$\|A_{T,S'}^{(2)} - A_{T,S}^{(2)}\| \le \frac{1 + \sqrt{5}}{2} \|A_{T,S'}^{(2)}\|
\|A_{T,S}^{(2)}\| \|A\| \hat\delta(S, S')$. -/
theorem norm_outerInverseWith_perturb_right_sub_le
    {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) (hS' : IsClosed (S' : Set Y))
    (hgap : sphereGap S S' < 1 / (2 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    ‖outerInverseWith A T S' - outerInverseWith A T S‖ ≤
      (1 + Real.sqrt 5) / 2 * ‖outerInverseWith A T S'‖ * ‖outerInverseWith A T S‖ * ‖A‖ *
        sphereGap S S' :=
  (perturb_right_core hT hS hEx hS' hgap).2.2

/-- Bundled kernel-subspace perturbation theorem for $A_{T,S}^{(2)}$: for closed subspaces
$T \subseteq X$ and $S, S' \subseteq Y$ such that $A_{T,S}^{(2)}$ exists and
$\hat\delta(S, S') < (2 + \|A\| \|A_{T,S}^{(2)}\|)^{-1}$, $A_{T,S'}^{(2)}$ exists,
$I_X + A_{T,S}^{(2)} (P_{(S')^\perp} - P_{S^\perp}) A P_T$ is invertible,
$1 - \|A_{T,S}^{(2)}\| \|A\| \hat\delta(S, S') > 0$, and $A_{T,S'}^{(2)}$ satisfies the explicit
formula and norm bounds. -/
theorem hasOuterInverseWith_perturb_right
    {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hS : IsClosed (S : Set Y))
    (hEx : HasOuterInverseWith A T S) (hS' : IsClosed (S' : Set Y))
    (hgap : sphereGap S S' < 1 / (2 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    HasOuterInverseWith A T S' ∧
      IsUnit
        (1 + outerInverseWith A T S ∘L (hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L
          hilbertProj T) ∧
      outerInverseWith A T S' =
        hilbertProj T ∘L
          Ring.inverse
            (1 + outerInverseWith A T S ∘L (hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L
              hilbertProj T) ∘L
          outerInverseWith A T S ∘L hilbertProj S'ᗮ ∧
      0 < 1 - ‖outerInverseWith A T S‖ * ‖A‖ * sphereGap S S' ∧
      ‖outerInverseWith A T S'‖ ≤
        ‖outerInverseWith A T S‖ / (1 - ‖outerInverseWith A T S‖ * ‖A‖ * sphereGap S S') ∧
      ‖outerInverseWith A T S' - outerInverseWith A T S‖ ≤
        (1 + Real.sqrt 5) / 2 * ‖outerInverseWith A T S'‖ * ‖outerInverseWith A T S‖ * ‖A‖ *
          sphereGap S S' := by
  obtain ⟨heq, hnorm, hsub⟩ := perturb_right_core hT hS hEx hS' hgap
  exact ⟨hasOuterInverseWith_of_sphereGap_right_lt hT hEx hS' hgap,
    isUnit_one_add_perturb_right hgap, heq,
    pos_one_sub_norm_mul_sphereGap_right hgap, hnorm, hsub⟩

/-! ### Simultaneous perturbation of $(T, S)$ to $(T', S')$ -/

/-- When $\max\{\hat\delta(T, T'), \hat\delta(S, S')\} < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$, the
inner operator $I_X + A_{T,S}^{(2)} P_{S^\perp} A (P_{T'} - P_T)$ is invertible in `X →L[ℂ] X`. -/
theorem isUnit_inner_perturb_both
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    IsUnit
      (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
        (hilbertProj T' - hilbertProj T)) :=
  isUnit_one_add_perturb_left ((le_max_left _ _).trans_lt hgap)

/-- When $\max\{\hat\delta(T, T'), \hat\delta(S, S')\} < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$, the
outer operator
$I_X + P_{T'} (I_X + A_{T,S}^{(2)} P_{S^\perp} A (P_{T'} - P_T))^{-1} A_{T,S}^{(2)}
(P_{S^\perp} P_{(S')^\perp} - P_{S^\perp}) A P_{T'}$ is invertible in `X →L[ℂ] X`. -/
theorem isUnit_outer_perturb_both
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    IsUnit
      (1 + hilbertProj T' ∘L
        Ring.inverse
          (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
            (hilbertProj T' - hilbertProj T)) ∘L
        outerInverseWith A T S ∘L
        (hilbertProj Sᗮ ∘L hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T') := by
  set G := outerInverseWith A T S
  set U := G ∘L hilbertProj Sᗮ ∘L A ∘L (hilbertProj T' - hilbertProj T)
  set R := Ring.inverse (1 + U)
  set W :=
    hilbertProj T' ∘L R ∘L G ∘L
      (hilbertProj Sᗮ ∘L hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T'
  have hgapT : sphereGap T T' < 1 / (1 + ‖A‖ * ‖G‖) ^ 2 := (le_max_left _ _).trans_lt hgap
  have hU_le : ‖U‖ ≤ ‖G‖ * ‖A‖ * sphereGap T T' := by
    have h := (opNorm_comp_le G _).trans
      (mul_le_mul_of_nonneg_left (norm_perturb_left_op_le A T T' S) (norm_nonneg G))
    exact h.trans_eq (mul_assoc _ _ _).symm
  have hposT : 0 < 1 - ‖G‖ * ‖A‖ * sphereGap T T' := pos_one_sub_norm_mul_sphereGap_left hgapT
  have hU_lt : ‖U‖ < 1 := by linarith
  have hR_le : ‖R‖ ≤ 1 / (1 - ‖G‖ * ‖A‖ * sphereGap T T') :=
    (norm_ringInverse_one_add_le hU_lt).trans
      (one_div_le_one_div_of_le hposT (by linarith))
  have htail_eq :
      (hilbertProj Sᗮ ∘L hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T' =
        hilbertProj Sᗮ ∘L ((hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T') := by
    have hsub :
        hilbertProj Sᗮ ∘L hilbertProj S'ᗮ - hilbertProj Sᗮ =
          hilbertProj Sᗮ ∘L (hilbertProj S'ᗮ - hilbertProj Sᗮ) := by
      rw [comp_sub, hilbertProj_comp_self Sᗮ]
    rw [hsub, comp_assoc]
  have htail_le :
      ‖(hilbertProj Sᗮ ∘L hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T'‖ ≤
        ‖A‖ * sphereGap S S' := by
    rw [htail_eq]
    calc ‖hilbertProj Sᗮ ∘L ((hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T')‖
        ≤ ‖hilbertProj Sᗮ‖ * ‖(hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T'‖ :=
          opNorm_comp_le _ _
      _ ≤ 1 * (‖A‖ * sphereGap S S') :=
          mul_le_mul (norm_hilbertProj_le_one Sᗮ) (norm_perturb_right_op_le A T' S S')
            (norm_nonneg _) zero_le_one
      _ = ‖A‖ * sphereGap S S' := one_mul _
  have hW_le : ‖W‖ ≤ ‖G‖ * ‖A‖ * sphereGap S S' / (1 - ‖G‖ * ‖A‖ * sphereGap T T') := by
    set Tail := (hilbertProj Sᗮ ∘L hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T'
    have h1 : ‖W‖ ≤ ‖R‖ * (‖G‖ * (‖A‖ * sphereGap S S')) := by
      calc ‖W‖ ≤ ‖hilbertProj T'‖ * ‖R ∘L G ∘L Tail‖ := opNorm_comp_le _ _
        _ ≤ 1 * ‖R ∘L G ∘L Tail‖ :=
            mul_le_mul_of_nonneg_right (norm_hilbertProj_le_one T') (norm_nonneg _)
        _ = ‖R ∘L G ∘L Tail‖ := one_mul _
        _ ≤ ‖R‖ * ‖G ∘L Tail‖ := opNorm_comp_le _ _
        _ ≤ ‖R‖ * (‖G‖ * ‖Tail‖) :=
            mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ ‖R‖ * (‖G‖ * (‖A‖ * sphereGap S S')) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left htail_le (norm_nonneg _)) (norm_nonneg _)
    calc ‖W‖ ≤ ‖R‖ * (‖G‖ * (‖A‖ * sphereGap S S')) := h1
      _ ≤ (1 / (1 - ‖G‖ * ‖A‖ * sphereGap T T')) * (‖G‖ * (‖A‖ * sphereGap S S')) :=
          mul_le_mul_of_nonneg_right hR_le
            (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (sphereGap_nonneg S S')))
      _ = ‖G‖ * ‖A‖ * sphereGap S S' / (1 - ‖G‖ * ‖A‖ * sphereGap T T') := by ring
  have hpos_both : 0 < 1 - ‖G‖ * ‖A‖ * (sphereGap T T' + sphereGap S S') :=
    pos_one_sub_norm_mul_add_sphereGap hgap
  have hW_lt : ‖W‖ < 1 := by
    refine hW_le.trans_lt ((div_lt_one hposT).mpr ?_)
    linarith
  exact isUnit_one_add_of_norm_lt_one hW_lt

private lemma perturb_both_core
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    HasOuterInverseWith A T' S' ∧
      outerInverseWith A T' S' =
        hilbertProj T' ∘L
          Ring.inverse
            (1 + hilbertProj T' ∘L
              Ring.inverse
                (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
                  (hilbertProj T' - hilbertProj T)) ∘L
              outerInverseWith A T S ∘L
              (hilbertProj Sᗮ ∘L hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T') ∘L
          hilbertProj T' ∘L
          Ring.inverse
            (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
              (hilbertProj T' - hilbertProj T)) ∘L
          outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L hilbertProj S'ᗮ ∧
      ‖outerInverseWith A T' S'‖ ≤
        ‖outerInverseWith A T S‖ /
          (1 - ‖outerInverseWith A T S‖ * ‖A‖ * (sphereGap T T' + sphereGap S S')) ∧
      ‖outerInverseWith A T' S' - outerInverseWith A T S‖ ≤
        (1 + Real.sqrt 5) / 2 *
          (‖outerInverseWith A T S‖ ^ 2 * ‖A‖ * (sphereGap T T' + sphereGap S S') /
            (1 - ‖outerInverseWith A T S‖ * ‖A‖ * (sphereGap T T' + sphereGap S S'))) := by
  have hgapT : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2 :=
    (le_max_left _ _).trans_lt hgap
  have hgapS : sphereGap S S' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2 :=
    (le_max_right _ _).trans_lt hgap
  by_cases hTbot : T = ⊥
  · subst hTbot
    obtain ⟨hStop, hG0⟩ := hEx.outerInverseWith_bot_eq_zero
    subst hStop
    have h1 : 1 / (1 + ‖A‖ * ‖outerInverseWith A ⊥ ⊤‖) ^ 2 = 1 := by
      rw [hG0, norm_zero, mul_zero, add_zero, one_pow, div_one]
    have hT'bot : T' = ⊥ := eq_bot_of_sphereGap_bot_lt_one (h1 ▸ hgapT)
    have hS'top : S' = ⊤ := eq_top_of_sphereGap_top_lt_one hS' (h1 ▸ hgapS)
    subst hT'bot
    subst hS'top
    refine ⟨hasOuterInverseWith_bot_top A, ?_, ?_, ?_⟩
    · rw [outerInverseWith_bot_top A, hilbertProj_bot, zero_comp]
    · simp [outerInverseWith_bot_top A]
    · simp [outerInverseWith_bot_top A]
  · set G := outerInverseWith A T S
    set G₁ := outerInverseWith A T' S
    have hEx₁ : HasOuterInverseWith A T' S :=
      hasOuterInverseWith_of_sphereGap_left_lt hS hEx hT' hgapT
    have heq₁ := outerInverseWith_perturb_left_eq hT hS hEx hT' hgapT
    have hnorm₁ : ‖G₁‖ ≤ ‖G‖ / (1 - ‖G‖ * ‖A‖ * sphereGap T T') :=
      norm_outerInverseWith_perturb_left_le hT hS hEx hT' hgapT
    have hlt_mul₁ : ‖G₁‖ < ‖G‖ * (1 + ‖A‖ * ‖G‖) :=
      norm_outerInverseWith_perturb_left_lt_mul hT hS hEx hT' hTbot hgapT
    have hsub₁ := norm_outerInverseWith_perturb_left_sub_le hT hS hEx hT' hgapT
    have hc1 : 1 ≤ ‖A‖ * ‖G‖ := hEx.one_le_norm_mul_norm_outerInverseWith hTbot
    have h2_lt_sq : 2 + ‖A‖ * ‖G₁‖ < (1 + ‖A‖ * ‖G‖) ^ 2 := by
      have hA_pos : 0 < ‖A‖ := by
        by_contra hle
        have hA0 : ‖A‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg A)
        rw [hA0, zero_mul] at hc1
        linarith
      have hmulA : ‖A‖ * ‖G₁‖ < ‖A‖ * (‖G‖ * (1 + ‖A‖ * ‖G‖)) :=
        mul_lt_mul_of_pos_left hlt_mul₁ hA_pos
      nlinarith
    have h2_pos : 0 < 2 + ‖A‖ * ‖G₁‖ := by positivity
    have hgapS' : sphereGap S S' < 1 / (2 + ‖A‖ * ‖G₁‖) :=
      hgapS.trans (one_div_lt_one_div_of_lt h2_pos h2_lt_sq)
    have hEx₂ : HasOuterInverseWith A T' S' :=
      hasOuterInverseWith_of_sphereGap_right_lt hT' hEx₁ hS' hgapS'
    have heq₂ := outerInverseWith_perturb_right_eq hT' hS hEx₁ hS' hgapS'
    have hnorm₂ := norm_outerInverseWith_perturb_right_le hT' hS hEx₁ hS' hgapS'
    have hsub₂ := norm_outerInverseWith_perturb_right_sub_le hT' hS hEx₁ hS' hgapS'
    set G₂ := outerInverseWith A T' S'
    set δT := sphereGap T T'
    set δS := sphereGap S S'
    have hδT_nonneg : 0 ≤ δT := sphereGap_nonneg T T'
    have hδS_nonneg : 0 ≤ δS := sphereGap_nonneg S S'
    set D₁ := 1 - ‖G‖ * ‖A‖ * δT
    set D₂ := 1 - ‖G‖ * ‖A‖ * (δT + δS)
    have hD₁_pos : 0 < D₁ := pos_one_sub_norm_mul_sphereGap_left hgapT
    have hD₂_pos : 0 < D₂ := pos_one_sub_norm_mul_add_sphereGap hgap
    have hDS_pos : 0 < 1 - ‖G₁‖ * ‖A‖ * δS := pos_one_sub_norm_mul_sphereGap_right hgapS'
    have hG₁_mul : ‖G₁‖ * D₁ ≤ ‖G‖ := (le_div_iff₀ hD₁_pos).mp hnorm₁
    have hG₂_mul_S : ‖G₂‖ * (1 - ‖G₁‖ * ‖A‖ * δS) ≤ ‖G₁‖ := (le_div_iff₀ hDS_pos).mp hnorm₂
    have hG₂_D₂ : ‖G₂‖ * D₂ ≤ ‖G‖ := by
      have hG₂_step : ‖G₂‖ ≤ ‖G₁‖ * (1 + ‖G₂‖ * ‖A‖ * δS) := by linarith
      have hfac_nonneg : 0 ≤ 1 + ‖G₂‖ * ‖A‖ * δS :=
        add_nonneg zero_le_one
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hδS_nonneg)
      have hstep2 : ‖G₂‖ * D₁ ≤ ‖G‖ * (1 + ‖G₂‖ * ‖A‖ * δS) :=
        (mul_le_mul_of_nonneg_right hG₂_step hD₁_pos.le).trans
          ((by ring : (‖G₁‖ * (1 + ‖G₂‖ * ‖A‖ * δS)) * D₁ =
            (‖G₁‖ * D₁) * (1 + ‖G₂‖ * ‖A‖ * δS)) ▸
            mul_le_mul_of_nonneg_right hG₁_mul hfac_nonneg)
      have hident : ‖G₂‖ * D₂ = ‖G₂‖ * D₁ - ‖G‖ * (‖G₂‖ * ‖A‖ * δS) := by
        simp only [D₁, D₂]
        ring
      linarith
    refine ⟨hEx₂, ?_, (le_div_iff₀ hD₂_pos).mpr hG₂_D₂, ?_⟩
    · set R₁ :=
        Ring.inverse (1 + G ∘L hilbertProj Sᗮ ∘L A ∘L (hilbertProj T' - hilbertProj T))
      have hproj_sub :
          hilbertProj Sᗮ ∘L (hilbertProj S'ᗮ - hilbertProj Sᗮ) =
            hilbertProj Sᗮ ∘L hilbertProj S'ᗮ - hilbertProj Sᗮ := by
        rw [comp_sub, hilbertProj_comp_self Sᗮ]
      have hinner_rw :
          G₁ ∘L (hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T' =
            hilbertProj T' ∘L R₁ ∘L G ∘L
              (hilbertProj Sᗮ ∘L hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T' := by
        calc G₁ ∘L (hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T'
            = hilbertProj T' ∘L R₁ ∘L G ∘L
                (hilbertProj Sᗮ ∘L (hilbertProj S'ᗮ - hilbertProj Sᗮ)) ∘L A ∘L hilbertProj T' := by
                rw [show G₁ = hilbertProj T' ∘L R₁ ∘L G ∘L hilbertProj Sᗮ from heq₁]
                simp only [comp_assoc]
          _ = hilbertProj T' ∘L R₁ ∘L G ∘L
                (hilbertProj Sᗮ ∘L hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T' := by
                rw [hproj_sub]
      rw [heq₂, show outerInverseWith A T' S = G₁ from rfl, hinner_rw,
        show G₁ = hilbertProj T' ∘L R₁ ∘L G ∘L hilbertProj Sᗮ from heq₁]
      simp only [comp_assoc]
    · set φ := (1 + Real.sqrt 5) / 2
      have hφ_nonneg : 0 ≤ φ := by positivity
      have htri : ‖G₂ - G‖ ≤ φ * (‖G₁‖ * ‖A‖ * (‖G₂‖ * δS + ‖G‖ * δT)) := by
        calc ‖G₂ - G‖
            ≤ ‖G₂ - G₁‖ + ‖G₁ - G‖ := norm_sub_le_norm_sub_add_norm_sub G₂ G₁ G
          _ ≤ φ * ‖G₂‖ * ‖G₁‖ * ‖A‖ * δS + φ * ‖G₁‖ * ‖G‖ * ‖A‖ * δT := add_le_add hsub₂ hsub₁
          _ = φ * (‖G₁‖ * ‖A‖ * (‖G₂‖ * δS + ‖G‖ * δT)) := by ring
      have hinner_D₂ : (‖G₂‖ * δS + ‖G‖ * δT) * D₂ ≤ ‖G‖ * (δT + δS) * D₁ := by
        have h1 : (‖G₂‖ * D₂) * δS ≤ ‖G‖ * δS :=
          mul_le_mul_of_nonneg_right hG₂_D₂ hδS_nonneg
        have h2 : (‖G₂‖ * δS + ‖G‖ * δT) * D₂ = (‖G₂‖ * D₂) * δS + ‖G‖ * δT * D₂ := by ring
        have h3 : ‖G‖ * δS + ‖G‖ * δT * D₂ = ‖G‖ * (δT + δS) * D₁ := by
          simp only [D₁, D₂]
          ring
        linarith
      have hprod_D₂ :
          (‖G₁‖ * ‖A‖ * (‖G₂‖ * δS + ‖G‖ * δT)) * D₂ ≤ ‖G‖ ^ 2 * ‖A‖ * (δT + δS) := by
        calc (‖G₁‖ * ‖A‖ * (‖G₂‖ * δS + ‖G‖ * δT)) * D₂
            = (‖G₁‖ * ‖A‖) * ((‖G₂‖ * δS + ‖G‖ * δT) * D₂) := by ring
          _ ≤ (‖G₁‖ * ‖A‖) * (‖G‖ * (δT + δS) * D₁) :=
              mul_le_mul_of_nonneg_left hinner_D₂ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = (‖G₁‖ * D₁) * (‖G‖ * ‖A‖ * (δT + δS)) := by ring
          _ ≤ ‖G‖ * (‖G‖ * ‖A‖ * (δT + δS)) :=
              mul_le_mul_of_nonneg_right hG₁_mul
                (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (add_nonneg hδT_nonneg hδS_nonneg))
          _ = ‖G‖ ^ 2 * ‖A‖ * (δT + δS) := by ring
      have hdiv :
          ‖G₁‖ * ‖A‖ * (‖G₂‖ * δS + ‖G‖ * δT) ≤ (‖G‖ ^ 2 * ‖A‖ * (δT + δS)) / D₂ :=
        (le_div_iff₀ hD₂_pos).mpr hprod_D₂
      exact htri.trans (mul_le_mul_of_nonneg_left hdiv hφ_nonneg)

/-- Simultaneous subspace-perturbation existence: for closed subspaces $T, T' \subseteq X$ and
$S, S' \subseteq Y$, if $A_{T,S}^{(2)}$ exists and
$\max\{\hat\delta(T, T'), \hat\delta(S, S')\} < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$, then
$A_{T',S'}^{(2)}$ exists. -/
theorem hasOuterInverseWith_of_max_sphereGap_lt
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    HasOuterInverseWith A T' S' :=
  (perturb_both_core hT hT' hS hS' hEx hgap).1

/-- Explicit operator representation for $A_{T',S'}^{(2)}$ under simultaneous small-gap
perturbation of closed subspaces $(T, S)$ to $(T', S')$. -/
theorem outerInverseWith_perturb_both_eq
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    outerInverseWith A T' S' =
      hilbertProj T' ∘L
        Ring.inverse
          (1 + hilbertProj T' ∘L
            Ring.inverse
              (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
                (hilbertProj T' - hilbertProj T)) ∘L
            outerInverseWith A T S ∘L
            (hilbertProj Sᗮ ∘L hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T') ∘L
        hilbertProj T' ∘L
        Ring.inverse
          (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
            (hilbertProj T' - hilbertProj T)) ∘L
        outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L hilbertProj S'ᗮ :=
  (perturb_both_core hT hT' hS hS' hEx hgap).2.1

/-- Norm upper bound for $A_{T',S'}^{(2)}$ under simultaneous small-gap perturbation of closed
subspaces $(T, S)$ to $(T', S')$:
$\|A_{T',S'}^{(2)}\| \le \|A_{T,S}^{(2)}\| /
(1 - \|A_{T,S}^{(2)}\| \|A\| (\hat\delta(T, T') + \hat\delta(S, S')))$. -/
theorem norm_outerInverseWith_perturb_both_le
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    ‖outerInverseWith A T' S'‖ ≤
      ‖outerInverseWith A T S‖ /
        (1 - ‖outerInverseWith A T S‖ * ‖A‖ * (sphereGap T T' + sphereGap S S')) :=
  (perturb_both_core hT hT' hS hS' hEx hgap).2.2.1

/-- Golden-ratio perturbation bound for $A_{T',S'}^{(2)} - A_{T,S}^{(2)}$ under simultaneous
small-gap perturbation of closed subspaces $(T, S)$ to $(T', S')$:
$\|A_{T',S'}^{(2)} - A_{T,S}^{(2)}\| \le \frac{1 + \sqrt{5}}{2}
\frac{\|A_{T,S}^{(2)}\|^2 \|A\| (\hat\delta(T, T') + \hat\delta(S, S'))}
{1 - \|A_{T,S}^{(2)}\| \|A\| (\hat\delta(T, T') + \hat\delta(S, S'))}$. -/
theorem norm_outerInverseWith_perturb_both_sub_le
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    ‖outerInverseWith A T' S' - outerInverseWith A T S‖ ≤
      (1 + Real.sqrt 5) / 2 *
        (‖outerInverseWith A T S‖ ^ 2 * ‖A‖ * (sphereGap T T' + sphereGap S S') /
          (1 - ‖outerInverseWith A T S‖ * ‖A‖ * (sphereGap T T' + sphereGap S S'))) :=
  (perturb_both_core hT hT' hS hS' hEx hgap).2.2.2

/-- Bundled simultaneous subspace-perturbation theorem for $A_{T,S}^{(2)}$: for closed subspaces
$T, T' \subseteq X$ and $S, S' \subseteq Y$ such that $A_{T,S}^{(2)}$ exists and
$\max\{\hat\delta(T, T'), \hat\delta(S, S')\} < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$,
$A_{T',S'}^{(2)}$ exists, both nested $(I_X + \cdots)$ factors are invertible,
$1 - \|A_{T,S}^{(2)}\| \|A\| (\hat\delta(T, T') + \hat\delta(S, S')) > 0$, and $A_{T',S'}^{(2)}$
satisfies the explicit formula and norm bounds. -/
theorem hasOuterInverseWith_perturb_subspaces
    {A : X →L[ℂ] Y} {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2) :
    HasOuterInverseWith A T' S' ∧
      IsUnit
        (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
          (hilbertProj T' - hilbertProj T)) ∧
      IsUnit
        (1 + hilbertProj T' ∘L
          Ring.inverse
            (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
              (hilbertProj T' - hilbertProj T)) ∘L
          outerInverseWith A T S ∘L
          (hilbertProj Sᗮ ∘L hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T') ∧
      outerInverseWith A T' S' =
        hilbertProj T' ∘L
          Ring.inverse
            (1 + hilbertProj T' ∘L
              Ring.inverse
                (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
                  (hilbertProj T' - hilbertProj T)) ∘L
              outerInverseWith A T S ∘L
              (hilbertProj Sᗮ ∘L hilbertProj S'ᗮ - hilbertProj Sᗮ) ∘L A ∘L hilbertProj T') ∘L
          hilbertProj T' ∘L
          Ring.inverse
            (1 + outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L A ∘L
              (hilbertProj T' - hilbertProj T)) ∘L
          outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L hilbertProj S'ᗮ ∧
      0 < 1 - ‖outerInverseWith A T S‖ * ‖A‖ * (sphereGap T T' + sphereGap S S') ∧
      ‖outerInverseWith A T' S'‖ ≤
        ‖outerInverseWith A T S‖ /
          (1 - ‖outerInverseWith A T S‖ * ‖A‖ * (sphereGap T T' + sphereGap S S')) ∧
      ‖outerInverseWith A T' S' - outerInverseWith A T S‖ ≤
        (1 + Real.sqrt 5) / 2 *
          (‖outerInverseWith A T S‖ ^ 2 * ‖A‖ * (sphereGap T T' + sphereGap S S') /
            (1 - ‖outerInverseWith A T S‖ * ‖A‖ * (sphereGap T T' + sphereGap S S'))) := by
  obtain ⟨hEx', heq, hnorm, hsub⟩ := perturb_both_core hT hT' hS hS' hEx hgap
  exact ⟨hEx', isUnit_inner_perturb_both hgap, isUnit_outer_perturb_both hgap,
    heq, pos_one_sub_norm_mul_add_sphereGap hgap, hnorm, hsub⟩

end HilbertSubspacePerturbation

end Papers.arxiv_1209_1767
