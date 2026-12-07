module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fapeng Du and Yifeng Xue,
"Perturbation analysis of $A_{T,S}^{(2)}$ on Hilbert spaces", arXiv:1209.1767 (v2),
https://arxiv.org/abs/1209.1767. Original paper copyright (c) 2012 Fapeng Du and Yifeng Xue,
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_1209_1767.SubspacePerturbation

/-!
# Full Perturbation Analysis of $A_{T,S}^{(2)}$ on Hilbert Spaces

Simultaneous operator-and-subspace perturbation analysis for the outer generalized inverse
$A_{T,S}^{(2)}$ on complex Hilbert spaces under small perturbations of the bounded linear operator
$A \leadsto \bar A = A + E$, the prescribed range subspace $T \leadsto T'$, and the prescribed
kernel subspace $S \leadsto S'$, following the conclusion of Section 3 of Fapeng Du and Yifeng Xue,
*Perturbation analysis of $A_{T,S}^{(2)}$ on Hilbert spaces* (`arXiv:1209.1767v2`), together with a
joint non-degenerate infinite-dimensional Hilbert-space witness on $\ell^2(\mathbb{N}, \mathbb{C})$.

All paper-specific declarations live in `namespace Papers.arxiv_1209_1767`.

## Main declarations

* **Denominator positivity and Neumann-invertibility guards**:
  - `Papers.arxiv_1209_1767.pos_one_sub_norm_mul_op_and_sphereGap`:
    $0 < 1 - \|A_{T,S}^{(2)}\| (\|E\| + \|A\| (\hat\delta(T, T') + \hat\delta(S, S')))$ whenever
    $A_{T,S}^{(2)}$ exists,
    $\max\{\hat\delta(T, T'), \hat\delta(S, S')\} < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$, and
    $\|A_{T,S}^{(2)}\| \|E\| < (1 + \|A_{T,S}^{(2)}\| \|A\|)^{-1}$.
  - `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_both_mul_lt_one`:
    $\|A_{T',S'}^{(2)}\| \|E\| < 1$.
  - `Papers.arxiv_1209_1767.isUnit_full_perturb`: invertibility of the outermost $(I_X + \cdots)$
    factor in the explicit representation of $(A + E)_{T',S'}^{(2)}$.
* **Full perturbation of $(A, T, S)$ to $(A + E, T', S')$**:
  - `Papers.arxiv_1209_1767.hasOuterInverseWith_add_of_max_sphereGap_lt`: existence of
    $(A + E)_{T',S'}^{(2)}$.
  - `Papers.arxiv_1209_1767.outerInverseWith_perturb_all_eq_comp`,
    `Papers.arxiv_1209_1767.outerInverseWith_perturb_all_eq`: concise factored formula
    $(A + E)_{T',S'}^{(2)} = (I_X + A_{T',S'}^{(2)} E)^{-1} A_{T',S'}^{(2)}$ and fully expanded
    three-level operator inverse representation.
  - `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_all_le`,
    `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_all_sub_le`: norm upper bound and
    golden-ratio perturbation error bound for $(A + E)_{T',S'}^{(2)} - A_{T,S}^{(2)}$.
  - `Papers.arxiv_1209_1767.hasOuterInverseWith_perturb_all`: bundled full perturbation theorem
    combining existence, invertibility of all three $(I_X + \cdots)$ factors, denominator
    positivity, explicit representation, and norm bounds.
* **Infinite-dimensional joint non-degeneracy witness**:
  - `Papers.arxiv_1209_1767.exists_infiniteDim_joint_perturbation_witness_lp`: concrete witness on
    $\ell^2(\mathbb{N}, \mathbb{C})$ (`lp (fun _ : ℕ ↦ ℂ) 2`) where a non-invertible operator $A$
    and proper nontrivial closed subspaces $T, T', S, S'$ with $T' \ne T$, $S' \ne S$, and $E \ne 0$
    jointly satisfy all hypotheses of the full perturbation theorem with
    $(A + E)_{T',S'}^{(2)} \ne A_{T,S}^{(2)}$.

## Source correspondence

Source file: `main.tex` (`arXiv:1209.1767v2`):
* Section 3:
  `Papers.arxiv_1209_1767.pos_one_sub_norm_mul_op_and_sphereGap`,
  `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_both_mul_lt_one`,
  `Papers.arxiv_1209_1767.isUnit_full_perturb`,
  `Papers.arxiv_1209_1767.hasOuterInverseWith_add_of_max_sphereGap_lt`,
  `Papers.arxiv_1209_1767.outerInverseWith_perturb_all_eq_comp`,
  `Papers.arxiv_1209_1767.outerInverseWith_perturb_all_eq`,
  `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_all_le`,
  `Papers.arxiv_1209_1767.norm_outerInverseWith_perturb_all_sub_le`,
  `Papers.arxiv_1209_1767.hasOuterInverseWith_perturb_all`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_1209_1767

open ContinuousLinearMap

/-! ### Combined denominator positivity guard -/

section DenomGuard

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- When $A_{T,S}^{(2)}$ exists,
$\max\{\hat\delta(T, T'), \hat\delta(S, S')\} < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$, and
$\|A_{T,S}^{(2)}\| \|E\| < (1 + \|A_{T,S}^{(2)}\| \|A\|)^{-1}$, the combined denominator
$1 - \|A_{T,S}^{(2)}\| (\|E\| + \|A\| (\hat\delta(T, T') + \hat\delta(S, S')))$ is strictly
positive. -/
theorem pos_one_sub_norm_mul_op_and_sphereGap
    (A E : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ <
      1 / (1 + ‖outerInverseWith A T S‖ * ‖A‖)) :
    0 < 1 - ‖outerInverseWith A T S‖ *
      (‖E‖ + ‖A‖ * (sphereGap T T' + sphereGap S S')) := by
  by_cases hTbot : T = ⊥
  · subst hTbot
    rw [hEx.outerInverseWith_bot_eq_zero.2, norm_zero, zero_mul, sub_zero]
    exact zero_lt_one
  · set G := outerInverseWith A T S
    set c := ‖A‖ * ‖G‖
    have hc1 : 1 ≤ c := hEx.one_le_norm_mul_norm_outerInverseWith hTbot
    have h1c_pos : 0 < 1 + c := by positivity
    have hsq_pos : 0 < (1 + c) ^ 2 := by positivity
    have hT_lt : (1 + c) ^ 2 * sphereGap T T' < 1 :=
      (lt_div_iff₀' hsq_pos).mp ((le_max_left _ _).trans_lt hgap)
    have hS_lt : (1 + c) ^ 2 * sphereGap S S' < 1 :=
      (lt_div_iff₀' hsq_pos).mp ((le_max_right _ _).trans_lt hgap)
    have hE_lt : (1 + c) * (‖G‖ * ‖E‖) < 1 := by
      have hcomm : 1 + ‖G‖ * ‖A‖ = 1 + c := by simp only [c, mul_comm]
      exact (lt_div_iff₀' h1c_pos).mp (hcomm ▸ hE)
    have hE_sq : (1 + c) ^ 2 * (‖G‖ * ‖E‖) < 1 + c := by nlinarith
    have hgap_sq : (1 + c) ^ 2 * (c * (sphereGap T T' + sphereGap S S')) < 2 * c := by
      nlinarith
    have hcomb :
        (1 + c) ^ 2 * (‖G‖ * (‖E‖ + ‖A‖ * (sphereGap T T' + sphereGap S S'))) =
          (1 + c) ^ 2 * (‖G‖ * ‖E‖) +
            (1 + c) ^ 2 * (c * (sphereGap T T' + sphereGap S S')) := by
      simp only [c]
      ring
    have h13c : 1 + 3 * c ≤ (1 + c) ^ 2 := by nlinarith
    have hlt_sq :
        (1 + c) ^ 2 * (‖G‖ * (‖E‖ + ‖A‖ * (sphereGap T T' + sphereGap S S'))) <
          (1 + c) ^ 2 * 1 := by
      linarith
    have hlt_one : ‖G‖ * (‖E‖ + ‖A‖ * (sphereGap T T' + sphereGap S S')) < 1 :=
      lt_of_mul_lt_mul_left hlt_sq hsq_pos.le
    linarith

end DenomGuard

/-! ### Full perturbation of $A_{T,S}^{(2)}$ under $(A, T, S) \leadsto (A + E, T', S')$ -/

section HilbertFullPerturbation

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- For closed subspaces $T, T' \subseteq X$ and $S, S' \subseteq Y$, if $A_{T,S}^{(2)}$ exists,
$\max\{\hat\delta(T, T'), \hat\delta(S, S')\} < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$, and
$\|A_{T,S}^{(2)}\| \|E\| < (1 + \|A_{T,S}^{(2)}\| \|A\|)^{-1}$, then
$\|A_{T',S'}^{(2)}\| \|E\| < 1$. -/
theorem norm_outerInverseWith_perturb_both_mul_lt_one
    (A E : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ <
      1 / (1 + ‖outerInverseWith A T S‖ * ‖A‖)) :
    ‖outerInverseWith A T' S'‖ * ‖E‖ < 1 := by
  have hD_sub : 0 < 1 - ‖outerInverseWith A T S‖ * ‖A‖ * (sphereGap T T' + sphereGap S S') :=
    pos_one_sub_norm_mul_add_sphereGap hgap
  have hD_all : 0 < 1 - ‖outerInverseWith A T S‖ *
      (‖E‖ + ‖A‖ * (sphereGap T T' + sphereGap S S')) :=
    pos_one_sub_norm_mul_op_and_sphereGap A E hEx hgap hE
  have hG' : ‖outerInverseWith A T' S'‖ ≤
      ‖outerInverseWith A T S‖ /
        (1 - ‖outerInverseWith A T S‖ * ‖A‖ * (sphereGap T T' + sphereGap S S')) :=
    norm_outerInverseWith_perturb_both_le hT hT' hS hS' hEx hgap
  calc ‖outerInverseWith A T' S'‖ * ‖E‖
      ≤ (‖outerInverseWith A T S‖ /
          (1 - ‖outerInverseWith A T S‖ * ‖A‖ * (sphereGap T T' + sphereGap S S'))) * ‖E‖ :=
        mul_le_mul_of_nonneg_right hG' (norm_nonneg E)
    _ = (‖outerInverseWith A T S‖ * ‖E‖) /
          (1 - ‖outerInverseWith A T S‖ * ‖A‖ * (sphereGap T T' + sphereGap S S')) :=
        div_mul_eq_mul_div _ _ _
    _ < 1 := (div_lt_one hD_sub).mpr (by linarith)

/-- Under the hypotheses of the full perturbation theorem, the outermost operator
$I_X + A_{T',S'}^{(2)} E$ written in expanded projection-inverse form is invertible in
`X →L[ℂ] X`. -/
theorem isUnit_full_perturb
    (A E : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ <
      1 / (1 + ‖outerInverseWith A T S‖ * ‖A‖)) :
    IsUnit
      (1 + hilbertProj T' ∘L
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
        outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L hilbertProj S'ᗮ ∘L E) := by
  have hu : IsUnit (1 + outerInverseWith A T' S' ∘L E) :=
    isUnit_one_add_outerInverseWith_comp A E
      (norm_outerInverseWith_perturb_both_mul_lt_one A E hT hT' hS hS' hEx hgap hE)
  rw [outerInverseWith_perturb_both_eq hT hT' hS hS' hEx hgap] at hu
  simpa only [comp_assoc] using hu

/-- Full perturbation existence: for closed subspaces $T, T' \subseteq X$ and $S, S' \subseteq Y$,
if $A_{T,S}^{(2)}$ exists,
$\max\{\hat\delta(T, T'), \hat\delta(S, S')\} < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$, and
$\|A_{T,S}^{(2)}\| \|E\| < (1 + \|A_{T,S}^{(2)}\| \|A\|)^{-1}$, then $(A + E)_{T',S'}^{(2)}$
exists. -/
theorem hasOuterInverseWith_add_of_max_sphereGap_lt
    (A E : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ <
      1 / (1 + ‖outerInverseWith A T S‖ * ‖A‖)) :
    HasOuterInverseWith (A + E) T' S' :=
  hasOuterInverseWith_add A E
    (hasOuterInverseWith_of_max_sphereGap_lt hT hT' hS hS' hEx hgap)
    (norm_outerInverseWith_perturb_both_mul_lt_one A E hT hT' hS hS' hEx hgap hE)

/-- Concise factored representation $(A + E)_{T',S'}^{(2)} =
(I_X + A_{T',S'}^{(2)} E)^{-1} A_{T',S'}^{(2)}$ under simultaneous small perturbations of $A$, $T$,
and $S$. -/
theorem outerInverseWith_perturb_all_eq_comp
    (A E : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ <
      1 / (1 + ‖outerInverseWith A T S‖ * ‖A‖)) :
    outerInverseWith (A + E) T' S' =
      Ring.inverse (1 + outerInverseWith A T' S' ∘L E) ∘L outerInverseWith A T' S' :=
  outerInverseWith_add_eq A E
    (hasOuterInverseWith_of_max_sphereGap_lt hT hT' hS hS' hEx hgap)
    (norm_outerInverseWith_perturb_both_mul_lt_one A E hT hT' hS hS' hEx hgap hE)

/-- Explicit three-level operator inverse representation for $(A + E)_{T',S'}^{(2)}$ under
simultaneous small perturbations of $A$, $T$, and $S$ in terms of $A_{T,S}^{(2)}$ and the
orthogonal projections onto $T$, $T'$, $S^\perp$, and $(S')^\perp$. -/
theorem outerInverseWith_perturb_all_eq
    (A E : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ <
      1 / (1 + ‖outerInverseWith A T S‖ * ‖A‖)) :
    outerInverseWith (A + E) T' S' =
      Ring.inverse
        (1 + hilbertProj T' ∘L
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
          outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L hilbertProj S'ᗮ ∘L E) ∘L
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
        outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L hilbertProj S'ᗮ := by
  rw [outerInverseWith_perturb_all_eq_comp A E hT hT' hS hS' hEx hgap hE,
    outerInverseWith_perturb_both_eq hT hT' hS hS' hEx hgap]
  simp only [comp_assoc]

/-- Norm upper bound for $(A + E)_{T',S'}^{(2)}$ under simultaneous small perturbations of $A$,
$T$, and $S$:
$\|(A + E)_{T',S'}^{(2)}\| \le \frac{\|A_{T,S}^{(2)}\|}
{1 - \|A_{T,S}^{(2)}\| (\|E\| + \|A\| (\hat\delta(T, T') + \hat\delta(S, S')))}$. -/
theorem norm_outerInverseWith_perturb_all_le
    (A E : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ <
      1 / (1 + ‖outerInverseWith A T S‖ * ‖A‖)) :
    ‖outerInverseWith (A + E) T' S'‖ ≤
      ‖outerInverseWith A T S‖ /
        (1 - ‖outerInverseWith A T S‖ *
          (‖E‖ + ‖A‖ * (sphereGap T T' + sphereGap S S'))) := by
  set G := outerInverseWith A T S
  set G' := outerInverseWith A T' S'
  set d := sphereGap T T' + sphereGap S S'
  have hEx' : HasOuterInverseWith A T' S' :=
    hasOuterInverseWith_of_max_sphereGap_lt hT hT' hS hS' hEx hgap
  have hE' : ‖G'‖ * ‖E‖ < 1 :=
    norm_outerInverseWith_perturb_both_mul_lt_one A E hT hT' hS hS' hEx hgap hE
  have hD_sub : 0 < 1 - ‖G‖ * ‖A‖ * d := pos_one_sub_norm_mul_add_sphereGap hgap
  have hD_all : 0 < 1 - ‖G‖ * (‖E‖ + ‖A‖ * d) :=
    pos_one_sub_norm_mul_op_and_sphereGap A E hEx hgap hE
  have hG'_mul : ‖G'‖ * (1 - ‖G‖ * ‖A‖ * d) ≤ ‖G‖ :=
    (le_div_iff₀ hD_sub).mp (norm_outerInverseWith_perturb_both_le hT hT' hS hS' hEx hgap)
  refine (norm_outerInverseWith_add_le A E hEx' hE').trans ?_
  rw [div_le_div_iff₀ (sub_pos.mpr hE') hD_all]
  have hident :
      ‖G'‖ * (1 - ‖G‖ * (‖E‖ + ‖A‖ * d)) =
        ‖G'‖ * (1 - ‖G‖ * ‖A‖ * d) - ‖G‖ * (‖G'‖ * ‖E‖) := by
    ring
  linarith

/-- Golden-ratio perturbation error bound for $(A + E)_{T',S'}^{(2)} - A_{T,S}^{(2)}$ under
simultaneous small perturbations of $A$, $T$, and $S$:
$\|(A + E)_{T',S'}^{(2)} - A_{T,S}^{(2)}\| \le
\frac{\|A_{T,S}^{(2)}\|^2 (\|E\| + \frac{1 + \sqrt{5}}{2} \|A\| (\hat\delta(T, T') +
\hat\delta(S, S')))}{1 - \|A_{T,S}^{(2)}\| (\|E\| + \|A\| (\hat\delta(T, T') +
\hat\delta(S, S')))}$. -/
theorem norm_outerInverseWith_perturb_all_sub_le
    (A E : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ <
      1 / (1 + ‖outerInverseWith A T S‖ * ‖A‖)) :
    ‖outerInverseWith (A + E) T' S' - outerInverseWith A T S‖ ≤
      ‖outerInverseWith A T S‖ ^ 2 *
        (‖E‖ + (1 + Real.sqrt 5) / 2 * ‖A‖ * (sphereGap T T' + sphereGap S S')) /
        (1 - ‖outerInverseWith A T S‖ *
          (‖E‖ + ‖A‖ * (sphereGap T T' + sphereGap S S'))) := by
  set G := outerInverseWith A T S
  set G' := outerInverseWith A T' S'
  set d := sphereGap T T' + sphereGap S S'
  set φ := (1 + Real.sqrt 5) / 2
  set D_sub := 1 - ‖G‖ * ‖A‖ * d
  set D_all := 1 - ‖G‖ * (‖E‖ + ‖A‖ * d)
  set N := ‖G‖ ^ 2 * (‖E‖ + φ * ‖A‖ * d)
  have hEx' : HasOuterInverseWith A T' S' :=
    hasOuterInverseWith_of_max_sphereGap_lt hT hT' hS hS' hEx hgap
  have hE' : ‖G'‖ * ‖E‖ < 1 :=
    norm_outerInverseWith_perturb_both_mul_lt_one A E hT hT' hS hS' hEx hgap hE
  have hG'E : ‖G' ∘L E‖ < 1 := (opNorm_comp_le G' E).trans_lt hE'
  have hinv_le : ‖Ring.inverse (1 + G' ∘L E)‖ ≤ 1 / (1 - ‖G'‖ * ‖E‖) :=
    (norm_ringInverse_one_add_le hG'E).trans
      (one_div_le_one_div_of_le (sub_pos.mpr hE') (by linarith [opNorm_comp_le G' E]))
  have htriple : ‖G' ∘L E ∘L G‖ ≤ ‖G'‖ * ‖E‖ * ‖G‖ := by
    calc ‖G' ∘L E ∘L G‖
        ≤ ‖G'‖ * ‖E ∘L G‖ := opNorm_comp_le G' (E ∘L G)
      _ ≤ ‖G'‖ * (‖E‖ * ‖G‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le E G) (norm_nonneg G')
      _ = ‖G'‖ * ‖E‖ * ‖G‖ := by ring
  have hstep1 :
      ‖outerInverseWith (A + E) T' S' - G‖ ≤
        (‖G' - G‖ + ‖G'‖ * ‖E‖ * ‖G‖) / (1 - ‖G'‖ * ‖E‖) := by
    rw [outerInverseWith_add_sub_eq A E hEx' hE' G]
    calc ‖Ring.inverse (1 + G' ∘L E) ∘L (G' - G - G' ∘L E ∘L G)‖
        ≤ ‖Ring.inverse (1 + G' ∘L E)‖ * ‖G' - G - G' ∘L E ∘L G‖ := opNorm_comp_le _ _
      _ ≤ (1 / (1 - ‖G'‖ * ‖E‖)) * (‖G' - G‖ + ‖G' ∘L E ∘L G‖) :=
          mul_le_mul hinv_le (norm_sub_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ (1 / (1 - ‖G'‖ * ‖E‖)) * (‖G' - G‖ + ‖G'‖ * ‖E‖ * ‖G‖) :=
          mul_le_mul_of_nonneg_left (add_le_add_right htriple _) (by positivity)
      _ = (‖G' - G‖ + ‖G'‖ * ‖E‖ * ‖G‖) / (1 - ‖G'‖ * ‖E‖) :=
          one_div_mul_eq_div _ _
  have hD_sub : 0 < D_sub := pos_one_sub_norm_mul_add_sphereGap hgap
  have hD_all : 0 < D_all := pos_one_sub_norm_mul_op_and_sphereGap A E hEx hgap hE
  have hG'_le : ‖G'‖ ≤ ‖G‖ / D_sub :=
    norm_outerInverseWith_perturb_both_le hT hT' hS hS' hEx hgap
  have hsub_le : ‖G' - G‖ ≤ φ * (‖G‖ ^ 2 * ‖A‖ * d / D_sub) :=
    norm_outerInverseWith_perturb_both_sub_le hT hT' hS hS' hEx hgap
  have hnum : ‖G' - G‖ + ‖G'‖ * ‖E‖ * ‖G‖ ≤ N / D_sub := by
    have hprod : ‖G'‖ * ‖E‖ * ‖G‖ ≤ (‖G‖ / D_sub) * ‖E‖ * ‖G‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hG'_le (norm_nonneg E)) (norm_nonneg G)
    calc ‖G' - G‖ + ‖G'‖ * ‖E‖ * ‖G‖
        ≤ φ * (‖G‖ ^ 2 * ‖A‖ * d / D_sub) + (‖G‖ / D_sub) * ‖E‖ * ‖G‖ :=
          add_le_add hsub_le hprod
      _ = N / D_sub := by simp only [N]; ring
  have hden : D_all / D_sub ≤ 1 - ‖G'‖ * ‖E‖ := by
    have hGE : ‖G'‖ * ‖E‖ ≤ (‖G‖ / D_sub) * ‖E‖ :=
      mul_le_mul_of_nonneg_right hG'_le (norm_nonneg E)
    have hrew : D_all / D_sub = 1 - (‖G‖ / D_sub) * ‖E‖ := by
      have hdiff : D_all = D_sub - ‖G‖ * ‖E‖ := by simp only [D_all, D_sub]; ring
      rw [hdiff, sub_div, div_self hD_sub.ne', div_mul_eq_mul_div]
    linarith
  have hd_nonneg : 0 ≤ d := add_nonneg (sphereGap_nonneg T T') (sphereGap_nonneg S S')
  have hN_nonneg : 0 ≤ N := by positivity
  calc ‖outerInverseWith (A + E) T' S' - G‖
      ≤ (‖G' - G‖ + ‖G'‖ * ‖E‖ * ‖G‖) / (1 - ‖G'‖ * ‖E‖) := hstep1
    _ ≤ (N / D_sub) / (1 - ‖G'‖ * ‖E‖) :=
        div_le_div_of_nonneg_right hnum (sub_pos.mpr hE').le
    _ ≤ (N / D_sub) / (D_all / D_sub) :=
        div_le_div_of_nonneg_left (div_nonneg hN_nonneg hD_sub.le) (div_pos hD_all hD_sub) hden
    _ = N / D_all := div_div_div_cancel_right₀ hD_sub.ne' N D_all

/-- Bundled full perturbation theorem for $A_{T,S}^{(2)}$: for closed subspaces $T, T' \subseteq X$
and $S, S' \subseteq Y$ such that $A_{T,S}^{(2)}$ exists,
$\max\{\hat\delta(T, T'), \hat\delta(S, S')\} < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-2}$, and
$\|A_{T,S}^{(2)}\| \|E\| < (1 + \|A_{T,S}^{(2)}\| \|A\|)^{-1}$, the perturbed outer inverse
$(A + E)_{T',S'}^{(2)}$ exists, all three nested $(I_X + \cdots)$ factors are invertible, the
combined denominator $1 - \|A_{T,S}^{(2)}\| (\|E\| + \|A\| (\hat\delta(T, T') +
\hat\delta(S, S')))$ is strictly positive, and $(A + E)_{T',S'}^{(2)}$ satisfies the explicit
representation, norm upper bound, and golden-ratio perturbation bound. -/
theorem hasOuterInverseWith_perturb_all
    (A E : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S S' : Submodule ℂ Y}
    (hT : IsClosed (T : Set X)) (hT' : IsClosed (T' : Set X))
    (hS : IsClosed (S : Set Y)) (hS' : IsClosed (S' : Set Y))
    (hEx : HasOuterInverseWith A T S)
    (hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ <
      1 / (1 + ‖outerInverseWith A T S‖ * ‖A‖)) :
    HasOuterInverseWith (A + E) T' S' ∧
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
      IsUnit
        (1 + hilbertProj T' ∘L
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
          outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L hilbertProj S'ᗮ ∘L E) ∧
      0 < 1 - ‖outerInverseWith A T S‖ *
        (‖E‖ + ‖A‖ * (sphereGap T T' + sphereGap S S')) ∧
      outerInverseWith (A + E) T' S' =
        Ring.inverse
          (1 + hilbertProj T' ∘L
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
            outerInverseWith A T S ∘L hilbertProj Sᗮ ∘L hilbertProj S'ᗮ ∘L E) ∘L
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
      ‖outerInverseWith (A + E) T' S'‖ ≤
        ‖outerInverseWith A T S‖ /
          (1 - ‖outerInverseWith A T S‖ *
            (‖E‖ + ‖A‖ * (sphereGap T T' + sphereGap S S'))) ∧
      ‖outerInverseWith (A + E) T' S' - outerInverseWith A T S‖ ≤
        ‖outerInverseWith A T S‖ ^ 2 *
          (‖E‖ + (1 + Real.sqrt 5) / 2 * ‖A‖ * (sphereGap T T' + sphereGap S S')) /
          (1 - ‖outerInverseWith A T S‖ *
            (‖E‖ + ‖A‖ * (sphereGap T T' + sphereGap S S'))) :=
  ⟨hasOuterInverseWith_add_of_max_sphereGap_lt A E hT hT' hS hS' hEx hgap hE,
    isUnit_inner_perturb_both hgap,
    isUnit_outer_perturb_both hgap,
    isUnit_full_perturb A E hT hT' hS hS' hEx hgap hE,
    pos_one_sub_norm_mul_op_and_sphereGap A E hEx hgap hE,
    outerInverseWith_perturb_all_eq A E hT hT' hS hS' hEx hgap hE,
    norm_outerInverseWith_perturb_all_le A E hT hT' hS hS' hEx hgap hE,
    norm_outerInverseWith_perturb_all_sub_le A E hT hT' hS hS' hEx hgap hE⟩

end HilbertFullPerturbation

/-! ### Infinite-dimensional joint non-degeneracy witness on $\ell^2(\mathbb{N}, \mathbb{C})$ -/

section InfiniteDimWitness

private lemma directedSphereGap_span_singleton_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u₁ u₂ : H} (hu₁ : ‖u₁‖ = 1) :
    directedSphereGap (Submodule.span ℂ {u₁}) (Submodule.span ℂ {u₂}) ≤ ‖u₁ - u₂‖ := by
  refine (directedSphereGap_le_iff (norm_nonneg _)).mpr fun x hx ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hmem : c • u₂ ∈ (Submodule.span ℂ {u₂} : Set H) :=
    Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  rw [dist_eq_norm, ← smul_sub, norm_smul, norm_smul, hu₁, mul_one, mul_comm]

private lemma sphereGap_span_singleton_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u₁ u₂ : H} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    sphereGap (Submodule.span ℂ {u₁}) (Submodule.span ℂ {u₂}) ≤ ‖u₁ - u₂‖ := by
  rw [sphereGap_def]
  refine max_le (directedSphereGap_span_singleton_le hu₁) ?_
  exact (directedSphereGap_span_singleton_le hu₂).trans_eq (norm_sub_rev u₂ u₁)

private lemma tilt_unit_and_gap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u w : H} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (horth : ⟪u, w⟫_ℂ = 0) :
    let v : H := (40 / 41 : ℂ) • u + (9 / 41 : ℂ) • w
    ‖v‖ = 1 ∧
      Submodule.span ℂ {v} ≠ Submodule.span ℂ {u} ∧
      0 < sphereGap (Submodule.span ℂ {u}) (Submodule.span ℂ {v}) ∧
      sphereGap (Submodule.span ℂ {u}) (Submodule.span ℂ {v}) < 1 / 4 := by
  intro v
  have horth' : ⟪(40 / 41 : ℂ) • u, (9 / 41 : ℂ) • w⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth'
    rw [norm_smul, norm_smul, hu, hw, mul_one, mul_one] at hpyth
    have h40 : ‖(40 / 41 : ℂ)‖ = 40 / 41 := by norm_num
    have h9 : ‖(9 / 41 : ℂ)‖ = 9 / 41 := by norm_num
    rw [h40, h9] at hpyth
    linarith
  have hv_norm : ‖v‖ = 1 := by
    nlinarith [norm_nonneg v]
  have hne : Submodule.span ℂ {v} ≠ Submodule.span ℂ {u} := by
    intro heq
    have hv_mem : v ∈ Submodule.span ℂ {u} := heq ▸ Submodule.mem_span_singleton_self v
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
    have horth_wu : ⟪w, u⟫_ℂ = 0 := inner_eq_zero_symm.mp horth
    have h1 : ⟪w, v⟫_ℂ = 0 := by
      rw [← hc, inner_smul_right, horth_wu, mul_zero]
    have h2 : ⟪w, v⟫_ℂ = (9 / 41 : ℂ) := by
      simp only [v, inner_add_right, inner_smul_right, horth_wu, mul_zero, zero_add]
      have hww : ⟪w, w⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hw]
        norm_num
      rw [hww, mul_one]
    rw [h1] at h2
    norm_num at h2
  have hU_closed : IsClosed ((Submodule.span ℂ {u} : Submodule ℂ H) : Set H) :=
    (Submodule.span ℂ {u}).isClosed_of_finiteDimensional
  have hV_closed : IsClosed ((Submodule.span ℂ {v} : Submodule ℂ H) : Set H) :=
    (Submodule.span ℂ {v}).isClosed_of_finiteDimensional
  have hgap_pos : 0 < sphereGap (Submodule.span ℂ {u}) (Submodule.span ℂ {v}) := by
    refine lt_of_le_of_ne (sphereGap_nonneg (Submodule.span ℂ {u}) _) fun h0 ↦ hne ?_
    exact ((sphereGap_eq_zero_iff hU_closed hV_closed).mp h0.symm).symm
  have hdiff_lt : ‖u - v‖ < 1 / 4 := by
    have hrew : u - v = (1 / 41 : ℂ) • u - (9 / 41 : ℂ) • w := by
      simp only [v]
      module
    rw [hrew]
    calc ‖(1 / 41 : ℂ) • u - (9 / 41 : ℂ) • w‖
        ≤ ‖(1 / 41 : ℂ) • u‖ + ‖(9 / 41 : ℂ) • w‖ := norm_sub_le _ _
      _ = ‖(1 / 41 : ℂ)‖ * ‖u‖ + ‖(9 / 41 : ℂ)‖ * ‖w‖ := by rw [norm_smul, norm_smul]
      _ < 1 / 4 := by
          rw [hu, hw]
          norm_num
  exact ⟨hv_norm, hne, hgap_pos, (sphereGap_span_singleton_le hu hv_norm).trans_lt hdiff_lt⟩

/-- Joint non-degenerate infinite-dimensional Hilbert-space witness on $\ell^2(\mathbb{N},
\mathbb{C})$ (`lp (fun _ : ℕ ↦ ℂ) 2`): there exist bounded operators $A, E$ with $A$ neither
injective nor surjective (`A.ker ≠ ⊥`, `A.range ≠ ⊤`) and $E \ne 0$, together with proper nontrivial
closed subspaces $T, T', S, S'$ satisfying $T' \ne T$ and $S' \ne S$, such that all hypotheses of
`hasOuterInverseWith_perturb_all` hold simultaneously, both subspace gaps are strictly positive, and
$(A + E)_{T',S'}^{(2)}$ exists and differs from $A_{T,S}^{(2)}$. -/
theorem exists_infiniteDim_joint_perturbation_witness_lp :
    ∃ (A E : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (T T' S S' : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)),
      IsClosed (T : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      IsClosed (T' : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      IsClosed (S : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      IsClosed (S' : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      HasOuterInverseWith A T S ∧
      max (sphereGap T T') (sphereGap S S') <
        1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2 ∧
      ‖outerInverseWith A T S‖ * ‖E‖ <
        1 / (1 + ‖outerInverseWith A T S‖ * ‖A‖) ∧
      T ≠ ⊥ ∧ T ≠ ⊤ ∧ S ≠ ⊥ ∧ S ≠ ⊤ ∧
      T' ≠ T ∧ S' ≠ S ∧ E ≠ 0 ∧
      0 < sphereGap T T' ∧ 0 < sphereGap S S' ∧
      A.ker ≠ ⊥ ∧ A.range ≠ ⊤ ∧
      HasOuterInverseWith (A + E) T' S' ∧
      outerInverseWith (A + E) T' S' ≠ outerInverseWith A T S := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lp.single 2 n (1 : ℂ)
  have he_norm : ∀ n : ℕ, ‖e n‖ = 1 := fun n ↦ by
    simpa only [norm_one] using lp.norm_single (E := fun _ : ℕ ↦ ℂ) zero_lt_two n (1 : ℂ)
  have he_ne : ∀ n : ℕ, e n ≠ 0 := fun n h0 ↦ by
    have h1 := he_norm n
    rw [h0, norm_zero] at h1
    norm_num at h1
  have he_orth : ∀ {m n : ℕ}, m ≠ n → ⟪e m, e n⟫_ℂ = 0 := by
    intro m n hmn
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hmn, inner_zero_right]
  let W : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := Submodule.span ℂ ({e 0, e 1} : Set _)
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton (e 1)).insert (e 0))
  have hW_closed : IsClosed (W : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := W.isClosed_of_finiteDimensional
  let A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := hilbertProj W
  let T : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := Submodule.span ℂ {e 0}
  let S : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := Tᗮ
  let u₁ : lp (fun _ : ℕ ↦ ℂ) 2 := (40 / 41 : ℂ) • e 0 + (9 / 41 : ℂ) • e 1
  let u₂ : lp (fun _ : ℕ ↦ ℂ) 2 := (40 / 41 : ℂ) • e 0 + (9 / 41 : ℂ) • e 2
  let T' : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := Submodule.span ℂ {u₁}
  let M' : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := Submodule.span ℂ {u₂}
  let S' : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := M'ᗮ
  let E : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (1 / 10 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
  have hT_closed : IsClosed (T : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := T.isClosed_of_finiteDimensional
  have hT'_closed : IsClosed (T' : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := T'.isClosed_of_finiteDimensional
  have hM'_closed : IsClosed (M' : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := M'.isClosed_of_finiteDimensional
  have hS_closed : IsClosed (S : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := T.isClosed_orthogonal
  have hS'_closed : IsClosed (S' : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := M'.isClosed_orthogonal
  have hT_le_W : T ≤ W :=
    Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert (e 0) {e 1}))
  have hIso : IsOuterInverseWith A T S (hilbertProj T) := by
    rw [isOuterInverseWith_iff]
    refine ⟨?_, range_hilbertProj_of_isClosed hT_closed, ker_hilbertProj T⟩
    ext y
    have hyT : hilbertProj T y ∈ T := hilbertProj_apply_mem_of_isClosed hT_closed y
    have hAy : A (hilbertProj T y) = hilbertProj T y := hilbertProj_apply_of_mem (hT_le_W hyT)
    simp only [comp_apply, hAy, hilbertProj_apply_hilbertProj T]
  have hEx : HasOuterInverseWith A T S := ⟨hilbertProj T, hIso⟩
  have hG_eq : outerInverseWith A T S = hilbertProj T := hIso.outerInverseWith_eq
  have he0_W : e 0 ∈ W := hT_le_W (Submodule.mem_span_singleton_self (e 0))
  have hA_norm : ‖A‖ = 1 := by
    refine le_antisymm (norm_hilbertProj_le_one W) ?_
    have hfix : A (e 0) = e 0 := hilbertProj_apply_of_mem he0_W
    have hle := A.le_opNorm (e 0)
    rw [hfix, he_norm 0, mul_one] at hle
    exact hle
  have hG_norm : ‖outerInverseWith A T S‖ = 1 := by
    rw [hG_eq]
    refine le_antisymm (norm_hilbertProj_le_one T) ?_
    have hfix : hilbertProj T (e 0) = e 0 :=
      hilbertProj_apply_of_mem (Submodule.mem_span_singleton_self (e 0))
    have hle := (hilbertProj T).le_opNorm (e 0)
    rw [hfix, he_norm 0, mul_one] at hle
    exact hle
  obtain ⟨_, hT'_ne_T, hgapT_pos, hgapT_lt⟩ :=
    tilt_unit_and_gap (he_norm 0) (he_norm 1) (he_orth (by decide))
  obtain ⟨_, hM'_ne_T, hgapM_pos, hgapM_lt⟩ :=
    tilt_unit_and_gap (he_norm 0) (he_norm 2) (he_orth (by decide))
  have hgapS_eq : sphereGap S S' = sphereGap T M' := sphereGap_orthogonal T M'
  have hgapS_pos : 0 < sphereGap S S' := hgapS_eq ▸ hgapM_pos
  have hgapS_lt : sphereGap S S' < 1 / 4 := hgapS_eq ▸ hgapM_lt
  have hgap : max (sphereGap T T') (sphereGap S S') <
      1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖) ^ 2 := by
    rw [hA_norm, hG_norm]
    norm_num [max_lt_iff]
    exact ⟨hgapT_lt, hgapS_lt⟩
  have hE_norm_le : ‖E‖ ≤ 1 / 10 := by
    calc ‖E‖ = ‖(1 / 10 : ℂ)‖ * ‖(1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)‖ :=
          norm_smul _ _
      _ ≤ (1 / 10) * 1 := by
          have h10 : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
          rw [h10]
          exact mul_le_mul_of_nonneg_left norm_id_le (by norm_num)
      _ = 1 / 10 := mul_one _
  have hE : ‖outerInverseWith A T S‖ * ‖E‖ <
      1 / (1 + ‖outerInverseWith A T S‖ * ‖A‖) := by
    rw [hG_norm, hA_norm]
    linarith
  have he1_S : e 1 ∈ S := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [inner_smul_left, he_orth (by decide), mul_zero]
  have he2_W_orth : e 2 ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun y z _ _ hy hz ↦ by rw [inner_add_left, hy, hz, add_zero])
      (fun c y _ hy ↦ by rw [inner_smul_left, hy, mul_zero]) hx
    rcases Set.mem_insert_iff.mp hy with rfl | hy1
    · exact he_orth (by decide)
    · rw [Set.mem_singleton_iff.mp hy1]
      exact he_orth (by decide)
  have hT_ne_bot : T ≠ ⊥ := fun h ↦ he_ne 0 ((Submodule.mem_bot ℂ).mp (h ▸
    Submodule.mem_span_singleton_self (e 0)))
  have hT_ne_top : T ≠ ⊤ := fun h ↦ he_ne 1 <| by
    have hmem : e 1 ∈ T ⊓ Tᗮ := ⟨h ▸ Submodule.mem_top, he1_S⟩
    rwa [T.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  have hS_ne_bot : S ≠ ⊥ := fun h ↦ he_ne 1 ((Submodule.mem_bot ℂ).mp (h ▸ he1_S))
  have hS_ne_top : S ≠ ⊤ := fun h ↦ he_ne 0 <| by
    have he0_S : e 0 ∈ S := h ▸ Submodule.mem_top
    have hmem : e 0 ∈ T ⊓ Tᗮ := ⟨Submodule.mem_span_singleton_self (e 0), he0_S⟩
    rwa [T.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  have hS'_ne_S : S' ≠ S := fun h ↦ by
    have : CompleteSpace T := hT_closed.completeSpace_coe
    have : CompleteSpace M' := hM'_closed.completeSpace_coe
    have horth := congrArg Submodule.orthogonal h
    rw [M'.orthogonal_orthogonal, T.orthogonal_orthogonal] at horth
    exact hM'_ne_T horth
  have hE_ne_zero : E ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 (e 0)
    simp only [E, smul_apply, zero_apply, smul_eq_zero] at h1
    rcases h1 with hnum | he0
    · norm_num at hnum
    · exact he_ne 0 he0
  have hA_ker_ne_bot : A.ker ≠ ⊥ := fun h ↦ he_ne 2 <| by
    have hmem : e 2 ∈ A.ker := by
      rw [LinearMap.mem_ker, coe_coe]
      exact hilbertProj_apply_of_mem_orthogonal he2_W_orth
    exact (Submodule.mem_bot ℂ).mp (h ▸ hmem)
  have hA_range_ne_top : A.range ≠ ⊤ := fun h ↦ he_ne 2 <| by
    have hW_top : W = ⊤ := (range_hilbertProj_of_isClosed hW_closed).symm.trans h
    have hmem : e 2 ∈ W ⊓ Wᗮ := ⟨hW_top ▸ Submodule.mem_top, he2_W_orth⟩
    rwa [W.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  have hEx_all : HasOuterInverseWith (A + E) T' S' :=
    hasOuterInverseWith_add_of_max_sphereGap_lt A E hT_closed hT'_closed hS_closed hS'_closed
      hEx hgap hE
  have hG_ne : outerInverseWith (A + E) T' S' ≠ outerInverseWith A T S := fun heq ↦ by
    have hr := congrArg LinearMap.range (congrArg ContinuousLinearMap.toLinearMap heq)
    change (outerInverseWith (A + E) T' S').range = (outerInverseWith A T S).range at hr
    rw [hEx_all.range_outerInverseWith, hEx.range_outerInverseWith] at hr
    exact hT'_ne_T hr
  exact ⟨A, E, T, T', S, S', hT_closed, hT'_closed, hS_closed, hS'_closed, hEx, hgap, hE,
    hT_ne_bot, hT_ne_top, hS_ne_bot, hS_ne_top, hT'_ne_T, hS'_ne_S, hE_ne_zero,
    hgapT_pos, hgapS_pos, hA_ker_ne_bot, hA_range_ne_top, hEx_all, hG_ne⟩

end InfiniteDimWitness

end Papers.arxiv_1209_1767
