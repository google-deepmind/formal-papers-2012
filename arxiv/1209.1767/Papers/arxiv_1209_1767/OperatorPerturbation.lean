module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fapeng Du and Yifeng Xue,
"Perturbation analysis of $A_{T,S}^{(2)}$ on Hilbert spaces", arXiv:1209.1767 (v1),
https://arxiv.org/abs/1209.1767. Original paper copyright (c) 2012 Fapeng Du and Yifeng Xue,
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1209_1767.Defs
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Subspace-Image Gap Distortion and Operator Perturbation for $A_{T,S}^{(2)}$

Subspace-image gap distortion bounds and operator perturbation results for the outer generalized
inverse $A_{T,S}^{(2)}$ on complex Hilbert spaces, following Section 3 of Fapeng Du and Yifeng Xue,
*Perturbation analysis of $A_{T,S}^{(2)}$ on Hilbert spaces* (`arXiv:1209.1767v1`), built over
`Papers.arxiv_1209_1767.Defs`.

All paper-specific declarations live in `namespace Papers.arxiv_1209_1767`.

## Main declarations

* **Subspace-image gap distortion**:
  - `Papers.arxiv_1209_1767.directedSphereGap_map_le_of_hasOuterInverseWith`: forward directed
    gap bound $\delta(A T, A T') \le \|A\| \|A_{T,S}^{(2)}\| \delta(T, T')$.
  - `Papers.arxiv_1209_1767.sub_one_add_mul_directedSphereGap_mul_norm_le`: key lower estimate
    for $\|A_{T,S}^{(2)}\| \|A x'\|$ on $x' \in T'$.
  - `Papers.arxiv_1209_1767.ker_inf_eq_bot_of_sphereGap_lt`,
    `Papers.arxiv_1209_1767.isClosed_map_of_sphereGap_lt`: injectivity of $A$ on $T'$ and
    closedness of $A T'$ under $\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-1}$.
  - `Papers.arxiv_1209_1767.directedSphereGap_map_rev_le_of_hasOuterInverseWith`: reverse
    directed gap bound $\delta(A T', A T) \le \dots$.
  - `Papers.arxiv_1209_1767.sphereGap_map_le`,
    `Papers.arxiv_1209_1767.sphereGap_map_le_of_hasOuterInverseWith`: full gap distortion bound
    and closedness of $A T, A T'$.
* **Operator perturbation**:
  - `Papers.arxiv_1209_1767.isUnit_one_add_outerInverseWith_comp`,
    `Papers.arxiv_1209_1767.isUnit_one_add_comp_outerInverseWith`,
    `Papers.arxiv_1209_1767.ringInverse_one_add_outerInverseWith_comm`: invertibility of
    $I_X + A_{T,S}^{(2)} E$ and $I_Y + E A_{T,S}^{(2)}$ and intertwining identity.
  - `Papers.arxiv_1209_1767.hasOuterInverseWith_add`,
    `Papers.arxiv_1209_1767.outerInverseWith_add_eq`,
    `Papers.arxiv_1209_1767.outerInverseWith_add_eq_comp_right`,
    `Papers.arxiv_1209_1767.outerInverseWith_add_sub_self`,
    `Papers.arxiv_1209_1767.outerInverseWith_add_sub_eq`: existence, formulas, and difference
    identities for $(A + E)_{T,S}^{(2)}$.
  - `Papers.arxiv_1209_1767.norm_outerInverseWith_add_le`,
    `Papers.arxiv_1209_1767.norm_outerInverseWith_add_sub_le`,
    `Papers.arxiv_1209_1767.hasOuterInverseWith_add_operator`: norm bounds and bundled operator
    perturbation theorem.

## Source correspondence

Source file: `main.tex` (`arXiv:1209.1767v1`):
* Section 3:
  `Papers.arxiv_1209_1767.sub_one_add_mul_directedSphereGap_mul_norm_le`.
* Section 3:
  `Papers.arxiv_1209_1767.directedSphereGap_map_le_of_hasOuterInverseWith`,
  `Papers.arxiv_1209_1767.ker_inf_eq_bot_of_sphereGap_lt`,
  `Papers.arxiv_1209_1767.isClosed_map_of_sphereGap_lt`,
  `Papers.arxiv_1209_1767.directedSphereGap_map_rev_le_of_hasOuterInverseWith`,
  `Papers.arxiv_1209_1767.sphereGap_map_le`,
  `Papers.arxiv_1209_1767.sphereGap_map_le_of_hasOuterInverseWith`.
* Section 3:
  `Papers.arxiv_1209_1767.ringInverse_one_add_outerInverseWith_comm`.
* Section 3:
  `Papers.arxiv_1209_1767.isUnit_one_add_outerInverseWith_comp`,
  `Papers.arxiv_1209_1767.isUnit_one_add_comp_outerInverseWith`,
  `Papers.arxiv_1209_1767.hasOuterInverseWith_add`,
  `Papers.arxiv_1209_1767.outerInverseWith_add_eq`,
  `Papers.arxiv_1209_1767.outerInverseWith_add_eq_comp_right`,
  `Papers.arxiv_1209_1767.outerInverseWith_add_sub_self`,
  `Papers.arxiv_1209_1767.outerInverseWith_add_sub_eq`,
  `Papers.arxiv_1209_1767.norm_outerInverseWith_add_le`,
  `Papers.arxiv_1209_1767.norm_outerInverseWith_add_sub_le`,
  `Papers.arxiv_1209_1767.hasOuterInverseWith_add_operator`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1209_1767

open ContinuousLinearMap

section GapDistortionPre

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- Forward directed gap bound for operator images: when $A_{T,S}^{(2)}$ exists,
$\delta(A T, A T') \le \|A\| \|A_{T,S}^{(2)}\| \delta(T, T')$. -/
theorem directedSphereGap_map_le_of_hasOuterInverseWith
    (A : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S) :
    directedSphereGap (T.map (A : X →ₗ[ℂ] Y)) (T'.map (A : X →ₗ[ℂ] Y)) ≤
      ‖A‖ * ‖outerInverseWith A T S‖ * directedSphereGap T T' := by
  have hc : 0 ≤ ‖A‖ * ‖outerInverseWith A T S‖ * directedSphereGap T T' :=
    mul_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg _)) (directedSphereGap_nonneg T T')
  refine (directedSphereGap_le_iff hc).mpr fun y hy ↦ ?_
  rcases Submodule.mem_map.mp hy with ⟨x, hxT, rfl⟩
  have hx_eq : outerInverseWith A T S (A x) = x :=
    hEx.outerInverseWith_comp_apply_of_mem hxT
  have hx_norm : ‖x‖ ≤ ‖outerInverseWith A T S‖ * ‖A x‖ := by
    calc ‖x‖ = ‖outerInverseWith A T S (A x)‖ := congrArg norm hx_eq.symm
      _ ≤ ‖outerInverseWith A T S‖ * ‖A x‖ := (outerInverseWith A T S).le_opNorm (A x)
  calc Metric.infDist (A x) ((T'.map (A : X →ₗ[ℂ] Y) : Submodule ℂ Y) : Set Y)
      ≤ ‖A‖ * Metric.infDist x (T' : Set X) := infDist_map_le_opNorm_mul_infDist A T' x
    _ ≤ ‖A‖ * (directedSphereGap T T' * ‖x‖) :=
        mul_le_mul_of_nonneg_left (infDist_le_directedSphereGap_mul_norm hxT)
          (norm_nonneg A)
    _ ≤ ‖A‖ * (directedSphereGap T T' * (‖outerInverseWith A T S‖ * ‖A x‖)) := by
        gcongr
        exact directedSphereGap_nonneg T T'
    _ = ‖A‖ * ‖outerInverseWith A T S‖ * directedSphereGap T T' * ‖A x‖ := by ring

private lemma norm_outerInverseWith_pos_of_ne_bot
    {A : X →L[ℂ] Y} {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S) (hTne : T ≠ ⊥) :
    0 < ‖outerInverseWith A T S‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ hTne ?_
  rw [← hEx.range_outerInverseWith, h0]
  exact LinearMap.range_zero

/-- Key lower norm estimate on $T'$: whenever $A_{T,S}^{(2)}$ exists and $x' \in T'$,
`(1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * directedSphereGap T' T) * ‖x'‖ ≤
‖outerInverseWith A T S‖ * ‖A x'‖`. -/
theorem sub_one_add_mul_directedSphereGap_mul_norm_le
    (A : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S) {x' : X} (hx' : x' ∈ T') :
    (1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * directedSphereGap T' T) * ‖x'‖ ≤
      ‖outerInverseWith A T S‖ * ‖A x'‖ := by
  by_cases hT : T = ⊥
  · subst hT
    have hG0 : outerInverseWith A ⊥ S = 0 := hEx.outerInverseWith_bot_eq_zero.2
    rw [hG0, norm_zero, mul_zero, add_zero, one_mul, zero_mul]
    by_cases hx0 : x' = 0
    · subst hx0
      simp
    · have hdist : Metric.infDist x' ((⊥ : Submodule ℂ X) : Set X) = ‖x'‖ := by
        rw [Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right]
      have h1 : 1 ≤ directedSphereGap T' ⊥ := by
        have hle := infDist_le_directedSphereGap_mul_norm (N := (⊥ : Submodule ℂ X)) hx'
        rw [hdist] at hle
        exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hx0)).mp hle
      have hgap1 : directedSphereGap T' ⊥ = 1 :=
        le_antisymm (directedSphereGap_le_one T' ⊥) h1
      rw [hgap1, sub_self, zero_mul]
  · set G := outerInverseWith A T S
    have hGpos : 0 < ‖G‖ := norm_outerInverseWith_pos_of_ne_bot hEx hT
    have hpt : ∀ x ∈ T, ‖x'‖ - ‖G‖ * ‖A x'‖ ≤ (1 + ‖A‖ * ‖G‖) * ‖x' - x‖ := by
      intro x hxT
      have hx_norm : ‖x‖ ≤ ‖G‖ * ‖A x‖ := by
        calc ‖x‖ = ‖G (A x)‖ := congrArg norm (hEx.outerInverseWith_comp_apply_of_mem hxT).symm
          _ ≤ ‖G‖ * ‖A x‖ := G.le_opNorm (A x)
      have hx'x : ‖x'‖ - ‖x‖ ≤ ‖x' - x‖ := norm_sub_norm_le x' x
      have hAx : ‖A x‖ - ‖A x'‖ ≤ ‖A‖ * ‖x' - x‖ := by
        calc ‖A x‖ - ‖A x'‖ ≤ ‖A x - A x'‖ := norm_sub_norm_le (A x) (A x')
          _ = ‖-(A (x' - x))‖ := by rw [← map_neg, neg_sub, map_sub]
          _ = ‖A (x' - x)‖ := norm_neg _
          _ ≤ ‖A‖ * ‖x' - x‖ := A.le_opNorm (x' - x)
      nlinarith
    have hinf_le : ‖x'‖ - ‖G‖ * ‖A x'‖ ≤
        (1 + ‖A‖ * ‖G‖) * Metric.infDist x' (T : Set X) := by
      have hc : 0 < 1 + ‖A‖ * ‖G‖ := by positivity
      have hdiv : (‖x'‖ - ‖G‖ * ‖A x'‖) / (1 + ‖A‖ * ‖G‖) ≤ Metric.infDist x' (T : Set X) := by
        rw [infDist_coe_eq_sInf_norm_sub]
        refine le_csInf (Set.Nonempty.image _ ⟨0, T.zero_mem⟩) ?_
        rintro _ ⟨x, hxT, rfl⟩
        exact (div_le_iff₀' hc).mpr (hpt x hxT)
      exact (div_le_iff₀' hc).mp hdiv
    have hdist : (1 + ‖A‖ * ‖G‖) * Metric.infDist x' (T : Set X) ≤
        (1 + ‖A‖ * ‖G‖) * (directedSphereGap T' T * ‖x'‖) :=
      mul_le_mul_of_nonneg_left (infDist_le_directedSphereGap_mul_norm hx')
        (by positivity)
    linarith

private lemma denom_pos_of_sphereGap_lt
    (A : X →L[ℂ] Y) (T T' : Submodule ℂ X) (S : Submodule ℂ Y)
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    0 < 1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T' := by
  have hc : 0 < 1 + ‖A‖ * ‖outerInverseWith A T S‖ := by positivity
  rw [lt_div_iff₀' hc] at hgap
  linarith

/-- If $A_{T,S}^{(2)}$ exists and $\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-1}$, then
$N(A) \cap T' = \{0\}$. -/
theorem ker_inf_eq_bot_of_sphereGap_lt
    (A : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S)
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    A.ker ⊓ T' = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x' hx'
  rcases Submodule.mem_inf.mp hx' with ⟨hxA, hxT'⟩
  rw [LinearMap.mem_ker, coe_coe] at hxA
  have h1 := sub_one_add_mul_directedSphereGap_mul_norm_le A hEx hxT'
  rw [hxA, norm_zero, mul_zero] at h1
  have hden : 0 < 1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T' :=
    denom_pos_of_sphereGap_lt A T T' S hgap
  have hdir : directedSphereGap T' T ≤ sphereGap T T' := by
    rw [sphereGap_comm]
    exact directedSphereGap_le_sphereGap T' T
  have hden' : 0 < 1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * directedSphereGap T' T := by
    nlinarith [mul_nonneg (norm_nonneg A) (norm_nonneg (outerInverseWith A T S))]
  have hnorm0 : ‖x'‖ ≤ 0 := by nlinarith [norm_nonneg x']
  exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg x'))

/-- Reverse directed gap bound for operator images: when $A_{T,S}^{(2)}$ exists and
$\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-1}$,
$\delta(A T', A T) \le \frac{\|A\| \|A_{T,S}^{(2)}\| \hat\delta(T, T')}
{1 - (1 + \|A\| \|A_{T,S}^{(2)}\|) \hat\delta(T, T')}$. -/
theorem directedSphereGap_map_rev_le_of_hasOuterInverseWith
    (A : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S)
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    directedSphereGap (T'.map (A : X →ₗ[ℂ] Y)) (T.map (A : X →ₗ[ℂ] Y)) ≤
      ‖A‖ * ‖outerInverseWith A T S‖ * sphereGap T T' /
        (1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T') := by
  have hden : 0 < 1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T' :=
    denom_pos_of_sphereGap_lt A T T' S hgap
  have hc : 0 ≤ ‖A‖ * ‖outerInverseWith A T S‖ * sphereGap T T' /
      (1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T') :=
    div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg _))
      (sphereGap_nonneg T T')) hden.le
  refine (directedSphereGap_le_iff hc).mpr fun y hy ↦ ?_
  rcases Submodule.mem_map.mp hy with ⟨x', hx', rfl⟩
  have hdir : directedSphereGap T' T ≤ sphereGap T T' := by
    rw [sphereGap_comm]
    exact directedSphereGap_le_sphereGap T' T
  have h31 : (1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T') * ‖x'‖ ≤
      ‖outerInverseWith A T S‖ * ‖A x'‖ := by
    have h1 := sub_one_add_mul_directedSphereGap_mul_norm_le A hEx hx'
    have hc0 : 0 ≤ 1 + ‖A‖ * ‖outerInverseWith A T S‖ := by positivity
    nlinarith [norm_nonneg x', mul_le_mul_of_nonneg_left hdir hc0]
  have hx'_le : ‖x'‖ ≤ ‖outerInverseWith A T S‖ * ‖A x'‖ /
      (1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T') :=
    (le_div_iff₀ hden).mpr (by linarith)
  calc Metric.infDist (A x') ((T.map (A : X →ₗ[ℂ] Y) : Submodule ℂ Y) : Set Y)
      ≤ ‖A‖ * Metric.infDist x' (T : Set X) := infDist_map_le_opNorm_mul_infDist A T x'
    _ ≤ ‖A‖ * (directedSphereGap T' T * ‖x'‖) :=
        mul_le_mul_of_nonneg_left (infDist_le_directedSphereGap_mul_norm hx')
          (norm_nonneg A)
    _ ≤ ‖A‖ * (sphereGap T T' * ‖x'‖) := by gcongr
    _ ≤ ‖A‖ * (sphereGap T T' * (‖outerInverseWith A T S‖ * ‖A x'‖ /
          (1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T'))) := by
        gcongr
        exact sphereGap_nonneg T T'
    _ = ‖A‖ * ‖outerInverseWith A T S‖ * sphereGap T T' /
          (1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T') * ‖A x'‖ := by
        ring

/-- Minimal-hypothesis gap distortion bound for operator images: when $A_{T,S}^{(2)}$ exists and
$\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-1}$,
$\hat\delta(A T, A T') \le \frac{\|A\| \|A_{T,S}^{(2)}\| \hat\delta(T, T')}
{1 - (1 + \|A\| \|A_{T,S}^{(2)}\|) \hat\delta(T, T')}$. -/
theorem sphereGap_map_le
    (A : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S)
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    sphereGap (T.map (A : X →ₗ[ℂ] Y)) (T'.map (A : X →ₗ[ℂ] Y)) ≤
      ‖A‖ * ‖outerInverseWith A T S‖ * sphereGap T T' /
        (1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T') := by
  have hden : 0 < 1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T' :=
    denom_pos_of_sphereGap_lt A T T' S hgap
  have hden_le : 1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T' ≤ 1 := by
    have hc0 : 0 ≤ (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T' :=
      mul_nonneg (by positivity) (sphereGap_nonneg T T')
    linarith
  have hnum_nonneg : 0 ≤ ‖A‖ * ‖outerInverseWith A T S‖ * sphereGap T T' :=
    mul_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg _)) (sphereGap_nonneg T T')
  have hfwd_num : ‖A‖ * ‖outerInverseWith A T S‖ * directedSphereGap T T' ≤
      ‖A‖ * ‖outerInverseWith A T S‖ * sphereGap T T' :=
    mul_le_mul_of_nonneg_left (directedSphereGap_le_sphereGap T T')
      (mul_nonneg (norm_nonneg A) (norm_nonneg _))
  have hfwd : directedSphereGap (T.map (A : X →ₗ[ℂ] Y)) (T'.map (A : X →ₗ[ℂ] Y)) ≤
      ‖A‖ * ‖outerInverseWith A T S‖ * sphereGap T T' /
        (1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T') := by
    refine (directedSphereGap_map_le_of_hasOuterInverseWith A hEx).trans ?_
    exact hfwd_num.trans (le_div_self hnum_nonneg hden hden_le)
  rw [sphereGap_def]
  exact max_le hfwd (directedSphereGap_map_rev_le_of_hasOuterInverseWith A hEx hgap)

end GapDistortionPre

section GapDistortionComplete

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- If $A_{T,S}^{(2)}$ exists, $T'$ is closed in $X$, and
$\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-1}$, then $A T'$ is closed in $Y$. -/
theorem isClosed_map_of_sphereGap_lt
    (A : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S) (hT' : IsClosed (T' : Set X))
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    IsClosed ((T'.map (A : X →ₗ[ℂ] Y) : Submodule ℂ Y) : Set Y) := by
  by_cases hT : T = ⊥
  · subst hT
    have hG0 : outerInverseWith A ⊥ S = 0 := hEx.outerInverseWith_bot_eq_zero.2
    rw [hG0, norm_zero, mul_zero, add_zero, div_one] at hgap
    have hT'bot : T' = ⊥ := eq_bot_of_sphereGap_bot_lt_one hgap
    subst hT'bot
    rw [Submodule.map_bot, Submodule.bot_coe]
    exact isClosed_singleton
  · have : CompleteSpace T' := hT'.completeSpace_coe
    set G := outerInverseWith A T S
    have hden : 0 < 1 - (1 + ‖A‖ * ‖G‖) * sphereGap T T' :=
      denom_pos_of_sphereGap_lt A T T' S hgap
    have hdir : directedSphereGap T' T ≤ sphereGap T T' := by
      rw [sphereGap_comm]
      exact directedSphereGap_le_sphereGap T' T
    have hden' : 0 < 1 - (1 + ‖A‖ * ‖G‖) * directedSphereGap T' T := by
      nlinarith [mul_nonneg (norm_nonneg A) (norm_nonneg G)]
    let K : NNReal := ⟨‖G‖ / (1 - (1 + ‖A‖ * ‖G‖) * directedSphereGap T' T),
      div_nonneg (norm_nonneg G) hden'.le⟩
    let f : T' →L[ℂ] Y := A ∘L T'.subtypeL
    have hf_anti : AntilipschitzWith K f := by
      refine ContinuousLinearMap.antilipschitz_of_bound f fun x ↦ ?_
      have h1 := sub_one_add_mul_directedSphereGap_mul_norm_le A hEx x.2
      change ‖(x : X)‖ ≤ (‖G‖ / (1 - (1 + ‖A‖ * ‖G‖) * directedSphereGap T' T)) * ‖A (x : X)‖
      rw [div_mul_eq_mul_div, le_div_iff₀ hden']
      linarith
    have hrange_eq : (T'.map (A : X →ₗ[ℂ] Y) : Set Y) = Set.range f := by
      ext y
      simp only [SetLike.mem_coe, Submodule.mem_map, coe_coe, Set.mem_range, f, comp_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨x, hx, hAx⟩ ↦ ⟨x, hx, hAx⟩, fun ⟨x, hx, hAx⟩ ↦ ⟨x, hx, hAx⟩⟩
    rw [hrange_eq]
    exact hf_anti.isClosed_range f.uniformContinuous

/-- Bundled gap distortion theorem for operator images: for subspaces $T, T' \subseteq X$
and $S \subseteq Y$ with $T'$ closed such that $A_{T,S}^{(2)}$ exists and
$\hat\delta(T, T') < (1 + \|A\| \|A_{T,S}^{(2)}\|)^{-1}$, the denominator
$1 - (1 + \|A\| \|A_{T,S}^{(2)}\|) \hat\delta(T, T')$ is positive, both $A T$ and $A T'$ are
closed in $Y$, and
$\hat\delta(A T, A T') \le \frac{\|A\| \|A_{T,S}^{(2)}\| \hat\delta(T, T')}
{1 - (1 + \|A\| \|A_{T,S}^{(2)}\|) \hat\delta(T, T')}$. -/
theorem sphereGap_map_le_of_hasOuterInverseWith
    (A : X →L[ℂ] Y) {T T' : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S) (hT' : IsClosed (T' : Set X))
    (hgap : sphereGap T T' < 1 / (1 + ‖A‖ * ‖outerInverseWith A T S‖)) :
    0 < 1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T' ∧
      IsClosed ((T.map (A : X →ₗ[ℂ] Y) : Submodule ℂ Y) : Set Y) ∧
      IsClosed ((T'.map (A : X →ₗ[ℂ] Y) : Submodule ℂ Y) : Set Y) ∧
      sphereGap (T.map (A : X →ₗ[ℂ] Y)) (T'.map (A : X →ₗ[ℂ] Y)) ≤
        ‖A‖ * ‖outerInverseWith A T S‖ * sphereGap T T' /
          (1 - (1 + ‖A‖ * ‖outerInverseWith A T S‖) * sphereGap T T') :=
  ⟨denom_pos_of_sphereGap_lt A T T' S hgap,
    hEx.isClosed_map,
    isClosed_map_of_sphereGap_lt A hEx hT' hgap,
    sphereGap_map_le A hEx hgap⟩

end GapDistortionComplete

section OperatorPerturbation

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- When $\|A_{T,S}^{(2)}\| \|E\| < 1$, $I_X + A_{T,S}^{(2)} E$ is invertible in `X →L[ℂ] X`. -/
theorem isUnit_one_add_outerInverseWith_comp [CompleteSpace X]
    (A E : X →L[ℂ] Y) {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ < 1) :
    IsUnit (1 + outerInverseWith A T S ∘L E) :=
  isUnit_one_add_of_norm_lt_one ((opNorm_comp_le _ _).trans_lt hE)

/-- When $\|A_{T,S}^{(2)}\| \|E\| < 1$, $I_Y + E A_{T,S}^{(2)}$ is invertible in `Y →L[ℂ] Y`. -/
theorem isUnit_one_add_comp_outerInverseWith [CompleteSpace Y]
    (A E : X →L[ℂ] Y) {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ < 1) :
    IsUnit (1 + E ∘L outerInverseWith A T S) :=
  isUnit_one_add_of_norm_lt_one
    ((opNorm_comp_le _ _).trans_lt (by rwa [mul_comm]))

section OperatorPerturbationComplete

variable [CompleteSpace X] [CompleteSpace Y]

/-- Intertwining identity $(I_X + A_{T,S}^{(2)} E)^{-1} A_{T,S}^{(2)} =
A_{T,S}^{(2)} (I_Y + E A_{T,S}^{(2)})^{-1}$ when $\|A_{T,S}^{(2)}\| \|E\| < 1$. -/
theorem ringInverse_one_add_outerInverseWith_comm
    (A E : X →L[ℂ] Y) {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ < 1) :
    Ring.inverse (1 + outerInverseWith A T S ∘L E) ∘L outerInverseWith A T S =
      outerInverseWith A T S ∘L Ring.inverse (1 + E ∘L outerInverseWith A T S) :=
  ringInverse_one_add_comp_comm (outerInverseWith A T S) E
    (isUnit_one_add_outerInverseWith_comp A E hE)
    (isUnit_one_add_comp_outerInverseWith A E hE)

private lemma isOuterInverseWith_add_candidate
    (A E : X →L[ℂ] Y) {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ < 1) :
    IsOuterInverseWith (A + E) T S
      (Ring.inverse (1 + outerInverseWith A T S ∘L E) ∘L outerInverseWith A T S) := by
  set G := outerInverseWith A T S
  set L : X →L[ℂ] X := Ring.inverse (1 + G ∘L E)
  set R : Y →L[ℂ] Y := Ring.inverse (1 + E ∘L G)
  set B : Y →L[ℂ] X := L ∘L G
  have hGE : ‖G ∘L E‖ < 1 := (opNorm_comp_le G E).trans_lt hE
  have hEG : ‖E ∘L G‖ < 1 := (opNorm_comp_le E G).trans_lt (by rwa [mul_comm])
  have hL_comp : L ∘L (1 + G ∘L E) = 1 := ringInverse_one_add_comp hGE
  have hcomp_L : (1 + G ∘L E) ∘L L = 1 := comp_ringInverse_one_add hGE
  have hR_comp : R ∘L (1 + E ∘L G) = 1 := ringInverse_one_add_comp hEG
  have hcomm : B = G ∘L R := ringInverse_one_add_outerInverseWith_comm A E hE
  refine ⟨?_, ?_, ?_⟩
  · have h_step : B ∘L (A + E) ∘L G = G := by
      calc B ∘L (A + E) ∘L G
          = L ∘L (G ∘L A ∘L G + G ∘L E ∘L G) := by
              ext y
              simp [B, comp_apply, add_apply]
        _ = L ∘L (G + G ∘L E ∘L G) := by rw [hEx.outerInverseWith_comp_self]
        _ = L ∘L ((1 + G ∘L E) ∘L G) := by
              rw [add_comp, one_def, id_comp, comp_assoc]
        _ = (L ∘L (1 + G ∘L E)) ∘L G := by rw [← comp_assoc]
        _ = G := by rw [hL_comp]; rfl
    calc B ∘L (A + E) ∘L B
        = B ∘L (A + E) ∘L (G ∘L R) := by rw [← hcomm]
      _ = (B ∘L (A + E) ∘L G) ∘L R := by
            rw [← comp_assoc (A + E) G R, ← comp_assoc B ((A + E) ∘L G) R]
      _ = G ∘L R := by rw [h_step]
      _ = B := hcomm.symm
  · have hR_surj : Function.Surjective R := by
      intro y
      refine ⟨(1 + E ∘L G) y, ?_⟩
      change (R ∘L (1 + E ∘L G)) y = y
      rw [hR_comp]
      rfl
    have hBR_range : B.range = G.range := by
      rw [hcomm]
      change LinearMap.range ((G : Y →ₗ[ℂ] X) ∘ₗ (R : Y →ₗ[ℂ] Y)) = G.range
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hR_surj, Submodule.map_top]
    exact hBR_range.trans hEx.range_outerInverseWith
  · have hL_inj : Function.Injective L := by
      intro x₁ x₂ hx
      have h1 : ((1 + G ∘L E) ∘L L) x₁ = x₁ := by rw [hcomp_L]; rfl
      have h2 : ((1 + G ∘L E) ∘L L) x₂ = x₂ := by rw [hcomp_L]; rfl
      change (1 + G ∘L E) (L x₁) = x₁ at h1
      change (1 + G ∘L E) (L x₂) = x₂ at h2
      rw [← h1, ← h2, hx]
    have hB_ker : B.ker = G.ker := by
      ext y
      simp only [LinearMap.mem_ker, coe_coe, B, comp_apply]
      exact ⟨fun hy ↦ hL_inj (by simpa only [map_zero] using hy),
        fun hy ↦ by rw [hy, map_zero]⟩
    exact hB_ker.trans hEx.ker_outerInverseWith

/-- Operator perturbation existence theorem: if $A_{T,S}^{(2)}$ exists and
$\|A_{T,S}^{(2)}\| \|E\| < 1$, then $(A + E)_{T,S}^{(2)}$ exists. -/
theorem hasOuterInverseWith_add
    (A E : X →L[ℂ] Y) {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ < 1) :
    HasOuterInverseWith (A + E) T S :=
  ⟨_, isOuterInverseWith_add_candidate A E hEx hE⟩

/-- Left-factor formula for the perturbed outer inverse:
`outerInverseWith (A + E) T S = Ring.inverse (1 + outerInverseWith A T S ∘L E) ∘L
outerInverseWith A T S`. -/
theorem outerInverseWith_add_eq
    (A E : X →L[ℂ] Y) {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ < 1) :
    outerInverseWith (A + E) T S =
      Ring.inverse (1 + outerInverseWith A T S ∘L E) ∘L outerInverseWith A T S :=
  (isOuterInverseWith_add_candidate A E hEx hE).outerInverseWith_eq

/-- Right-factor formula for the perturbed outer inverse:
`outerInverseWith (A + E) T S = outerInverseWith A T S ∘L
Ring.inverse (1 + E ∘L outerInverseWith A T S)`. -/
theorem outerInverseWith_add_eq_comp_right
    (A E : X →L[ℂ] Y) {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ < 1) :
    outerInverseWith (A + E) T S =
      outerInverseWith A T S ∘L Ring.inverse (1 + E ∘L outerInverseWith A T S) :=
  (outerInverseWith_add_eq A E hEx hE).trans
    (ringInverse_one_add_outerInverseWith_comm A E hE)

/-- General two-operator difference identity for the perturbed outer inverse: for any
`G₀ : Y →L[ℂ] X`, `outerInverseWith (A + E) T S - G₀ =
Ring.inverse (1 + outerInverseWith A T S ∘L E) ∘L
(outerInverseWith A T S - G₀ - outerInverseWith A T S ∘L E ∘L G₀)`. -/
theorem outerInverseWith_add_sub_eq
    (A E : X →L[ℂ] Y) {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ < 1) (G₀ : Y →L[ℂ] X) :
    outerInverseWith (A + E) T S - G₀ =
      Ring.inverse (1 + outerInverseWith A T S ∘L E) ∘L
        (outerInverseWith A T S - G₀ - outerInverseWith A T S ∘L E ∘L G₀) := by
  set G := outerInverseWith A T S
  set L := Ring.inverse (1 + G ∘L E)
  have hGE : ‖G ∘L E‖ < 1 := (opNorm_comp_le G E).trans_lt hE
  have hL : L ∘L (1 + G ∘L E) = 1 := ringInverse_one_add_comp hGE
  rw [outerInverseWith_add_eq A E hEx hE]
  calc L ∘L G - G₀
      = L ∘L G - (L ∘L (1 + G ∘L E)) ∘L G₀ := by rw [hL]; rfl
    _ = L ∘L (G - G₀ - G ∘L E ∘L G₀) := by
          ext y
          simp [comp_apply, sub_apply, add_apply]
          abel

/-- Exact difference identity `(A + E)_{T,S}^{(2)} - A_{T,S}^{(2)} =
-(I_X + A_{T,S}^{(2)} E)^{-1} A_{T,S}^{(2)} E A_{T,S}^{(2)}`. -/
theorem outerInverseWith_add_sub_self
    (A E : X →L[ℂ] Y) {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ < 1) :
    outerInverseWith (A + E) T S - outerInverseWith A T S =
      -(Ring.inverse (1 + outerInverseWith A T S ∘L E) ∘L
        outerInverseWith A T S ∘L E ∘L outerInverseWith A T S) := by
  have h := outerInverseWith_add_sub_eq A E hEx hE (outerInverseWith A T S)
  simpa only [sub_self, zero_sub, comp_neg, comp_assoc] using h

/-- Norm upper bound for the perturbed outer inverse:
`‖outerInverseWith (A + E) T S‖ ≤
‖outerInverseWith A T S‖ / (1 - ‖outerInverseWith A T S‖ * ‖E‖)`. -/
theorem norm_outerInverseWith_add_le
    (A E : X →L[ℂ] Y) {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ < 1) :
    ‖outerInverseWith (A + E) T S‖ ≤
      ‖outerInverseWith A T S‖ / (1 - ‖outerInverseWith A T S‖ * ‖E‖) := by
  set G := outerInverseWith A T S
  have hGE : ‖G ∘L E‖ < 1 := (opNorm_comp_le G E).trans_lt hE
  have hinv_le : ‖Ring.inverse (1 + G ∘L E)‖ ≤ 1 / (1 - ‖G‖ * ‖E‖) :=
    (norm_ringInverse_one_add_le hGE).trans
      (one_div_le_one_div_of_le (sub_pos.mpr hE) (by linarith [opNorm_comp_le G E]))
  rw [outerInverseWith_add_eq A E hEx hE]
  calc ‖Ring.inverse (1 + G ∘L E) ∘L G‖
      ≤ ‖Ring.inverse (1 + G ∘L E)‖ * ‖G‖ := opNorm_comp_le _ G
    _ ≤ (1 / (1 - ‖G‖ * ‖E‖)) * ‖G‖ :=
        mul_le_mul_of_nonneg_right hinv_le (norm_nonneg G)
    _ = ‖G‖ / (1 - ‖G‖ * ‖E‖) := by ring

/-- Perturbation norm bound for $(A + E)_{T,S}^{(2)} - A_{T,S}^{(2)}$:
`‖outerInverseWith (A + E) T S - outerInverseWith A T S‖ ≤
‖outerInverseWith A T S‖ ^ 2 * ‖E‖ / (1 - ‖outerInverseWith A T S‖ * ‖E‖)`. -/
theorem norm_outerInverseWith_add_sub_le
    (A E : X →L[ℂ] Y) {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ < 1) :
    ‖outerInverseWith (A + E) T S - outerInverseWith A T S‖ ≤
      ‖outerInverseWith A T S‖ ^ 2 * ‖E‖ / (1 - ‖outerInverseWith A T S‖ * ‖E‖) := by
  set G := outerInverseWith A T S
  have hGE : ‖G ∘L E‖ < 1 := (opNorm_comp_le G E).trans_lt hE
  have hinv_le : ‖Ring.inverse (1 + G ∘L E)‖ ≤ 1 / (1 - ‖G‖ * ‖E‖) :=
    (norm_ringInverse_one_add_le hGE).trans
      (one_div_le_one_div_of_le (sub_pos.mpr hE) (by linarith [opNorm_comp_le G E]))
  rw [outerInverseWith_add_sub_self A E hEx hE, norm_neg]
  calc ‖Ring.inverse (1 + G ∘L E) ∘L G ∘L E ∘L G‖
      ≤ ‖Ring.inverse (1 + G ∘L E)‖ * ‖G ∘L E ∘L G‖ := opNorm_comp_le _ _
    _ ≤ ‖Ring.inverse (1 + G ∘L E)‖ * (‖G‖ * ‖E ∘L G‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le G (E ∘L G)) (norm_nonneg _)
    _ ≤ ‖Ring.inverse (1 + G ∘L E)‖ * (‖G‖ * (‖E‖ * ‖G‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (opNorm_comp_le E G) (norm_nonneg G)) (norm_nonneg _)
    _ ≤ (1 / (1 - ‖G‖ * ‖E‖)) * (‖G‖ * (‖E‖ * ‖G‖)) :=
        mul_le_mul_of_nonneg_right hinv_le (by positivity)
    _ = ‖G‖ ^ 2 * ‖E‖ / (1 - ‖G‖ * ‖E‖) := by ring

/-- Bundled operator perturbation theorem for $A_{T,S}^{(2)}$: for subspaces $T \subseteq X$
and $S \subseteq Y$, if $A_{T,S}^{(2)}$ exists and $\|A_{T,S}^{(2)}\| \|E\| < 1$, then
$(A + E)_{T,S}^{(2)}$ exists, equals both
$(I_X + A_{T,S}^{(2)} E)^{-1} A_{T,S}^{(2)}$ and
$A_{T,S}^{(2)} (I_Y + E A_{T,S}^{(2)})^{-1}$, and satisfies the norm bounds
$\|(A + E)_{T,S}^{(2)}\| \le \|A_{T,S}^{(2)}\| / (1 - \|A_{T,S}^{(2)}\| \|E\|)$ and
$\|(A + E)_{T,S}^{(2)} - A_{T,S}^{(2)}\| \le
\|A_{T,S}^{(2)}\|^2 \|E\| / (1 - \|A_{T,S}^{(2)}\| \|E\|)$. -/
theorem hasOuterInverseWith_add_operator
    (A E : X →L[ℂ] Y) {T : Submodule ℂ X} {S : Submodule ℂ Y}
    (hEx : HasOuterInverseWith A T S)
    (hE : ‖outerInverseWith A T S‖ * ‖E‖ < 1) :
    HasOuterInverseWith (A + E) T S ∧
      outerInverseWith (A + E) T S =
        Ring.inverse (1 + outerInverseWith A T S ∘L E) ∘L outerInverseWith A T S ∧
      outerInverseWith (A + E) T S =
        outerInverseWith A T S ∘L Ring.inverse (1 + E ∘L outerInverseWith A T S) ∧
      ‖outerInverseWith (A + E) T S‖ ≤
        ‖outerInverseWith A T S‖ / (1 - ‖outerInverseWith A T S‖ * ‖E‖) ∧
      ‖outerInverseWith (A + E) T S - outerInverseWith A T S‖ ≤
        ‖outerInverseWith A T S‖ ^ 2 * ‖E‖ / (1 - ‖outerInverseWith A T S‖ * ‖E‖) :=
  ⟨hasOuterInverseWith_add A E hEx hE,
    outerInverseWith_add_eq A E hEx hE,
    outerInverseWith_add_eq_comp_right A E hEx hE,
    norm_outerInverseWith_add_le A E hEx hE,
    norm_outerInverseWith_add_sub_le A E hEx hE⟩

end OperatorPerturbationComplete

end OperatorPerturbation

end Papers.arxiv_1209_1767
