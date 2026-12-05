module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Raghupathi, "A Note on the Norm and
   Spectrum of a Foguel Operator", arXiv:1206.6725, https://arxiv.org/abs/1206.6725. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Foguel Operators: Definitions, Quadratic Norm Function, and Spectral Preliminaries

Core definitions and helper lemmas for Mrinal Raghupathi, *"A Note on the Norm and Spectrum of a
Foguel Operator"* (`arXiv:1206.6725`).

## Main declarations

* `Papers.arxiv_1206_6725.foguelOp`: the `2 × 2` block operator `[[V.adjoint, T], [0, V]]` on
  `WithLp 2 (H × H)`.
* `Papers.arxiv_1206_6725.foguelNormBound`: the closed-form function
  `t ↦ (t + √(t ^ 2 + 4)) / 2`.
* `Papers.arxiv_1206_6725.foguelOp_comp_adjoint_of_isometry`: block expansion of
  `R_T ∘L R_T.adjoint` for an isometry `V`.
* `Papers.arxiv_1206_6725.isUnit_of_comp_eq_one_of_isSelfAdjoint`: right-invertibility implies
  invertibility for self-adjoint operators.
* `Papers.arxiv_1206_6725.opNorm_sq_mem_spectrum_self_comp_adjoint`: `‖M‖ ^ 2` lies in the
  spectrum of `M ∘L M.adjoint` on a nontrivial Hilbert space.
* `Papers.arxiv_1206_6725.exists_nontrivial_foguelOp_nonunitary_shift`: intended-domain witness
  exhibiting a nontrivial complex Hilbert space with a non-unitary isometry `V` and nonzero `T`.

## Source correspondence

* Section 1 (`main.tex:90-95`): `foguelOp`.
* Section 2 preamble (`main.tex:114-117`): `isUnit_of_comp_eq_one_of_isSelfAdjoint`.
* Section 2 proof identities (`main.tex:135-139, 195-213`): `foguelOp_comp_adjoint_of_isometry`,
  `foguelNormBound`, `eq_foguelNormBound_iff`, `opNorm_sq_mem_spectrum_self_comp_adjoint`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for full paper discrepancy notes.
-/

@[expose] public section
noncomputable section

open scoped ENNReal InnerProductSpace
open ContinuousLinearMap

namespace Papers.arxiv_1206_6725

section Definitions

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The **Foguel operator** `R_T = [[V.adjoint, T], [0, V]]` on `WithLp 2 (H × H)` associated to
an operator `V : H →L[𝕜] H` (typically an isometry) and symbol `T : H →L[𝕜] H`. -/
def foguelOp (V T : H →L[𝕜] H) : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) :=
  blockOp V.adjoint T 0 V

/-- Definitional unfolding of `foguelOp`. -/
theorem foguelOp_def (V T : H →L[𝕜] H) : foguelOp V T = blockOp V.adjoint T 0 V := rfl

/-- Evaluation of `foguelOp V T` on an element of `WithLp 2 (H × H)`. -/
@[simp, grind =]
theorem foguelOp_apply (V T : H →L[𝕜] H) (x : WithLp 2 (H × H)) :
    foguelOp V T x = WithLp.toLp 2 (V.adjoint x.fst + T x.snd, V x.snd) := by
  simp [foguelOp_def]

/-- Adjoint of the Foguel operator `R_T = [[V.adjoint, T], [0, V]]`. -/
@[simp, grind =]
theorem adjoint_foguelOp (V T : H →L[𝕜] H) :
    (foguelOp V T).adjoint = blockOp V 0 T.adjoint V.adjoint := by
  simp [foguelOp_def, adjoint_blockOp]

/-- Bundle an isometric continuous linear map as a `LinearIsometry`. -/
def linearIsometryOfIsometry {V : H →L[𝕜] H} (hV : Isometry V) : H →ₗᵢ[𝕜] H where
  toLinearMap := V.toLinearMap
  norm_map' := hV.norm_map_of_map_zero (map_zero V)

/-- For an isometry `V : H →L[𝕜] H`, `V.adjoint ∘L V = 1`. -/
theorem adjoint_comp_self_of_isometry {V : H →L[𝕜] H} (hV : Isometry V) :
    V.adjoint ∘L V = 1 := by
  ext x
  refine ext_inner_right 𝕜 fun y ↦ ?_
  rw [comp_apply, adjoint_inner_left, one_apply_eq_self]
  exact (linearIsometryOfIsometry hV).inner_map_map x y

private lemma adjoint_apply_of_isometry {V : H →L[𝕜] H} (hV : Isometry V) (x : H) :
    V.adjoint (V x) = x :=
  DFunLike.congr_fun (adjoint_comp_self_of_isometry hV) x

/-- Block matrix expansion `R_T ∘L R_T.adjoint = [[1 + T ∘L T.adjoint, T ∘L V.adjoint],
[V ∘L T.adjoint, V ∘L V.adjoint]]` for an isometry `V`. -/
theorem foguelOp_comp_adjoint_of_isometry {V : H →L[𝕜] H} (hV : Isometry V) (T : H →L[𝕜] H) :
    foguelOp V T ∘L (foguelOp V T).adjoint =
      blockOp (1 + T ∘L T.adjoint) (T ∘L V.adjoint) (V ∘L T.adjoint) (V ∘L V.adjoint) := by
  rw [adjoint_foguelOp, foguelOp_def, blockOp_comp_blockOp, adjoint_comp_self_of_isometry hV]
  simp

/-- `R_T ∘L R_T.adjoint` is self-adjoint. -/
theorem isSelfAdjoint_foguelOp_comp_adjoint (V T : H →L[𝕜] H) :
    IsSelfAdjoint (foguelOp V T ∘L (foguelOp V T).adjoint) := by
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]

/-- `R_T ∘L R_T.adjoint` is positive. -/
theorem isPositive_foguelOp_comp_adjoint (V T : H →L[𝕜] H) :
    (foguelOp V T ∘L (foguelOp V T).adjoint).IsPositive :=
  isPositive_self_comp_adjoint (foguelOp V T)

omit [CompleteSpace H] in
/-- On a nontrivial Hilbert space, every isometry `V : H →L[𝕜] H` has operator norm `1`. -/
theorem opNorm_eq_one_of_isometry [Nontrivial H] {V : H →L[𝕜] H} (hV : Isometry V) :
    ‖V‖ = 1 :=
  (linearIsometryOfIsometry hV).norm_toContinuousLinearMap

/-- On a nontrivial Hilbert space, `1 ≤ ‖foguelOp V T‖` for every isometry `V`. -/
theorem one_le_opNorm_foguelOp [Nontrivial H] {V : H →L[𝕜] H} (hV : Isometry V) (T : H →L[𝕜] H) :
    1 ≤ ‖foguelOp V T‖ := by
  rw [← opNorm_eq_one_of_isometry (𝕜 := 𝕜) hV, foguelOp_def]
  simpa only [blockEntry22_blockOp] using opNorm_blockEntry22_le (blockOp V.adjoint T 0 V)

/-- A self-adjoint operator on a Hilbert space is invertible whenever it is right-invertible. -/
theorem isUnit_of_comp_eq_one_of_isSelfAdjoint {R S : H →L[𝕜] H}
    (hR : IsSelfAdjoint R) (hRS : R ∘L S = 1) : IsUnit R := by
  have hSR : S.adjoint ∘L R = 1 := by
    have h := congrArg ContinuousLinearMap.adjoint hRS
    rw [adjoint_comp, hR.adjoint_eq, adjoint_one] at h
    exact h
  have hS_eq : S.adjoint = S := by
    ext x
    have h1 := DFunLike.congr_fun hRS x
    have h2 := DFunLike.congr_fun hSR (S x)
    simp only [comp_apply, one_apply_eq_self] at h1 h2
    rw [← h2, h1]
  rw [hS_eq] at hSR
  exact isUnit_iff_exists.mpr ⟨S, hRS, hSR⟩

end Definitions

section QuadraticNormFunction

/-- Closed-form Foguel norm expression `(t + √(t ^ 2 + 4)) / 2`. -/
def foguelNormBound (t : ℝ) : ℝ :=
  (t + Real.sqrt (t ^ 2 + 4)) / 2

/-- Definitional unfolding of `foguelNormBound`. -/
theorem foguelNormBound_def (t : ℝ) :
    foguelNormBound t = (t + Real.sqrt (t ^ 2 + 4)) / 2 := rfl

/-- At `t = 0`, `foguelNormBound 0 = 1`. -/
@[simp]
theorem foguelNormBound_zero : foguelNormBound 0 = 1 := by
  rw [foguelNormBound_def]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- For `0 ≤ t`, `1 ≤ foguelNormBound t`. -/
theorem one_le_foguelNormBound {t : ℝ} (ht : 0 ≤ t) : 1 ≤ foguelNormBound t := by
  rw [foguelNormBound_def]
  have h2 : (2 : ℝ) ≤ Real.sqrt (t ^ 2 + 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- For `0 ≤ t`, `0 < foguelNormBound t`. -/
theorem foguelNormBound_pos {t : ℝ} (ht : 0 ≤ t) : 0 < foguelNormBound t :=
  lt_of_lt_of_le zero_lt_one (one_le_foguelNormBound ht)

/-- `foguelNormBound` is monotone on `[0, ∞)`. -/
theorem foguelNormBound_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    foguelNormBound s ≤ foguelNormBound t := by
  rw [foguelNormBound_def, foguelNormBound_def]
  have hsq : Real.sqrt (s ^ 2 + 4) ≤ Real.sqrt (t ^ 2 + 4) :=
    Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- Quadratic identity `(foguelNormBound t ^ 2 - 1) / foguelNormBound t = t` for `0 ≤ t`. -/
theorem sq_sub_one_div_foguelNormBound {t : ℝ} (ht : 0 ≤ t) :
    (foguelNormBound t ^ 2 - 1) / foguelNormBound t = t := by
  have hxpos : 0 < foguelNormBound t := foguelNormBound_pos ht
  rw [div_eq_iff hxpos.ne', foguelNormBound_def]
  have hsq : Real.sqrt (t ^ 2 + 4) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  nlinarith

/-- For `1 ≤ x` and `0 ≤ t`, `(x ^ 2 - 1) / x = t` holds if and only if `x = foguelNormBound t`. -/
theorem eq_foguelNormBound_iff {x t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t) :
    (x ^ 2 - 1) / x = t ↔ x = foguelNormBound t := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  constructor
  · intro h
    have hquad : x ^ 2 - t * x - 1 = 0 := by
      have hmul : x ^ 2 - 1 = t * x := (div_eq_iff hxpos.ne').mp h
      linarith
    have hdisc : (2 * x - t) ^ 2 = t ^ 2 + 4 := by nlinarith
    have h2xt : 0 ≤ 2 * x - t := by
      have : t * x = x ^ 2 - 1 := by linarith
      nlinarith
    have hsqrt : Real.sqrt (t ^ 2 + 4) = 2 * x - t := by
      rw [← hdisc, Real.sqrt_sq h2xt]
    rw [foguelNormBound_def, hsqrt]
    linarith
  · rintro rfl
    exact sq_sub_one_div_foguelNormBound ht

/-- For `1 < x` and `0 ≤ t`, `(x ^ 2 - 1) ^ 2 / x ^ 2 ≤ t ^ 2` iff `x ≤ foguelNormBound t`. -/
theorem foguelNormBound_le_iff_sq_ge {x t : ℝ} (hx : 1 < x) (ht : 0 ≤ t) :
    (x ^ 2 - 1) ^ 2 / x ^ 2 ≤ t ^ 2 ↔ x ≤ foguelNormBound t := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hnum : 0 ≤ (x ^ 2 - 1) / x := div_nonneg (by nlinarith) hxpos.le
  have hdiv_sq : (x ^ 2 - 1) ^ 2 / x ^ 2 = ((x ^ 2 - 1) / x) ^ 2 := by ring
  rw [hdiv_sq, sq_le_sq₀ hnum ht, div_le_iff₀ hxpos]
  have hb := sq_sub_one_div_foguelNormBound ht
  have hbpos : 0 < foguelNormBound t := foguelNormBound_pos ht
  have hbeq : foguelNormBound t ^ 2 - 1 = t * foguelNormBound t := (div_eq_iff hbpos.ne').mp hb
  constructor
  · intro h
    nlinarith [sq_nonneg (x - foguelNormBound t)]
  · intro h
    nlinarith [sq_nonneg (x - foguelNormBound t)]

/-- For `1 < x` and `0 ≤ t`, `t ^ 2 ≤ (x ^ 2 - 1) ^ 2 / x ^ 2` iff `foguelNormBound t ≤ x`. -/
theorem le_foguelNormBound_iff_sq_le {x t : ℝ} (hx : 1 < x) (ht : 0 ≤ t) :
    t ^ 2 ≤ (x ^ 2 - 1) ^ 2 / x ^ 2 ↔ foguelNormBound t ≤ x := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hnum : 0 ≤ (x ^ 2 - 1) / x := div_nonneg (by nlinarith) hxpos.le
  have hdiv_sq : (x ^ 2 - 1) ^ 2 / x ^ 2 = ((x ^ 2 - 1) / x) ^ 2 := by ring
  rw [hdiv_sq, sq_le_sq₀ ht hnum, le_div_iff₀ hxpos]
  have hb := sq_sub_one_div_foguelNormBound ht
  have hbpos : 0 < foguelNormBound t := foguelNormBound_pos ht
  have hbeq : foguelNormBound t ^ 2 - 1 = t * foguelNormBound t := (div_eq_iff hbpos.ne').mp hb
  constructor
  · intro h
    nlinarith [sq_nonneg (x - foguelNormBound t)]
  · intro h
    nlinarith [sq_nonneg (x - foguelNormBound t)]

/-- For every `t > 0`, there exists `l > 1` with `(l - 1) ^ 2 / l = t`. -/
theorem exists_gt_one_sq_sub_one_div_eq {t : ℝ} (ht : 0 < t) :
    ∃ l : ℝ, 1 < l ∧ (l - 1) ^ 2 / l = t := by
  let l : ℝ := (t + 2 + Real.sqrt (t ^ 2 + 4 * t)) / 2
  have hsqrt_pos : 0 < Real.sqrt (t ^ 2 + 4 * t) := Real.sqrt_pos.mpr (by positivity)
  have hl1 : 1 < l := by
    dsimp [l]
    linarith
  have hsq : Real.sqrt (t ^ 2 + 4 * t) ^ 2 = t ^ 2 + 4 * t := Real.sq_sqrt (by positivity)
  refine ⟨l, hl1, ?_⟩
  rw [div_eq_iff (zero_lt_one.trans hl1).ne']
  dsimp [l]
  nlinarith

/-- The rational function `l ↦ (l - 1) ^ 2 / l` is strictly monotone on `[1, ∞)`. -/
theorem sq_sub_one_div_strictMonoOn :
    StrictMonoOn (fun l : ℝ ↦ (l - 1) ^ 2 / l) (Set.Ici 1) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  rw [div_lt_div_iff₀ ha0 hb0]
  have h1 : 1 < a * b := by nlinarith
  have hsub : (b - 1) ^ 2 * a - (a - 1) ^ 2 * b = (b - a) * (a * b - 1) := by ring
  nlinarith

end QuadraticNormFunction

section PositiveSpectrum

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every spectral point `z ∈ spectrum 𝕜 P` of a self-adjoint operator `P : H →L[𝕜] H` has
vanishing imaginary part. -/
theorem im_eq_zero_of_mem_spectrum_of_isSelfAdjoint {P : H →L[𝕜] H} (hPsa : IsSelfAdjoint P)
    {z : 𝕜} (hz : z ∈ spectrum 𝕜 P) : RCLike.im z = 0 := by
  by_contra him
  set b : ℝ := RCLike.im z
  let Q : H →L[𝕜] H := (RCLike.re z : 𝕜) • (1 : H →L[𝕜] H) - P
  have hQsym : ∀ u v : H, ⟪Q u, v⟫_𝕜 = ⟪u, Q v⟫_𝕜 := fun u v ↦ by
    simp only [Q, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    rw [show ⟪P u, v⟫_𝕜 = ⟪u, P v⟫_𝕜 from hPsa.isSymmetric u v]
  have hz_eq : (RCLike.re z : 𝕜) + (b : 𝕜) * RCLike.I = z := RCLike.re_add_im z
  have hu : IsUnit (algebraMap 𝕜 (H →L[𝕜] H) z - P) := by
    refine isUnit_of_forall_le_norm_inner_map _ (c := ⟨|b|, abs_nonneg b⟩)
      (NNReal.coe_pos.mp (abs_pos.mpr him)) fun x ↦ ?_
    have hsplit : (algebraMap 𝕜 (H →L[𝕜] H) z - P) x = Q x + ((b : 𝕜) * RCLike.I) • x := by
      rw [← hz_eq]
      simp only [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self, Q,
        add_apply, add_smul]
      abel
    have him_inner : RCLike.im ⟪(algebraMap 𝕜 (H →L[𝕜] H) z - P) x, x⟫_𝕜 =
        -b * ‖x‖ ^ 2 := by
      rw [hsplit, inner_add_left, inner_smul_left, map_add, map_mul (starRingEnd 𝕜),
        RCLike.conj_ofReal, RCLike.conj_I, inner_self_eq_norm_sq_to_K]
      have hQim : RCLike.im ⟪Q x, x⟫_𝕜 = 0 := by
        have h := congrArg RCLike.im (hQsym x x)
        rw [inner_im_symm] at h
        rw [hQsym x x]
        linarith
      have hbI : b * RCLike.im (RCLike.I : 𝕜) = b := by
        have h := congrArg RCLike.im hz_eq
        simpa using h
      simp [hQim, hbI]
    have habs : |RCLike.im ⟪(algebraMap 𝕜 (H →L[𝕜] H) z - P) x, x⟫_𝕜| ≤
        ‖⟪(algebraMap 𝕜 (H →L[𝕜] H) z - P) x, x⟫_𝕜‖ := RCLike.abs_im_le_norm _
    rw [him_inner, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖x‖), mul_comm] at habs
    exact habs
  exact (spectrum.mem_iff.mp hz) hu

/-- Every real spectral point of a positive operator `P : H →L[𝕜] H` lies in `[0, ‖P‖]`. -/
theorem spectrum_real_bounds_of_nonneg {P : H →L[𝕜] H} (hP : 0 ≤ P) {r : ℝ}
    (hr : (r : 𝕜) ∈ spectrum 𝕜 P) : 0 ≤ r ∧ r ≤ ‖P‖ := by
  have hP_pos : P.IsPositive := nonneg_iff_isPositive.mp hP
  have hr0 : 0 ≤ r := by
    by_contra hlt
    push Not at hlt
    have hsa_sub : IsSelfAdjoint (P - (r : 𝕜) • (1 : H →L[𝕜] H)) := by
      refine hP_pos.isSelfAdjoint.sub ?_
      rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff]
      intro u v
      simp [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    have hsp : IsStrictlyPositive (P - (r : 𝕜) • (1 : H →L[𝕜] H)) := by
      refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hsa_sub, -r, neg_pos.mpr hlt, fun x ↦ ?_⟩
      simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
        map_sub, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
      have hx := hP_pos.re_inner_nonneg_right x
      nlinarith
    have hu : IsUnit (algebraMap 𝕜 (H →L[𝕜] H) (r : 𝕜) - P) := by
      have heq : algebraMap 𝕜 (H →L[𝕜] H) (r : 𝕜) - P = -(P - (r : 𝕜) • (1 : H →L[𝕜] H)) := by
        ext x; simp [Algebra.algebraMap_eq_smul_one]
      rw [heq]
      exact hsp.isUnit.neg
    exact (spectrum.mem_iff.mp hr) hu
  refine ⟨hr0, ?_⟩
  by_contra hgt
  push Not at hgt
  have hsa_sub : IsSelfAdjoint ((r : 𝕜) • (1 : H →L[𝕜] H) - P) := by
    refine IsSelfAdjoint.sub ?_ hP_pos.isSelfAdjoint
    rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff]
    intro u v
    simp [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  have hsp : IsStrictlyPositive ((r : 𝕜) • (1 : H →L[𝕜] H) - P) := by
    refine isStrictlyPositive_iff_exists_coercive.mpr
      ⟨hsa_sub, r - ‖P‖, sub_pos.mpr hgt, fun x ↦ ?_⟩
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      map_sub, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    have hPx : RCLike.re ⟪x, P x⟫_𝕜 ≤ ‖P‖ * ‖x‖ ^ 2 := by
      calc RCLike.re ⟪x, P x⟫_𝕜 ≤ ‖⟪x, P x⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖x‖ * ‖P x‖ := norm_inner_le_norm x (P x)
        _ ≤ ‖x‖ * (‖P‖ * ‖x‖) := mul_le_mul_of_nonneg_left (le_opNorm P x) (norm_nonneg x)
        _ = ‖P‖ * ‖x‖ ^ 2 := by ring
    nlinarith
  have hu : IsUnit (algebraMap 𝕜 (H →L[𝕜] H) (r : 𝕜) - P) := by
    have heq : algebraMap 𝕜 (H →L[𝕜] H) (r : 𝕜) - P = (r : 𝕜) • (1 : H →L[𝕜] H) - P := by
      ext x; simp [Algebra.algebraMap_eq_smul_one]
    rw [heq]
    exact hsp.isUnit
  exact (spectrum.mem_iff.mp hr) hu

/-- On a nontrivial Hilbert space, the operator norm `‖P‖` of a positive operator `P : H →L[𝕜] H`
belongs to `spectrum 𝕜 P`. -/
theorem opNorm_mem_spectrum_of_nonneg [Nontrivial H] {P : H →L[𝕜] H} (hP : 0 ≤ P) :
    ((‖P‖ : ℝ) : 𝕜) ∈ spectrum 𝕜 P := by
  by_cases hP0 : P = 0
  · subst hP0
    rw [norm_zero, RCLike.ofReal_zero, spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have h01 : (0 : H →L[𝕜] H) = 1 := by
      have hmul := u.mul_inv
      simp only [Algebra.algebraMap_eq_smul_one, zero_smul, sub_zero] at hu
      rw [hu, zero_mul] at hmul
      exact hmul
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have h := DFunLike.congr_fun h01 x
    simp only [zero_apply, one_apply_eq_self] at h
    exact hx h.symm
  have hP_pos : P.IsPositive := nonneg_iff_isPositive.mp hP
  have hPsa : IsSelfAdjoint P := hP_pos.isSelfAdjoint
  have hrad : spectralRadius 𝕜 P = ‖P‖₊ :=
    ContinuousLinearMap.spectralRadius_eq_nnNorm (T := P) hPsa
  obtain ⟨z, hz_qmem, hz_rad⟩ := exists_nnNorm_quasispectrum_eq_spectralRadius (𝕜 := 𝕜) P
  have hznorm : ‖z‖ = ‖P‖ := by
    have heq : (‖z‖₊ : ℝ≥0∞) = (‖P‖₊ : ℝ≥0∞) := hz_rad.trans hrad
    exact congrArg NNReal.toReal (ENNReal.coe_inj.mp heq)
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, norm_zero] at hznorm
    exact hP0 (norm_eq_zero.mp hznorm.symm)
  have hz_mem : z ∈ spectrum 𝕜 P := by
    rw [quasispectrum_eq_spectrum_union_zero] at hz_qmem
    exact hz_qmem.resolve_right hz_ne
  have him : RCLike.im z = 0 := im_eq_zero_of_mem_spectrum_of_isSelfAdjoint hPsa hz_mem
  have hz_eq : z = ((RCLike.re z : ℝ) : 𝕜) := by
    have h := RCLike.re_add_im z
    rw [him, RCLike.ofReal_zero, zero_mul, add_zero] at h
    exact h.symm
  have hre_mem : ((RCLike.re z : ℝ) : 𝕜) ∈ spectrum 𝕜 P := hz_eq ▸ hz_mem
  have hbounds := spectrum_real_bounds_of_nonneg hP hre_mem
  have hre_eq : RCLike.re z = ‖P‖ := by
    have habs : |RCLike.re z| = ‖P‖ := by
      have hn : ‖((RCLike.re z : ℝ) : 𝕜)‖ = ‖P‖ := by rw [← hz_eq, hznorm]
      rwa [RCLike.norm_ofReal] at hn
    rwa [abs_of_nonneg hbounds.1] at habs
  rwa [← hre_eq]

/-- On a nontrivial Hilbert space, `‖M‖ ^ 2` belongs to `spectrum 𝕜 (M ∘L M.adjoint)`. -/
theorem opNorm_sq_mem_spectrum_self_comp_adjoint [Nontrivial H] (M : H →L[𝕜] H) :
    ((‖M‖ ^ 2 : ℝ) : 𝕜) ∈ spectrum 𝕜 (M ∘L M.adjoint) := by
  have hnonneg : 0 ≤ M ∘L M.adjoint :=
    nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint M)
  have hnorm : ‖M ∘L M.adjoint‖ = ‖M‖ ^ 2 := by
    have h := norm_adjoint_comp_self (M.adjoint)
    rw [adjoint_adjoint, ← sq, LinearIsometryEquiv.norm_map] at h
    exact h
  rw [← hnorm]
  exact opNorm_mem_spectrum_of_nonneg hnonneg

end PositiveSpectrum

section IntendedDomainWitness

/-- Intended-domain witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the unilateral right shift `V` is a
non-unitary isometry on a nontrivial complex Hilbert space, and `T = 1` is a nonzero symbol. -/
theorem exists_nontrivial_foguelOp_nonunitary_shift :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (V T : H →L[ℂ] H),
      Isometry V ∧ V ∉ unitary (H →L[ℂ] H) ∧ T ≠ 0 := by
  let H : Type := lp (fun _ : ℕ ↦ ℂ) 2
  let b : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
  have hv : Orthonormal ℂ (b ∘ Nat.succ) := b.orthonormal.comp Nat.succ Nat.succ_injective
  let V : H →L[ℂ] H := hv.orthogonalFamily.linearIsometry.toContinuousLinearMap
  have hViso : Isometry V := hv.orthogonalFamily.linearIsometry.isometry
  have hVadj_b0 : V.adjoint (b 0) = 0 := by
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [inner_zero_left, adjoint_inner_left]
    refine ((hv.orthogonalFamily.hasSum_linearIsometry y).map (innerSL ℂ (b 0))
      (innerSL ℂ (b 0)).continuous).unique ?_
    convert hasSum_zero (α := ℂ) (β := ℕ) using 1
    ext i
    change ⟪b 0, LinearIsometry.toSpanSingleton ℂ H (hv.1 i) (y i)⟫_ℂ = 0
    rw [LinearIsometry.toSpanSingleton_apply, inner_smul_right]
    dsimp only [Function.comp_apply]
    rw [b.orthonormal.2 (Nat.zero_ne_add_one i), mul_zero]
  refine ⟨H, inferInstance, inferInstance, inferInstance, ⟨⟨b 0, 0, fun h0 ↦ ?_⟩⟩, V,
    ContinuousLinearMap.id ℂ H, hViso, fun hunit ↦ ?_, fun h10 ↦ ?_⟩
  · have hn := congrArg norm h0
    rw [b.orthonormal.1 0, norm_zero] at hn
    norm_num at hn
  · have h1 := DFunLike.congr_fun hunit.2 (b 0)
    simp only [mul_apply_eq_comp, star_eq_adjoint, hVadj_b0, map_zero, one_apply_eq_self] at h1
    have hn := congrArg norm h1
    rw [norm_zero, b.orthonormal.1 0] at hn
    norm_num at hn
  · have h0 := DFunLike.congr_fun h10 (b 0)
    simp only [id_apply, zero_apply] at h0
    have hn := congrArg norm h0
    rw [b.orthonormal.1 0, norm_zero] at hn
    norm_num at hn

end IntendedDomainWitness

end Papers.arxiv_1206_6725
