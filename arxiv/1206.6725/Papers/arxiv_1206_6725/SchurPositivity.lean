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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Schur-Complement Positivity Proof of the Foguel Operator Norm

Formalization of Section 3 (*"A positivity proof of the norm"*) of Mrinal Raghupathi, *"A Note on
the Norm and Spectrum of a Foguel Operator"* (`arXiv:1206.6725`).

## Main declarations

* `Papers.arxiv_1206_6725.re_inner_blockOp_self_eq_add_opSchurComplement22`: quadratic-form
  completion of the square for a self-adjoint `2 × 2` block operator `[[P, X], [X†, Q]]` with
  invertible `(2, 2)` block `Q`.
* `Papers.arxiv_1206_6725.isPositive_blockOp_iff_opSchurComplement22`: upper-left Schur
  complement positivity criterion `[[P, X], [X†, Q]] ≥ 0 ↔ P - X Q⁻¹ X† ≥ 0` for `Q > 0`.
* `Papers.arxiv_1206_6725.self_comp_adjoint_le_sq_smul_one_iff_opNorm_le`: Loewner norm
  equivalence `T ∘L T.adjoint ≤ M ^ 2 • 1 ↔ ‖T‖ ≤ M` for `0 ≤ M`.
* `Papers.arxiv_1206_6725.opNorm_eq_sInf_isStrictlyPositive_sq_sub`: infimum formula
  `‖T‖ = sInf {M : ℝ | 0 < M ∧ IsStrictlyPositive (M ^ 2 • 1 - T ∘L T.adjoint)}`.
* `Papers.arxiv_1206_6725.isStrictlyPositive_sq_sub_self_comp_adjoint_of_isometry`,
  `Papers.arxiv_1206_6725.hasSum_neumann_isometry_proj`,
  `Papers.arxiv_1206_6725.comp_adjoint_comp_ringInverse_sub_self_comp_adjoint`: strict positivity
  of `M ^ 2 • 1 - V ∘L V.adjoint` for `M > 1` and an isometry `V`, its Neumann series expansion,
  and the resolvent identity `T V† (M ^ 2 • 1 - V V†)⁻¹ V T† = (M ^ 2 - 1)⁻¹ T T†`.
* `Papers.arxiv_1206_6725.isPositive_sq_sub_foguelOp_comp_adjoint_iff`,
  `Papers.arxiv_1206_6725.opNorm_foguelOp_eq_via_schurPositivity`: independent Schur-complement
  positivity proof that `‖foguelOp V T‖ = foguelNormBound ‖T‖` on a nontrivial Hilbert space.

## Source correspondence

* Section 3 Schur complement criterion (`main.tex:309-315`):
  `re_inner_blockOp_self_eq_add_opSchurComplement22`,
  `isPositive_blockOp_iff_opSchurComplement22`.
* Section 3 infimum characterization (`main.tex:317`):
  `self_comp_adjoint_le_sq_smul_one_iff_opNorm_le`, `isStrictlyPositive_sq_sub_iff_opNorm_lt`,
  `opNorm_eq_sInf_isStrictlyPositive_sq_sub`.
* Section 3 Neumann series and resolvent collapse (`main.tex:327-333`):
  `isStrictlyPositive_sq_sub_self_comp_adjoint_of_isometry`, `hasSum_neumann_isometry_proj`,
  `comp_adjoint_comp_ringInverse_sub_self_comp_adjoint`.
* Section 3 Foguel norm identity (`main.tex:319-341`):
  `isPositive_sq_sub_foguelOp_comp_adjoint_iff`, `opNorm_foguelOp_eq_via_schurPositivity`.

## Formalization Notes

* In `main.tex:317`, `‖T‖ = inf {M : M ^ 2 I - T T* > 0}` omits the positivity restriction `M > 0`
  (without `M > 0`, every `M < -‖T‖` also satisfies `M ^ 2 I - T T* > 0`).
* In `main.tex:320`, `‖R_T‖ ≥ 1` implicitly assumes the ambient Hilbert space `H` is nontrivial
  (`Nontrivial H`).
* In `main.tex:338`, the inequality `T T* ≤ M ^ (-2) (M ^ 2 - 1) ^ 2` omits the identity operator
  `I` on the right-hand side.
-/

@[expose] public section
noncomputable section

open scoped ENNReal InnerProductSpace
open ContinuousLinearMap

namespace Papers.arxiv_1206_6725

section ScalarHelpers

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma isSelfAdjoint_ofReal_smul_one (r : ℝ) :
    IsSelfAdjoint ((r : 𝕜) • (1 : H →L[𝕜] H)) := by
  rw [isSelfAdjoint_iff', ← star_eq_adjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal,
    star_one]

private lemma isPositive_ofReal_smul {c : ℝ} (hc : 0 ≤ c) {A : H →L[𝕜] H} (hA : A.IsPositive) :
    (((c : ℝ) : 𝕜) • A).IsPositive := by
  obtain ⟨hAsa, hAnonneg⟩ := isPositive_def'.mp hA
  refine isPositive_def'.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [isSelfAdjoint_iff', ← star_eq_adjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal,
      star_eq_adjoint, hAsa.adjoint_eq]
  · rw [reApplyInnerSelf, smul_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    exact mul_nonneg hc (hAnonneg x)

private lemma isPositive_ofReal_smul_iff {c : ℝ} (hc : 0 < c) {A : H →L[𝕜] H} :
    (((c : ℝ) : 𝕜) • A).IsPositive ↔ A.IsPositive := by
  refine ⟨fun h ↦ ?_, isPositive_ofReal_smul hc.le⟩
  have hinv := isPositive_ofReal_smul (inv_nonneg.mpr hc.le) h
  have heq : (((c⁻¹ : ℝ) : 𝕜) • (((c : ℝ) : 𝕜) • A)) = A := by
    rw [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc.ne', RCLike.ofReal_one, one_smul]
  rwa [heq] at hinv

private lemma re_inner_sq_smul_one_sub_self_comp_adjoint
    (T : H →L[𝕜] H) (M : ℝ) (x : H) :
    RCLike.re ⟪x, ((M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - T ∘L T.adjoint) x⟫_𝕜 =
      M ^ 2 * ‖x‖ ^ 2 - ‖T.adjoint x‖ ^ 2 := by
  rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right, map_sub,
    ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, comp_apply,
    ← adjoint_inner_left, inner_self_eq_norm_sq]

end ScalarHelpers

section SchurComplementPositivity

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Quadratic-form completion of the square for `[[P, X], [X†, Q]]` when `Q` is self-adjoint
and `Q ∘L Q_inv = 1`. -/
theorem re_inner_blockOp_self_eq_add_opSchurComplement22
    {Q Q_inv : H →L[𝕜] H} (P X : H →L[𝕜] H)
    (hQsa : IsSelfAdjoint Q) (hQ : Q ∘L Q_inv = 1) (z : WithLp 2 (H × H)) :
    RCLike.re ⟪z, blockOp P X X.adjoint Q z⟫_𝕜 =
      RCLike.re ⟪z.fst, (P - X ∘L Q_inv ∘L X.adjoint) z.fst⟫_𝕜 +
        RCLike.re ⟪z.snd + Q_inv (X.adjoint z.fst),
          Q (z.snd + Q_inv (X.adjoint z.fst))⟫_𝕜 := by
  set u : H := Q_inv (X.adjoint z.fst)
  have hQu : Q u = X.adjoint z.fst := by
    simpa only [u, comp_apply, one_apply_eq_self] using DFunLike.congr_fun hQ (X.adjoint z.fst)
  have huQz : ⟪u, Q z.snd⟫_𝕜 = ⟪z.fst, X z.snd⟫_𝕜 := by
    rw [← adjoint_inner_left Q, hQsa.adjoint_eq, hQu, adjoint_inner_left]
  have huX : RCLike.re ⟪u, X.adjoint z.fst⟫_𝕜 = RCLike.re ⟪z.fst, X u⟫_𝕜 := by
    rw [adjoint_inner_right X u z.fst, inner_re_symm]
  rw [inner_blockOp_apply, Q.map_add, inner_add_left, inner_add_right, inner_add_right,
    sub_apply, comp_apply, comp_apply, inner_sub_right]
  simp only [map_add, map_sub, hQu, huQz, huX]
  ring

/-- Upper-left Schur-complement positivity criterion: for `Q` strictly positive, the `2 × 2`
block operator `[[P, X], [X†, Q]]` is positive if and only if `P - X Q⁻¹ X†` is positive. -/
theorem isPositive_blockOp_iff_opSchurComplement22
    {P Q X : H →L[𝕜] H} (hQ : IsStrictlyPositive Q) :
    (blockOp P X X.adjoint Q).IsPositive ↔
      (opSchurComplement22 P X X.adjoint (Ring.inverse Q)).IsPositive := by
  set S : H →L[𝕜] H := opSchurComplement22 P X X.adjoint (Ring.inverse Q)
  obtain ⟨hQsa, c, hc, hQcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hQ
  have hQQinv : Q ∘L Ring.inverse Q = 1 := Ring.mul_inverse_cancel Q hQ.isUnit
  obtain ⟨uQ, huQ⟩ := hQ.isUnit
  have hQinv_sp : IsStrictlyPositive (Ring.inverse Q) := by
    rw [← huQ, Ring.inverse_unit]
    exact _root_.Units.isStrictlyPositive_inv (huQ.symm ▸ hQ)
  have hQinv_sa : IsSelfAdjoint (Ring.inverse Q) :=
    (isStrictlyPositive_iff_exists_coercive.mp hQinv_sp).1
  have hS_eq : S = P - X ∘L Ring.inverse Q ∘L X.adjoint := rfl
  refine ⟨fun hM ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨hMsa, hMnonneg⟩ := isPositive_def'.mp hM
    have hPsa : IsSelfAdjoint P := (isSelfAdjoint_blockOp_iff.mp hMsa).1
    have hSsa : IsSelfAdjoint S := by
      rw [isSelfAdjoint_iff', adjoint_opSchurComplement22, adjoint_adjoint, hPsa.adjoint_eq,
        hQinv_sa.adjoint_eq]
    refine isPositive_def'.mpr ⟨hSsa, fun x₁ ↦ ?_⟩
    set z : WithLp 2 (H × H) := WithLp.toLp 2 (x₁, -Ring.inverse Q (X.adjoint x₁))
    have hsq := re_inner_blockOp_self_eq_add_opSchurComplement22 P X hQsa hQQinv z
    simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, neg_add_cancel, map_zero, inner_zero_right,
      ← hS_eq] at hsq
    have hz : 0 ≤ RCLike.re ⟪z, blockOp P X X.adjoint Q z⟫_𝕜 := by
      rw [← inner_re_symm]
      exact hMnonneg z
    rw [reApplyInnerSelf, inner_re_symm]
    linarith
  · obtain ⟨hSsa, hSnonneg⟩ := isPositive_def'.mp hS
    have hP_eq : P = S + X ∘L Ring.inverse Q ∘L X.adjoint := by
      ext x₁
      simp [S, opSchurComplement22_apply]
    have hPsa : IsSelfAdjoint P := by
      rw [hP_eq, isSelfAdjoint_iff', map_add, hSsa.adjoint_eq, adjoint_comp, adjoint_comp,
        adjoint_adjoint, hQinv_sa.adjoint_eq, comp_assoc]
    have hMsa : IsSelfAdjoint (blockOp P X X.adjoint Q) :=
      isSelfAdjoint_blockOp_iff.mpr ⟨hPsa, hQsa, (adjoint_adjoint X).symm⟩
    refine isPositive_def'.mpr ⟨hMsa, fun z ↦ ?_⟩
    rw [reApplyInnerSelf, inner_re_symm,
      re_inner_blockOp_self_eq_add_opSchurComplement22 P X hQsa hQQinv z, ← hS_eq]
    have h1 : 0 ≤ RCLike.re ⟪z.fst, S z.fst⟫_𝕜 := by
      rw [← inner_re_symm]
      exact hSnonneg z.fst
    set w : H := z.snd + Ring.inverse Q (X.adjoint z.fst)
    have h2 : 0 ≤ RCLike.re ⟪w, Q w⟫_𝕜 :=
      (mul_nonneg hc.le (sq_nonneg ‖w‖)).trans (hQcoer w)
    exact add_nonneg h1 h2

end SchurComplementPositivity

section OperatorNormPositivity

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- For `0 ≤ M`, `T ∘L T.adjoint ≤ M ^ 2 • 1` holds if and only if `‖T‖ ≤ M`. -/
theorem self_comp_adjoint_le_sq_smul_one_iff_opNorm_le
    (T : H →L[𝕜] H) {M : ℝ} (hM : 0 ≤ M) :
    T ∘L T.adjoint ≤ (M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) ↔ ‖T‖ ≤ M := by
  have hsa : IsSelfAdjoint ((M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - T ∘L T.adjoint) := by
    rw [← RCLike.ofReal_pow]
    exact (isSelfAdjoint_ofReal_smul_one (M ^ 2)).sub (isPositive_self_comp_adjoint T).isSelfAdjoint
  rw [ContinuousLinearMap.le_def, isPositive_def', and_iff_right hsa]
  simp only [reApplyInnerSelf, inner_re_symm, re_inner_sq_smul_one_sub_self_comp_adjoint,
    sub_nonneg]
  rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · refine opNorm_le_bound T.adjoint hM fun x ↦ ?_
    have hx : ‖T.adjoint x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      calc ‖T.adjoint x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := h x
        _ = (M * ‖x‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp hx
  · calc ‖T.adjoint x‖ ^ 2 ≤ (‖T.adjoint‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (le_opNorm T.adjoint x) 2
      _ ≤ (M * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h (norm_nonneg x)) 2
      _ = M ^ 2 * ‖x‖ ^ 2 := by ring

/-- For `0 < M`, `M ^ 2 • 1 - T ∘L T.adjoint` is strictly positive if and only if `‖T‖ < M`. -/
theorem isStrictlyPositive_sq_sub_iff_opNorm_lt
    (T : H →L[𝕜] H) {M : ℝ} (hM : 0 < M) :
    IsStrictlyPositive ((M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - T ∘L T.adjoint) ↔ ‖T‖ < M := by
  have hsa : IsSelfAdjoint ((M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - T ∘L T.adjoint) := by
    rw [← RCLike.ofReal_pow]
    exact (isSelfAdjoint_ofReal_smul_one (M ^ 2)).sub (isPositive_self_comp_adjoint T).isSelfAdjoint
  rw [isStrictlyPositive_iff_exists_coercive, and_iff_right hsa]
  simp only [re_inner_sq_smul_one_sub_self_comp_adjoint]
  rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T]
  constructor
  · rintro ⟨c, hc, hcoer⟩
    set b : ℝ := Real.sqrt (max 0 (M ^ 2 - c))
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hbM : b < M := by
      have hsq : b ^ 2 < M ^ 2 := by
        rw [Real.sq_sqrt (le_max_left _ _)]
        exact max_lt (sq_pos_of_pos hM) (by linarith)
      nlinarith [norm_nonneg T.adjoint]
    refine (opNorm_le_bound T.adjoint hb0 fun x ↦ ?_).trans_lt hbM
    have hx : ‖T.adjoint x‖ ^ 2 ≤ (b * ‖x‖) ^ 2 := by
      have hx1 : ‖T.adjoint x‖ ^ 2 ≤ (M ^ 2 - c) * ‖x‖ ^ 2 := by linarith [hcoer x]
      have hx2 : (M ^ 2 - c) * ‖x‖ ^ 2 ≤ b ^ 2 * ‖x‖ ^ 2 := by
        rw [Real.sq_sqrt (le_max_left _ _)]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      linarith [show b ^ 2 * ‖x‖ ^ 2 = (b * ‖x‖) ^ 2 by ring]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb0 (norm_nonneg _))).mp hx
  · intro hlt
    refine ⟨M ^ 2 - ‖T.adjoint‖ ^ 2, by nlinarith [norm_nonneg T.adjoint], fun x ↦ ?_⟩
    have hx : ‖T.adjoint x‖ ^ 2 ≤ ‖T.adjoint‖ ^ 2 * ‖x‖ ^ 2 := by
      calc ‖T.adjoint x‖ ^ 2 ≤ (‖T.adjoint‖ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (le_opNorm T.adjoint x) 2
        _ = ‖T.adjoint‖ ^ 2 * ‖x‖ ^ 2 := by ring
    linarith

/-- Operator norm characterization `‖T‖ = inf {M > 0 : M ^ 2 • 1 - T ∘L T.adjoint > 0}`. -/
theorem opNorm_eq_sInf_isStrictlyPositive_sq_sub (T : H →L[𝕜] H) :
    ‖T‖ = sInf {M : ℝ | 0 < M ∧
      IsStrictlyPositive ((M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - T ∘L T.adjoint)} := by
  have hset : {M : ℝ | 0 < M ∧
      IsStrictlyPositive ((M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - T ∘L T.adjoint)} = Set.Ioi ‖T‖ := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    refine ⟨fun ⟨hM, hsp⟩ ↦ (isStrictlyPositive_sq_sub_iff_opNorm_lt T hM).mp hsp, fun hlt ↦ ?_⟩
    have hM : 0 < M := lt_of_le_of_lt (norm_nonneg T) hlt
    exact ⟨hM, (isStrictlyPositive_sq_sub_iff_opNorm_lt T hM).mpr hlt⟩
  rw [hset, csInf_Ioi]

end OperatorNormPositivity

section IsometryNeumannSeries

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma opNorm_le_one_of_isometry {V : H →L[𝕜] H} (hV : Isometry V) : ‖V‖ ≤ 1 := by
  refine opNorm_le_bound V zero_le_one fun x ↦ ?_
  rw [hV.norm_map_of_map_zero (map_zero V) x, one_mul]

private lemma norm_pow_self_comp_adjoint_le_one_of_isometry
    {V : H →L[𝕜] H} (hV : Isometry V) (j : ℕ) :
    ‖(V ∘L V.adjoint) ^ j‖ ≤ 1 := by
  have hP : ‖V ∘L V.adjoint‖ ≤ 1 := by
    calc ‖V ∘L V.adjoint‖ ≤ ‖V‖ * ‖V.adjoint‖ := opNorm_comp_le V V.adjoint
      _ = ‖V‖ * ‖V‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * 1 := mul_self_le_mul_self (norm_nonneg V) (opNorm_le_one_of_isometry hV)
      _ = 1 := mul_one 1
  induction j with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ j ih =>
    rw [pow_succ]
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg ((V ∘L V.adjoint) ^ j), norm_nonneg (V ∘L V.adjoint)]

/-- For `1 < M` and an isometry `V`, the operator `M ^ 2 • 1 - V ∘L V.adjoint` is strictly
positive. -/
theorem isStrictlyPositive_sq_sub_self_comp_adjoint_of_isometry
    {V : H →L[𝕜] H} (hV : Isometry V) {M : ℝ} (hM : 1 < M) :
    IsStrictlyPositive ((M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - V ∘L V.adjoint) :=
  (isStrictlyPositive_sq_sub_iff_opNorm_lt V (zero_lt_one.trans hM)).mpr
    ((opNorm_le_one_of_isometry hV).trans_lt hM)

/-- Neumann series expansion of `(M ^ 2 • 1 - V ∘L V.adjoint)⁻¹` for `1 < M` and an isometry
`V`. -/
theorem hasSum_neumann_isometry_proj
    {V : H →L[𝕜] H} (hV : Isometry V) {M : ℝ} (hM : 1 < M) :
    HasSum
      (fun j : ℕ ↦ ((M ^ (-2 : ℤ) * (M ^ (-2 : ℤ)) ^ j : ℝ) : 𝕜) • ((V ∘L V.adjoint) ^ j))
      (Ring.inverse ((M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - V ∘L V.adjoint)) := by
  set P : H →L[𝕜] H := V ∘L V.adjoint
  set r : ℝ := M ^ (-2 : ℤ)
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hMsq : 1 < M ^ 2 := by nlinarith
    rw [show r = (M ^ 2)⁻¹ by norm_num [r, zpow_neg]]
    exact inv_lt_one_of_one_lt₀ hMsq
  let a : ℕ → H →L[𝕜] H := fun j ↦ ((r * r ^ j : ℝ) : 𝕜) • (P ^ j)
  have hnorm_le : ∀ j : ℕ, ‖a j‖ ≤ r * r ^ j := fun j ↦ by
    dsimp only [a]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg hr0 (pow_nonneg hr0 j))]
    exact (mul_le_mul_of_nonneg_left (norm_pow_self_comp_adjoint_le_one_of_isometry hV j)
      (mul_nonneg hr0 (pow_nonneg hr0 j))).trans_eq (mul_one _)
  have hsumm : Summable a :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left r) hnorm_le
  set S : H →L[𝕜] H := ∑' j : ℕ, a j
  have hS : HasSum a S := hsumm.hasSum
  let Q : H →L[𝕜] H := (M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - P
  let f : ℕ → H →L[𝕜] H := fun j ↦ ((r ^ j : ℝ) : 𝕜) • (P ^ j)
  have hf_lim : Filter.Tendsto f Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    dsimp only [f]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (pow_nonneg hr0 j)]
    exact (mul_le_mul_of_nonneg_left (norm_pow_self_comp_adjoint_le_one_of_isometry hV j)
      (pow_nonneg hr0 j)).trans_eq (mul_one _)
  have hM2r : M ^ 2 * r = 1 := by
    rw [show r = (M ^ 2)⁻¹ by norm_num [r, zpow_neg]]
    exact mul_inv_cancel₀ (by positivity)
  have htel_left : ∀ j : ℕ, Q * a j = f j - f (j + 1) := fun j ↦ by
    dsimp only [Q, a, f]
    rw [sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, ← mul_assoc, hM2r, one_mul, ← pow_succ' r j, ← pow_succ' P j]
  have htel_right : ∀ j : ℕ, a j * Q = f j - f (j + 1) := fun j ↦ by
    dsimp only [Q, a, f]
    rw [mul_sub, mul_smul_comm, mul_one, smul_mul_assoc, smul_smul, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, ← mul_assoc, hM2r, one_mul, ← pow_succ' r j, ← pow_succ P j]
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (f j - f (j + 1)))
      Filter.atTop (nhds 1) := by
    have hsub : (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (f j - f (j + 1))) = fun n ↦ 1 - f n := by
      ext n
      rw [Finset.sum_range_sub']
      simp only [f, pow_zero, RCLike.ofReal_one, one_smul]
    rw [hsub]
    simpa only [sub_zero] using tendsto_const_nhds.sub hf_lim
  have hQS : Q * S = 1 := by
    have h1 := (hS.mul_left Q).tendsto_sum_nat
    simp_rw [htel_left] at h1
    exact tendsto_nhds_unique h1 hlim1
  have hSQ : S * Q = 1 := by
    have h1 := (hS.mul_right Q).tendsto_sum_nat
    simp_rw [htel_right] at h1
    exact tendsto_nhds_unique h1 hlim1
  have hinv : Ring.inverse Q = S := Ring.inverse_unit ⟨Q, S, hQS, hSQ⟩
  rwa [hinv]

private lemma adjoint_comp_pow_self_comp_adjoint_comp_self
    {V : H →L[𝕜] H} (hV : Isometry V) (j : ℕ) :
    V.adjoint ∘L ((V ∘L V.adjoint) ^ j) ∘L V = 1 := by
  induction j with
  | zero =>
    rw [pow_zero, ← mul_def, ← mul_def, one_mul, mul_def, adjoint_comp_self_of_isometry hV]
  | succ j ih =>
    simp only [← mul_def] at ih ⊢
    calc V.adjoint * ((V * V.adjoint) ^ j * (V * V.adjoint)) * V
        = (V.adjoint * ((V * V.adjoint) ^ j * V)) * (V.adjoint * V) := by
          simp only [mul_assoc]
      _ = 1 * (V.adjoint * V) := by rw [ih]
      _ = 1 := by
        rw [show V.adjoint * V = V.adjoint ∘L V from rfl, adjoint_comp_self_of_isometry hV,
          mul_one]

/-- Resolvent collapse `T V† (M ^ 2 • 1 - V V†)⁻¹ V T† = (M ^ 2 - 1)⁻¹ (T T†)` for `1 < M` and
an isometry `V`. -/
theorem comp_adjoint_comp_ringInverse_sub_self_comp_adjoint
    {V : H →L[𝕜] H} (hV : Isometry V) (T : H →L[𝕜] H) {M : ℝ} (hM : 1 < M) :
    T ∘L V.adjoint ∘L
      Ring.inverse ((M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - V ∘L V.adjoint) ∘L V ∘L T.adjoint =
      (((M ^ 2 - 1)⁻¹ : ℝ) : 𝕜) • (T ∘L T.adjoint) := by
  set r : ℝ := M ^ (-2 : ℤ)
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hMsq : 1 < M ^ 2 := by nlinarith
    rw [show r = (M ^ 2)⁻¹ by norm_num [r, zpow_neg]]
    exact inv_lt_one_of_one_lt₀ hMsq
  have hneumann := hasSum_neumann_isometry_proj hV hM
  have hleft0 : HasSum
      (fun j : ℕ ↦ (T ∘L V.adjoint) *
        (((r * r ^ j : ℝ) : 𝕜) • ((V ∘L V.adjoint) ^ j)) * (V ∘L T.adjoint))
      ((T ∘L V.adjoint) *
        Ring.inverse ((M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - V ∘L V.adjoint) * (V ∘L T.adjoint)) :=
    (hneumann.mul_left (T ∘L V.adjoint)).mul_right (V ∘L T.adjoint)
  have hterm : ∀ j : ℕ,
      (T ∘L V.adjoint) * (((r * r ^ j : ℝ) : 𝕜) • ((V ∘L V.adjoint) ^ j)) * (V ∘L T.adjoint) =
        ((r * r ^ j : ℝ) : 𝕜) • (T ∘L T.adjoint) := fun j ↦ by
    rw [mul_smul_comm, smul_mul_assoc]
    have hassoc : (T ∘L V.adjoint) * (V ∘L V.adjoint) ^ j * (V ∘L T.adjoint) =
        T ∘L (V.adjoint ∘L ((V ∘L V.adjoint) ^ j) ∘L V) ∘L T.adjoint := by
      ext x
      rfl
    rw [hassoc, adjoint_comp_pow_self_comp_adjoint_comp_self hV j, one_def, id_comp]
  have hleft : HasSum
      (fun j : ℕ ↦ ((r * r ^ j : ℝ) : 𝕜) • (T ∘L T.adjoint))
      ((T ∘L V.adjoint) *
        Ring.inverse ((M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - V ∘L V.adjoint) * (V ∘L T.adjoint)) := by
    convert hleft0 using 1
    ext j x
    exact DFunLike.congr_fun (hterm j).symm x
  have hgeom : HasSum (fun j : ℕ ↦ r * r ^ j) (M ^ 2 - 1)⁻¹ := by
    have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
    have hsum_eq : r * (1 - r)⁻¹ = (M ^ 2 - 1)⁻¹ := by
      have hM2 : M ^ 2 ≠ 0 := by positivity
      have hM2sub : M ^ 2 - 1 ≠ 0 := by nlinarith
      rw [show r = (M ^ 2)⁻¹ by norm_num [r, zpow_neg]]
      field_simp
    rwa [hsum_eq] at hg
  let φ : ℝ →+ (H →L[𝕜] H) :=
    { toFun := fun s ↦ ((s : ℝ) : 𝕜) • (T ∘L T.adjoint)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [add_smul] }
  have hcont : Continuous ⇑φ := by
    change Continuous fun s : ℝ ↦ ((s : ℝ) : 𝕜) • (T ∘L T.adjoint)
    exact Continuous.smul (RCLike.continuous_ofReal (K := 𝕜))
      (continuous_const (y := T ∘L T.adjoint))
  have hright : HasSum (fun j : ℕ ↦ ((r * r ^ j : ℝ) : 𝕜) • (T ∘L T.adjoint))
      ((((M ^ 2 - 1)⁻¹ : ℝ) : 𝕜) • (T ∘L T.adjoint)) :=
    hgeom.map φ hcont
  have heq := hleft.unique hright
  simpa only [mul_def, comp_assoc] using heq

end IsometryNeumannSeries

section FoguelNormViaSchurPositivity

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- For `1 < M` and an isometry `V`, `M ^ 2 • 1 - R_T ∘L R_T.adjoint ≥ 0` holds if and only if
`foguelNormBound ‖T‖ ≤ M`. -/
theorem isPositive_sq_sub_foguelOp_comp_adjoint_iff
    {V : H →L[𝕜] H} (hV : Isometry V) (T : H →L[𝕜] H) {M : ℝ} (hM : 1 < M) :
    ((M ^ 2 : 𝕜) • (1 : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) -
      foguelOp V T ∘L (foguelOp V T).adjoint).IsPositive ↔
      foguelNormBound ‖T‖ ≤ M := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hM2sub : 0 < M ^ 2 - 1 := by nlinarith
  set Q : H →L[𝕜] H := (M ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - V ∘L V.adjoint
  have hQ : IsStrictlyPositive Q := isStrictlyPositive_sq_sub_self_comp_adjoint_of_isometry hV hM
  have hblock : (M ^ 2 : 𝕜) • (1 : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) -
      foguelOp V T ∘L (foguelOp V T).adjoint =
      blockOp (((M ^ 2 - 1 : ℝ) : 𝕜) • (1 : H →L[𝕜] H) - T ∘L T.adjoint)
        (-(T ∘L V.adjoint)) (-(T ∘L V.adjoint)).adjoint Q := by
    dsimp only [Q]
    rw [foguelOp_comp_adjoint_of_isometry hV T, ← blockOp_one, ← blockOp_smul, ← blockOp_sub,
      smul_zero, zero_sub, zero_sub, RCLike.ofReal_sub, RCLike.ofReal_pow, RCLike.ofReal_one,
      sub_smul, one_smul, map_neg, adjoint_comp, adjoint_adjoint]
    abel_nf
  rw [hblock, isPositive_blockOp_iff_opSchurComplement22 hQ]
  have hschur : opSchurComplement22 (((M ^ 2 - 1 : ℝ) : 𝕜) • (1 : H →L[𝕜] H) - T ∘L T.adjoint)
      (-(T ∘L V.adjoint)) (-(T ∘L V.adjoint)).adjoint (Ring.inverse Q) =
      ((M ^ 2 * (M ^ 2 - 1)⁻¹ : ℝ) : 𝕜) •
        ((((M ^ 2 - 1) ^ 2 / M ^ 2 : ℝ) : 𝕜) • (1 : H →L[𝕜] H) - T ∘L T.adjoint) := by
    dsimp only [Q]
    rw [opSchurComplement22_def, map_neg, adjoint_comp, adjoint_adjoint, neg_comp, sub_neg_eq_add,
      comp_neg, comp_neg, ← sub_eq_add_neg, comp_assoc,
      comp_adjoint_comp_ringInverse_sub_self_comp_adjoint hV T hM, smul_sub, smul_smul,
      ← RCLike.ofReal_mul]
    have h1 : M ^ 2 * (M ^ 2 - 1)⁻¹ * ((M ^ 2 - 1) ^ 2 / M ^ 2) = M ^ 2 - 1 := by
      have hM2ne : M ^ 2 ≠ 0 := by positivity
      have hsubne : M ^ 2 - 1 ≠ 0 := hM2sub.ne'
      field_simp
    have h2 : M ^ 2 * (M ^ 2 - 1)⁻¹ = 1 + (M ^ 2 - 1)⁻¹ := by
      have hsubne : M ^ 2 - 1 ≠ 0 := hM2sub.ne'
      field_simp
      ring
    rw [h1, h2, RCLike.ofReal_add, RCLike.ofReal_one, add_smul, one_smul]
    abel
  rw [hschur, isPositive_ofReal_smul_iff (by positivity)]
  have hsq_eq : (((M ^ 2 - 1) ^ 2 / M ^ 2 : ℝ) : 𝕜) • (1 : H →L[𝕜] H) =
      ((((M ^ 2 - 1) / M : ℝ) : 𝕜) ^ 2) • (1 : H →L[𝕜] H) := by
    rw [← RCLike.ofReal_pow, div_pow]
  rw [hsq_eq, ← ContinuousLinearMap.le_def,
    self_comp_adjoint_le_sq_smul_one_iff_opNorm_le T (div_nonneg hM2sub.le hM0.le),
    ← sq_le_sq₀ (norm_nonneg T) (div_nonneg hM2sub.le hM0.le), div_pow,
    le_foguelNormBound_iff_sq_le hM (norm_nonneg T)]

/-- Independent Schur-complement positivity proof of the Foguel norm identity: on a nontrivial
Hilbert space, `‖foguelOp V T‖ = foguelNormBound ‖T‖` for every isometry `V` and symbol `T`. -/
theorem opNorm_foguelOp_eq_via_schurPositivity [Nontrivial H]
    {V : H →L[𝕜] H} (hV : Isometry V) (T : H →L[𝕜] H) :
    ‖foguelOp V T‖ = foguelNormBound ‖T‖ := by
  have hr1 : 1 ≤ ‖foguelOp V T‖ := one_le_opNorm_foguelOp hV T
  have hb1 : 1 ≤ foguelNormBound ‖T‖ := one_le_foguelNormBound (norm_nonneg T)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun M hM ↦ ?_
    have hM1 : 1 < M := lt_of_le_of_lt hb1 hM
    have hpos := (isPositive_sq_sub_foguelOp_comp_adjoint_iff hV T hM1).mpr hM.le
    rw [← ContinuousLinearMap.le_def,
      self_comp_adjoint_le_sq_smul_one_iff_opNorm_le _ (zero_lt_one.trans hM1).le] at hpos
    exact hpos
  · refine le_of_forall_gt_imp_ge_of_dense fun M hM ↦ ?_
    have hM1 : 1 < M := lt_of_le_of_lt hr1 hM
    have hle : foguelOp V T ∘L (foguelOp V T).adjoint ≤
        (M ^ 2 : 𝕜) • (1 : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) :=
      (self_comp_adjoint_le_sq_smul_one_iff_opNorm_le _ (zero_lt_one.trans hM1).le).mpr hM.le
    exact (isPositive_sq_sub_foguelOp_comp_adjoint_iff hV T hM1).mp
      (ContinuousLinearMap.le_def.mp hle)

end FoguelNormViaSchurPositivity

end Papers.arxiv_1206_6725
