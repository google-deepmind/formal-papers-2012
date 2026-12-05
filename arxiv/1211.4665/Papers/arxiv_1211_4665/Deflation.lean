/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoi-To Wai, Wing-Kin Ma, "A Decentralized
   Method for Joint Admission Control and Beamforming in Coordinated Multicell Downlink",
   arXiv:1211.4665 (v1), https://arxiv.org/abs/1211.4665v1. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_1211_4665.Centralized

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Finset.Max

/-!
# Prescreening Condition and Deflation Heuristic (Section 4)

Formalization of Section 4 of Wai and Ma, *A Decentralized Method for Joint Admission Control
and Beamforming in Coordinated Multicell Downlink* (`arXiv:1211.4665v1`,
`asilomar_revised_v2.tex`):

1. **Trace identity and one-sided Huber lower bound**:
   `sum_sinrResidual_add_eps_trace_eq` establishes the exact duality/trace identity
   `\sum_q (f_q(W) + \epsilon \mathrm{Tr}(W_q)) = |\mathcal{K}| +`
   `\sum_m \mathrm{Re}\,\mathrm{Tr}(\bm{\Phi}_m W_m)`, and `oneSidedHuber_ge_sub_half` proves
   `h(x) \ge x - 1/2` with equality iff `x \ge 1`.
2. **Fact 2 — Prescreening condition (`asilomar_revised_v2.tex:572-582`, `\eqref{eq:prescreen}`)**:
   `prescreen_implies_zero_optimal_l1` and `prescreen_implies_zero_optimal_huber` prove that
   `\bm{\Phi}_q \succeq \bm{0}` for all `q` guarantees `(t_q = 1, \bm{W}_q = \bm{0})` is globally
   optimal for `\eqref{eq:mcadm_l1}` and `\bm{W}_q = \bm{0}` is globally optimal for
   `\eqref{eq:mcadm_huber}`; `prescreen_posDef_implies_zero_unique_huber` proves `\bm{W} = \bm{0}`
   is the unique minimizer of `\eqref{eq:mcadm_huber}` when `\bm{\Phi}_q \succ \bm{0}` for all `q`.
3. **Deflation heuristic (`asilomar_revised_v2.tex:585-603`)**:
   `prescreenMat_isHermitian`, active-subset operator `prescreenMatOn`, minimum eigenvalue
   `minEigenvaluePrescreen`, `prescreenStep`, `deflationStep`, and `deflation_termination_sound`
   proving that any rank-one SDR-feasible fixed point with `t_q^\star = 0` yields an admitted
   subset with explicit unicast beamformers meeting all SINR and per-BS power constraints.
4. **Concrete `M = 2, N = 2, K = 2` non-vacuity witnesses**:
   `nonvacuity_jacob_admitted_example` and `nonvacuity_prescreen_example`.

## Main declarations

- `Papers.arxiv_1211_4665.sum_sinrResidual_add_eps_trace_eq`
- `Papers.arxiv_1211_4665.oneSidedHuber_ge_sub_half`
- `Papers.arxiv_1211_4665.prescreen_implies_zero_optimal_l1` (Fact 2, `\ell_1`)
- `Papers.arxiv_1211_4665.prescreen_implies_zero_optimal_huber` (Fact 2, Huber)
- `Papers.arxiv_1211_4665.prescreen_posDef_implies_zero_unique_huber` (Fact 2, strict uniqueness)
- `Papers.arxiv_1211_4665.prescreenMat_isHermitian`, `Papers.arxiv_1211_4665.prescreenMatOn`
- `Papers.arxiv_1211_4665.minEigenvaluePrescreen`, `Papers.arxiv_1211_4665.prescreenStep`,
  `Papers.arxiv_1211_4665.deflationStep`, `Papers.arxiv_1211_4665.deflation_termination_sound`
- `Papers.arxiv_1211_4665.nonvacuity_jacob_admitted_example`,
  `Papers.arxiv_1211_4665.nonvacuity_prescreen_example`

## Source correspondence

Read against `asilomar_revised_v2.tex` (`arXiv:1211.4665v1`):

- `asilomar_revised_v2.tex:572-582` (`Fact 2`, `\eqref{eq:prescreen}`):
  `sum_sinrResidual_add_eps_trace_eq`, `oneSidedHuber_ge_sub_half`,
  `prescreen_implies_zero_optimal_l1`, `prescreen_implies_zero_optimal_huber`,
  `prescreen_posDef_implies_zero_unique_huber`.
- `asilomar_revised_v2.tex:585-603` (`Deflation heuristic`):
  `prescreenMat_isHermitian`, `prescreenMatOn`, `minEigenvaluePrescreen`, `prescreenStep`,
  `deflationStep`, `deflation_termination_sound`.

## Formalization Notes

None; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1211_4665

open scoped Matrix ComplexOrder

section PrescreeningHelpers

variable {N : ℕ}

private lemma trace_posSemidef_mul_re_eq_sum_eigenvalues
    {A W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosSemidef) :
    ((A * W).trace).re =
      ∑ k : Fin N,
        (star ⇑(hW.isHermitian.eigenvectorBasis k) ⬝ᵥ
          (A *ᵥ ⇑(hW.isHermitian.eigenvectorBasis k))).re *
        hW.isHermitian.eigenvalues k := by
  let U : Matrix (Fin N) (Fin N) ℂ :=
    (hW.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  let D : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal (RCLike.ofReal ∘ hW.isHermitian.eigenvalues)
  have hspec : W = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hW.isHermitian.spectral_theorem
  have htr : (A * W).trace = ((star U * A * U) * D).trace := by
    rw [hspec, ← Matrix.mul_assoc A (U * D) (star U), Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  have htr_diag : ((star U * A * U) * D).trace = ∑ k : Fin N, ((star U * A * U) * D) k k := rfl
  rw [htr, htr_diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiag : ((star U * A * U) * D) k k =
      (star U * A * U) k k * (hW.isHermitian.eigenvalues k : ℂ) := by
    simp [D, Matrix.mul_diagonal]
  have hquad : (star U * A * U) k k =
      star ⇑(hW.isHermitian.eigenvectorBasis k) ⬝ᵥ
        (A *ᵥ ⇑(hW.isHermitian.eigenvectorBasis k)) := by
    have hUk : U *ᵥ Pi.single k 1 = ⇑(hW.isHermitian.eigenvectorBasis k) :=
      hW.isHermitian.eigenvectorUnitary_mulVec k
    have hmul : (star U * A * U) k k =
        (star U * (A * U)) k k := by rw [Matrix.mul_assoc]
    rw [hmul, Matrix.mul_apply]
    simp only [Matrix.star_apply, Pi.star_apply, dotProduct, Matrix.mulVec, U]
    rfl
  rw [hdiag, hquad, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma trace_posSemidef_mul_re_nonneg
    {A W : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef) (hW : W.PosSemidef) :
    0 ≤ ((A * W).trace).re := by
  rw [trace_posSemidef_mul_re_eq_sum_eigenvalues hW]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact mul_nonneg (hA.re_dotProduct_nonneg _) (hW.eigenvalues_nonneg k)

private lemma eq_zero_of_posDef_mul_posSemidef_trace_re_eq_zero
    {A W : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) (hW : W.PosSemidef)
    (htr : ((A * W).trace).re = 0) :
    W = 0 := by
  rw [trace_posSemidef_mul_re_eq_sum_eigenvalues hW] at htr
  have hall_zero : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      (star ⇑(hW.isHermitian.eigenvectorBasis k) ⬝ᵥ
        (A *ᵥ ⇑(hW.isHermitian.eigenvectorBasis k))).re *
      hW.isHermitian.eigenvalues k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hA.posSemidef.re_dotProduct_nonneg _) (hW.eigenvalues_nonneg k)).mp htr
  have heig_zero : ∀ k : Fin N, hW.isHermitian.eigenvalues k = 0 := by
    intro k
    have hv_ne : (⇑(hW.isHermitian.eigenvectorBasis k) : Fin N → ℂ) ≠ 0 := by
      intro hv0
      have hnorm := hW.isHermitian.eigenvectorBasis.orthonormal.1 k
      have hb0 : hW.isHermitian.eigenvectorBasis k = 0 :=
        WithLp.toLp_injective (p := 2) (by simpa using hv0)
      simp [hb0] at hnorm
    have hpos : 0 < (star ⇑(hW.isHermitian.eigenvectorBasis k) ⬝ᵥ
        (A *ᵥ ⇑(hW.isHermitian.eigenvectorBasis k))).re :=
      hA.re_dotProduct_pos hv_ne
    exact (mul_eq_zero.mp (hall_zero k (Finset.mem_univ k))).resolve_left hpos.ne'
  have hspec := hW.isHermitian.spectral_theorem
  have hD : Matrix.diagonal (RCLike.ofReal ∘ hW.isHermitian.eigenvalues) =
      (0 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    simp [Matrix.diagonal_apply, heig_zero]
  rw [hD, map_zero] at hspec
  exact hspec

private lemma sinrResidual_zero {M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (cell : ι → Fin M) (q : ι) :
    sinrResidual h σSq γ cell (0 : ι → Matrix (Fin N) (Fin N) ℂ) q = 1 := by
  rw [sinrResidual_eq_single_sum]
  simp

end PrescreeningHelpers

section Fact2Prescreening

variable {M N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Algebraic trace identity for prescreening (`asilomar_revised_v2.tex:575-581`)**:
`\sum_q (f_q(W) + \epsilon \mathrm{Tr}(W_q)) = |\mathcal{K}| +`
`\sum_m \mathrm{Re}\,\mathrm{Tr}(\bm{\Phi}_m W_m)`. -/
theorem sum_sinrResidual_add_eps_trace_eq (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (ε : ℝ) (W : ι → Matrix (Fin N) (Fin N) ℂ) :
    ∑ q : ι, (sinrResidual h σSq γ cell W q + ε * ((W q).trace).re) =
      (Fintype.card ι : ℝ) + ∑ m : ι, ((prescreenMat h σSq γ cell ε m * W m).trace).re := by
  have hcomm :
      (∑ q : ι, ∑ m ∈ Finset.univ.erase q, ((channelMat h σSq (cell m) q * W m).trace).re) =
        ∑ m : ι, ∑ q ∈ Finset.univ.erase m, ((channelMat h σSq (cell m) q * W m).trace).re := by
    let f : ι → ι → ℝ := fun q m ↦ ((channelMat h σSq (cell m) q * W m).trace).re
    have h1 : ∑ q : ι, (f q q + ∑ m ∈ Finset.univ.erase q, f q m) = ∑ q : ι, ∑ m : ι, f q m :=
      Finset.sum_congr rfl fun q _ ↦ Finset.add_sum_erase Finset.univ (f q) (Finset.mem_univ q)
    have h2 : ∑ m : ι, (f m m + ∑ q ∈ Finset.univ.erase m, f q m) = ∑ m : ι, ∑ q : ι, f q m :=
      Finset.sum_congr rfl fun m _ ↦
        Finset.add_sum_erase Finset.univ (fun q ↦ f q m) (Finset.mem_univ m)
    rw [Finset.sum_add_distrib] at h1 h2
    rw [Finset.sum_comm] at h1
    change (∑ q : ι, f q q) +
        (∑ q : ι, ∑ m ∈ Finset.univ.erase q, f q m) =
      ∑ m : ι, ∑ q : ι, f q m at h1
    change (∑ m : ι, f m m) +
        (∑ m : ι, ∑ q ∈ Finset.univ.erase m, f q m) =
      ∑ m : ι, ∑ q : ι, f q m at h2
    linarith
  have hphi : ∀ m : ι, ((prescreenMat h σSq γ cell ε m * W m).trace).re =
      ε * ((W m).trace).re +
        (∑ q ∈ Finset.univ.erase m, ((channelMat h σSq (cell m) q * W m).trace).re) -
        (1 / γ m) * ((channelMat h σSq (cell m) m * W m).trace).re := by
    intro m
    simp [prescreenMat_def, Matrix.sub_mul, Matrix.add_mul, Matrix.sum_mul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, Complex.sub_re, Complex.add_re,
      Complex.re_sum, smul_eq_mul]
  simp_rw [sinrResidual_eq_single_sum, hphi]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  linarith

/-- **One-sided Huber tangent lower bound (`asilomar_revised_v2.tex:453-458`)**:
for all `x : ℝ`, `x - 1 / 2 \le h(x)`, with equality `h(x) = x - 1 / 2 \iff 1 \le x`. -/
theorem oneSidedHuber_ge_sub_half (x : ℝ) :
    x - 1 / 2 ≤ oneSidedHuber x ∧ (oneSidedHuber x = x - 1 / 2 ↔ 1 ≤ x) := by
  by_cases hx0 : x ≤ 0
  · rw [oneSidedHuber_of_nonpos hx0]
    refine ⟨by linarith, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  · push Not at hx0
    by_cases hx1 : x ≤ 1
    · rw [oneSidedHuber_of_pos_of_le_one hx0 hx1]
      have hsq : 0 ≤ (1 / 2 : ℝ) * (x - 1) ^ 2 := by positivity
      refine ⟨by linarith, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · have hsq0 : (x - 1) ^ 2 = 0 := by linarith
        have hx_eq : x = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        linarith
      · have hx_eq : x = 1 := le_antisymm hx1 h
        rw [hx_eq]
        norm_num
    · push Not at hx1
      rw [oneSidedHuber_of_one_lt hx1]
      exact ⟨le_rfl, ⟨fun _ ↦ hx1.le, fun _ ↦ rfl⟩⟩

/-- **Fact 2 — Prescreening condition for `\ell_1`-SDR (`asilomar_revised_v2.tex:572-582`)**:
when `0 \le P_{\max,i}` for all `i` and `\bm{\Phi}_q \succeq \bm{0}` for all `q`, the
trivial solution `(t_q = 1, \bm{W}_q = \bm{0})` is feasible and globally optimal for
`\eqref{eq:mcadm_l1}`. -/
theorem prescreen_implies_zero_optimal_l1 (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    {pMax : Fin M → ℝ} (hpMax : ∀ i, 0 ≤ pMax i) (cell : ι → Fin M) {ε : ℝ}
    (hprescreen : ∀ q : ι, (prescreenMat h σSq γ cell ε q).PosSemidef) :
    IsJacobL1Feasible h σSq γ pMax cell (fun _ ↦ 1) (0 : ι → Matrix (Fin N) (Fin N) ℂ) ∧
      ∀ t W, IsJacobL1Feasible h σSq γ pMax cell t W →
        jacobL1Obj ε (fun _ ↦ 1) (0 : ι → Matrix (Fin N) (Fin N) ℂ) ≤ jacobL1Obj ε t W := by
  have hfeas0 :
      IsJacobL1Feasible h σSq γ pMax cell (fun _ ↦ 1) (0 : ι → Matrix (Fin N) (Fin N) ℂ) := by
    refine ⟨⟨fun _ ↦ Matrix.PosSemidef.zero, fun i ↦ ?_⟩, fun _ ↦ zero_le_one, fun q ↦ ?_⟩
    · simp [bsTracePower_def, hpMax i]
    · rw [sinrResidual_zero]
  refine ⟨hfeas0, fun t W ⟨hsdr, ht0, htf⟩ ↦ ?_⟩
  have hobj0 : jacobL1Obj ε (fun _ ↦ 1) (0 : ι → Matrix (Fin N) (Fin N) ℂ) =
      (Fintype.card ι : ℝ) := by
    simp [jacobL1Obj_def, l1Norm_def]
  rw [hobj0, jacobL1Obj_def, l1Norm_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hnonneg : 0 ≤ ∑ m : ι, ((prescreenMat h σSq γ cell ε m * W m).trace).re :=
    Finset.sum_nonneg fun m _ ↦ trace_posSemidef_mul_re_nonneg (hprescreen m) (hsdr.1 m)
  have hstep1 : (Fintype.card ι : ℝ) ≤
      ∑ q : ι, (sinrResidual h σSq γ cell W q + ε * ((W q).trace).re) := by
    rw [sum_sinrResidual_add_eps_trace_eq]
    linarith
  refine hstep1.trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [abs_of_nonneg (ht0 q)]
  linarith [htf q]

/-- **Fact 2 — Prescreening condition for Huber-SDR (`asilomar_revised_v2.tex:572-582`)**:
when `0 \le P_{\max,i}` for all `i` and `\bm{\Phi}_q \succeq \bm{0}` for all `q`, `\bm{W} = \bm{0}`
is SDR-feasible and globally optimal for `\eqref{eq:mcadm_huber}`. -/
theorem prescreen_implies_zero_optimal_huber (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    {pMax : Fin M → ℝ} (hpMax : ∀ i, 0 ≤ pMax i) (cell : ι → Fin M) {ε : ℝ}
    (hprescreen : ∀ q : ι, (prescreenMat h σSq γ cell ε q).PosSemidef) :
    IsSdrFeasible pMax cell (0 : ι → Matrix (Fin N) (Fin N) ℂ) ∧
      ∀ W, IsSdrFeasible pMax cell W →
        jacobHuberObj h σSq γ cell ε (0 : ι → Matrix (Fin N) (Fin N) ℂ) ≤
          jacobHuberObj h σSq γ cell ε W := by
  have hsdr0 : IsSdrFeasible pMax cell (0 : ι → Matrix (Fin N) (Fin N) ℂ) := by
    refine ⟨fun _ ↦ Matrix.PosSemidef.zero, fun i ↦ ?_⟩
    simp [bsTracePower_def, hpMax i]
  have hobj0 : jacobHuberObj h σSq γ cell ε (0 : ι → Matrix (Fin N) (Fin N) ℂ) =
      (Fintype.card ι : ℝ) - (Fintype.card ι : ℝ) * (1 / 2) := by
    have h1 : oneSidedHuber (1 : ℝ) = 1 - 1 / 2 :=
      (oneSidedHuber_ge_sub_half 1).2.mpr le_rfl
    rw [jacobHuberObj_def]
    simp_rw [sinrResidual_zero, h1]
    simp [sub_eq_add_neg]
  refine ⟨hsdr0, fun W hsdr ↦ ?_⟩
  rw [hobj0, jacobHuberObj_def]
  have hnonneg : 0 ≤ ∑ m : ι, ((prescreenMat h σSq γ cell ε m * W m).trace).re :=
    Finset.sum_nonneg fun m _ ↦ trace_posSemidef_mul_re_nonneg (hprescreen m) (hsdr.1 m)
  have hsum_ge :
      (Fintype.card ι : ℝ) - (Fintype.card ι : ℝ) * (1 / 2) ≤
        ∑ q : ι, (sinrResidual h σSq γ cell W q - 1 / 2 + ε * ((W q).trace).re) := by
    have hrearr :
        ∑ q : ι, (sinrResidual h σSq γ cell W q - 1 / 2 + ε * ((W q).trace).re) =
          (∑ q : ι, (sinrResidual h σSq γ cell W q + ε * ((W q).trace).re)) -
            (Fintype.card ι : ℝ) * (1 / 2) := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring
    rw [hrearr, sum_sinrResidual_add_eps_trace_eq]
    linarith
  refine hsum_ge.trans (Finset.sum_le_sum fun q _ ↦ ?_)
  linarith [(oneSidedHuber_ge_sub_half (sinrResidual h σSq γ cell W q)).1]

/-- **Fact 2 — Strict positive definiteness uniqueness (`asilomar_revised_v2.tex:572-582`)**:
when `\bm{\Phi}_q \succ \bm{0}` for all `q`, `\bm{W} = \bm{0}` is the unique optimal solution of
`\eqref{eq:mcadm_huber}`. -/
theorem prescreen_posDef_implies_zero_unique_huber (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (pMax : Fin M → ℝ) (cell : ι → Fin M) {ε : ℝ}
    (hprescreen : ∀ q : ι, (prescreenMat h σSq γ cell ε q).PosDef) :
    ∀ W, IsSdrFeasible pMax cell W →
      jacobHuberObj h σSq γ cell ε W ≤
        jacobHuberObj h σSq γ cell ε (0 : ι → Matrix (Fin N) (Fin N) ℂ) →
      W = 0 := by
  intro W hsdr hle
  have hobj0 : jacobHuberObj h σSq γ cell ε (0 : ι → Matrix (Fin N) (Fin N) ℂ) =
      (Fintype.card ι : ℝ) - (Fintype.card ι : ℝ) * (1 / 2) := by
    have h1 : oneSidedHuber (1 : ℝ) = 1 - 1 / 2 :=
      (oneSidedHuber_ge_sub_half 1).2.mpr le_rfl
    rw [jacobHuberObj_def]
    simp_rw [sinrResidual_zero, h1]
    simp [sub_eq_add_neg]
  have hsum_ge :
      (Fintype.card ι : ℝ) + ∑ m : ι, ((prescreenMat h σSq γ cell ε m * W m).trace).re -
        (Fintype.card ι : ℝ) * (1 / 2) ≤
        jacobHuberObj h σSq γ cell ε W := by
    rw [← sum_sinrResidual_add_eps_trace_eq, jacobHuberObj_def]
    have hrearr :
        (∑ q : ι, (sinrResidual h σSq γ cell W q + ε * ((W q).trace).re)) -
          (Fintype.card ι : ℝ) * (1 / 2) =
          ∑ q : ι, (sinrResidual h σSq γ cell W q - 1 / 2 + ε * ((W q).trace).re) := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring
    rw [hrearr]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    linarith [(oneSidedHuber_ge_sub_half (sinrResidual h σSq γ cell W q)).1]
  have hnonneg : 0 ≤ ∑ m : ι, ((prescreenMat h σSq γ cell ε m * W m).trace).re :=
    Finset.sum_nonneg fun m _ ↦
      trace_posSemidef_mul_re_nonneg (hprescreen m).posSemidef (hsdr.1 m)
  have hsum_zero : ∑ m : ι, ((prescreenMat h σSq γ cell ε m * W m).trace).re = 0 := by
    linarith [hobj0 ▸ hle]
  have heach_zero : ∀ m ∈ (Finset.univ : Finset ι),
      ((prescreenMat h σSq γ cell ε m * W m).trace).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      trace_posSemidef_mul_re_nonneg (hprescreen m).posSemidef (hsdr.1 m)).mp hsum_zero
  funext m
  exact eq_zero_of_posDef_mul_posSemidef_trace_re_eq_zero (hprescreen m) (hsdr.1 m)
    (heach_zero m (Finset.mem_univ m))

end Fact2Prescreening

section DeflationHeuristic

variable {M N : ℕ} {ι : Type*} [DecidableEq ι]

/-- Active-subset prescreening matrix `\bm{\Phi}_q(\{\bm{H}_{i(q),m}\}_{m \in \mathcal{K}})`
for user subset `\mathcal{K} \subseteq \iota` (`asilomar_revised_v2.tex:575-581`). -/
noncomputable def prescreenMatOn (K : Finset ι) (h : Fin M → ι → (Fin N → ℂ))
    (σSq γ : ι → ℝ) (cell : ι → Fin M) (ε : ℝ) (q : ι) :
    Matrix (Fin N) (Fin N) ℂ :=
  (ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
    (∑ m ∈ K.erase q, channelMat h σSq (cell q) m) -
    ((1 / γ q : ℝ) : ℂ) • channelMat h σSq (cell q) q

lemma prescreenMatOn_def (K : Finset ι) (h : Fin M → ι → (Fin N → ℂ))
    (σSq γ : ι → ℝ) (cell : ι → Fin M) (ε : ℝ) (q : ι) :
    prescreenMatOn K h σSq γ cell ε q =
      (ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        (∑ m ∈ K.erase q, channelMat h σSq (cell q) m) -
        ((1 / γ q : ℝ) : ℂ) • channelMat h σSq (cell q) q := by
  simp only [prescreenMatOn]

lemma prescreenMatOn_univ [Fintype ι] (h : Fin M → ι → (Fin N → ℂ))
    (σSq γ : ι → ℝ) (cell : ι → Fin M) (ε : ℝ) (q : ι) :
    prescreenMatOn Finset.univ h σSq γ cell ε q = prescreenMat h σSq γ cell ε q := by
  rw [prescreenMatOn_def, prescreenMat_def]

/-- Hermitian symmetry of the active-subset prescreening matrix `\bm{\Phi}_q`. -/
theorem prescreenMatOn_isHermitian (K : Finset ι) (h : Fin M → ι → (Fin N → ℂ))
    (σSq γ : ι → ℝ) (cell : ι → Fin M) (ε : ℝ) (q : ι) :
    (prescreenMatOn K h σSq γ cell ε q).IsHermitian := by
  rw [prescreenMatOn_def]
  have h1 : ((ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian :=
    IsSelfAdjoint.smul (Complex.conj_ofReal ε) Matrix.isHermitian_one
  have h2 : (∑ m ∈ K.erase q, channelMat h σSq (cell q) m).IsHermitian := by
    refine Finset.sum_induction _ (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A.IsHermitian)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.isHermitian_zero fun m _ ↦ ?_
    exact channelMat_isHermitian h σSq (cell q) m
  have h3 : (((1 / γ q : ℝ) : ℂ) • channelMat h σSq (cell q) q).IsHermitian :=
    IsSelfAdjoint.smul (Complex.conj_ofReal _) (channelMat_isHermitian h σSq (cell q) q)
  exact (h1.add h2).sub h3

/-- Hermitian symmetry of the full-system prescreening matrix `\bm{\Phi}_q`. -/
theorem prescreenMat_isHermitian [Fintype ι] (h : Fin M → ι → (Fin N → ℂ))
    (σSq γ : ι → ℝ) (cell : ι → Fin M) (ε : ℝ) (q : ι) :
    (prescreenMat h σSq γ cell ε q).IsHermitian :=
  prescreenMatOn_isHermitian Finset.univ h σSq γ cell ε q

/-- Minimum eigenvalue `\lambda_{\min}(\bm{\Phi}_q)` of the Hermitian prescreening matrix on `K`
for `N > 0` (`asilomar_revised_v2.tex:585, 597`). -/
noncomputable def minEigenvaluePrescreen (K : Finset ι) (h : Fin M → ι → (Fin N → ℂ))
    (σSq γ : ι → ℝ) (cell : ι → Fin M) (ε : ℝ) (q : ι) (hN : 0 < N) : ℝ :=
  (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    (prescreenMatOn_isHermitian K h σSq γ cell ε q).eigenvalues

lemma minEigenvaluePrescreen_def (K : Finset ι) (h : Fin M → ι → (Fin N → ℂ))
    (σSq γ : ι → ℝ) (cell : ι → Fin M) (ε : ℝ) (q : ι) (hN : 0 < N) :
    minEigenvaluePrescreen K h σSq γ cell ε q hN =
      (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (prescreenMatOn_isHermitian K h σSq γ cell ε q).eigenvalues := by
  simp only [minEigenvaluePrescreen]

theorem posSemidef_prescreenMatOn_iff_minEigenvalue_nonneg (K : Finset ι)
    (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (cell : ι → Fin M) (ε : ℝ) (q : ι)
    (hN : 0 < N) :
    (prescreenMatOn K h σSq γ cell ε q).PosSemidef ↔
      0 ≤ minEigenvaluePrescreen K h σSq γ cell ε q hN := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [(prescreenMatOn_isHermitian K h σSq γ cell ε q).posSemidef_iff_eigenvalues_nonneg,
    minEigenvaluePrescreen_def, Finset.le_inf'_iff huniv]
  exact ⟨fun h0 a _ ↦ h0 a, fun h0 a ↦ h0 a (Finset.mem_univ a)⟩

/-- One step of the prescreening procedure (`asilomar_revised_v2.tex:596-598`): if `K` is nonempty
and `\bm{\Phi}_q \succeq \bm{0}` for all `q \in K`, drops a user `m \in K` maximizing
`\lambda_{\min}(\bm{\Phi}_q)`; otherwise leaves `K` unchanged. -/
noncomputable def prescreenStep (K : Finset ι) (h : Fin M → ι → (Fin N → ℂ))
    (σSq γ : ι → ℝ) (cell : ι → Fin M) (ε : ℝ) (hN : 0 < N) : Finset ι := by
  classical
  exact if hcond : K.Nonempty ∧ ∀ q ∈ K, (prescreenMatOn K h σSq γ cell ε q).PosSemidef then
    K.erase (Classical.choose (Finset.exists_max_image K
      (fun q ↦ minEigenvaluePrescreen K h σSq γ cell ε q hN) hcond.1))
  else
    K

lemma prescreenStep_def (K : Finset ι) (h : Fin M → ι → (Fin N → ℂ))
    (σSq γ : ι → ℝ) (cell : ι → Fin M) (ε : ℝ) (hN : 0 < N) :
    prescreenStep K h σSq γ cell ε hN =
      @dite _ (K.Nonempty ∧ ∀ q ∈ K, (prescreenMatOn K h σSq γ cell ε q).PosSemidef)
        (Classical.propDecidable _)
        (fun hcond ↦ K.erase (Classical.choose (Finset.exists_max_image K
          (fun q ↦ minEigenvaluePrescreen K h σSq γ cell ε q hN) hcond.1)))
        (fun _ ↦ K) := by
  unfold prescreenStep
  congr

theorem prescreenStep_subset (K : Finset ι) (h : Fin M → ι → (Fin N → ℂ))
    (σSq γ : ι → ℝ) (cell : ι → Fin M) (ε : ℝ) (hN : 0 < N) :
    prescreenStep K h σSq γ cell ε hN ⊆ K := by
  unfold prescreenStep
  split_ifs
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.rfl

theorem prescreenStep_card_lt {K : Finset ι} (h : Fin M → ι → (Fin N → ℂ))
    (σSq γ : ι → ℝ) (cell : ι → Fin M) (ε : ℝ) (hN : 0 < N)
    (hK : K.Nonempty) (hpre : ∀ q ∈ K, (prescreenMatOn K h σSq γ cell ε q).PosSemidef) :
    (prescreenStep K h σSq γ cell ε hN).card < K.card := by
  unfold prescreenStep
  split_ifs with hcond
  · have hm := (Classical.choose_spec (Finset.exists_max_image K
      (fun q ↦ minEigenvaluePrescreen K h σSq γ cell ε q hN) hK)).1
    exact Finset.card_erase_lt_of_mem hm
  · exact absurd ⟨hK, hpre⟩ hcond

theorem prescreenStep_mem_maximizes {K : Finset ι} (h : Fin M → ι → (Fin N → ℂ))
    (σSq γ : ι → ℝ) (cell : ι → Fin M) (ε : ℝ) (hN : 0 < N)
    (hK : K.Nonempty) (hpre : ∀ q ∈ K, (prescreenMatOn K h σSq γ cell ε q).PosSemidef) :
    ∃ m ∈ K,
      prescreenStep K h σSq γ cell ε hN = K.erase m ∧
      ∀ q ∈ K,
        minEigenvaluePrescreen K h σSq γ cell ε q hN ≤
          minEigenvaluePrescreen K h σSq γ cell ε m hN := by
  have hspec := Classical.choose_spec (Finset.exists_max_image K
    (fun q ↦ minEigenvaluePrescreen K h σSq γ cell ε q hN) hK)
  refine ⟨_, hspec.1, ?_, hspec.2⟩
  unfold prescreenStep
  split_ifs with hcond
  · rfl
  · exact absurd ⟨hK, hpre⟩ hcond

/-- One step of the deflation user-dropping rule (`asilomar_revised_v2.tex:599`): if some `q \in K`
has `t_q^\star > 0`, drops a user `m \in K` maximizing `t_q^\star`; otherwise terminates (`K`). -/
noncomputable def deflationStep (K : Finset ι) (tStar : ι → ℝ) : Finset ι := by
  classical
  exact if hviol : ∃ q ∈ K, 0 < tStar q then
    K.erase (Classical.choose (Finset.exists_max_image K tStar
      ⟨Classical.choose hviol, (Classical.choose_spec hviol).1⟩))
  else
    K

lemma deflationStep_def (K : Finset ι) (tStar : ι → ℝ) :
    deflationStep K tStar =
      @dite _ (∃ q ∈ K, 0 < tStar q)
        (Classical.propDecidable _)
        (fun hviol ↦ K.erase (Classical.choose (Finset.exists_max_image K tStar
          ⟨Classical.choose hviol, (Classical.choose_spec hviol).1⟩)))
        (fun _ ↦ K) := by
  unfold deflationStep
  congr

theorem deflationStep_subset (K : Finset ι) (tStar : ι → ℝ) :
    deflationStep K tStar ⊆ K := by
  unfold deflationStep
  split_ifs
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.rfl

theorem deflationStep_card_lt {K : Finset ι} {tStar : ι → ℝ} (hviol : ∃ q ∈ K, 0 < tStar q) :
    (deflationStep K tStar).card < K.card := by
  unfold deflationStep
  split_ifs
  have hK : K.Nonempty := ⟨Classical.choose hviol, (Classical.choose_spec hviol).1⟩
  have hm := (Classical.choose_spec (Finset.exists_max_image K tStar hK)).1
  exact Finset.card_erase_lt_of_mem hm

theorem deflationStep_mem_maximizes {K : Finset ι} {tStar : ι → ℝ} (hviol : ∃ q ∈ K, 0 < tStar q) :
    ∃ m ∈ K, deflationStep K tStar = K.erase m ∧ ∀ q ∈ K, tStar q ≤ tStar m := by
  have hK : K.Nonempty := ⟨Classical.choose hviol, (Classical.choose_spec hviol).1⟩
  have hspec := Classical.choose_spec (Finset.exists_max_image K tStar hK)
  refine ⟨_, hspec.1, ?_, hspec.2⟩
  unfold deflationStep
  split_ifs
  rfl

theorem deflationStep_eq_self_of_nonpos {K : Finset ι} {tStar : ι → ℝ}
    (hnonpos : ∀ q ∈ K, tStar q ≤ 0) :
    deflationStep K tStar = K := by
  unfold deflationStep
  split_ifs with hcond
  · rcases hcond with ⟨q, hqK, hpos⟩
    linarith [hnonpos q hqK]
  · rfl

/-- **Soundness of deflation heuristic termination (`asilomar_revised_v2.tex:599-600`)**:
whenever the deflation loop terminates on a subset `K : Finset \iota` with rank-one SDR-feasible
matrices `WStar` and `t_q^\star = \max\{0, f_q(\cdot)\} = 0` for all `q \in K`, `K` is an
admitted user subset (`IsAdmittedSubset`) witnessed by explicit beamformers `wStar` satisfying
`WStar q = wStar q (wStar q)^H` for `q \in K`, all per-BS power budgets, and
`\mathsf{SINR}_q(\{w^\star\}) \ge \gamma_q` for all `q \in K`. -/
theorem deflation_termination_sound [Fintype ι] (h : Fin M → ι → (Fin N → ℂ))
    {K : Finset ι} {σSq γ : ι → ℝ} (hσ : ∀ q ∈ K, 0 < σSq q) (hγ : ∀ q ∈ K, 0 < γ q)
    {pMax : Fin M → ℝ} (cell : ι → Fin M)
    {tStar : ι → ℝ} {WStar : ι → Matrix (Fin N) (Fin N) ℂ}
    (hsdr : IsSdrFeasible pMax cell WStar)
    (hrank : ∀ q ∈ K, (WStar q).rank ≤ 1)
    (ht_eq : ∀ q ∈ K,
      tStar q = max 0 (sinrResidual h σSq γ cell (fun m ↦ if m ∈ K then WStar m else 0) q))
    (ht_zero : ∀ q ∈ K, tStar q = 0) :
    IsAdmittedSubset h σSq γ pMax cell K ∧
      ∃ wStar : ι → (Fin N → ℂ),
        (∀ q, q ∉ K → wStar q = 0) ∧
        (∀ q ∈ K, WStar q = rankOneOuter (wStar q)) ∧
        (∀ i, bsBeamformerPower cell wStar i ≤ pMax i) ∧
        (∀ q ∈ K, γ q ≤ sinr h σSq cell wStar q) := by
  have hex : ∀ q ∈ K, ∃ wq : Fin N → ℂ, WStar q = rankOneOuter wq := fun q hqK ↦
    (isRankOneCone_iff_exists_outer (WStar q)).mp ⟨hsdr.1 q, hrank q hqK⟩
  let wStar : ι → (Fin N → ℂ) := fun q ↦
    if hqK : q ∈ K then Classical.choose (hex q hqK) else 0
  have hw_supp : ∀ q, q ∉ K → wStar q = 0 := fun q hqK ↦ by simp [wStar, hqK]
  have hw_outer : ∀ q ∈ K, WStar q = rankOneOuter (wStar q) := fun q hqK ↦ by
    simpa [wStar, hqK] using Classical.choose_spec (hex q hqK)
  have hw_pwr : ∀ i : Fin M, bsBeamformerPower cell wStar i ≤ pMax i := by
    intro i
    have hpwr_i := hsdr.2 i
    rw [bsTracePower_def] at hpwr_i
    rw [bsBeamformerPower_def]
    refine (Finset.sum_le_sum fun q _ ↦ ?_).trans hpwr_i
    by_cases hqK : q ∈ K
    · have htr := congrArg (fun M ↦ (M.trace).re) (hw_outer q hqK)
      rw [trace_rankOneOuter_re] at htr
      exact htr.ge
    · have htr_nonneg : 0 ≤ ((WStar q).trace).re := trace_posSemidef_re_nonneg (hsdr.1 q)
      simp [wStar, hqK, htr_nonneg]
  have hw_sinr : ∀ q ∈ K, γ q ≤ sinr h σSq cell wStar q := by
    intro q hqK
    have ht0 : max 0 (sinrResidual h σSq γ cell (fun m ↦ if m ∈ K then WStar m else 0) q) = 0 :=
      (ht_eq q hqK).symm.trans (ht_zero q hqK)
    have hres_K : sinrResidual h σSq γ cell (fun m ↦ if m ∈ K then WStar m else 0) q ≤ 0 :=
      max_eq_left_iff.mp ht0
    have hmat_eq : (fun m ↦ if m ∈ K then WStar m else 0) =
        fun m ↦ rankOneOuter (wStar m) := by
      funext m
      by_cases hmK : m ∈ K
      · simp [hmK, hw_outer m hmK]
      · simp [hmK, wStar]
    rw [hmat_eq] at hres_K
    exact (sinr_ge_iff_sinrResidual_nonpos h (hσ q hqK) (hγ q hqK) cell wStar).mpr hres_K
  exact ⟨⟨wStar, hw_supp, hw_sinr, hw_pwr⟩, ⟨wStar, hw_supp, hw_outer, hw_pwr, hw_sinr⟩⟩

end DeflationHeuristic

section ConcreteNonVacuity

/-- Concrete `M = 2, N = 2, K = 2` (`\iota = \mathrm{Fin}\,4`) equal-cell assignment
`[0, 0, 1, 1]`. -/
def exCell : Fin 4 → Fin 2 := ![0, 0, 1, 1]

lemma exCell_def : exCell = ![0, 0, 1, 1] := by
  unfold exCell
  rfl

/-- Concrete unit noise variance `\sigma_q^2 = 1` for all `q \in \mathrm{Fin}\,4`. -/
def exSigmaSq : Fin 4 → ℝ := fun _ ↦ 1

lemma exSigmaSq_def : exSigmaSq = fun _ ↦ 1 := by
  unfold exSigmaSq
  rfl

/-- Concrete unit SINR threshold `\gamma_q = 1` for all `q \in \mathrm{Fin}\,4`. -/
def exGamma : Fin 4 → ℝ := fun _ ↦ 1

lemma exGamma_def : exGamma = fun _ ↦ 1 := by
  unfold exGamma
  rfl

/-- Concrete per-BS power budget `P_{\max,i} = 2` for `i \in \mathrm{Fin}\,2`. -/
def exPMax : Fin 2 → ℝ := fun _ ↦ 2

lemma exPMax_def : exPMax = fun _ ↦ 2 := by
  unfold exPMax
  rfl

/-- Concrete exact-penalty parameter `\epsilon = 1 / 10`. -/
noncomputable def exEps : ℝ := 1 / 10

lemma exEps_def : exEps = 1 / 10 := by
  unfold exEps
  rfl

/-- Concrete `2 \times 2 \times 4` channel vectors supporting simultaneous admission of all
4 users with orthogonal spatial signatures within each cell. -/
def exChannelAdmitted : Fin 2 → Fin 4 → (Fin 2 → ℂ)
  | 0, 0 => ![2, 0]
  | 0, 1 => ![0, 2]
  | 0, 2 => ![1, 0]
  | 0, 3 => ![0, 1]
  | 1, 0 => ![1, 0]
  | 1, 1 => ![0, 1]
  | 1, 2 => ![2, 0]
  | 1, 3 => ![0, 2]

lemma exChannelAdmitted_def (j : Fin 2) (q : Fin 4) :
    exChannelAdmitted j q = match j, q with
      | 0, 0 => ![2, 0]
      | 0, 1 => ![0, 2]
      | 0, 2 => ![1, 0]
      | 0, 3 => ![0, 1]
      | 1, 0 => ![1, 0]
      | 1, 1 => ![0, 1]
      | 1, 2 => ![2, 0]
      | 1, 3 => ![0, 2] := by
  fin_cases j <;> fin_cases q <;> rfl

/-- Concrete unit-norm orthogonal beamformers for `exChannelAdmitted`. -/
def exBeamformerAdmitted : Fin 4 → (Fin 2 → ℂ)
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 0]
  | 3 => ![0, 1]

lemma exBeamformerAdmitted_def (q : Fin 4) :
    exBeamformerAdmitted q = match q with
      | 0 => ![1, 0]
      | 1 => ![0, 1]
      | 2 => ![1, 0]
      | 3 => ![0, 1] := by
  fin_cases q <;> rfl

/-- **Non-vacuity witness 1 (`M = 2, N = 2, K = 2`)**: concrete 2-BS, 2-antenna, 4-user system
satisfying `IsEqualCellPartition 2`, exact-penalty condition
`0 < \epsilon` and `\epsilon \sum_i P_{\max,i} < 1`, full-set admission `IsAdmittedSubset`, and
zero-residual `\ell_0` feasibility. -/
theorem nonvacuity_jacob_admitted_example :
    IsEqualCellPartition 2 exCell ∧
      0 < exEps ∧
      exEps * (∑ i : Fin 2, exPMax i) < 1 ∧
      IsAdmittedSubset exChannelAdmitted exSigmaSq exGamma exPMax exCell Finset.univ ∧
      ∃ t W, IsJacobL0Feasible exChannelAdmitted exSigmaSq exGamma exPMax exCell t W ∧
        ∀ q, t q = 0 := by
  have hpart : IsEqualCellPartition 2 exCell := by
    intro i
    fin_cases i <;> decide
  have heps_pos : 0 < exEps := by
    rw [exEps_def]
    norm_num
  have heps_lt : exEps * (∑ i : Fin 2, exPMax i) < 1 := by
    rw [exEps_def, exPMax_def, Fin.sum_univ_two]
    norm_num
  have hadm : IsAdmittedSubset exChannelAdmitted exSigmaSq exGamma exPMax exCell Finset.univ := by
    refine ⟨exBeamformerAdmitted, fun q hq ↦ absurd (Finset.mem_univ q) hq, fun q _ ↦ ?_,
      fun i ↦ ?_⟩
    · rw [sinr_def, exGamma_def, exSigmaSq_def]
      fin_cases q <;>
        simp [exCell, exChannelAdmitted, exBeamformerAdmitted, dotProduct, Fin.sum_univ_four,
          Fin.sum_univ_two] <;>
        norm_num
    · rw [bsBeamformerPower_def, cellUsers_def, Finset.sum_filter, exPMax_def]
      fin_cases i <;>
        simp [exCell, exBeamformerAdmitted, Fin.sum_univ_four, Fin.sum_univ_two] <;>
        norm_num
  have hL0 : ∃ t W, IsJacobL0Feasible exChannelAdmitted exSigmaSq exGamma exPMax exCell t W ∧
      ∀ q, t q = 0 := by
    have h := (isAdmittedSubset_iff_exists_jacobL0Feasible exChannelAdmitted
      (fun _ ↦ by rw [exSigmaSq_def]; norm_num)
      (fun _ ↦ by rw [exGamma_def]; norm_num)
      exCell Finset.univ).mp hadm
    obtain ⟨t, W, hfeas, ht0⟩ := h
    exact ⟨t, W, hfeas, fun q ↦ ht0 q (Finset.mem_univ q)⟩
  exact ⟨hpart, heps_pos, heps_lt, hadm, hL0⟩

/-- Concrete `2 \times 2 \times 4` channel vectors whose prescreening matrices `\bm{\Phi}_q` are
positive semidefinite (in fact positive definite diagonal) for all `q \in \mathrm{Fin}\,4`. -/
def exChannelPrescreen : Fin 2 → Fin 4 → (Fin 2 → ℂ)
  | _, 0 => ![1, 0]
  | _, 1 => ![0, 1]
  | _, 2 => ![1, 0]
  | _, 3 => ![0, 1]

lemma exChannelPrescreen_def (j : Fin 2) (q : Fin 4) :
    exChannelPrescreen j q = match q with
      | 0 => ![1, 0]
      | 1 => ![0, 1]
      | 2 => ![1, 0]
      | 3 => ![0, 1] := by
  fin_cases j <;> fin_cases q <;> rfl

private lemma rankOneOuter_e0 (i j : Fin 2) :
    rankOneOuter (![1, 0] : Fin 2 → ℂ) i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [rankOneOuter_def, Matrix.vecMulVec_apply]

private lemma rankOneOuter_e1 (i j : Fin 2) :
    rankOneOuter (![0, 1] : Fin 2 → ℂ) i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [rankOneOuter_def, Matrix.vecMulVec_apply]

/-- **Non-vacuity witness 2 (`M = 2, N = 2, K = 2`)**: concrete 2-BS, 2-antenna, 4-user parameter
choice jointly satisfying positive noise variances, positive SINR thresholds, `\epsilon > 0`,
nonnegative power budgets, and `\bm{\Phi}_q \succeq \bm{0}` for all `q \in \mathrm{Fin}\,4`. -/
theorem nonvacuity_prescreen_example :
    (∀ q, 0 < exSigmaSq q) ∧
      (∀ q, 0 < exGamma q) ∧
      0 < exEps ∧
      (∀ i, 0 ≤ exPMax i) ∧
      (∀ q : Fin 4,
        (prescreenMat exChannelPrescreen exSigmaSq exGamma exCell exEps q).PosSemidef) := by
  refine ⟨fun _ ↦ by rw [exSigmaSq_def]; norm_num,
    fun _ ↦ by rw [exGamma_def]; norm_num,
    by rw [exEps_def]; norm_num,
    fun _ ↦ by rw [exPMax_def]; norm_num,
    fun q ↦ ?_⟩
  have hdiag : ∀ q : Fin 4,
      prescreenMat exChannelPrescreen exSigmaSq exGamma exCell exEps q =
        Matrix.diagonal (if q.1 % 2 = 0 then ![((1 / 10 : ℝ) : ℂ), ((21 / 10 : ℝ) : ℂ)]
          else ![((21 / 10 : ℝ) : ℂ), ((1 / 10 : ℝ) : ℂ)]) := by
    intro q
    rw [prescreenMat_def, exSigmaSq_def, exGamma_def, exEps_def]
    simp_rw [channelMat_def]
    fin_cases q <;>
      ext i j <;>
      fin_cases i <;> fin_cases j <;>
      simp [exCell, exChannelPrescreen, Fin.sum_univ_four, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, rankOneOuter_e0, rankOneOuter_e1] <;>
      norm_num
  rw [hdiag q]
  split_ifs
  · refine (Matrix.PosDef.diagonal fun i ↦ ?_).posSemidef
    fin_cases i <;> simp
  · refine (Matrix.PosDef.diagonal fun i ↦ ?_).posSemidef
    fin_cases i <;> simp

end ConcreteNonVacuity

end Papers.arxiv_1211_4665
