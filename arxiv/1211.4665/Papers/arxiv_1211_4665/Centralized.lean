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

public import Papers.arxiv_1211_4665.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Centralized Joint Admission Control and Beamforming (JACoB)

Formalization of Section 3.1 of Wai and Ma, *A Decentralized Method for Joint Admission Control
and Beamforming in Coordinated Multicell Downlink* (`arXiv:1211.4665v1`,
`asilomar_revised_v2.tex`):

1. **Linearized SINR equivalence and rank-one cone (`\eqref{eq:equiv}`, `\eqref{eq:mcadm}`)**:
   `sinr_ge_iff_sinrResidual_nonpos` proves `\mathsf{SINR}_q \ge \gamma_q \iff f_q(\{W_m\}) \le 0`
   for `W_m = w_m w_mᴴ`; `isRankOneCone_iff_exists_outer` characterizes `W ⪰ 0 ∧ rank(W) ≤ 1` as
   `∃ w, W = w wᴴ` (together with `rankOneOuter_zero_rank_ne_one` illustrating `rank(0) = 0 ≠ 1`).
2. **Combinatorial JACoB and exact `\ell_0` penalty (`asilomar_revised_v2.tex:381-391`)**:
   `isAdmittedSubset_iff_exists_jacobL0Feasible` connects admitted user subsets to `\ell_0`
   feasibility, and `jacobL0_exact_penalty` proves that for `0 < \epsilon < 1 / \sum_i P_{\max,i}`,
   any optimal solution of `\eqref{eq:mcadm}` with penalty `\epsilon` achieves the minimum number
   of unadmitted users of the `\epsilon = 0` problem.
3. **Centralized `\ell_1`-SDR relaxation and rank-one tightness (`Proposition 1`)**:
   `isMinOn_jacobL1_iff_jacobElimL1` establishes equivalence between `\eqref{eq:mcadm_l1}` and
   `\eqref{eq:mcadm_bcd}`; `rankOneReduction_psd` constructs a trace-decreasing rank-one PSD
   replacement preserving desired-signal power; `jacobL1_optimal_rank_le_one` proves **Proposition
   1** (`\mathrm{rank}(W_q^\star) \le 1` for all `q` whenever `\epsilon > 0`); and
   `jacobL1_beamformer_recovery` extracts feasible unicast beamformers for all users with
   `t_q^\star = 0`.

## Main declarations

- `Papers.arxiv_1211_4665.sinr_ge_iff_sinrResidual_nonpos`
- `Papers.arxiv_1211_4665.isRankOneCone_iff_exists_outer`
- `Papers.arxiv_1211_4665.isAdmittedSubset_iff_exists_jacobL0Feasible`
- `Papers.arxiv_1211_4665.jacobL0_exact_penalty`
- `Papers.arxiv_1211_4665.isMinOn_jacobL1_iff_jacobElimL1`
- `Papers.arxiv_1211_4665.rankOneReduction_psd`
- `Papers.arxiv_1211_4665.jacobL1_optimal_rank_le_one` (Proposition 1)
- `Papers.arxiv_1211_4665.jacobL1_beamformer_recovery`

## Source correspondence

Read against `asilomar_revised_v2.tex` (`arXiv:1211.4665v1`):

- `asilomar_revised_v2.tex:358-365` (`\eqref{eq:equiv}`): `sinr_ge_iff_sinrResidual_nonpos`.
- `asilomar_revised_v2.tex:373, 382`: `isRankOneCone_iff_exists_outer`,
  `rankOneOuter_zero_rank_ne_one`.
- `asilomar_revised_v2.tex:383-391`: `isAdmittedSubset_iff_exists_jacobL0Feasible`,
  `jacobL0_exact_penalty`.
- `asilomar_revised_v2.tex:400-410, 434-442` (`\eqref{eq:mcadm_l1}`, `\eqref{eq:mcadm_bcd}`):
  `isMinOn_jacobL1_iff_jacobElimL1`.
- `asilomar_revised_v2.tex:415-424` (`Proposition 1`): `rankOneReduction_psd`,
  `jacobL1_optimal_rank_le_one`, `jacobL1_beamformer_recovery`.

## Formalization Notes

See `README.md#formalization-notes` and `rankOneOuter_zero_rank_ne_one` for the strict
`\mathrm{rank}(W_q) = 1` vs `\mathrm{rank}(W_q) \le 1` notation in `\eqref{eq:mcadm_l1e}`
(`asilomar_revised_v2.tex:373`).
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_1211_4665

section TraceAndPsdHelpers

variable {M N : ℕ} {ι : Type*}

/-- Trace identity `Tr((v vᴴ) W) = vᴴ W v` for a rank-one outer product `v vᴴ`. -/
lemma trace_rankOneOuter_mul (v : Fin N → ℂ) (W : Matrix (Fin N) (Fin N) ℂ) :
    (rankOneOuter v * W).trace = star v ⬝ᵥ (W *ᵥ v) := by
  simp only [rankOneOuter_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Trace of `rankOneOuter w` equals `∑ a, ‖w a‖ ^ 2`. -/
lemma trace_rankOneOuter_re (w : Fin N → ℂ) :
    ((rankOneOuter w).trace).re = ∑ a : Fin N, ‖w a‖ ^ 2 := by
  simp only [rankOneOuter_def, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.mul_re, Complex.normSq_apply]

private lemma rankOneOuter_mulVec (w v : Fin N → ℂ) :
    rankOneOuter w *ᵥ v = (star w ⬝ᵥ v) • w := by
  ext i
  simp only [rankOneOuter_def, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
    Pi.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Trace identity `Re Tr(H_{j,q} (w wᴴ)) = |h_{j,q}ᴴ w|^2 / σ_q^2`. -/
lemma trace_channelMat_mul_rankOneOuter (h : Fin M → ι → (Fin N → ℂ)) (σSq : ι → ℝ)
    (j : Fin M) (q : ι) (w : Fin N → ℂ) :
    ((channelMat h σSq j q * rankOneOuter w).trace).re =
      ‖star (h j q) ⬝ᵥ w‖ ^ 2 / σSq q := by
  rw [channelMat_def, Matrix.smul_mul, Matrix.trace_smul, trace_rankOneOuter_mul,
    rankOneOuter_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hconj : star w ⬝ᵥ h j q = star (star (h j q) ⬝ᵥ w) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hconj, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, Complex.normSq_apply, div_eq_inv_mul]
  ring

/-- For positive semidefinite `W` and `0 ≤ σ_q^2`, `Re Tr(H_{j,q} W) ≥ 0`. -/
lemma trace_channelMat_mul_nonneg {h : Fin M → ι → (Fin N → ℂ)} {σSq : ι → ℝ} {q : ι}
    (hσ : 0 ≤ σSq q) (j : Fin M) {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosSemidef) :
    0 ≤ ((channelMat h σSq j q * W).trace).re := by
  rw [channelMat_def, Matrix.smul_mul, Matrix.trace_smul, trace_rankOneOuter_mul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hquad : 0 ≤ (star (h j q) ⬝ᵥ (W *ᵥ h j q)).re :=
    (Complex.le_def.mp (hW.dotProduct_mulVec_nonneg (h j q))).1
  exact mul_nonneg (div_nonneg zero_le_one hσ) hquad

/-- Monotonicity of `Re Tr(H_{j,q} ·)` with respect to Loewner order `W' ⪯ W`. -/
lemma trace_channelMat_mul_le_of_sub_posSemidef {h : Fin M → ι → (Fin N → ℂ)} {σSq : ι → ℝ} {q : ι}
    (hσ : 0 ≤ σSq q) (j : Fin M) {W W' : Matrix (Fin N) (Fin N) ℂ}
    (hsub : (W - W').PosSemidef) :
    ((channelMat h σSq j q * W').trace).re ≤ ((channelMat h σSq j q * W).trace).re := by
  have hnonneg := trace_channelMat_mul_nonneg (h := h) hσ j hsub
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnonneg
  linarith

/-- For any positive semidefinite complex matrix `W`, `0 ≤ Re Tr(W)`. -/
lemma trace_posSemidef_re_nonneg {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosSemidef) :
    0 ≤ (W.trace).re :=
  (Complex.le_def.mp hW.trace_nonneg).1

/-- A positive semidefinite complex matrix `W` has `Re Tr(W) = 0` if and only if `W = 0`. -/
lemma trace_posSemidef_re_eq_zero_iff {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosSemidef) :
    (W.trace).re = 0 ↔ W = 0 := by
  refine ⟨fun htr ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hdiag_nonneg : ∀ i : Fin N, 0 ≤ (W i i).re := fun i ↦
    (Complex.le_def.mp (hW.diag_nonneg (i := i))).1
  have hdiag_im : ∀ i : Fin N, (W i i).im = 0 := fun i ↦
    (Complex.le_def.mp (hW.diag_nonneg (i := i))).2.symm
  have hsum : ∑ i : Fin N, (W i i).re = 0 := by
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using htr
  have hdiag_re : ∀ i : Fin N, (W i i).re = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hdiag_nonneg j).mp hsum i (Finset.mem_univ i)
  ext a b
  classical
  have hquad : star (Pi.single b (1 : ℂ)) ⬝ᵥ (W *ᵥ Pi.single b (1 : ℂ)) = 0 := by
    have hdiag0 : W b b = 0 := Complex.ext (hdiag_re b) (hdiag_im b)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hdiag0
  have hcol := hW.dotProduct_mulVec_zero_iff.mp hquad
  have ha := congrFun hcol a
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using ha

/-- Strict trace decrease `Re Tr(W') < Re Tr(W)` whenever `W - W' ⪰ 0` and `W' ≠ W`. -/
lemma trace_re_lt_of_sub_posSemidef_of_ne {W W' : Matrix (Fin N) (Fin N) ℂ}
    (hsub : (W - W').PosSemidef) (hne : W' ≠ W) :
    (W'.trace).re < (W.trace).re := by
  have hnonneg : 0 ≤ ((W - W').trace).re := trace_posSemidef_re_nonneg hsub
  have hne0 : ((W - W').trace).re ≠ 0 := by
    intro h0
    exact hne (sub_eq_zero.mp ((trace_posSemidef_re_eq_zero_iff hsub).mp h0)).symm
  rw [Matrix.trace_sub, Complex.sub_re] at hnonneg hne0
  have hpos : 0 < (W.trace).re - (W'.trace).re := lt_of_le_of_ne hnonneg (Ne.symm hne0)
  linarith

end TraceAndPsdHelpers

section RankOneConeAndEquiv

variable {M N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Equivalence `\eqref{eq:equiv}` (`asilomar_revised_v2.tex:360`)**: for `W_m = w_m w_mᴴ`,
`\mathsf{SINR}_q \ge \gamma_q \iff f_q(\{W_m\}) \le 0`. -/
theorem sinr_ge_iff_sinrResidual_nonpos (h : Fin M → ι → (Fin N → ℂ)) {σSq γ : ι → ℝ}
    {q : ι} (hσ : 0 < σSq q) (hγ : 0 < γ q) (cell : ι → Fin M) (w : ι → (Fin N → ℂ)) :
    γ q ≤ sinr h σSq cell w q ↔
      sinrResidual h σSq γ cell (fun m ↦ rankOneOuter (w m)) q ≤ 0 := by
  rw [sinr_def, sinrResidual_eq_single_sum]
  set num := ‖star (h (cell q) q) ⬝ᵥ w q‖ ^ 2
  set interf := ∑ m ∈ Finset.univ.erase q, ‖star (h (cell m) q) ⬝ᵥ w m‖ ^ 2
  have hinterf_nonneg : 0 ≤ interf := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden_pos : 0 < σSq q + interf := by linarith
  have hsum_tr : ∑ m ∈ Finset.univ.erase q,
      ((channelMat h σSq (cell m) q * rankOneOuter (w m)).trace).re = interf / σSq q := by
    simp only [interf, trace_channelMat_mul_rankOneOuter, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsum_tr, trace_channelMat_mul_rankOneOuter, le_div_iff₀ hden_pos]
  have hid : 1 + interf / σSq q - 1 / γ q * (num / σSq q) =
      (γ q * (σSq q + interf) - num) / (σSq q * γ q) := by
    field_simp [hσ.ne', hγ.ne']
  rw [hid, div_nonpos_iff]
  have hprod_pos : 0 < σSq q * γ q := mul_pos hσ hγ
  constructor
  · intro hle
    right
    exact ⟨sub_nonpos.mpr hle, hprod_pos.le⟩
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact sub_nonpos.mp h1

/-- **Rank-one PSD cone characterization (`asilomar_revised_v2.tex:382`)**: a complex matrix `W`
satisfies `W ⪰ 0` and `rank(W) ≤ 1` if and only if `W = w wᴴ` for some vector `w : Fin N → ℂ`. -/
theorem isRankOneCone_iff_exists_outer (W : Matrix (Fin N) (Fin N) ℂ) :
    IsRankOneCone W ↔ ∃ w : Fin N → ℂ, W = rankOneOuter w := by
  rw [isRankOneCone_def]
  refine ⟨fun ⟨hW, hrank⟩ ↦ ?_, ?_⟩
  · by_cases hW0 : W = 0
    · exact ⟨0, by simp [hW0]⟩
    · have htr_pos : 0 < (W.trace).re := by
        have h1 := trace_posSemidef_re_nonneg hW
        have h2 : (W.trace).re ≠ 0 := fun h0 ↦
          hW0 ((trace_posSemidef_re_eq_zero_iff hW).mp h0)
        exact lt_of_le_of_ne h1 (Ne.symm h2)
      have hex_diag : ∃ k : Fin N, 0 < (W k k).re := by
        by_contra hall
        push Not at hall
        have hle : (W.trace).re ≤ 0 := by
          simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using
            Finset.sum_nonpos fun k _ ↦ hall k
        linarith
      obtain ⟨k, hk_pos⟩ := hex_diag
      have hk_im : (W k k).im = 0 := (Complex.le_def.mp (hW.diag_nonneg (i := k))).2.symm
      have hk_ne : W k k ≠ 0 := fun h0 ↦ by simp [h0] at hk_pos
      let c : Fin N → ℂ := fun i ↦ W i k
      have hc_mem : c ∈ LinearMap.range W.mulVecLin := by
        refine ⟨Pi.single k 1, ?_⟩
        ext i
        simp [c, Matrix.mulVec, dotProduct, Pi.single_apply]
      have hc_ne : c ≠ 0 := fun hc0 ↦ hk_ne (congrFun hc0 k)
      have hspan_eq : Submodule.span ℂ ({c} : Set (Fin N → ℂ)) = LinearMap.range W.mulVecLin := by
        refine Submodule.eq_of_le_of_finrank_le ?_ ?_
        · exact (Submodule.span_singleton_le_iff_mem c _).mpr hc_mem
        · rw [finrank_span_singleton hc_ne]
          simpa [Matrix.rank] using hrank
      have hcol_decomp : ∀ j : Fin N, ∃ α : ℂ, ∀ i : Fin N, W i j = α * c i := by
        intro j
        have hj_mem : (fun i ↦ W i j) ∈ LinearMap.range W.mulVecLin := by
          refine ⟨Pi.single j 1, ?_⟩
          ext i
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [← hspan_eq, Submodule.mem_span_singleton] at hj_mem
        obtain ⟨α, hα⟩ := hj_mem
        exact ⟨α, fun i ↦ by simpa [smul_eq_mul] using (congrFun hα i).symm⟩
      let r : ℝ := Real.sqrt (W k k).re
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hk_pos
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hr_sq : (r : ℂ) ^ 2 = W k k := by
        apply Complex.ext
        · simp [r, sq, Real.mul_self_sqrt hk_pos.le]
        · simp [r, sq, hk_im]
      refine ⟨fun i ↦ c i / (r : ℂ), ?_⟩
      ext i j
      obtain ⟨α, hα⟩ := hcol_decomp j
      have hαk : W k j = α * W k k := hα k
      have hWkj : W k j = star (c j) := by
        have hherm := congrArg star (congrFun (congrFun hW.isHermitian j) k)
        simpa [c, Matrix.conjTranspose_apply] using hherm
      have hα_eq : α = star (c j) / W k k := by
        rw [eq_div_iff hk_ne]
        calc
          α * W k k = W k j := hαk.symm
          _ = star (c j) := hWkj
      simp only [rankOneOuter_def, Matrix.vecMulVec_apply, Pi.star_apply]
      rw [hα i, hα_eq, ← hr_sq]
      have hstar_div : star (c j / (r : ℂ)) = star (c j) / (r : ℂ) := by
        simp [Complex.conj_ofReal]
      rw [hstar_div]
      field_simp [hr_ne]
  · rintro ⟨w, rfl⟩
    exact ⟨rankOneOuter_posSemidef w, Matrix.rank_vecMulVec_le w (star w)⟩

/-- Counterexample witness showing that `0 = 0 0ᴴ` has rank `0 ≠ 1` (relevant to the rank
constraint notation in `\eqref{eq:mcadm_l1e}`). -/
theorem rankOneOuter_zero_rank_ne_one :
    (rankOneOuter (0 : Fin 2 → ℂ)).PosSemidef ∧
      (rankOneOuter (0 : Fin 2 → ℂ)).rank = 0 := by
  rw [rankOneOuter_zero]
  exact ⟨Matrix.PosSemidef.zero, Matrix.rank_zero⟩

end RankOneConeAndEquiv

section CombinatorialAndExactPenalty

variable {M N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Combinatorial JACoB vs `\ell_0` formulation (`asilomar_revised_v2.tex:383-387`)**:
a user subset `S` is admissible with power budgets `pMax` if and only if there exists a feasible
solution `(t, W)` of `\eqref{eq:mcadm}` whose zero residual set `{q | t q = 0}` contains `S`
(in particular `l0Count t ≤ Fintype.card ι - S.card`). -/
theorem isAdmittedSubset_iff_exists_jacobL0Feasible (h : Fin M → ι → (Fin N → ℂ))
    {σSq γ : ι → ℝ} (hσ : ∀ q, 0 < σSq q) (hγ : ∀ q, 0 < γ q)
    {pMax : Fin M → ℝ} (cell : ι → Fin M) (S : Finset ι) :
    IsAdmittedSubset h σSq γ pMax cell S ↔
      ∃ t W, IsJacobL0Feasible h σSq γ pMax cell t W ∧ ∀ q ∈ S, t q = 0 := by
  constructor
  · rintro ⟨w, hw0, hsinr, hpwr⟩
    let W : ι → Matrix (Fin N) (Fin N) ℂ := fun q ↦ rankOneOuter (w q)
    let t : ι → ℝ := fun q ↦ max 0 (sinrResidual h σSq γ cell W q)
    refine ⟨t, W, ⟨⟨fun q ↦ rankOneOuter_posSemidef (w q), fun i ↦ ?_⟩, fun _ ↦ rfl,
      fun q ↦ Matrix.rank_vecMulVec_le (w q) (star (w q))⟩, fun q hqS ↦ ?_⟩
    · simpa [bsTracePower_def, bsBeamformerPower_def, W, trace_rankOneOuter_re] using hpwr i
    · have hres := (sinr_ge_iff_sinrResidual_nonpos h (hσ q) (hγ q) cell w).mp (hsinr q hqS)
      exact max_eq_left hres
  · rintro ⟨t, W, ⟨⟨hpsd, hpwr⟩, ht_eq, hrank⟩, htS⟩
    have hex_w : ∀ q : ι, ∃ wq : Fin N → ℂ, W q = rankOneOuter wq := fun q ↦
      (isRankOneCone_iff_exists_outer (W q)).mp ⟨hpsd q, hrank q⟩
    choose w hw_eq using hex_w
    let wS : ι → (Fin N → ℂ) := fun q ↦ if q ∈ S then w q else 0
    refine ⟨wS, fun q hqS ↦ by simp [wS, hqS], fun q hqS ↦ ?_, fun i ↦ ?_⟩
    · have ht0 : max 0 (sinrResidual h σSq γ cell W q) = 0 := (ht_eq q).symm.trans (htS q hqS)
      have hres_W : sinrResidual h σSq γ cell W q ≤ 0 := max_eq_left_iff.mp ht0
      have hW_fun : W = fun m ↦ rankOneOuter (w m) := funext hw_eq
      rw [hW_fun] at hres_W
      have hsinr_w := (sinr_ge_iff_sinrResidual_nonpos h (hσ q) (hγ q) cell w).mpr hres_W
      refine hsinr_w.trans ?_
      rw [sinr_def, sinr_def]
      have hnum : ‖star (h (cell q) q) ⬝ᵥ wS q‖ ^ 2 = ‖star (h (cell q) q) ⬝ᵥ w q‖ ^ 2 := by
        simp [wS, hqS]
      rw [hnum]
      refine div_le_div_of_nonneg_left (sq_nonneg _) ?_ ?_
      · have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.univ.erase q, ‖star (h (cell m) q) ⬝ᵥ wS m‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith [hσ q]
      · refine add_le_add (le_refl (σSq q)) (Finset.sum_le_sum fun m _ ↦ ?_)
        by_cases hmS : m ∈ S
        · simp [wS, hmS]
        · simp [wS, hmS]
    · have hpwr_i := hpwr i
      rw [bsTracePower_def] at hpwr_i
      rw [bsBeamformerPower_def]
      refine (Finset.sum_le_sum fun q _ ↦ ?_).trans hpwr_i
      by_cases hqS : q ∈ S
      · simp [wS, hqS, hw_eq q, trace_rankOneOuter_re]
      · have htr_nonneg : 0 ≤ ((W q).trace).re := trace_posSemidef_re_nonneg (hpsd q)
        simp [wS, hqS, htr_nonneg]

/-- **Exact `\ell_0` penalty equivalence (`asilomar_revised_v2.tex:390`)**: when
`0 < \epsilon` and `\epsilon \sum_{i=1}^M P_{\max,i} < 1`, any global minimizer of
`\eqref{eq:mcadm}` with parameter `\epsilon` achieves the exact minimum number of unadmitted
users `\|t\|_0` of the `\epsilon = 0` problem. -/
theorem jacobL0_exact_penalty (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    {pMax : Fin M → ℝ} (cell : ι → Fin M) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε * (∑ i : Fin M, pMax i) < 1)
    {tStar : ι → ℝ} {WStar : ι → Matrix (Fin N) (Fin N) ℂ}
    (hfeasStar : IsJacobL0Feasible h σSq γ pMax cell tStar WStar)
    (hopt : ∀ t W, IsJacobL0Feasible h σSq γ pMax cell t W →
      jacobL0Obj ε tStar WStar ≤ jacobL0Obj ε t W) :
    ∀ t W, IsJacobL0Feasible h σSq γ pMax cell t W → l0Count tStar ≤ l0Count t := by
  intro t W hfeas
  have hobj := hopt t W hfeas
  rw [jacobL0Obj_def, jacobL0Obj_def] at hobj
  have htr_star_nonneg : 0 ≤ ∑ q : ι, ((WStar q).trace).re :=
    Finset.sum_nonneg fun q _ ↦ trace_posSemidef_re_nonneg (hfeasStar.1.1 q)
  have htr_W_le : ∑ q : ι, ((W q).trace).re ≤ ∑ i : Fin M, pMax i := by
    rw [← sum_cellUsers cell (fun q ↦ ((W q).trace).re)]
    exact Finset.sum_le_sum fun i _ ↦ hfeas.1.2 i
  have hpen1 : 0 ≤ ε * ∑ q : ι, ((WStar q).trace).re := mul_nonneg hε_pos.le htr_star_nonneg
  have hpen2 : ε * ∑ q : ι, ((W q).trace).re < 1 :=
    (mul_le_mul_of_nonneg_left htr_W_le hε_pos.le).trans_lt hε_lt
  have hnat_lt : ((l0Count tStar : ℕ) : ℝ) < ((l0Count t + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hnat_lt)

end CombinatorialAndExactPenalty

section CentralizedL1AndProposition1

variable {M N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Equivalence between `\eqref{eq:mcadm_l1}` and `\eqref{eq:mcadm_bcd}`
(`asilomar_revised_v2.tex:409-410, 434-442`)**: `(t^\star, W^\star)` is optimal for
`\eqref{eq:mcadm_l1}` if and only if `W^\star` is SDR-feasible,
`t_q^\star = \max\{0, f_q(W^\star)\}`, and `W^\star` minimizes `jacobElimL1Obj` over
`IsSdrFeasible`. -/
theorem isMinOn_jacobL1_iff_jacobElimL1 (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (pMax : Fin M → ℝ) (cell : ι → Fin M) (ε : ℝ)
    (tStar : ι → ℝ) (WStar : ι → Matrix (Fin N) (Fin N) ℂ) :
    (IsJacobL1Feasible h σSq γ pMax cell tStar WStar ∧
      ∀ t W, IsJacobL1Feasible h σSq γ pMax cell t W →
        jacobL1Obj ε tStar WStar ≤ jacobL1Obj ε t W) ↔
      (IsSdrFeasible pMax cell WStar ∧
        (∀ q, tStar q = max 0 (sinrResidual h σSq γ cell WStar q)) ∧
        ∀ W, IsSdrFeasible pMax cell W →
          jacobElimL1Obj h σSq γ cell ε WStar ≤ jacobElimL1Obj h σSq γ cell ε W) := by
  have heq_obj : ∀ W : ι → Matrix (Fin N) (Fin N) ℂ,
      jacobL1Obj ε (fun q ↦ max 0 (sinrResidual h σSq γ cell W q)) W =
        jacobElimL1Obj h σSq γ cell ε W := by
    intro W
    rw [jacobL1Obj_def, l1Norm_def, jacobElimL1Obj_def, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact abs_of_nonneg (le_max_left 0 _)
    · rw [Finset.mul_sum]
  constructor
  · rintro ⟨⟨hsdrStar, ht0, htf⟩, hopt⟩
    have ht_eq : ∀ q, tStar q = max 0 (sinrResidual h σSq γ cell WStar q) := by
      intro q
      have hge : max 0 (sinrResidual h σSq γ cell WStar q) ≤ tStar q := max_le (ht0 q) (htf q)
      refine le_antisymm ?_ hge
      by_contra hlt
      push Not at hlt
      let tAlt : ι → ℝ := Function.update tStar q (max 0 (sinrResidual h σSq γ cell WStar q))
      have hfeasAlt : IsJacobL1Feasible h σSq γ pMax cell tAlt WStar := by
        refine ⟨hsdrStar, fun r ↦ ?_, fun r ↦ ?_⟩
        · by_cases hrq : r = q
          · subst hrq; simp [tAlt]
          · simp [tAlt, Function.update_of_ne hrq, ht0 r]
        · by_cases hrq : r = q
          · subst hrq; simp [tAlt]
          · simp [tAlt, Function.update_of_ne hrq, htf r]
      have hle := hopt tAlt WStar hfeasAlt
      rw [jacobL1Obj_def, jacobL1Obj_def, l1Norm_def, l1Norm_def] at hle
      have hsum_lt : (∑ r : ι, |tAlt r|) < (∑ r : ι, |tStar r|) := by
        refine Finset.sum_lt_sum (f := fun r ↦ |tAlt r|) (g := fun r ↦ |tStar r|)
          (fun r _ ↦ ?_) ⟨q, Finset.mem_univ q, ?_⟩
        · by_cases hrq : r = q
          · subst hrq
            simp only [tAlt, Function.update_self]
            rw [abs_of_nonneg (le_max_left 0 _), abs_of_nonneg (ht0 r)]
            exact hlt.le
          · simp [tAlt, Function.update_of_ne hrq]
        · simp only [tAlt, Function.update_self]
          rw [abs_of_nonneg (le_max_left 0 _), abs_of_nonneg (ht0 q)]
          exact hlt
      linarith
    refine ⟨hsdrStar, ht_eq, fun W hsdrW ↦ ?_⟩
    have hfeasW : IsJacobL1Feasible h σSq γ pMax cell
        (fun q ↦ max 0 (sinrResidual h σSq γ cell W q)) W :=
      ⟨hsdrW, fun _ ↦ le_max_left 0 _, fun _ ↦ le_max_right 0 _⟩
    have hle := hopt _ W hfeasW
    have htStar_fun : tStar = fun q ↦ max 0 (sinrResidual h σSq γ cell WStar q) := funext ht_eq
    rw [htStar_fun, heq_obj WStar, heq_obj W] at hle
    exact hle
  · rintro ⟨hsdrStar, ht_eq, hopt⟩
    have htStar_fun : tStar = fun q ↦ max 0 (sinrResidual h σSq γ cell WStar q) := funext ht_eq
    refine ⟨⟨hsdrStar, fun q ↦ by rw [ht_eq q]; exact le_max_left 0 _,
      fun q ↦ by rw [ht_eq q]; exact le_max_right 0 _⟩, fun t W ⟨hsdrW, ht0, htf⟩ ↦ ?_⟩
    rw [htStar_fun, heq_obj WStar]
    have hle_t : jacobElimL1Obj h σSq γ cell ε W ≤ jacobL1Obj ε t W := by
      rw [jacobElimL1Obj_def, jacobL1Obj_def, l1Norm_def, Finset.sum_add_distrib]
      refine add_le_add (Finset.sum_le_sum fun q _ ↦ ?_) (by rw [Finset.mul_sum])
      rw [abs_of_nonneg (ht0 q)]
      exact max_le (ht0 q) (htf q)
    exact (hopt W hsdrW).trans hle_t

private lemma rank_smul_le_rank (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (c • A).rank ≤ A.rank := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨c • x, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- **Constructive PSD rank-one reduction lemma**: given any positive semidefinite complex matrix
`W` and any vector `v : Fin N → ℂ`, there exists a positive semidefinite matrix `W'` of rank at
most one such that `W - W' ⪰ 0`, `Re Tr((v vᴴ) W') = Re Tr((v vᴴ) W)`, and `Re Tr(W') < Re Tr(W)`
whenever `W' ≠ W`. -/
theorem rankOneReduction_psd {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosSemidef) (v : Fin N → ℂ) :
    ∃ W' : Matrix (Fin N) (Fin N) ℂ,
      W'.PosSemidef ∧
      W'.rank ≤ 1 ∧
      (W - W').PosSemidef ∧
      ((rankOneOuter v * W').trace).re = ((rankOneOuter v * W).trace).re ∧
      (W' ≠ W → (W'.trace).re < (W.trace).re) := by
  let α : ℝ := (star v ⬝ᵥ (W *ᵥ v)).re
  have hα_nonneg : 0 ≤ α := (Complex.le_def.mp (hW.dotProduct_mulVec_nonneg v)).1
  have hα_im : (star v ⬝ᵥ (W *ᵥ v)).im = 0 :=
    (Complex.le_def.mp (hW.dotProduct_mulVec_nonneg v)).2.symm
  have hα_complex : star v ⬝ᵥ (W *ᵥ v) = (α : ℂ) := Complex.ext rfl hα_im
  have hα_star : star (α : ℂ) = (α : ℂ) := by
    simp [Complex.conj_ofReal]
  by_cases hα0 : α = 0
  · refine ⟨0, (Matrix.PosSemidef.zero : (0 : Matrix (Fin N) (Fin N) ℂ).PosSemidef),
      by simp, by simpa using hW, ?_,
      fun hne ↦ trace_re_lt_of_sub_posSemidef_of_ne (by simpa using hW) hne⟩
    rw [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, trace_rankOneOuter_mul]
    exact hα0.symm
  · have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hα0)
    let W' : Matrix (Fin N) (Fin N) ℂ := ((1 / α : ℝ) : ℂ) • rankOneOuter (W *ᵥ v)
    have hW'_psd : W'.PosSemidef := by
      have hnonneg : (0 : ℂ) ≤ ((1 / α : ℝ) : ℂ) := by
        exact_mod_cast div_nonneg zero_le_one hα_pos.le
      exact (rankOneOuter_posSemidef (W *ᵥ v)).smul hnonneg
    have hW'_rank : W'.rank ≤ 1 :=
      (rank_smul_le_rank _ _).trans (Matrix.rank_vecMulVec_le _ _)
    have hsub_psd : (W - W').PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hW.isHermitian.sub hW'_psd.isHermitian)
        fun z ↦ ?_
      let β : ℂ := star v ⬝ᵥ (W *ᵥ z)
      have hzWv : star z ⬝ᵥ (W *ᵥ v) = star β := by
        rw [← hW.isHermitian.star_dotProduct_mulVec_comm v z]
      have hβ_eq : star (W *ᵥ v) ⬝ᵥ z = β := by
        have hconj : star (W *ᵥ v) ⬝ᵥ z = star (star z ⬝ᵥ (W *ᵥ v)) := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        rw [hconj, hzWv, star_star]
      let u : Fin N → ℂ := (α : ℂ) • z - β • v
      have hu_nonneg : 0 ≤ star u ⬝ᵥ (W *ᵥ u) := hW.dotProduct_mulVec_nonneg u
      have hu_expand : star u ⬝ᵥ (W *ᵥ u) =
          (α : ℂ) ^ 2 * (star z ⬝ᵥ (W *ᵥ z)) - (α : ℂ) * (β * star β) := by
        have hvz : star v ⬝ᵥ (W *ᵥ z) = β := rfl
        simp only [u, star_sub, star_smul, hα_star, Matrix.mulVec_sub,
          Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hα_complex, hzWv, hvz]
        ring
      have hW'_quad : star z ⬝ᵥ (W' *ᵥ z) = ((1 / α : ℝ) : ℂ) * (β * star β) := by
        simp only [W', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          rankOneOuter_mulVec, hβ_eq, hzWv]
      rw [Matrix.sub_mulVec, dotProduct_sub, hW'_quad]
      rw [hu_expand] at hu_nonneg
      have hu_re : 0 ≤ ((α : ℂ) ^ 2 * (star z ⬝ᵥ (W *ᵥ z)) - (α : ℂ) * (β * star β)).re :=
        (Complex.le_def.mp hu_nonneg).1
      have hzz_im : (star z ⬝ᵥ (W *ᵥ z)).im = 0 :=
        (Complex.le_def.mp (hW.dotProduct_mulVec_nonneg z)).2.symm
      have hβ_norm : (β * star β).re = Complex.normSq β ∧ (β * star β).im = 0 := by
        simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply, mul_comm]
      rw [Complex.le_def]
      refine ⟨?_, ?_⟩
      · simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, hβ_norm.1, hβ_norm.2, zero_mul, sub_zero]
        simp only [sq, mul_assoc, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, hzz_im, hβ_norm.1, hβ_norm.2, zero_mul, sub_zero] at hu_re
        have hu_re' : 0 ≤ α * (α * (star z ⬝ᵥ (W *ᵥ z)).re - Complex.normSq β) := by
          linarith
        have hdiv : 0 ≤ (α * (α * (star z ⬝ᵥ (W *ᵥ z)).re - Complex.normSq β)) / (α * α) :=
          div_nonneg hu_re' (mul_nonneg hα_pos.le hα_pos.le)
        have hcalc : (α * (α * (star z ⬝ᵥ (W *ᵥ z)).re - Complex.normSq β)) / (α * α) =
            (star z ⬝ᵥ (W *ᵥ z)).re - 1 / α * Complex.normSq β := by
          field_simp [hα_pos.ne']
        linarith
      · simp only [Complex.zero_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, hzz_im, hβ_norm.2, zero_mul, add_zero]
        ring
    have htr_preserve :
        ((rankOneOuter v * W').trace).re = ((rankOneOuter v * W).trace).re := by
      rw [trace_rankOneOuter_mul, trace_rankOneOuter_mul, hα_complex, Complex.ofReal_re]
      have hvWv : star (W *ᵥ v) ⬝ᵥ v = (α : ℂ) := by
        have hconj : star (W *ᵥ v) ⬝ᵥ v = star (star v ⬝ᵥ (W *ᵥ v)) := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        rw [hconj, hα_complex, hα_star]
      simp only [W', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        rankOneOuter_mulVec, hvWv, hα_complex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hα_pos.ne']
    exact ⟨W', hW'_psd, hW'_rank, hsub_psd, htr_preserve,
      fun hne ↦ trace_re_lt_of_sub_posSemidef_of_ne hsub_psd hne⟩

/-- **Proposition 1 (`asilomar_revised_v2.tex:415-418`)**: for `\epsilon > 0`, every optimal
solution `\{W_q^\star\}_{q=1}^{KM}` of the centralized `\ell_1`-SDR problem `\eqref{eq:mcadm_l1}`
must satisfy `\mathrm{rank}(W_q^\star) \le 1` for all `q`. -/
theorem jacobL1_optimal_rank_le_one (h : Fin M → ι → (Fin N → ℂ))
    {σSq γ : ι → ℝ} (hσ : ∀ q, 0 < σSq q)
    {pMax : Fin M → ℝ} (cell : ι → Fin M) {ε : ℝ} (hε : 0 < ε)
    {tStar : ι → ℝ} {WStar : ι → Matrix (Fin N) (Fin N) ℂ}
    (hfeasStar : IsJacobL1Feasible h σSq γ pMax cell tStar WStar)
    (hopt : ∀ t W, IsJacobL1Feasible h σSq γ pMax cell t W →
      jacobL1Obj ε tStar WStar ≤ jacobL1Obj ε t W) :
    ∀ q : ι, (WStar q).rank ≤ 1 := by
  have helim := (isMinOn_jacobL1_iff_jacobElimL1 h σSq γ pMax cell ε tStar WStar).mp
    ⟨hfeasStar, hopt⟩
  rcases helim with ⟨hsdrStar, _, hoptElim⟩
  intro q₀
  obtain ⟨W', hW'_psd, hW'_rank, hsub_psd, htr_eq, htr_lt⟩ :=
    rankOneReduction_psd (hsdrStar.1 q₀) (h (cell q₀) q₀)
  let WAlt : ι → Matrix (Fin N) (Fin N) ℂ := Function.update WStar q₀ W'
  have hsdrAlt : IsSdrFeasible pMax cell WAlt := by
    refine ⟨fun q ↦ ?_, fun i ↦ ?_⟩
    · by_cases hqq : q = q₀
      · subst hqq; simpa [WAlt] using hW'_psd
      · simp [WAlt, Function.update_of_ne hqq, hsdrStar.1 q]
    · have htr_le : (W'.trace).re ≤ ((WStar q₀).trace).re := by
        by_cases hne : W' = WStar q₀
        · rw [hne]
        · exact (htr_lt hne).le
      refine (Finset.sum_le_sum fun q _ ↦ ?_).trans (hsdrStar.2 i)
      by_cases hqq : q = q₀
      · subst hqq; simpa [WAlt] using htr_le
      · simp [WAlt, Function.update_of_ne hqq]
  have hres_q₀ : sinrResidual h σSq γ cell WAlt q₀ = sinrResidual h σSq γ cell WStar q₀ := by
    rw [sinrResidual_eq_single_sum, sinrResidual_eq_single_sum]
    have hsum_eq : ∑ m ∈ Finset.univ.erase q₀,
          ((channelMat h σSq (cell m) q₀ * WAlt m).trace).re =
        ∑ m ∈ Finset.univ.erase q₀,
          ((channelMat h σSq (cell m) q₀ * WStar m).trace).re := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : m ≠ q₀ := (Finset.mem_erase.mp hm).1
      simp [WAlt, Function.update_of_ne hne]
    rw [hsum_eq]
    congr 2
    simp only [WAlt, Function.update_self, channelMat_def, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [htr_eq]
  have hres_other : ∀ r : ι, r ≠ q₀ →
      sinrResidual h σSq γ cell WAlt r ≤ sinrResidual h σSq γ cell WStar r := by
    intro r hrq₀
    rw [sinrResidual_eq_single_sum, sinrResidual_eq_single_sum]
    have hself_eq : ((channelMat h σSq (cell r) r * WAlt r).trace).re =
        ((channelMat h σSq (cell r) r * WStar r).trace).re := by
      simp [WAlt, Function.update_of_ne hrq₀]
    rw [hself_eq]
    refine sub_le_sub (add_le_add (le_refl (1 : ℝ)) (Finset.sum_le_sum fun m _ ↦ ?_))
      (le_refl _)
    by_cases hmq : m = q₀
    · subst hmq
      simpa [WAlt] using trace_channelMat_mul_le_of_sub_posSemidef (h := h) (hσ r).le
        (cell m) hsub_psd
    · simp [WAlt, Function.update_of_ne hmq]
  have hmax_le : ∑ q : ι, max 0 (sinrResidual h σSq γ cell WAlt q) ≤
      ∑ q : ι, max 0 (sinrResidual h σSq γ cell WStar q) := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    by_cases hqq : q = q₀
    · subst hqq; rw [hres_q₀]
    · exact max_le_max_left 0 (hres_other q hqq)
  by_cases hne : W' = WStar q₀
  · rw [← hne]
    exact hW'_rank
  · exfalso
    have htr_strict :
        (∑ q : ι, ε * ((WAlt q).trace).re) < (∑ q : ι, ε * ((WStar q).trace).re) := by
      refine Finset.sum_lt_sum (f := fun q ↦ ε * ((WAlt q).trace).re)
        (g := fun q ↦ ε * ((WStar q).trace).re) (fun q _ ↦ ?_) ⟨q₀, Finset.mem_univ q₀, ?_⟩
      · by_cases hqq : q = q₀
        · subst hqq
          simpa [WAlt] using mul_le_mul_of_nonneg_left (htr_lt hne).le hε.le
        · simp [WAlt, Function.update_of_ne hqq]
      · simpa [WAlt] using mul_lt_mul_of_pos_left (htr_lt hne) hε
    have hobj_lt : jacobElimL1Obj h σSq γ cell ε WAlt < jacobElimL1Obj h σSq γ cell ε WStar := by
      rw [jacobElimL1Obj_def, jacobElimL1Obj_def, Finset.sum_add_distrib, Finset.sum_add_distrib]
      linarith
    linarith [hoptElim WAlt hsdrAlt]

/-- **Beamformer extraction from rank-one SDR solution (`asilomar_revised_v2.tex:423`)**:
any SDR-feasible solution `\{W_q^\star\}` with `\mathrm{rank}(W_q^\star) \le 1` decomposes as
`W_q^\star = w_q^\star (w_q^\star)^H`, where `\{w_q^\star\}` satisfies all per-BS power budgets
and meets the requested SINR threshold `\gamma_q` for every user `q` with `t_q^\star = 0`. -/
theorem jacobL1_beamformer_recovery (h : Fin M → ι → (Fin N → ℂ))
    {σSq γ : ι → ℝ} (hσ : ∀ q, 0 < σSq q) (hγ : ∀ q, 0 < γ q)
    {pMax : Fin M → ℝ} (cell : ι → Fin M)
    {tStar : ι → ℝ} {WStar : ι → Matrix (Fin N) (Fin N) ℂ}
    (hfeas : IsJacobL1Feasible h σSq γ pMax cell tStar WStar)
    (hrank : ∀ q : ι, (WStar q).rank ≤ 1) :
    ∃ wStar : ι → (Fin N → ℂ),
      (∀ q, WStar q = rankOneOuter (wStar q)) ∧
      (∀ i, bsBeamformerPower cell wStar i ≤ pMax i) ∧
      (∀ q, tStar q = 0 → γ q ≤ sinr h σSq cell wStar q) := by
  have hex : ∀ q : ι, ∃ wq : Fin N → ℂ, WStar q = rankOneOuter wq := fun q ↦
    (isRankOneCone_iff_exists_outer (WStar q)).mp ⟨hfeas.1.1 q, hrank q⟩
  choose wStar hwStar using hex
  refine ⟨wStar, hwStar, fun i ↦ ?_, fun q htq ↦ ?_⟩
  · have hpwr := hfeas.1.2 i
    rw [bsTracePower_def] at hpwr
    rw [bsBeamformerPower_def]
    simpa [hwStar, trace_rankOneOuter_re] using hpwr
  · have hres : sinrResidual h σSq γ cell (fun m ↦ rankOneOuter (wStar m)) q ≤ 0 := by
      have h1 := hfeas.2.2 q
      rw [htq] at h1
      have hW_fun : WStar = fun m ↦ rankOneOuter (wStar m) := funext hwStar
      rwa [← hW_fun]
    exact (sinr_ge_iff_sinrResidual_nonpos h (hσ q) (hγ q) cell wStar).mpr hres

end CentralizedL1AndProposition1

end Papers.arxiv_1211_4665
