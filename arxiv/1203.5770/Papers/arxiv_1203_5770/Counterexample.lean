module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elias Camouzis, "On the Boundedness of Solutions of a Rational System with a Variable
Coefficient", arXiv:1203.5770v1, https://arxiv.org/abs/1203.5770. Original paper copyright (c)
2012 the author, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1203_5770.System

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Explicit Counterexample to Boundedness and Conjugate Subsequence Limits

Formalization of an explicit variable-coefficient solution `(cexGamma, cexX, cexY)` of the
rational difference system `IsSolution` whose coefficients stay strictly inside `[1 / 16, 1 / 2]`
for all `n`, yet both components `cexX` and `cexY` are unbounded above and `liminf cexY = 0`.
From the cycle-index subsequence `cexCycleIdx`, we further extract a strictly increasing
subsequence `k` along which `cexX (k i) → 0`, `dualW cexGamma cexX cexY (k i) → M ∈ [1 / 2, 1]`,
`cexX (k i + r + 1) → 0` for every `r : ℕ`, and `liminf (fun i ↦ cexX (k i + 1)) atTop = 0`.

## Main declarations

* `Papers.arxiv_1203_5770.Dynamics.cexState`, `Papers.arxiv_1203_5770.Dynamics.cexX`,
  `Papers.arxiv_1203_5770.Dynamics.cexY`, `Papers.arxiv_1203_5770.Dynamics.cexGamma`: recursive
  state, component sequences, and bounded variable coefficient sequence taking values in
  `{1 / 16, 1 / 2}`.
* `Papers.arxiv_1203_5770.Dynamics.cex_isSolution`,
  `Papers.arxiv_1203_5770.Dynamics.cexGamma_bounds`: verification that `(cexGamma, cexX, cexY)`
  solves the rational difference system with `1 / 16 ≤ cexGamma n ≤ 1 / 2`.
* `Papers.arxiv_1203_5770.Dynamics.cex_cycle_step`: quantitative one-cycle amplification lemma
  sending a low-`x` cycle entry `(m, k)` to a later cycle entry `(m + 1, k')` after passing
  through large values of `cexX` and `cexY` and a small trough of `cexY`.
* `Papers.arxiv_1203_5770.Dynamics.cexCycleIdx`,
  `Papers.arxiv_1203_5770.Dynamics.cexCycleIdx_zero`,
  `Papers.arxiv_1203_5770.Dynamics.cexCycleIdx_strictMono`,
  `Papers.arxiv_1203_5770.Dynamics.one_le_cexCycleIdx`: strictly increasing sequence of cycle
  entry indices starting at `1`.
* `Papers.arxiv_1203_5770.Dynamics.not_bddAbove_cexX`,
  `Papers.arxiv_1203_5770.Dynamics.not_bddAbove_cexY`,
  `Papers.arxiv_1203_5770.Dynamics.liminf_cexY_eq_zero`,
  `Papers.arxiv_1203_5770.Dynamics.erratum_thm2_1_disproof`: unboundedness of `cexX` and `cexY`,
  zero limit inferior of `cexY`, and explicit refutation of Theorem 2.1.
* `Papers.arxiv_1203_5770.Dynamics.cex_subseq_exists`: existence of a strictly increasing
  subsequence `k` (`1 ≤ k i`) and `M ∈ [1 / 2, 1]` satisfying the hypotheses on `x_{k_i}` and
  `w_{k_i}` while `x_{k_i + r + 1} → 0` for all `r` and `liminf x_{k_i + 1} = 0`.

## Source correspondence

* `main.tex` (`arXiv:1203.5770v1`):
  - Section 2, Theorem 2.1 (lines 279--289): refuted by
    `Papers.arxiv_1203_5770.Dynamics.erratum_thm2_1_disproof` via
    `Papers.arxiv_1203_5770.Dynamics.cex_isSolution`,
    `Papers.arxiv_1203_5770.Dynamics.cexGamma_bounds`,
    `Papers.arxiv_1203_5770.Dynamics.not_bddAbove_cexX`, and
    `Papers.arxiv_1203_5770.Dynamics.not_bddAbove_cexY`.
  - Section 2, Lemma 2.6 (lines 445--624): counterexample subsequence supplied by
    `Papers.arxiv_1203_5770.Dynamics.cex_subseq_exists` (with `BddAbove (Set.range (cexX ∘ k))`,
    `dualW cexGamma cexX cexY (k i) → M ∈ [1 / 2, 1]`, `cexX (k i + r + 1) → 0` for all `r`,
    and `liminf (fun i ↦ cexX (k i + 1)) atTop = 0`).
  - See `Papers/arxiv_1203_5770/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
    for full details.
-/

public section

namespace Papers.arxiv_1203_5770.Dynamics

open _root_.Filter
open scoped Topology

/-! ### Counterexample State, System Verification, and Coefficient Bounds -/

section Definitions

/-- Recursive state pair `(x_n, y_n)` of the explicit counterexample started from
`(2 ^ (-50 : ℤ), 1)` with `γ_n = 1 / 2` when `1 ≤ y_n` and `γ_n = 1 / 16` when `y_n < 1`. -/
@[expose] noncomputable def cexState : ℕ → ℝ × ℝ
  | 0 => ((2 : ℝ) ^ (-50 : ℤ), 1)
  | n + 1 =>
    let p := cexState n
    let g : ℝ := if 1 ≤ p.2 then 1 / 2 else 1 / 16
    (p.1 / p.2, p.1 + g * p.2)

/-- First component `x_n` of `cexState`. -/
@[expose] noncomputable def cexX (n : ℕ) : ℝ :=
  (cexState n).1

/-- Second component `y_n` of `cexState`. -/
@[expose] noncomputable def cexY (n : ℕ) : ℝ :=
  (cexState n).2

/-- Variable coefficient `γ_n` of the explicit counterexample: `1 / 2` when `1 ≤ cexY n`, and
`1 / 16` when `cexY n < 1`. -/
@[expose] noncomputable def cexGamma (n : ℕ) : ℝ :=
  if 1 ≤ cexY n then 1 / 2 else 1 / 16

/-- Definitional unfolding of `Dynamics.cexX`. -/
lemma cexX_def (n : ℕ) : cexX n = (cexState n).1 :=
  rfl

/-- Definitional unfolding of `Dynamics.cexY`. -/
lemma cexY_def (n : ℕ) : cexY n = (cexState n).2 :=
  rfl

/-- Definitional unfolding of `Dynamics.cexGamma`. -/
lemma cexGamma_def (n : ℕ) : cexGamma n = if 1 ≤ cexY n then 1 / 2 else 1 / 16 :=
  rfl

/-- Initial state of `Dynamics.cexState` at `n = 0`. -/
@[simp, grind =]
lemma cexState_zero : cexState 0 = ((2 : ℝ) ^ (-50 : ℤ), 1) :=
  rfl

/-- Initial value `cexX 0 = 2 ^ (-50 : ℤ)`. -/
@[simp, grind =]
lemma cexX_zero : cexX 0 = (2 : ℝ) ^ (-50 : ℤ) :=
  rfl

/-- Initial value `cexY 0 = 1`. -/
@[simp, grind =]
lemma cexY_zero : cexY 0 = 1 :=
  rfl

/-- Step recurrence `cexX (n + 1) = cexX n / cexY n`. -/
@[simp, grind =]
lemma cexX_succ (n : ℕ) : cexX (n + 1) = cexX n / cexY n :=
  rfl

/-- Step recurrence `cexY (n + 1) = cexX n + cexGamma n * cexY n`. -/
@[simp, grind =]
lemma cexY_succ (n : ℕ) : cexY (n + 1) = cexX n + cexGamma n * cexY n :=
  rfl

/-- Evaluation of `Dynamics.cexGamma` when `1 ≤ cexY n`. -/
lemma cexGamma_eq_half_of_one_le {n : ℕ} (h : 1 ≤ cexY n) : cexGamma n = 1 / 2 := by
  simp [cexGamma_def, h]

/-- Evaluation of `Dynamics.cexGamma` when `cexY n < 1`. -/
lemma cexGamma_eq_sixteenth_of_lt_one {n : ℕ} (h : cexY n < 1) : cexGamma n = 1 / 16 := by
  simp [cexGamma_def, not_le.mpr h]

/-- Uniform bounds `1 / 16 ≤ cexGamma n ≤ 1 / 2` for all `n`. -/
theorem cexGamma_bounds : ∀ n, (1 / 16 : ℝ) ≤ cexGamma n ∧ cexGamma n ≤ 1 / 2 := by
  intro n
  rw [cexGamma_def]
  split_ifs <;> norm_num

/-- `(cexGamma, cexX, cexY)` is a positive solution of the rational difference system. -/
theorem cex_isSolution : IsSolution cexGamma cexX cexY := by
  rw [isSolution_iff]
  refine ⟨fun n ↦ ?_, ?_, ?_, fun n ↦ ⟨cexX_succ n, cexY_succ n⟩⟩
  · linarith [(cexGamma_bounds n).1]
  · rw [cexX_zero]
    exact zpow_pos (by norm_num) _
  · rw [cexY_zero]
    norm_num

end Definitions

/-! ### Cycle Analysis and Amplification Step -/

section CycleAnalysis

private lemma two_zpow_pos (z : ℤ) : (0 : ℝ) < (2 : ℝ) ^ z :=
  zpow_pos (by norm_num) z

private lemma two_zpow_le_two_zpow {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by norm_num) h

private lemma cexX_add_mul_prod (k t : ℕ) :
    cexX (k + t) * ∏ u ∈ Finset.range t, cexY (k + u) = cexX k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← Nat.add_assoc, cexX_succ]
    rw [mul_right_comm, div_mul_cancel₀ _ (cex_isSolution.y_pos (k + t)).ne', ih]

private lemma prod_two_zpow (f : ℕ → ℤ) (n : ℕ) :
    ∏ u ∈ Finset.range n, (2 : ℝ) ^ f u = (2 : ℝ) ^ (∑ u ∈ Finset.range n, f u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, zpow_add₀ (by norm_num)]

private lemma two_mul_sum_sub_eq (M : ℤ) (s : ℕ) :
    2 * ∑ j ∈ Finset.range s, (M - (j : ℤ)) = (s : ℤ) * (2 * M - (s : ℤ) + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private def cexPhaseAPred (k t : ℕ) : Prop :=
  1 ≤ cexY (k + t) ∨ (1 / 16 : ℝ) * cexY (k + t) < cexX (k + t)

private lemma cexPhaseA_bounds {k t : ℕ} (hy_lo : (1 / 2 : ℝ) ≤ cexY k) (hy_hi : cexY k < 1)
    (hmin : ∀ u < t, ¬ cexPhaseAPred k u) :
    cexY (k + t) < (2 : ℝ) ^ (-3 * (t : ℤ)) ∧
      (2 : ℝ) ^ (-(4 * (t : ℤ) + 1)) ≤ cexY (k + t) ∧
      (2 : ℝ) ^ (-(2 * (t : ℤ) ^ 2 - (t : ℤ))) ≤ ∏ u ∈ Finset.range t, cexY (k + u) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simpa using hy_hi
    · simpa using hy_lo
    · simp
  | succ t ih =>
    obtain ⟨hy_up, hy_dn, hprod⟩ := ih fun u hu ↦ hmin u (Nat.lt_succ_of_lt hu)
    have hnot : ¬ cexPhaseAPred k t := hmin t (Nat.lt_succ_self t)
    simp only [cexPhaseAPred, not_or, not_le, not_lt] at hnot
    have hg : cexGamma (k + t) = 1 / 16 := cexGamma_eq_sixteenth_of_lt_one hnot.1
    have hy_step : cexY (k + (t + 1)) = cexX (k + t) + (1 / 16 : ℝ) * cexY (k + t) := by
      rw [← Nat.add_assoc, cexY_succ, hg]
    have h_up_step : cexY (k + (t + 1)) < (2 : ℝ) ^ (-3 * ((t + 1 : ℕ) : ℤ)) := by
      have h1 : cexY (k + (t + 1)) ≤ (2 : ℝ) ^ (-3 : ℤ) * cexY (k + t) := by
        have hsum : (1 / 16 : ℝ) * cexY (k + t) + (1 / 16 : ℝ) * cexY (k + t) =
            (2 : ℝ) ^ (-3 : ℤ) * cexY (k + t) := by
          calc
            (1 / 16 : ℝ) * cexY (k + t) + (1 / 16 : ℝ) * cexY (k + t) =
                (1 / 16 + 1 / 16 : ℝ) * cexY (k + t) := by ring
            _ = (2 : ℝ) ^ (-3 : ℤ) * cexY (k + t) := by norm_num
        rw [← hsum]
        linarith [hy_step, hnot.2]
      have h2 : (2 : ℝ) ^ (-3 : ℤ) * cexY (k + t) <
          (2 : ℝ) ^ (-3 : ℤ) * (2 : ℝ) ^ (-3 * (t : ℤ)) :=
        mul_lt_mul_of_pos_left hy_up (two_zpow_pos (-3))
      have h3 : (2 : ℝ) ^ (-3 : ℤ) * (2 : ℝ) ^ (-3 * (t : ℤ)) =
          (2 : ℝ) ^ (-3 * ((t + 1 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (by norm_num)]
        congr 1
        push_cast
        ring
      exact h1.trans_lt (h2.trans_eq h3)
    have h_dn_step : (2 : ℝ) ^ (-(4 * ((t + 1 : ℕ) : ℤ) + 1)) ≤ cexY (k + (t + 1)) := by
      have hxpos : 0 < cexX (k + t) := cex_isSolution.x_pos (k + t)
      have h1 : (2 : ℝ) ^ (-4 : ℤ) * (2 : ℝ) ^ (-(4 * (t : ℤ) + 1)) ≤
          (2 : ℝ) ^ (-4 : ℤ) * cexY (k + t) :=
        mul_le_mul_of_nonneg_left hy_dn (two_zpow_pos (-4)).le
      have h2 : (2 : ℝ) ^ (-4 : ℤ) * cexY (k + t) ≤ cexY (k + (t + 1)) := by
        have hval : (2 : ℝ) ^ (-4 : ℤ) * cexY (k + t) = (1 / 16 : ℝ) * cexY (k + t) := by
          norm_num
        rw [hval]
        linarith [hy_step]
      have h3 : (2 : ℝ) ^ (-(4 * ((t + 1 : ℕ) : ℤ) + 1)) =
          (2 : ℝ) ^ (-4 : ℤ) * (2 : ℝ) ^ (-(4 * (t : ℤ) + 1)) := by
        rw [← zpow_add₀ (by norm_num)]
        congr 1
        push_cast
        ring
      exact h3.le.trans (h1.trans h2)
    have h_prod_step :
        (2 : ℝ) ^ (-(2 * ((t + 1 : ℕ) : ℤ) ^ 2 - ((t + 1 : ℕ) : ℤ))) ≤
          ∏ u ∈ Finset.range (t + 1), cexY (k + u) := by
      rw [Finset.prod_range_succ]
      have hmul : (2 : ℝ) ^ (-(2 * (t : ℤ) ^ 2 - (t : ℤ))) * (2 : ℝ) ^ (-(4 * (t : ℤ) + 1)) ≤
          (∏ u ∈ Finset.range t, cexY (k + u)) * cexY (k + t) :=
        mul_le_mul hprod hy_dn (two_zpow_pos _).le
          (Finset.prod_nonneg fun u _ ↦ (cex_isSolution.y_pos (k + u)).le)
      have hexp : (2 : ℝ) ^ (-(2 * ((t + 1 : ℕ) : ℤ) ^ 2 - ((t + 1 : ℕ) : ℤ))) =
          (2 : ℝ) ^ (-(2 * (t : ℤ) ^ 2 - (t : ℤ))) * (2 : ℝ) ^ (-(4 * (t : ℤ) + 1)) := by
        rw [← zpow_add₀ (by norm_num)]
        congr 1
        push_cast
        ring
      exact hexp.le.trans hmul
    exact ⟨h_up_step, h_dn_step, h_prod_step⟩

private lemma cexPhaseA_not_pred_lt {m k t : ℕ} (hm : 5 ≤ m) (hy_lo : (1 / 2 : ℝ) ≤ cexY k)
    (hy_hi : cexY k < 1) (hx_le : cexX k ≤ (2 : ℝ) ^ (-2 * (m : ℤ) ^ 2)) (ht : t < m) :
    ¬ cexPhaseAPred k t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    obtain ⟨hy_up, hy_dn, hprod⟩ := cexPhaseA_bounds hy_lo hy_hi fun u hu ↦ ih u hu (hu.trans ht)
    have hy_lt1 : cexY (k + t) < 1 := by
      have hpow1 : (2 : ℝ) ^ (-3 * (t : ℤ)) ≤ 1 := by
        simpa using two_zpow_le_two_zpow (show (-3 * (t : ℤ)) ≤ 0 by omega)
      exact hy_up.trans_le hpow1
    have hprod_pos : 0 < ∏ u ∈ Finset.range t, cexY (k + u) :=
      Finset.prod_pos fun u _ ↦ cex_isSolution.y_pos (k + u)
    have hx_eq : cexX (k + t) = cexX k / ∏ u ∈ Finset.range t, cexY (k + u) :=
      eq_div_of_mul_eq hprod_pos.ne' (cexX_add_mul_prod k t)
    have hx_bound1 : cexX (k + t) ≤ (2 : ℝ) ^ (-(2 * (m : ℤ) ^ 2 - 2 * (t : ℤ) ^ 2 + (t : ℤ))) := by
      have hdiv : cexX k / ∏ u ∈ Finset.range t, cexY (k + u) ≤
          (2 : ℝ) ^ (-2 * (m : ℤ) ^ 2) / (2 : ℝ) ^ (-(2 * (t : ℤ) ^ 2 - (t : ℤ))) :=
        div_le_div₀ (two_zpow_pos _).le hx_le (two_zpow_pos _) hprod
      have hexp : (2 : ℝ) ^ (-2 * (m : ℤ) ^ 2) / (2 : ℝ) ^ (-(2 * (t : ℤ) ^ 2 - (t : ℤ))) =
          (2 : ℝ) ^ (-(2 * (m : ℤ) ^ 2 - 2 * (t : ℤ) ^ 2 + (t : ℤ))) := by
        rw [← zpow_sub₀ (by norm_num)]
        congr 1
        ring
      exact hx_eq.le.trans (hdiv.trans_eq hexp)
    have hexp_cmp : -(2 * (m : ℤ) ^ 2 - 2 * (t : ℤ) ^ 2 + (t : ℤ)) ≤ -(4 * (t : ℤ) + 5) := by
      have hm_int : (5 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have ht_int : (t : ℤ) ≤ (m : ℤ) - 1 := by omega
      have ht_nonneg : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg t
      have hsq : (t : ℤ) ^ 2 ≤ ((m : ℤ) - 1) ^ 2 := by nlinarith
      linarith
    have hx_bound2 : cexX (k + t) ≤ (1 / 16 : ℝ) * cexY (k + t) := by
      have hpow : (2 : ℝ) ^ (-(4 * (t : ℤ) + 5)) =
          (1 / 16 : ℝ) * (2 : ℝ) ^ (-(4 * (t : ℤ) + 1)) := by
        have h16 : (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℤ) := by norm_num
        rw [h16, ← zpow_add₀ (by norm_num)]
        congr 1
        ring
      calc
        cexX (k + t) ≤ (2 : ℝ) ^ (-(2 * (m : ℤ) ^ 2 - 2 * (t : ℤ) ^ 2 + (t : ℤ))) := hx_bound1
        _ ≤ (2 : ℝ) ^ (-(4 * (t : ℤ) + 5)) := two_zpow_le_two_zpow hexp_cmp
        _ = (1 / 16 : ℝ) * (2 : ℝ) ^ (-(4 * (t : ℤ) + 1)) := hpow
        _ ≤ (1 / 16 : ℝ) * cexY (k + t) := mul_le_mul_of_nonneg_left hy_dn (by norm_num)
    simp only [cexPhaseAPred, not_or, not_le, not_lt]
    exact ⟨hy_lt1, hx_bound2⟩

private lemma cexPhaseA_exists {k : ℕ} (hy_lo : (1 / 2 : ℝ) ≤ cexY k) (hy_hi : cexY k < 1) :
    ∃ T : ℕ, cexPhaseAPred k T := by
  by_contra hnone
  push Not at hnone
  have hy_half : ∀ u : ℕ, 1 ≤ u → cexY (k + u) ≤ 1 / 2 := by
    intro u hu
    obtain ⟨hy_up, _, _⟩ := cexPhaseA_bounds hy_lo hy_hi fun v _ ↦ hnone v
    have hpow : (2 : ℝ) ^ (-3 * (u : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      two_zpow_le_two_zpow (by omega)
    have hhalf : (2 : ℝ) ^ (-1 : ℤ) = (1 / 2 : ℝ) := by norm_num
    exact hy_up.le.trans (hpow.trans_eq hhalf)
  have hx_grow : ∀ s : ℕ, cexX (k + 1) * (2 : ℝ) ^ s ≤ cexX (k + 1 + s) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have hy_pos : 0 < cexY (k + 1 + s) := cex_isSolution.y_pos (k + 1 + s)
      have hy_le : cexY (k + 1 + s) ≤ 1 / 2 := by
        simpa [Nat.add_assoc] using hy_half (1 + s) (by omega)
      have hstep : 2 * cexX (k + 1 + s) ≤ cexX (k + 1 + (s + 1)) := by
        rw [← Nat.add_assoc, cexX_succ]
        have hmul : 2 * cexY (k + 1 + s) ≤ 1 := by linarith
        calc
          2 * cexX (k + 1 + s) =
              (cexX (k + 1 + s) * (2 * cexY (k + 1 + s))) / cexY (k + 1 + s) := by
            field_simp [hy_pos.ne']
          _ ≤ (cexX (k + 1 + s) * 1) / cexY (k + 1 + s) := by
            gcongr
            exact (cex_isSolution.x_pos _).le
          _ = cexX (k + 1 + s) / cexY (k + 1 + s) := by rw [mul_one]
      calc
        cexX (k + 1) * (2 : ℝ) ^ (s + 1) = 2 * (cexX (k + 1) * (2 : ℝ) ^ s) := by ring
        _ ≤ 2 * cexX (k + 1 + s) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ cexX (k + 1 + (s + 1)) := hstep
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 16 * cexX (k + 1) by positivity [cex_isSolution.x_pos (k + 1)])
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hlarge : (1 / 16 : ℝ) < cexX (k + 1 + s) := by
    have hdiv : (1 / 16 : ℝ) < cexX (k + 1) * (2 : ℝ) ^ s := by
      rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (by positivity)] at hs
      linarith
    exact hdiv.trans_le (hx_grow s)
  have hnot := hnone (1 + s)
  simp only [cexPhaseAPred, not_or, not_le, not_lt] at hnot
  have hsmall : cexX (k + 1 + s) ≤ 1 / 16 := by
    rw [Nat.add_assoc]
    have hmul : (1 / 16 : ℝ) * cexY (k + (1 + s)) ≤ (1 / 16 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hnot.1.le (by norm_num)
    linarith [hnot.2]
  linarith

private lemma cexPhaseB_invariant {p t : ℕ} (hxp : cexX p < 1 / 4)
    (hmin : ∀ u < t, 1 ≤ cexY (p + u)) :
    cexX (p + t) < 1 / 4 ∧
      cexY (p + t) ≤ (3 / 4 : ℝ) ^ t * cexY p ∧
      (2 : ℝ) ^ (-(t : ℤ)) * cexY p ≤ cexY (p + t) := by
  induction t with
  | zero => exact ⟨hxp, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨hx_t, hy_up, hy_dn⟩ := ih fun u hu ↦ hmin u (Nat.lt_succ_of_lt hu)
    have hy1 : 1 ≤ cexY (p + t) := hmin t (Nat.lt_succ_self t)
    have hy_pos : 0 < cexY (p + t) := by linarith
    have hg : cexGamma (p + t) = 1 / 2 := cexGamma_eq_half_of_one_le hy1
    have hx_next : cexX (p + (t + 1)) < 1 / 4 := by
      rw [← Nat.add_assoc, cexX_succ]
      exact (div_le_self (cex_isSolution.x_pos _).le hy1).trans_lt hx_t
    have hy_step : cexY (p + (t + 1)) = cexX (p + t) + (1 / 2 : ℝ) * cexY (p + t) := by
      rw [← Nat.add_assoc, cexY_succ, hg]
    have hy_up_next : cexY (p + (t + 1)) ≤ (3 / 4 : ℝ) ^ (t + 1) * cexY p := by
      have hquart : cexX (p + t) < (1 / 4 : ℝ) * cexY (p + t) := by nlinarith
      have h1 : cexY (p + (t + 1)) ≤ (3 / 4 : ℝ) * cexY (p + t) := by linarith [hy_step]
      calc
        cexY (p + (t + 1)) ≤ (3 / 4 : ℝ) * cexY (p + t) := h1
        _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ t * cexY p) :=
          mul_le_mul_of_nonneg_left hy_up (by norm_num)
        _ = (3 / 4 : ℝ) ^ (t + 1) * cexY p := by ring
    have hy_dn_next : (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ)) * cexY p ≤ cexY (p + (t + 1)) := by
      have hxpos : 0 < cexX (p + t) := cex_isSolution.x_pos (p + t)
      have h1 : (2 : ℝ) ^ (-1 : ℤ) * cexY (p + t) ≤ cexY (p + (t + 1)) := by
        have hhalf : (2 : ℝ) ^ (-1 : ℤ) * cexY (p + t) = (1 / 2 : ℝ) * cexY (p + t) := by
          norm_num
        rw [hhalf]
        linarith [hy_step]
      have h2 : (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ)) * cexY p =
          (2 : ℝ) ^ (-1 : ℤ) * ((2 : ℝ) ^ (-(t : ℤ)) * cexY p) := by
        rw [← mul_assoc, ← zpow_add₀ (by norm_num)]
        congr 2
        push_cast
        ring
      calc
        (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ)) * cexY p =
            (2 : ℝ) ^ (-1 : ℤ) * ((2 : ℝ) ^ (-(t : ℤ)) * cexY p) := h2
        _ ≤ (2 : ℝ) ^ (-1 : ℤ) * cexY (p + t) :=
          mul_le_mul_of_nonneg_left hy_dn (two_zpow_pos (-1)).le
        _ ≤ cexY (p + (t + 1)) := h1
    exact ⟨hx_next, hy_up_next, hy_dn_next⟩

private lemma cexPhaseB_exists {p : ℕ} (hxp : cexX p < 1 / 4) : ∃ t : ℕ, cexY (p + t) < 1 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one
    (inv_pos.mpr (cex_isSolution.y_pos p)) (show (3 / 4 : ℝ) < 1 by norm_num)
  obtain ⟨_, hy_up, _⟩ := cexPhaseB_invariant hxp fun u _ ↦ hnone u
  rw [← one_div, lt_div_iff₀ (cex_isSolution.y_pos p)] at ht
  exact absurd (hnone t) (hy_up.trans_lt ht).not_ge

private lemma cexX_add_antitone_of_one_le {a u v : ℕ} (huv : u ≤ v)
    (hy : ∀ j, u ≤ j → j < v → 1 ≤ cexY (a + j)) :
    cexX (a + v) ≤ cexX (a + u) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  clear huv
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev : cexX (a + (u + d)) ≤ cexX (a + u) :=
      ih fun j hj1 hj2 ↦ hy j hj1 (Nat.lt_succ_of_lt hj2)
    have hy1 : 1 ≤ cexY (a + (u + d)) := hy (u + d) (Nat.le_add_right u d) (by omega)
    have hstep : cexX (a + (u + (d + 1))) ≤ cexX (a + (u + d)) := by
      have hEq : a + (u + (d + 1)) = (a + (u + d)) + 1 := by omega
      rw [hEq, cexX_succ]
      exact div_le_self (cex_isSolution.x_pos _).le hy1
    exact hstep.trans hprev

private lemma cexY_succ_gt_half_zpow {n : ℕ} {a : ℤ} (ha : 0 ≤ a)
    (hy : (2 : ℝ) ^ a < cexY n) : (2 : ℝ) ^ (a - 1) < cexY (n + 1) := by
  have hy1 : 1 ≤ cexY n :=
    (by simpa using two_zpow_le_two_zpow ha : (1 : ℝ) ≤ (2 : ℝ) ^ a).trans hy.le
  have hg : cexGamma n = 1 / 2 := cexGamma_eq_half_of_one_le hy1
  have hx : 0 < cexX n := cex_isSolution.x_pos n
  have h1 : (2 : ℝ) ^ (-1 : ℤ) * cexY n < cexY (n + 1) := by
    rw [cexY_succ n, hg]
    norm_num
    exact hx
  have h2 : (2 : ℝ) ^ (a - 1) = (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ a := by
    rw [← zpow_add₀ (by norm_num)]
    congr 1
    ring
  rw [h2]
  exact (mul_lt_mul_of_pos_left hy (two_zpow_pos (-1))).trans h1

private lemma cex_cycle_bridge {m k T : ℕ} (hm : 5 ≤ m)
    (hyT_lt_m : cexY (k + T) < (2 : ℝ) ^ (-(3 * (m : ℤ))))
    (hyT_lt_one : cexY (k + T) < 1)
    (hxT_gt : (1 / 16 : ℝ) * cexY (k + T) < cexX (k + T))
    (hxT_le : cexX (k + T) ≤ 1 / 16) :
    (2 : ℝ) ^ (3 * (m : ℤ) - 1) < cexX (k + T + 2) ∧
      (2 : ℝ) ^ (3 * (m : ℤ) - 1) < cexY (k + T + 3) ∧
      cexX (k + T + 5) < 1 / 4 ∧
      (2 : ℝ) ^ (3 * (m : ℤ) - 3) < cexY (k + T + 5) := by
  have hyT_pos : 0 < cexY (k + T) := cex_isSolution.y_pos (k + T)
  have hxT1_gt : (1 / 16 : ℝ) < cexX (k + T + 1) := by
    rw [cexX_succ]
    exact (lt_div_iff₀ hyT_pos).mpr (by linarith)
  have hgT : cexGamma (k + T) = 1 / 16 := cexGamma_eq_sixteenth_of_lt_one hyT_lt_one
  have hyT1_lt_two_xT : cexY (k + T + 1) < 2 * cexX (k + T) := by
    rw [cexY_succ, hgT]
    linarith
  have hyT1_lt_one : cexY (k + T + 1) < 1 := by
    rw [cexY_succ, hgT]
    linarith
  have hyT1_pos : 0 < cexY (k + T + 1) := cex_isSolution.y_pos (k + T + 1)
  have hxT2_gt : (2 : ℝ) ^ (3 * (m : ℤ) - 1) < cexX (k + T + 2) := by
    have hpow : (2 : ℝ) ^ (3 * (m : ℤ) - 1) < 1 / (2 * cexY (k + T)) := by
      have hmul : 2 * cexY (k + T) < (2 : ℝ) ^ (1 - 3 * (m : ℤ)) := by
        have h2 : 2 * (2 : ℝ) ^ (-(3 * (m : ℤ))) = (2 : ℝ) ^ (1 - 3 * (m : ℤ)) := by
          calc
            2 * (2 : ℝ) ^ (-(3 * (m : ℤ))) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(3 * (m : ℤ))) := by
              norm_num
            _ = (2 : ℝ) ^ (1 - 3 * (m : ℤ)) := by
              rw [← zpow_add₀ (by norm_num), ← sub_eq_add_neg]
        linarith
      have hdiv : ((2 : ℝ) ^ (1 - 3 * (m : ℤ)))⁻¹ < (2 * cexY (k + T))⁻¹ :=
        inv_strictAnti₀ (by positivity) hmul
      have hinv : ((2 : ℝ) ^ (1 - 3 * (m : ℤ)))⁻¹ = (2 : ℝ) ^ (3 * (m : ℤ) - 1) := by
        rw [← zpow_neg]
        congr 1
        ring
      rw [one_div, ← hinv]
      exact hdiv
    have hxT2_gt_inv : 1 / (2 * cexY (k + T)) < cexX (k + T + 2) := by
      have hxT_pos : 0 < cexX (k + T) := cex_isSolution.x_pos (k + T)
      have h1 : 1 / (2 * cexY (k + T)) = cexX (k + T) / ((2 * cexY (k + T)) * cexX (k + T)) := by
        field_simp [hxT_pos.ne']
      have hstep2 : cexX (k + T + 2) = cexX (k + T) / (cexY (k + T) * cexY (k + T + 1)) := by
        rw [cexX_succ, cexX_succ, div_div]
      rw [h1, hstep2]
      refine div_lt_div_of_pos_left hxT_pos (mul_pos hyT_pos hyT1_pos) ?_
      calc
        cexY (k + T) * cexY (k + T + 1) < cexY (k + T) * (2 * cexX (k + T)) :=
          mul_lt_mul_of_pos_left hyT1_lt_two_xT hyT_pos
        _ = (2 * cexY (k + T)) * cexX (k + T) := by ring
    exact hpow.trans hxT2_gt_inv
  have hyT2_gt : (1 / 16 : ℝ) < cexY (k + T + 2) := by
    have hgT1 : cexGamma (k + T + 1) = 1 / 16 := cexGamma_eq_sixteenth_of_lt_one hyT1_lt_one
    rw [cexY_succ, hgT1]
    linarith
  have hyT3_gt : (2 : ℝ) ^ (3 * (m : ℤ) - 1) < cexY (k + T + 3) :=
    hxT2_gt.trans (cex_isSolution.x_lt_y_succ (k + T + 2))
  have hyT4_gt : (2 : ℝ) ^ (3 * (m : ℤ) - 2) < cexY (k + T + 4) := by
    have hstep := cexY_succ_gt_half_zpow (show (0 : ℤ) ≤ 3 * (m : ℤ) - 1 by omega) hyT3_gt
    have hexp : (3 * (m : ℤ) - 1) - 1 = 3 * (m : ℤ) - 2 := by ring
    rwa [hexp] at hstep
  have hxT4_lt : cexX (k + T + 4) < 16 := by
    have hyT2_pos : 0 < cexY (k + T + 2) := cex_isSolution.y_pos (k + T + 2)
    have hyT3_pos : 0 < cexY (k + T + 3) := cex_isSolution.y_pos (k + T + 3)
    have hxT2_lt_yT3 : cexX (k + T + 2) < cexY (k + T + 3) :=
      cex_isSolution.x_lt_y_succ (k + T + 2)
    have h1 : cexX (k + T + 4) < 1 / cexY (k + T + 2) := by
      rw [cexX_succ (k + T + 3), cexX_succ (k + T + 2), div_div, mul_comm (cexY (k + T + 2)),
        ← div_div]
      exact div_lt_div_of_pos_right ((div_lt_one hyT3_pos).mpr hxT2_lt_yT3) hyT2_pos
    have h2 : 1 / cexY (k + T + 2) < 16 := by
      rw [one_div, inv_lt_comm₀ hyT2_pos (by norm_num)]
      linarith
    exact h1.trans h2
  have hxT5_lt : cexX (k + T + 5) < 1 / 4 := by
    have hlt1 : cexX (k + T + 5) < 16 / (2 : ℝ) ^ (3 * (m : ℤ) - 2) := by
      calc
        cexX (k + T + 5) = cexX (k + T + 4) / cexY (k + T + 4) := cexX_succ (k + T + 4)
        _ < 16 / cexY (k + T + 4) :=
          div_lt_div_of_pos_right hxT4_lt (cex_isSolution.y_pos (k + T + 4))
        _ < 16 / (2 : ℝ) ^ (3 * (m : ℤ) - 2) :=
          div_lt_div_of_pos_left (by norm_num) (two_zpow_pos _) hyT4_gt
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
    have hpow : (16 : ℝ) / (2 : ℝ) ^ (3 * (m : ℤ) - 2) ≤ (2 : ℝ) ^ (-9 : ℤ) := by
      rw [h16, ← zpow_sub₀ (by norm_num)]
      exact two_zpow_le_two_zpow (by omega)
    have h9 : (2 : ℝ) ^ (-9 : ℤ) < 1 / 4 := by norm_num
    exact hlt1.trans_le (hpow.trans h9.le)
  have hyT5_gt : (2 : ℝ) ^ (3 * (m : ℤ) - 3) < cexY (k + T + 5) := by
    have hstep := cexY_succ_gt_half_zpow (show (0 : ℤ) ≤ 3 * (m : ℤ) - 2 by omega) hyT4_gt
    have hexp : (3 * (m : ℤ) - 2) - 1 = 3 * (m : ℤ) - 3 := by ring
    rwa [hexp] at hstep
  exact ⟨hxT2_gt, hyT3_gt, hxT5_lt, hyT5_gt⟩

/-- One-cycle amplification lemma: starting from `(m, k)` with `5 ≤ m`, `1 / 2 ≤ cexY k < 1`,
and `cexX k ≤ 2 ^ (-2 * m ^ 2)`, the orbit reaches a trough at `k + T` with
`cexY (k + T) < 2 ^ (-3m)`, amplifies above `2 ^ (3m - 1)` in both `cexX (k + T + 2)` and
`cexY (k + T + 3)`, and returns to `cexY k' ∈ [1 / 2, 1)` at a later index `k' > k + T + 3`
with `1 ≤ cexY (k' - 1)` and `cexX k' ≤ 2 ^ (-2 * (m + 1) ^ 2)`. -/
theorem cex_cycle_step {m k : ℕ} (hm : 5 ≤ m) (hy_lo : (1 / 2 : ℝ) ≤ cexY k)
    (hy_hi : cexY k < 1) (hx_le : cexX k ≤ (2 : ℝ) ^ (-2 * (m : ℤ) ^ 2)) :
    ∃ k' T : ℕ,
      k < k' ∧
      1 ≤ cexY (k' - 1) ∧
      (1 / 2 : ℝ) ≤ cexY k' ∧
      cexY k' < 1 ∧
      cexX k' ≤ (2 : ℝ) ^ (-2 * ((m : ℤ) + 1) ^ 2) ∧
      k + T < k' ∧
      k + T + 3 < k' ∧
      (2 : ℝ) ^ (3 * (m : ℤ) - 1) < cexX (k + T + 2) ∧
      (2 : ℝ) ^ (3 * (m : ℤ) - 1) < cexY (k + T + 3) ∧
      cexY (k + T) < (2 : ℝ) ^ (-(3 * (m : ℤ))) := by
  classical
  have hA_ex := cexPhaseA_exists hy_lo hy_hi
  let T := Nat.find hA_ex
  have hPT : cexPhaseAPred k T := Nat.find_spec hA_ex
  have hA_min : ∀ u < T, ¬ cexPhaseAPred k u := fun u hu ↦ Nat.find_min hA_ex hu
  have hm_le_T : m ≤ T := by
    by_contra hlt
    exact cexPhaseA_not_pred_lt hm hy_lo hy_hi hx_le (Nat.lt_of_not_ge hlt) hPT
  have hT_pos : 1 ≤ T := by omega
  obtain ⟨hyT_up, _, _⟩ := cexPhaseA_bounds hy_lo hy_hi hA_min
  have hyT_lt_m : cexY (k + T) < (2 : ℝ) ^ (-(3 * (m : ℤ))) := by
    have hpow : (2 : ℝ) ^ (-3 * (T : ℤ)) ≤ (2 : ℝ) ^ (-(3 * (m : ℤ))) := by
      apply two_zpow_le_two_zpow
      have hm_le_T' : (m : ℤ) ≤ (T : ℤ) := Int.ofNat_le.mpr hm_le_T
      linarith
    exact hyT_up.trans_le hpow
  have hyT_lt_one : cexY (k + T) < 1 := by
    have hpow : (2 : ℝ) ^ (-(3 * (m : ℤ))) ≤ 1 := by
      simpa using two_zpow_le_two_zpow (show -(3 * (m : ℤ)) ≤ 0 by omega)
    exact hyT_lt_m.trans_le hpow
  have hxT_gt : (1 / 16 : ℝ) * cexY (k + T) < cexX (k + T) := by
    rcases hPT with hge | hgt
    · linarith
    · exact hgt
  have hxT_le : cexX (k + T) ≤ 1 / 16 := by
    have hnot_prev := hA_min (T - 1) (Nat.sub_lt hT_pos Nat.one_pos)
    simp only [cexPhaseAPred, not_or, not_le, not_lt] at hnot_prev
    have hkT : k + T = (k + (T - 1)) + 1 := by omega
    rw [hkT, cexX_succ]
    exact div_le_of_le_mul₀ (cex_isSolution.y_pos _).le (by norm_num) (by linarith [hnot_prev.2])
  obtain ⟨hxT2_gt, hyT3_gt, hxT5_lt, hyT5_gt⟩ :=
    cex_cycle_bridge hm hyT_lt_m hyT_lt_one hxT_gt hxT_le
  have hyT5_ge1 : 1 ≤ cexY (k + T + 5) := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * (m : ℤ) - 3) := by
      simpa using two_zpow_le_two_zpow (show (0 : ℤ) ≤ 3 * (m : ℤ) - 3 by omega)
    exact hpow.trans hyT5_gt.le
  let p := k + T + 5
  have hB_ex := cexPhaseB_exists hxT5_lt
  let t₀ := Nat.find hB_ex
  have hQt₀ : cexY (p + t₀) < 1 := Nat.find_spec hB_ex
  have hB_min : ∀ u < t₀, 1 ≤ cexY (p + u) := fun u hu ↦ by
    by_contra hlt
    exact Nat.find_min hB_ex hu (not_le.mp hlt)
  have ht₀_pos : 1 ≤ t₀ := by
    by_contra hlt
    have ht0 : t₀ = 0 := by omega
    rw [ht0, Nat.add_zero] at hQt₀
    linarith
  have hy_j_gt : ∀ j ≤ t₀, (2 : ℝ) ^ (3 * (m : ℤ) - 3 - (j : ℤ)) < cexY (p + j) := by
    intro j hj
    have hinv := (cexPhaseB_invariant hxT5_lt fun u hu ↦ hB_min u (hu.trans_le hj)).2.2
    have h1 : (2 : ℝ) ^ (3 * (m : ℤ) - 3 - (j : ℤ)) =
        (2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ (3 * (m : ℤ) - 3) := by
      rw [← zpow_add₀ (by norm_num)]
      congr 1
      ring
    rw [h1]
    exact (mul_lt_mul_of_pos_left hyT5_gt (two_zpow_pos (-(j : ℤ)))).trans_le hinv
  have hN_lt_t₀ : 3 * m - 2 ≤ t₀ := by
    by_contra hlt
    have hle : t₀ ≤ 3 * m - 3 := by omega
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * (m : ℤ) - 3 - (t₀ : ℤ)) := by
      simpa using two_zpow_le_two_zpow (show (0 : ℤ) ≤ 3 * (m : ℤ) - 3 - (t₀ : ℤ) by omega)
    linarith [hy_j_gt t₀ le_rfl]
  let N := 3 * m - 2
  let E : ℤ := ∑ j ∈ Finset.range N, (3 * (m : ℤ) - 3 - (j : ℤ))
  have hE_eq : 2 * E = (3 * (m : ℤ) - 2) * (3 * (m : ℤ) - 3) := by
    have hsum := two_mul_sum_sub_eq (3 * (m : ℤ) - 3) N
    have hN_cast : (N : ℤ) = 3 * (m : ℤ) - 2 := by omega
    dsimp [E]
    rw [hsum, hN_cast]
    ring
  have hE_exp : -2 - E ≤ -2 * ((m : ℤ) + 1) ^ 2 := by
    have hm_int : (5 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hnonneg : (0 : ℤ) ≤ ((m : ℤ) - 5) * (5 * (m : ℤ) + 2) := by positivity
    linarith
  have hx_k'_le : cexX (p + t₀) ≤ (2 : ℝ) ^ (-2 * ((m : ℤ) + 1) ^ 2) := by
    have hant := cexX_add_antitone_of_one_le hN_lt_t₀ fun j _ hj ↦ hB_min j hj
    have hprod_pos : 0 < ∏ j ∈ Finset.range N, cexY (p + j) :=
      Finset.prod_pos fun j _ ↦ cex_isSolution.y_pos (p + j)
    have hprod_ge : (2 : ℝ) ^ E ≤ ∏ j ∈ Finset.range N, cexY (p + j) := by
      have hpow : (2 : ℝ) ^ E = ∏ j ∈ Finset.range N, (2 : ℝ) ^ (3 * (m : ℤ) - 3 - (j : ℤ)) :=
        (prod_two_zpow (fun j ↦ 3 * (m : ℤ) - 3 - (j : ℤ)) N).symm
      rw [hpow]
      exact Finset.prod_le_prod₀ (fun j _ ↦ (two_zpow_pos _).le) fun j hj ↦
        (hy_j_gt j ((Finset.mem_range.mp hj).le.trans hN_lt_t₀)).le
    have hxN_eq : cexX (p + N) = cexX p / ∏ j ∈ Finset.range N, cexY (p + j) :=
      eq_div_of_mul_eq hprod_pos.ne' (cexX_add_mul_prod p N)
    have hxN_le : cexX (p + N) ≤ (2 : ℝ) ^ (-2 : ℤ) / (2 : ℝ) ^ E := by
      have hxp_2 : cexX p ≤ (2 : ℝ) ^ (-2 : ℤ) := by
        have hquart : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
        rw [hquart]
        exact hxT5_lt.le
      rw [hxN_eq]
      exact div_le_div₀ (two_zpow_pos (-2)).le hxp_2 (two_zpow_pos E) hprod_ge
    have hdiv_eq : (2 : ℝ) ^ (-2 : ℤ) / (2 : ℝ) ^ E = (2 : ℝ) ^ (-2 - E) := by
      rw [← zpow_sub₀ (by norm_num)]
    exact hant.trans (hxN_le.trans (hdiv_eq.le.trans (two_zpow_le_two_zpow hE_exp)))
  have hy_pred_ge1 : 1 ≤ cexY (p + t₀ - 1) := by
    have hprev := hB_min (t₀ - 1) (Nat.sub_lt ht₀_pos Nat.one_pos)
    have hidx : p + t₀ - 1 = p + (t₀ - 1) := by omega
    rwa [hidx]
  have hy_k'_ge_half : (1 / 2 : ℝ) ≤ cexY (p + t₀) := by
    have hsucc : p + t₀ = (p + t₀ - 1) + 1 := by omega
    have hg : cexGamma (p + t₀ - 1) = 1 / 2 := cexGamma_eq_half_of_one_le hy_pred_ge1
    have hx_pos : 0 < cexX (p + t₀ - 1) := cex_isSolution.x_pos (p + t₀ - 1)
    rw [hsucc, cexY_succ, hg]
    linarith
  refine ⟨p + t₀, T, by omega, hy_pred_ge1, hy_k'_ge_half, hQt₀, hx_k'_le,
    by omega, by omega, hxT2_gt, hyT3_gt, hyT_lt_m⟩

end CycleAnalysis

/-! ### Cycle Index Sequence, Unboundedness, and Subsequence Extraction -/

section Consequences

private lemma cexCycle_init :
    1 ≤ (1 : ℕ) ∧ (1 / 2 : ℝ) ≤ cexY 1 ∧ cexY 1 < 1 ∧
      cexX 1 ≤ (2 : ℝ) ^ (-2 * ((0 : ℤ) + 5) ^ 2) := by
  have hx0 : cexX 0 = (2 : ℝ) ^ (-50 : ℤ) := cexX_zero
  have hy0 : cexY 0 = 1 := cexY_zero
  have hg0 : cexGamma 0 = 1 / 2 := cexGamma_eq_half_of_one_le (by rw [hy0])
  have hx1 : cexX 1 = (2 : ℝ) ^ (-50 : ℤ) := by rw [cexX_succ, hx0, hy0, div_one]
  have hy1 : cexY 1 = (2 : ℝ) ^ (-50 : ℤ) + 1 / 2 := by
    rw [cexY_succ, hx0, hy0, hg0, mul_one]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-50 : ℤ) := two_zpow_pos (-50)
  have hsmall : (2 : ℝ) ^ (-50 : ℤ) < 1 / 2 := by norm_num
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · rw [hy1]
    linarith
  · rw [hy1]
    linarith
  · rw [hx1]
    norm_num

private lemma cexCycleNext_exists (s k : ℕ) :
    ∃ k' : ℕ,
      ((1 / 2 : ℝ) ≤ cexY k ∧ cexY k < 1 ∧ cexX k ≤ (2 : ℝ) ^ (-2 * ((s : ℤ) + 5) ^ 2)) →
        ∃ T : ℕ,
          k < k' ∧
          1 ≤ cexY (k' - 1) ∧
          (1 / 2 : ℝ) ≤ cexY k' ∧
          cexY k' < 1 ∧
          cexX k' ≤ (2 : ℝ) ^ (-2 * (((s : ℤ) + 5) + 1) ^ 2) ∧
          k + T < k' ∧
          k + T + 3 < k' ∧
          (2 : ℝ) ^ (3 * ((s : ℤ) + 5) - 1) < cexX (k + T + 2) ∧
          (2 : ℝ) ^ (3 * ((s : ℤ) + 5) - 1) < cexY (k + T + 3) ∧
          cexY (k + T) < (2 : ℝ) ^ (-(3 * ((s : ℤ) + 5))) := by
  classical
  by_cases h : (1 / 2 : ℝ) ≤ cexY k ∧ cexY k < 1 ∧
      cexX k ≤ (2 : ℝ) ^ (-2 * ((s : ℤ) + 5) ^ 2)
  · obtain ⟨k', T, hk'⟩ := cex_cycle_step (m := s + 5) (by omega) h.1 h.2.1 h.2.2
    exact ⟨k', fun _ ↦ ⟨T, hk'⟩⟩
  · exact ⟨k + 1, fun h' ↦ False.elim (h h')⟩

/-- Strictly increasing sequence of cycle entry indices `cexCycleIdx s` with
`cexCycleIdx 0 = 1`, `cexY (cexCycleIdx s) ∈ [1 / 2, 1)`, `1 ≤ cexY (cexCycleIdx s - 1)`, and
`cexX (cexCycleIdx s) ≤ 2 ^ (-2 * (s + 5) ^ 2)`. -/
@[expose] noncomputable def cexCycleIdx : ℕ → ℕ
  | 0 => 1
  | s + 1 =>
    Classical.choose (by
      classical
      let k := cexCycleIdx s
      by_cases h : (1 / 2 : ℝ) ≤ cexY k ∧ cexY k < 1 ∧
          cexX k ≤ (2 : ℝ) ^ (-2 * ((s : ℤ) + 5) ^ 2)
      · obtain ⟨k', T, hk'⟩ := cex_cycle_step (m := s + 5) (by omega) h.1 h.2.1 h.2.2
        exact ⟨k', fun _ ↦ ⟨T, hk'⟩⟩
      · exact ⟨k + 1, fun h' ↦ False.elim (h h')⟩ :
      ∃ k' : ℕ,
        ((1 / 2 : ℝ) ≤ cexY (cexCycleIdx s) ∧ cexY (cexCycleIdx s) < 1 ∧
            cexX (cexCycleIdx s) ≤ (2 : ℝ) ^ (-2 * ((s : ℤ) + 5) ^ 2)) →
          ∃ T : ℕ,
            cexCycleIdx s < k' ∧
            1 ≤ cexY (k' - 1) ∧
            (1 / 2 : ℝ) ≤ cexY k' ∧
            cexY k' < 1 ∧
            cexX k' ≤ (2 : ℝ) ^ (-2 * (((s : ℤ) + 5) + 1) ^ 2) ∧
            cexCycleIdx s + T < k' ∧
            cexCycleIdx s + T + 3 < k' ∧
            (2 : ℝ) ^ (3 * ((s : ℤ) + 5) - 1) < cexX (cexCycleIdx s + T + 2) ∧
            (2 : ℝ) ^ (3 * ((s : ℤ) + 5) - 1) < cexY (cexCycleIdx s + T + 3) ∧
            cexY (cexCycleIdx s + T) < (2 : ℝ) ^ (-(3 * ((s : ℤ) + 5))))

/-- Initial index `cexCycleIdx 0 = 1`. -/
@[simp, grind =]
lemma cexCycleIdx_zero : cexCycleIdx 0 = 1 :=
  rfl

private lemma cexCycleIdx_step_spec (s : ℕ)
    (hs : (1 / 2 : ℝ) ≤ cexY (cexCycleIdx s) ∧ cexY (cexCycleIdx s) < 1 ∧
      cexX (cexCycleIdx s) ≤ (2 : ℝ) ^ (-2 * ((s : ℤ) + 5) ^ 2)) :
    ∃ T : ℕ,
      cexCycleIdx s < cexCycleIdx (s + 1) ∧
      1 ≤ cexY (cexCycleIdx (s + 1) - 1) ∧
      (1 / 2 : ℝ) ≤ cexY (cexCycleIdx (s + 1)) ∧
      cexY (cexCycleIdx (s + 1)) < 1 ∧
      cexX (cexCycleIdx (s + 1)) ≤ (2 : ℝ) ^ (-2 * (((s + 1 : ℕ) : ℤ) + 5) ^ 2) ∧
      cexCycleIdx s + T < cexCycleIdx (s + 1) ∧
      cexCycleIdx s + T + 3 < cexCycleIdx (s + 1) ∧
      (2 : ℝ) ^ (3 * ((s : ℤ) + 5) - 1) < cexX (cexCycleIdx s + T + 2) ∧
      (2 : ℝ) ^ (3 * ((s : ℤ) + 5) - 1) < cexY (cexCycleIdx s + T + 3) ∧
      cexY (cexCycleIdx s + T) < (2 : ℝ) ^ (-(3 * ((s : ℤ) + 5))) := by
  have hspec := Classical.choose_spec (cexCycleNext_exists s (cexCycleIdx s))
  have hidx : cexCycleIdx (s + 1) = Classical.choose (cexCycleNext_exists s (cexCycleIdx s)) :=
    rfl
  obtain ⟨T, hlt, hy_pred, hy_lo, hy_hi, hx_le, hT1, hT3, hx, hy3, hyT⟩ := hspec hs
  rw [hidx]
  refine ⟨T, hlt, hy_pred, hy_lo, hy_hi, ?_, hT1, hT3, hx, hy3, hyT⟩
  push_cast
  simpa [add_assoc, add_left_comm, add_comm] using hx_le

private lemma cexCycleIdx_inv (s : ℕ) :
    1 ≤ cexCycleIdx s ∧ (1 / 2 : ℝ) ≤ cexY (cexCycleIdx s) ∧ cexY (cexCycleIdx s) < 1 ∧
      cexX (cexCycleIdx s) ≤ (2 : ℝ) ^ (-2 * ((s : ℤ) + 5) ^ 2) ∧
      1 ≤ cexY (cexCycleIdx s - 1) := by
  induction s with
  | zero =>
    refine ⟨cexCycle_init.1, cexCycle_init.2.1, cexCycle_init.2.2.1, cexCycle_init.2.2.2, ?_⟩
    simp
  | succ s ih =>
    obtain ⟨T, hlt, hy_pred, hy_lo, hy_hi, hx_le, _⟩ :=
      cexCycleIdx_step_spec s ⟨ih.2.1, ih.2.2.1, ih.2.2.2.1⟩
    exact ⟨by omega, hy_lo, hy_hi, hx_le, hy_pred⟩

private lemma cexCycleIdx_step_witness (s : ℕ) :
    ∃ T : ℕ,
      cexCycleIdx s < cexCycleIdx (s + 1) ∧
      cexCycleIdx s + T < cexCycleIdx (s + 1) ∧
      cexCycleIdx s + T + 3 < cexCycleIdx (s + 1) ∧
      (2 : ℝ) ^ (3 * ((s : ℤ) + 5) - 1) < cexX (cexCycleIdx s + T + 2) ∧
      (2 : ℝ) ^ (3 * ((s : ℤ) + 5) - 1) < cexY (cexCycleIdx s + T + 3) ∧
      cexY (cexCycleIdx s + T) < (2 : ℝ) ^ (-(3 * ((s : ℤ) + 5))) := by
  have ih := cexCycleIdx_inv s
  obtain ⟨T, hlt, _, _, _, _, hT1, hT3, hx, hy3, hyT⟩ :=
    cexCycleIdx_step_spec s ⟨ih.2.1, ih.2.2.1, ih.2.2.2.1⟩
  exact ⟨T, hlt, hT1, hT3, hx, hy3, hyT⟩

/-- Strict monotonicity of the cycle entry index sequence `Dynamics.cexCycleIdx`. -/
theorem cexCycleIdx_strictMono : StrictMono cexCycleIdx :=
  strictMono_nat_of_lt_succ fun s ↦ (cexCycleIdx_step_witness s).choose_spec.1

/-- Every cycle entry index satisfies `1 ≤ cexCycleIdx s`. -/
theorem one_le_cexCycleIdx (s : ℕ) : 1 ≤ cexCycleIdx s :=
  (cexCycleIdx_inv s).1

private lemma nat_le_two_zpow_cycle (s : ℕ) :
    (s : ℝ) ≤ (2 : ℝ) ^ (3 * ((s : ℤ) + 5) - 1) := by
  have hle : s ≤ 2 ^ (3 * (s + 5) - 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hcast : ((2 ^ (3 * (s + 5) - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (3 * ((s : ℤ) + 5) - 1) := by
    have hexp : ((3 * (s + 5) - 1 : ℕ) : ℤ) = 3 * ((s : ℤ) + 5) - 1 := by omega
    rw [← hexp, zpow_natCast]
    push_cast
    rfl
  exact (Nat.cast_le.mpr hle).trans_eq hcast

/-- The first component `Dynamics.cexX` is not bounded above. -/
theorem not_bddAbove_cexX : ¬ BddAbove (Set.range cexX) := by
  rintro ⟨B, hB⟩
  obtain ⟨s, hs⟩ := exists_nat_gt B
  obtain ⟨T, _, _, _, hx, _, _⟩ := cexCycleIdx_step_witness s
  have hpow : (s : ℝ) ≤ (2 : ℝ) ^ (3 * ((s : ℤ) + 5) - 1) := nat_le_two_zpow_cycle s
  have hmem : cexX (cexCycleIdx s + T + 2) ≤ B := hB ⟨cexCycleIdx s + T + 2, rfl⟩
  linarith

/-- The second component `Dynamics.cexY` is not bounded above. -/
theorem not_bddAbove_cexY : ¬ BddAbove (Set.range cexY) := by
  rintro ⟨B, hB⟩
  obtain ⟨s, hs⟩ := exists_nat_gt B
  obtain ⟨T, _, _, _, _, hy, _⟩ := cexCycleIdx_step_witness s
  have hpow : (s : ℝ) ≤ (2 : ℝ) ^ (3 * ((s : ℤ) + 5) - 1) := nat_le_two_zpow_cycle s
  have hmem : cexY (cexCycleIdx s + T + 3) ≤ B := hB ⟨cexCycleIdx s + T + 3, rfl⟩
  linarith

/-- The limit inferior of `cexY` at infinity is `0`. -/
theorem liminf_cexY_eq_zero : _root_.Filter.liminf cexY atTop = 0 := by
  have hbdd_ge : _root_.Filter.IsBoundedUnder (· ≥ ·) atTop cexY :=
    ⟨0, _root_.Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ (cex_isSolution.y_pos n).le)⟩
  have hfreq_le1 : ∃ᶠ n in atTop, cexY n ≤ 1 := by
    rw [_root_.Filter.frequently_atTop]
    intro N
    refine ⟨cexCycleIdx N, ?_, (cexCycleIdx_inv N).2.2.1.le⟩
    exact cexCycleIdx_strictMono.id_le N
  have hcobdd_ge : _root_.Filter.IsCoboundedUnder (· ≥ ·) atTop cexY :=
    _root_.Filter.IsCoboundedUnder.of_frequently_le hfreq_le1
  have h0_le : 0 ≤ _root_.Filter.liminf cexY atTop :=
    _root_.Filter.le_liminf_of_le hcobdd_ge
      (Eventually.of_forall fun n ↦ (cex_isSolution.y_pos n).le)
  have h_le0 : _root_.Filter.liminf cexY atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    have hfreq : ∃ᶠ n in atTop, cexY n ≤ ε := by
      rw [_root_.Filter.frequently_atTop]
      intro N
      let s := max m N
      obtain ⟨T, _, _, _, _, _, hyT⟩ := cexCycleIdx_step_witness s
      have hs_ge : s ≤ cexCycleIdx s + T :=
        (cexCycleIdx_strictMono.id_le s).trans (Nat.le_add_right _ T)
      have hN_le : N ≤ cexCycleIdx s + T := (le_max_right m N).trans hs_ge
      have hpow_le : (2 : ℝ) ^ (-(3 * ((s : ℤ) + 5))) ≤ (1 / 2 : ℝ) ^ m := by
        have h12 : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℤ)) := by
          rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
        rw [h12]
        apply two_zpow_le_two_zpow
        have hm_le_s : (m : ℤ) ≤ (s : ℤ) := Int.ofNat_le.mpr (le_max_left m N)
        linarith
      exact ⟨cexCycleIdx s + T, hN_le, hyT.le.trans (hpow_le.trans hm.le)⟩
    exact _root_.Filter.liminf_le_of_frequently_le hfreq hbdd_ge
  exact le_antisymm h_le0 h0_le

/-- Explicit disproof of the Section 2 boundedness claim: `(cexGamma, cexX, cexY)` satisfies
`1 / 16 ≤ cexGamma n ≤ 1 / 2` with `0 < 1 / 16 < 1` and `0 < 1 / 2 < 1`, solves the rational
system `IsSolution`, and has both `cexX` and `cexY` unbounded above. -/
theorem erratum_thm2_1_disproof :
    ∃ (γ x y : ℕ → ℝ) (γ' γ'' : ℝ),
      0 < γ' ∧ γ' < 1 ∧ 0 < γ'' ∧ γ'' < 1 ∧
      (∀ n, γ' ≤ γ n ∧ γ n ≤ γ'') ∧
      IsSolution γ x y ∧
      ¬ BddAbove (Set.range x) ∧
      ¬ BddAbove (Set.range y) :=
  ⟨cexGamma, cexX, cexY, 1 / 16, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    cexGamma_bounds, cex_isSolution, not_bddAbove_cexX, not_bddAbove_cexY⟩

/-- Extraction of a strictly increasing subsequence `k` (`1 ≤ k i`) and limit `M ∈ [1 / 2, 1]`
satisfying boundedness of `x_{k_i}` and `w_{k_i} → M > 0`, while `x_{k_i + r + 1} → 0` for
every `r : ℕ` and `liminf_{i → ∞} x_{k_i + 1} = 0`. -/
theorem cex_subseq_exists :
    ∃ (k : ℕ → ℕ) (M : ℝ),
      StrictMono k ∧
      (∀ i, 1 ≤ k i) ∧
      (1 / 2 : ℝ) ≤ M ∧
      M ≤ 1 ∧
      BddAbove (Set.range (cexX ∘ k)) ∧
      Tendsto (fun i ↦ cexX (k i)) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ dualW cexGamma cexX cexY (k i)) atTop (𝓝 M) ∧
      (∀ r : ℕ, Tendsto (fun i ↦ cexX (k i + r + 1)) atTop (𝓝 0)) ∧
      _root_.Filter.liminf (fun i ↦ cexX (k i + 1)) atTop = 0 := by
  have hy_mem : ∀ s, cexY (cexCycleIdx s) ∈ Set.Icc (1 / 2 : ℝ) 1 := fun s ↦
    ⟨(cexCycleIdx_inv s).2.1, (cexCycleIdx_inv s).2.2.1.le⟩
  obtain ⟨L, hL_mem, φ, hφ_mono, hy_tend⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_Icc (1 / 2 : ℝ) 1) hy_mem
  rw [isClosed_Icc.closure_eq] at hL_mem
  have hL_ge : (1 / 2 : ℝ) ≤ L := hL_mem.1
  have hL_le : L ≤ 1 := hL_mem.2
  have hL_pos : 0 < L := by linarith
  let k : ℕ → ℕ := fun i ↦ cexCycleIdx (φ i)
  let M : ℝ := (1 / 2 : ℝ) / L
  have hk_mono : StrictMono k := cexCycleIdx_strictMono.comp hφ_mono
  have hk_pos : ∀ i, 1 ≤ k i := fun i ↦ one_le_cexCycleIdx (φ i)
  have hM_ge : (1 / 2 : ℝ) ≤ M := by
    rw [le_div_iff₀ hL_pos]
    nlinarith
  have hM_le : M ≤ 1 := div_le_one_of_le₀ (by linarith) hL_pos.le
  have hx_le_pow : ∀ i, cexX (k i) ≤ (1 / 2 : ℝ) ^ i := by
    intro i
    have hxi := (cexCycleIdx_inv (φ i)).2.2.2.1
    have hi_le : i ≤ φ i := hφ_mono.id_le i
    have hexp : -(2 * ((φ i : ℤ) + 5) ^ 2) ≤ -(i : ℤ) := by
      have hi' : (i : ℤ) ≤ (φ i : ℤ) := Int.ofNat_le.mpr hi_le
      have h0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
      nlinarith
    have hpow : (2 : ℝ) ^ (-(i : ℤ)) = (1 / 2 : ℝ) ^ i := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    exact hxi.trans ((two_zpow_le_two_zpow hexp).trans_eq hpow)
  have hx_tend : Tendsto (fun i ↦ cexX (k i)) atTop (𝓝 0) := by
    have hhalf_tend : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhalf_tend
      (fun i ↦ (cex_isSolution.x_pos (k i)).le) hx_le_pow
  have hx_bdd : BddAbove (Set.range (cexX ∘ k)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hpow1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact (hx_le_pow i).trans hpow1
  have hw_tend : Tendsto (fun i ↦ dualW cexGamma cexX cexY (k i)) atTop (𝓝 M) := by
    have hquot : Tendsto (fun i ↦ (1 / 2 + cexX (k i)) / cexY (k i)) atTop (𝓝 ((1 / 2 + 0) / L)) :=
      (tendsto_const_nhds.add hx_tend).div hy_tend hL_pos.ne'
    have hM_eq : (1 / 2 + 0) / L = M := by simp [M]
    rw [hM_eq] at hquot
    refine hquot.congr fun i ↦ ?_
    have hk1 : 1 ≤ k i := hk_pos i
    have hpred : 1 ≤ cexY (k i - 1) := (cexCycleIdx_inv (φ i)).2.2.2.2
    have hidx : ((k i : ℤ) - 1) = ((k i - 1 : ℕ) : ℤ) := by omega
    rw [dualW_def, hidx, gammaExt_natCast, cexGamma_eq_half_of_one_le hpred]
  have hy_lower : ∀ s i : ℕ, (1 / 16 : ℝ) ^ s * (1 / 2) ≤ cexY (k i + s) := by
    intro s i
    induction s with
    | zero => simpa using (cexCycleIdx_inv (φ i)).2.1
    | succ s ih =>
      have hstep : (1 / 16 : ℝ) * cexY (k i + s) ≤ cexY (k i + (s + 1)) := by
        rw [← Nat.add_assoc, cexY_succ]
        have hxpos : 0 < cexX (k i + s) := cex_isSolution.x_pos (k i + s)
        have hg_lo : (1 / 16 : ℝ) ≤ cexGamma (k i + s) := (cexGamma_bounds (k i + s)).1
        have hmul : (1 / 16 : ℝ) * cexY (k i + s) ≤ cexGamma (k i + s) * cexY (k i + s) :=
          mul_le_mul_of_nonneg_right hg_lo (cex_isSolution.y_pos (k i + s)).le
        linarith
      calc
        (1 / 16 : ℝ) ^ (s + 1) * (1 / 2) = (1 / 16 : ℝ) * ((1 / 16 : ℝ) ^ s * (1 / 2)) := by
          ring
        _ ≤ (1 / 16 : ℝ) * cexY (k i + s) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ cexY (k i + (s + 1)) := hstep
  have hx_shift_tend : ∀ s : ℕ, Tendsto (fun i ↦ cexX (k i + s)) atTop (𝓝 0) := by
    intro s
    induction s with
    | zero => simpa using hx_tend
    | succ s ih =>
      have hc_pos : (0 : ℝ) < (1 / 16 : ℝ) ^ s * (1 / 2) := by positivity
      have hdiv_tend : Tendsto (fun i ↦ cexX (k i + s) / ((1 / 16 : ℝ) ^ s * (1 / 2))) atTop
          (𝓝 (0 / ((1 / 16 : ℝ) ^ s * (1 / 2)))) :=
        ih.div_const _
      rw [zero_div] at hdiv_tend
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv_tend
        (fun i ↦ (cex_isSolution.x_pos (k i + (s + 1))).le) fun i ↦ ?_
      rw [← Nat.add_assoc, cexX_succ]
      exact div_le_div_of_nonneg_left (cex_isSolution.x_pos (k i + s)).le hc_pos (hy_lower s i)
  have hr_tend : ∀ r : ℕ, Tendsto (fun i ↦ cexX (k i + r + 1)) atTop (𝓝 0) := fun r ↦ by
    simpa [Nat.add_assoc] using hx_shift_tend (r + 1)
  have hliminf : _root_.Filter.liminf (fun i ↦ cexX (k i + 1)) atTop = 0 :=
    (hr_tend 0).liminf_eq
  exact ⟨k, M, hk_mono, hk_pos, hM_ge, hM_le, hx_bdd, hx_tend, hw_tend, hr_tend, hliminf⟩

end Consequences

end Papers.arxiv_1203_5770.Dynamics
