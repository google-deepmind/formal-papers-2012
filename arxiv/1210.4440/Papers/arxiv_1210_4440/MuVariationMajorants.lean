module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, Artur Sahakian, "On the
   convergence of multiple Fourier series of functions of bounded partial generalized
   variation", arXiv:1210.4440v1, https://arxiv.org/abs/1210.4440v1. Original paper copyright (c)
   2012 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_1210_4440.Defs
public import Papers.arxiv_1210_4440.MuVariationRearrangement

/-!
# Majorant Series Convergence and Slice Tail Estimates for Mean Harmonic Weights

This module establishes the series convergence, harmonic-logarithmic majorant bounds, and
shifted singleton variation tail estimates needed for the mean harmonic weight bridge
$PBV_\Lambda \subseteq CV_H$ on $T^d$ in U. Goginava and A. Sahakian, *"On the convergence of
multiple Fourier series of functions of bounded partial generalized variation"*
(`arXiv:1210.4440v1`).
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset LambdaVariation
open scoped ENNReal

/-! ## Step B: Series Convergence and Tail Estimates -/

theorem tendsto_tsum_zero_of_dominated {f : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hf_nn : ∀ n k, 0 ≤ f n k) (hf_le : ∀ n k, f n k ≤ b k) (hb : Summable b)
    (hf_lim : ∀ k, Tendsto (fun n ↦ f n k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' k, f n k) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun n ↦
    ha.trans_le (tsum_nonneg fun k ↦ hf_nn n k), fun ε hε ↦ ?_⟩
  have htail : Tendsto (fun K : ℕ ↦ ∑' k : ℕ, b (k + K)) atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := ∑' k : ℕ, b k)).sub hb.tendsto_sum_tsum_nat
    rw [sub_self] at h0
    exact h0.congr fun K ↦ by have h := hb.sum_add_tsum_nat_add K; linarith
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 htail).2 (ε / 2) (by linarith))
  have hfin : Tendsto (fun n ↦ ∑ k ∈ Finset.range K, f n k) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum_real (Finset.range K) (fun k n ↦ f n k) (fun _ ↦ 0)
      (fun k _ ↦ hf_lim k)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 hfin).2 (ε / 2) (by linarith))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hfn_sum : Summable (f n) := Summable.of_nonneg_of_le (hf_nn n) (hf_le n) hb
  have hsplit := hfn_sum.sum_add_tsum_nat_add K
  have htail_le : ∑' k : ℕ, f n (k + K) ≤ ∑' k : ℕ, b (k + K) :=
    ((summable_nat_add_iff K).mpr hfn_sum).tsum_mono ((summable_nat_add_iff K).mpr hb)
      (fun k ↦ hf_le n (k + K))
  linarith [hN n hn, hK K le_rfl]

private theorem log_add_one_ge_half {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
  have hn_pos : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
  have h1 : (1 / 2 : ℝ) ≤ 1 - ((n + 1 : ℕ) : ℝ)⁻¹ := by
    have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hn_pos
    linarith
  exact h1.trans (Real.one_sub_inv_le_log_of_pos (by positivity))

theorem harmonic_Icc_le_one_add_log (k : ℕ) :
    ∑ j ∈ Finset.Icc 0 k, (1 / ((j + 1 : ℕ) : ℝ)) ≤ 1 + Real.log ((k + 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 0 ≤ k + 1)]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk2 hk1)
    rw [Real.log_div hk2.ne' hk1.ne', inv_div] at hlog
    have heq : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) =
        1 / ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
    linarith

private theorem one_add_log_le_mul_sqrt (q : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (1 + Real.log t) ^ q ≤ (2 * (q : ℝ) + 3) ^ q * t ^ (1 / 2 : ℝ) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  let ε : ℝ := 1 / (2 * ((q + 1 : ℕ) : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hlog_le : Real.log t ≤ t ^ ε / ε := Real.log_le_rpow_div ht_pos.le hε_pos
  have h1_le : 1 ≤ t ^ ε := Real.one_le_rpow ht hε_pos.le
  have heps : (1 : ℝ) + ε⁻¹ = 2 * (q : ℝ) + 3 := by
    dsimp [ε]; rw [one_div, inv_inv]; push_cast; ring
  have hlin : 1 + Real.log t ≤ (2 * (q : ℝ) + 3) * t ^ ε := by
    rw [div_eq_inv_mul] at hlog_le; nlinarith
  have hp1 : (1 + Real.log t) ^ q ≤ (2 * (q : ℝ) + 3) ^ q * (t ^ ε) ^ q := by
    simpa [mul_pow] using pow_le_pow_left₀ (by linarith) hlin q
  have hpow_mul : (t ^ ε) ^ q = t ^ (ε * (q : ℝ)) := by
    rw [← Real.rpow_natCast (t ^ ε) q, ← Real.rpow_mul ht_pos.le]
  have hexp : ε * (q : ℝ) ≤ 1 / 2 := by
    dsimp [ε]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast; linarith
  have hp2 : t ^ (ε * (q : ℝ)) ≤ t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht hexp
  exact hp1.trans (mul_le_mul_of_nonneg_left (hpow_mul.symm ▸ hp2) (by positivity))

private theorem log_pow_div_sq_le_sqrt (q r k : ℕ) :
    (1 + Real.log ((k + r + 2 : ℕ) : ℝ)) ^ q / ((k + r + 2 : ℕ) : ℝ) ^ 2 ≤
      ((2 * (q : ℝ) + 3) ^ q *
        ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q / Real.sqrt ((r + 1 : ℕ) : ℝ))) *
          (Real.sqrt ((k + r + 2 : ℕ) : ℝ) / ((k + r + 2 : ℕ) : ℝ) ^ 2) := by
  have hR_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < ((k + r + 2 : ℕ) : ℝ) := by positivity
  have hRM : 1 ≤ ((k + r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) := by
    rw [one_le_div hR_pos]; exact_mod_cast (by omega : r + 1 ≤ k + r + 2)
  have h1 : 1 + Real.log ((k + r + 2 : ℕ) : ℝ) ≤
      (1 + Real.log ((r + 1 : ℕ) : ℝ)) *
        (1 + Real.log (((k + r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))) := by
    have hdiv : Real.log ((k + r + 2 : ℕ) : ℝ) =
        Real.log ((r + 1 : ℕ) : ℝ) +
          Real.log (((k + r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
      rw [Real.log_div hM_pos.ne' hR_pos.ne']; ring
    have hlogR := Real.log_natCast_nonneg (r + 1)
    have hlog_t := Real.log_nonneg hRM
    nlinarith
  have h2 := one_add_log_le_mul_sqrt q hRM
  have hsqrt : (((k + r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) =
      Real.sqrt ((k + r + 2 : ℕ) : ℝ) / Real.sqrt ((r + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hM_pos.le]
  have h3 : (1 + Real.log ((k + r + 2 : ℕ) : ℝ)) ^ q ≤
      (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q *
        ((2 * (q : ℝ) + 3) ^ q *
          (Real.sqrt ((k + r + 2 : ℕ) : ℝ) / Real.sqrt ((r + 1 : ℕ) : ℝ))) := by
    have hp : (1 + Real.log ((k + r + 2 : ℕ) : ℝ)) ^ q ≤
        (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q *
          (1 + Real.log (((k + r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))) ^ q := by
      simpa [mul_pow] using
        pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg (k + r + 2)]) h1 q
    have hlogR := Real.log_natCast_nonneg (r + 1)
    exact hp.trans (mul_le_mul_of_nonneg_left (h2.trans_eq (by rw [hsqrt])) (by positivity))
  calc (1 + Real.log ((k + r + 2 : ℕ) : ℝ)) ^ q / ((k + r + 2 : ℕ) : ℝ) ^ 2
      ≤ ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q * ((2 * (q : ℝ) + 3) ^ q *
          (Real.sqrt ((k + r + 2 : ℕ) : ℝ) / Real.sqrt ((r + 1 : ℕ) : ℝ)))) /
            ((k + r + 2 : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right h3 (by positivity)
    _ = ((2 * (q : ℝ) + 3) ^ q *
          ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q / Real.sqrt ((r + 1 : ℕ) : ℝ))) *
            (Real.sqrt ((k + r + 2 : ℕ) : ℝ) / ((k + r + 2 : ℕ) : ℝ) ^ 2) := by ring

private theorem sqrt_div_sq_le_tele (m : ℕ) (hm : 1 ≤ m) :
    Real.sqrt ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
      2 * (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
  have ha_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
  have hb_sq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hab : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
  have hdiff : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (m : ℝ) ^ 2 = 1 := by
    rw [hb_sq, ha_sq]; push_cast; ring
  have hsub_eq : Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) =
      1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by
    rw [eq_div_iff (by positivity), ← hdiff]; ring
  have hden_le : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤
      2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by linarith
  have hinv_ge : 1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
      Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) := by
    rw [hsub_eq]; exact one_div_le_one_div_of_le (by positivity) hden_le
  have hmul2 : Real.sqrt ((m + 1 : ℕ) : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
      2 * ((m + 1 : ℕ) : ℝ) ^ 2 *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
    have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
        Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hab hb_pos.le) hb_pos.le
    have h2 : Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) =
        2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ))) := by
      field_simp [hb_pos.ne']
      rw [show Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 4 = (Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2) ^ 2 by ring,
        hb_sq]
    have h3 : 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ))) ≤
        2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv_ge (by positivity)
    exact h1.trans (h2.trans_le h3)
  have heq :
      2 * (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
          ((m + 1 : ℕ) : ℝ) ^ 2 =
        2 * ((m + 1 : ℕ) : ℝ) ^ 2 *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) /
            (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
    field_simp [ha_pos.ne', hb_pos.ne']
  rw [div_le_iff₀ (by positivity), heq, le_div_iff₀ (mul_pos ha_pos hb_pos)]
  exact hmul2

private theorem tail_sqrt_div_sq_sum_le (r N : ℕ) :
    ∑ k ∈ Finset.range N, Real.sqrt ((k + r + 2 : ℕ) : ℝ) / ((k + r + 2 : ℕ) : ℝ) ^ 2 ≤
      2 / Real.sqrt ((r + 1 : ℕ) : ℝ) := by
  calc ∑ k ∈ Finset.range N, Real.sqrt ((k + r + 2 : ℕ) : ℝ) / ((k + r + 2 : ℕ) : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.range N,
          2 * (1 / Real.sqrt ((k + r + 1 : ℕ) : ℝ) -
            1 / Real.sqrt ((k + r + 2 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ by
          simpa [Nat.add_assoc] using sqrt_div_sq_le_tele (k + r + 1) (by omega)
    _ = 2 * ∑ k ∈ Finset.range N,
          (1 / Real.sqrt ((k + r + 1 : ℕ) : ℝ) -
            1 / Real.sqrt (((k + 1) + r + 1 : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : (k + r + 2 : ℕ) = (k + 1) + r + 1 := by omega
        rw [hk]
    _ = 2 * (1 / Real.sqrt ((0 + r + 1 : ℕ) : ℝ) -
          1 / Real.sqrt ((N + r + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_range_sub' (fun k ↦ 1 / Real.sqrt ((k + r + 1 : ℕ) : ℝ)) N]
    _ ≤ 2 / Real.sqrt ((r + 1 : ℕ) : ℝ) := by
        have h0 : (0 + r + 1 : ℕ) = r + 1 := by omega
        have hnn : 0 ≤ 1 / Real.sqrt ((N + r + 1 : ℕ) : ℝ) := by positivity
        rw [h0]
        linarith [show 2 * (1 / Real.sqrt ((r + 1 : ℕ) : ℝ)) =
          2 / Real.sqrt ((r + 1 : ℕ) : ℝ) by ring]

private theorem tail_log_pow_div_sq_le (q r : ℕ) :
    Summable (fun m : ℕ ↦
      (1 + Real.log ((m + r + 2 : ℕ) : ℝ)) ^ q / ((m + r + 2 : ℕ) : ℝ) ^ 2) ∧
    (∑' m : ℕ, (1 + Real.log ((m + r + 2 : ℕ) : ℝ)) ^ q / ((m + r + 2 : ℕ) : ℝ) ^ 2) ≤
      2 * (2 * (q : ℝ) + 3) ^ q *
        ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q / ((r + 1 : ℕ) : ℝ)) := by
  have hR_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hlogR_nn : 0 ≤ Real.log ((r + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg (r + 1)
  let C : ℝ := (2 * (q : ℝ) + 3) ^ q *
    ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q / Real.sqrt ((r + 1 : ℕ) : ℝ))
  have hC_nn : 0 ≤ C := by positivity
  have hrange : ∀ N : ℕ,
      ∑ k ∈ Finset.range N,
        (1 + Real.log ((k + r + 2 : ℕ) : ℝ)) ^ q / ((k + r + 2 : ℕ) : ℝ) ^ 2 ≤
          2 * (2 * (q : ℝ) + 3) ^ q *
            ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q / ((r + 1 : ℕ) : ℝ)) := fun N ↦ by
    calc ∑ k ∈ Finset.range N,
          (1 + Real.log ((k + r + 2 : ℕ) : ℝ)) ^ q / ((k + r + 2 : ℕ) : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.range N,
            C * (Real.sqrt ((k + r + 2 : ℕ) : ℝ) / ((k + r + 2 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ log_pow_div_sq_le_sqrt q r k
      _ = C * ∑ k ∈ Finset.range N,
            Real.sqrt ((k + r + 2 : ℕ) : ℝ) / ((k + r + 2 : ℕ) : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C * (2 / Real.sqrt ((r + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (tail_sqrt_div_sq_sum_le r N) hC_nn
      _ = 2 * (2 * (q : ℝ) + 3) ^ q *
            ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q / ((r + 1 : ℕ) : ℝ)) := by
          dsimp [C]
          have hsr_pos : 0 < Real.sqrt ((r + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hR_pos
          field_simp [hR_pos.ne', hsr_pos.ne']
          rw [Real.sq_sqrt hR_pos.le]
  have hnn : ∀ m : ℕ,
      0 ≤ (1 + Real.log ((m + r + 2 : ℕ) : ℝ)) ^ q / ((m + r + 2 : ℕ) : ℝ) ^ 2 := fun m ↦ by
    have : 0 ≤ Real.log ((m + r + 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    positivity
  exact ⟨summable_of_sum_range_le hnn hrange, Real.tsum_le_of_sum_range_le hnn hrange⟩

private theorem summable_mu_tail_of_mu_summable {d : ℕ} {Λ : ℕ → ℝ}
    (hΛ : IsProperLambdaSeq Λ)
    (hmu : Summable (fun m : ℕ ↦
      meanHarmonicWeight Λ (m + 1) * Real.log ((m + 1 : ℕ) : ℝ) ^ (d - 1) /
        ((m + 1 : ℕ) : ℝ) ^ 2)) :
    Summable (fun r : ℕ ↦
      (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
        ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ (d - 1) / ((r + 1 : ℕ) : ℝ))) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun r ↦ ?_) (fun r ↦ ?_)
    (((summable_nat_add_iff 1).mpr hmu).mul_left ((3 : ℝ) ^ (d - 1)))
  · have := (meanHarmonicWeight_pos hΛ (Nat.succ_pos (r + 1))).le
    have := Real.log_natCast_nonneg (r + 1 + 1)
    positivity
  · have hlog : (1 / 2 : ℝ) ≤ Real.log ((r + 1 + 1 : ℕ) : ℝ) :=
      log_add_one_ge_half (by omega : 1 ≤ r + 1)
    have hpow : (1 + Real.log ((r + 1 + 1 : ℕ) : ℝ)) ^ (d - 1) ≤
        (3 : ℝ) ^ (d - 1) * Real.log ((r + 1 + 1 : ℕ) : ℝ) ^ (d - 1) := by
      simpa [mul_pow] using pow_le_pow_left₀ (by linarith) (by linarith :
        1 + Real.log ((r + 1 + 1 : ℕ) : ℝ) ≤ 3 * Real.log ((r + 1 + 1 : ℕ) : ℝ)) (d - 1)
    have hμ_nn := (meanHarmonicWeight_pos hΛ (Nat.succ_pos (r + 1))).le
    calc (meanHarmonicWeight Λ (r + 1 + 1) / ((r + 1 + 1 : ℕ) : ℝ)) *
          ((1 + Real.log ((r + 1 + 1 : ℕ) : ℝ)) ^ (d - 1) / ((r + 1 + 1 : ℕ) : ℝ))
        = meanHarmonicWeight Λ (r + 1 + 1) *
            (1 + Real.log ((r + 1 + 1 : ℕ) : ℝ)) ^ (d - 1) /
              ((r + 1 + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ meanHarmonicWeight Λ (r + 1 + 1) *
            ((3 : ℝ) ^ (d - 1) * Real.log ((r + 1 + 1 : ℕ) : ℝ) ^ (d - 1)) /
              ((r + 1 + 1 : ℕ) : ℝ) ^ 2 := by gcongr
      _ = (3 : ℝ) ^ (d - 1) *
            (meanHarmonicWeight Λ (r + 1 + 1) * Real.log ((r + 1 + 1 : ℕ) : ℝ) ^ (d - 1) /
              ((r + 1 + 1 : ℕ) : ℝ) ^ 2) := by ring

/-- Summable majorant term $(\mu_{r+1}/(r+1)) \cdot (1 + \log(s+1))^q / ((s+1)(n+s+r))$ used to
dominate the shifted index-set variation tails in the Theorem 3(a) proof. -/
def majorantTerm (Λ : ℕ → ℝ) (q r s : ℕ) (n : ℕ) : ℝ :=
  (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
    ((1 + Real.log ((s + 1 : ℕ) : ℝ)) ^ q /
      (((s + 1 : ℕ) : ℝ) * ((n + s + r : ℕ) : ℝ)))

theorem majorantTerm_def (Λ : ℕ → ℝ) (q r s n : ℕ) :
    majorantTerm Λ q r s n =
      (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
        ((1 + Real.log ((s + 1 : ℕ) : ℝ)) ^ q /
          (((s + 1 : ℕ) : ℝ) * ((n + s + r : ℕ) : ℝ))) := by
  rfl

theorem majorantTerm_nonneg {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (q r s n : ℕ) : 0 ≤ majorantTerm Λ q r s n := by
  have hμ := (meanHarmonicWeight_pos hΛ (Nat.succ_pos r)).le
  have hlog := Real.log_natCast_nonneg (s + 1)
  rw [majorantTerm_def]; positivity

private theorem majorant_inner_summable_and_le (q r : ℕ) :
    Summable (fun s : ℕ ↦
      (1 + Real.log ((s + 1 : ℕ) : ℝ)) ^ q /
        (((s + 1 : ℕ) : ℝ) * ((1 + s + r : ℕ) : ℝ))) ∧
    (∑' s : ℕ, (1 + Real.log ((s + 1 : ℕ) : ℝ)) ^ q /
        (((s + 1 : ℕ) : ℝ) * ((1 + s + r : ℕ) : ℝ))) ≤
      (1 + 2 * (2 * (q : ℝ) + 3) ^ q) *
        ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ (q + 1) / ((r + 1 : ℕ) : ℝ)) := by
  let g : ℕ → ℝ := fun s ↦
    (1 + Real.log ((s + 1 : ℕ) : ℝ)) ^ q /
      (((s + 1 : ℕ) : ℝ) * ((1 + s + r : ℕ) : ℝ))
  have hg_nn : ∀ s : ℕ, 0 ≤ g s := fun s ↦ by
    have := Real.log_natCast_nonneg (s + 1); dsimp [g]; positivity
  obtain ⟨ht_sum, ht_le⟩ := tail_log_pow_div_sq_le q r
  have htail_le : ∀ m : ℕ,
      g (m + (r + 1)) ≤
        (1 + Real.log ((m + r + 2 : ℕ) : ℝ)) ^ q / ((m + r + 2 : ℕ) : ℝ) ^ 2 := fun m ↦ by
    dsimp [g]
    have hlog_nn := Real.log_natCast_nonneg (m + r + 2)
    have hm1 : (m + (r + 1) + 1 : ℕ) = m + r + 2 := by omega
    rw [hm1]
    have hmul : ((m + r + 2 : ℕ) : ℝ) ≤ ((1 + (m + (r + 1)) + r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + r + 2 ≤ 1 + (m + (r + 1)) + r)
    have hpos : (0 : ℝ) < ((m + r + 2 : ℕ) : ℝ) := by positivity
    calc (1 + Real.log ((m + r + 2 : ℕ) : ℝ)) ^ q /
            (((m + r + 2 : ℕ) : ℝ) * ((1 + (m + (r + 1)) + r : ℕ) : ℝ))
        ≤ (1 + Real.log ((m + r + 2 : ℕ) : ℝ)) ^ q /
            (((m + r + 2 : ℕ) : ℝ) * ((m + r + 2 : ℕ) : ℝ)) := by gcongr
      _ = (1 + Real.log ((m + r + 2 : ℕ) : ℝ)) ^ q / ((m + r + 2 : ℕ) : ℝ) ^ 2 := by ring
  have hg_shift_sum : Summable (fun m : ℕ ↦ g (m + (r + 1))) :=
    Summable.of_nonneg_of_le (fun m ↦ hg_nn _) htail_le ht_sum
  have hg_sum : Summable g := (summable_nat_add_iff (r + 1)).mp hg_shift_sum
  have hsplit := hg_sum.sum_add_tsum_nat_add (r + 1)
  have hhead : ∑ s ∈ Finset.range (r + 1), g s ≤
      (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ (q + 1) / ((r + 1 : ℕ) : ℝ) := by
    calc ∑ s ∈ Finset.range (r + 1), g s
        ≤ ∑ s ∈ Finset.range (r + 1),
            (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q /
              (((s + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          dsimp [g]
          have hlog1 : Real.log ((s + 1 : ℕ) : ℝ) ≤ Real.log ((r + 1 : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ hsr)
          have hlog_nn := Real.log_natCast_nonneg (s + 1)
          have hr_den : ((r + 1 : ℕ) : ℝ) ≤ ((1 + s + r : ℕ) : ℝ) := by
            exact_mod_cast (by omega : r + 1 ≤ 1 + s + r)
          gcongr
      _ = ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q / ((r + 1 : ℕ) : ℝ)) *
            ∑ s ∈ Finset.range (r + 1), (1 / ((s + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ ≤ ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q / ((r + 1 : ℕ) : ℝ)) *
            (1 + Real.log ((r + 1 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by
            have := Real.log_natCast_nonneg (r + 1); positivity)
          have hIcc : ∑ s ∈ Finset.range (r + 1), (1 / ((s + 1 : ℕ) : ℝ)) =
              ∑ j ∈ Finset.Icc 0 r, (1 / ((j + 1 : ℕ) : ℝ)) := by
            rw [← Nat.range_succ_eq_Icc_zero]
          rw [hIcc]
          exact harmonic_Icc_le_one_add_log r
      _ = (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ (q + 1) / ((r + 1 : ℕ) : ℝ) := by
          rw [pow_succ]; ring
  have htail : ∑' m : ℕ, g (m + (r + 1)) ≤
      2 * (2 * (q : ℝ) + 3) ^ q *
        ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ (q + 1) / ((r + 1 : ℕ) : ℝ)) := by
    have hts := hg_shift_sum.tsum_mono ht_sum htail_le
    have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log ((r + 1 : ℕ) : ℝ) := by
      linarith [Real.log_natCast_nonneg (r + 1)]
    have hpow_le : (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q ≤
        (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ (q + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hlog_ge1
    calc ∑' m : ℕ, g (m + (r + 1))
        ≤ 2 * (2 * (q : ℝ) + 3) ^ q *
            ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ q / ((r + 1 : ℕ) : ℝ)) :=
          hts.trans ht_le
      _ ≤ 2 * (2 * (q : ℝ) + 3) ^ q *
            ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ (q + 1) / ((r + 1 : ℕ) : ℝ)) := by gcongr
  refine ⟨hg_sum, ?_⟩
  linarith

theorem majorant_double_summable {d q : ℕ} (hd : 2 ≤ d) (hq : q ≤ d - 2)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hmu : Summable (fun m : ℕ ↦
      meanHarmonicWeight Λ (m + 1) * Real.log ((m + 1 : ℕ) : ℝ) ^ (d - 1) /
        ((m + 1 : ℕ) : ℝ) ^ 2)) :
    Summable (fun p : ℕ × ℕ ↦ majorantTerm Λ q p.1 p.2 1) := by
  let b : ℕ × ℕ → ℝ := fun p ↦ majorantTerm Λ q p.1 p.2 1
  have hb_nn : 0 ≤ b := fun p ↦ majorantTerm_nonneg hΛ q p.1 p.2 1
  have houter_sum_base := summable_mu_tail_of_mu_summable hΛ hmu
  have hinner : ∀ r : ℕ, Summable (fun s : ℕ ↦ b (r, s)) := fun r ↦ by
    obtain ⟨hs_sum, _⟩ := majorant_inner_summable_and_le q r
    simpa [b, majorantTerm_def] using
      hs_sum.mul_left (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ))
  have houter : Summable (fun r : ℕ ↦ ∑' s : ℕ, b (r, s)) := by
    let C : ℝ := 1 + 2 * (2 * (q : ℝ) + 3) ^ q
    refine Summable.of_nonneg_of_le (fun r ↦ tsum_nonneg fun s ↦ hb_nn (r, s)) (fun r ↦ ?_)
      (houter_sum_base.mul_left C)
    obtain ⟨_, hs_le⟩ := majorant_inner_summable_and_le q r
    have hμ_div : 0 ≤ meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ) :=
      div_nonneg (meanHarmonicWeight_pos hΛ (Nat.succ_pos r)).le (by positivity)
    have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log ((r + 1 : ℕ) : ℝ) := by
      linarith [Real.log_natCast_nonneg (r + 1)]
    have hpow_le : (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ (q + 1) ≤
        (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ (d - 1) :=
      pow_le_pow_right₀ hlog_ge1 (by omega)
    calc ∑' s : ℕ, b (r, s)
        = (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
            ∑' s : ℕ, (1 + Real.log ((s + 1 : ℕ) : ℝ)) ^ q /
              (((s + 1 : ℕ) : ℝ) * ((1 + s + r : ℕ) : ℝ)) := by
          simp only [b, majorantTerm_def]; exact tsum_mul_left
      _ ≤ (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
            (C * ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ (q + 1) / ((r + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hs_le hμ_div
      _ ≤ (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
            (C * ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ (d - 1) / ((r + 1 : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hpow_le (by positivity)) (by positivity)) hμ_div
      _ = C * ((meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
            ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ (d - 1) / ((r + 1 : ℕ) : ℝ))) := by ring
  exact (summable_prod_of_nonneg hb_nn).mpr ⟨hinner, houter⟩

theorem singleton_majorant_summable_and_tendsto {d : ℕ} {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hmu : Summable (fun m : ℕ ↦
      meanHarmonicWeight Λ (m + 1) * Real.log ((m + 1 : ℕ) : ℝ) ^ (d - 1) /
        ((m + 1 : ℕ) : ℝ) ^ 2)) :
    Summable (fun r : ℕ ↦
      (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) * (1 / ((1 + r : ℕ) : ℝ))) ∧
    Tendsto (fun n : ℕ ↦
      ∑' r : ℕ, (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) * (1 / ((n + r : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun r ↦
    (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) * (1 / ((1 + r : ℕ) : ℝ))
  have hbase := summable_mu_tail_of_mu_summable hΛ hmu
  have hb_sum : Summable b := by
    refine Summable.of_nonneg_of_le (fun r ↦ ?_) (fun r ↦ ?_) hbase
    · have := (meanHarmonicWeight_pos hΛ (Nat.succ_pos r)).le; positivity
    · have hμ_div : 0 ≤ meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ) :=
        div_nonneg (meanHarmonicWeight_pos hΛ (Nat.succ_pos r)).le (by positivity)
      have hlog : (1 : ℝ) ≤ (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ (d - 1) :=
        one_le_pow₀ (by linarith [Real.log_natCast_nonneg (r + 1)])
      have hden : ((r + 1 : ℕ) : ℝ) = ((1 + r : ℕ) : ℝ) := by push_cast; ring
      refine mul_le_mul_of_nonneg_left ?_ hμ_div
      rw [← hden]
      exact div_le_div_of_nonneg_right hlog (by positivity)
  have htend : Tendsto (fun n : ℕ ↦
      ∑' r : ℕ, (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) * (1 / ((n + r : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have h_ev : Tendsto (fun n : ℕ ↦
        ∑' r : ℕ,
          (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) * (1 / (((n + 1) + r : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      refine tendsto_tsum_zero_of_dominated
        (fun n r ↦ mul_nonneg (div_nonneg (meanHarmonicWeight_pos hΛ (Nat.succ_pos r)).le
          (by positivity)) (by positivity))
        (fun n r ↦ by
          have hμ_div : 0 ≤ meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ) :=
            div_nonneg (meanHarmonicWeight_pos hΛ (Nat.succ_pos r)).le (by positivity)
          have hle : ((1 + r : ℕ) : ℝ) ≤ (((n + 1) + r : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 + r ≤ (n + 1) + r)
          refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hle) hμ_div)
        hb_sum
        (fun r ↦ by
          have hadd : Tendsto (fun n : ℕ ↦ (n + 1) + r) atTop atTop :=
            tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1) + r : ℕ) : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hadd)
          simpa using tendsto_const_nhds.mul h0)
    exact (tendsto_add_atTop_iff_nat 1).mp h_ev
  exact ⟨hb_sum, htend⟩

/-! ## Shared Combinatorial and Shifted Tail Helpers -/

private def liftPermSucc {p : ℕ} (σ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (p + 1)) where
  toFun := Fin.cases 0 (fun k ↦ (σ k).succ)
  invFun := Fin.cases 0 (fun k ↦ (σ.symm k).succ)
  left_inv i := by induction i using Fin.cases <;> simp
  right_inv i := by induction i using Fin.cases <;> simp

theorem exists_perm_monotone :
    ∀ {p : ℕ} (v : Fin p → ℕ), ∃ σ : Equiv.Perm (Fin p), Monotone (v ∘ σ)
  | 0, _ => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | p + 1, v => by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
    let τ : Equiv.Perm (Fin (p + 1)) := Equiv.swap 0 i₀
    obtain ⟨σ', hσ'⟩ := exists_perm_monotone (fun k : Fin p ↦ v (τ k.succ))
    refine ⟨τ * liftPermSucc σ', fun a b hab ↦ ?_⟩
    induction a using Fin.cases with
    | zero => simpa [liftPermSucc, τ] using hi₀ _
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (by exact_mod_cast Nat.not_succ_le_zero a.val)
      | succ b => simpa [liftPermSucc] using hσ' (by exact_mod_cast Nat.succ_le_succ_iff.mp hab)

theorem sum_biUnion_le_sum {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ≥0∞) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : ∑ x ∈ t i ∪ s.biUnion t, f x ≤ ∑ x ∈ t i, f x + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]; exact le_add_of_le_of_nonneg le_rfl bot_le
    refine hunion.trans ?_; gcongr

theorem cornerPoint_congr_on {d : ℕ} (α β : Finset (Fin d))
    {u₁ u₂ v₁ v₂ : Fin d → ℝ} (huv : ∀ j ∈ α, u₁ j = u₂ j ∧ v₁ j = v₂ j) (x : Fin d → ℝ) :
    LambdaVariation.cornerPoint α β u₁ v₁ x = LambdaVariation.cornerPoint α β u₂ v₂ x := by
  ext j; by_cases hjα : j ∈ α
  · by_cases hjβ : j ∈ β
    · rw [cornerPoint_apply_of_mem_of_mem hjα hjβ, cornerPoint_apply_of_mem_of_mem hjα hjβ,
        (huv j hjα).2]
    · rw [cornerPoint_apply_of_mem_of_notMem hjα hjβ, cornerPoint_apply_of_mem_of_notMem hjα hjβ,
        (huv j hjα).1]
  · rw [cornerPoint_apply_of_notMem hjα, cornerPoint_apply_of_notMem hjα]

private theorem isTorusIntervalFamily_shift_sub {m : ℕ} {a b : Fin m → ℝ}
    (hab : IsTorusIntervalFamily m a b) (r₀ : ℕ) :
    IsTorusIntervalFamily (m - r₀)
      (fun r' : Fin (m - r₀) ↦ a ⟨r₀ + r'.val, by omega⟩)
      (fun r' : Fin (m - r₀) ↦ b ⟨r₀ + r'.val, by omega⟩) := by
  change LambdaVariation.IsTorusIntervalFamily (m - r₀) _ _
  change LambdaVariation.IsTorusIntervalFamily m a b at hab
  rw [LambdaVariation.isTorusIntervalFamily_iff] at hab ⊢
  refine ⟨fun r' ↦ hab.1 ⟨r₀ + r'.val, by omega⟩, fun i j hij ↦ hab.2 (fun heq ↦ hij (Fin.ext ?_))⟩
  have hval := congrArg Fin.val heq
  change r₀ + i.val = r₀ + j.val at hval
  omega

theorem slice_tail_inv_sum_le {d : ℕ} {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (f : (Fin d → ℝ) → ℝ) (k : Fin d) {y : Fin d → ℝ} (hy : y ∈ torusCube d)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : indexSetVariation (fun _ ↦ Λ) {k} f ≤ ENNReal.ofReal M)
    {m : ℕ} {a b : Fin m → ℝ} (hab : IsTorusIntervalFamily m a b)
    (r₀ n : ℕ) (hn : 1 ≤ n) :
    ∑ s ∈ (Finset.range m).filter (fun s ↦ r₀ ≤ s),
      |mixedDiff f {k} (fun _ ↦ if h : s < m then a ⟨s, h⟩ else 0)
          (fun _ ↦ if h : s < m then b ⟨s, h⟩ else 0) y| / ((n + s : ℕ) : ℝ) ≤
      M * ∑ r ∈ Finset.range (m - r₀),
        (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
          (1 / ((n + r₀ + r : ℕ) : ℝ)) := by
  by_cases hm : m ≤ r₀
  · have hemp : (Finset.range m).filter (fun s ↦ r₀ ≤ s) = ∅ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    have hm0 : m - r₀ = 0 := by omega
    rw [hm0, Finset.range_zero, Finset.sum_empty, mul_zero]
  push Not at hm
  let a' : Fin (m - r₀) → ℝ := fun r' ↦ a ⟨r₀ + r'.val, by omega⟩
  let b' : Fin (m - r₀) → ℝ := fun r' ↦ b ⟨r₀ + r'.val, by omega⟩
  have hab' := isTorusIntervalFamily_shift_sub hab r₀
  let w : ℕ → ℝ := fun r ↦ 1 / ((n + r₀ + r : ℕ) : ℝ)
  have hw_anti : ∀ r s, r ≤ s → s < m - r₀ → w s ≤ w r := fun r s hrs _ ↦ by
    dsimp [w]
    have hr_pos : (0 : ℝ) < ((n + r₀ + r : ℕ) : ℝ) := by positivity
    exact one_div_le_one_div_of_le hr_pos (by exact_mod_cast (by omega : n + r₀ + r ≤ n + r₀ + s))
  have hw_nn : ∀ r < m - r₀, 0 ≤ w r := fun r _ ↦ by dsimp [w]; positivity
  have hslice := slice_weighted_sum_le hΛ f k hy hM_nn hM hab' w hw_anti hw_nn
  have h_lhs :
      ∑ s ∈ (Finset.range m).filter (fun s ↦ r₀ ≤ s),
        |mixedDiff f {k} (fun _ ↦ if h : s < m then a ⟨s, h⟩ else 0)
            (fun _ ↦ if h : s < m then b ⟨s, h⟩ else 0) y| / ((n + s : ℕ) : ℝ) =
        ∑ r' : Fin (m - r₀), |mixedDiff f {k} (fun _ ↦ a' r') (fun _ ↦ b' r') y| * w r'.val := by
    refine Finset.sum_bij (fun s hs ↦ ⟨s - r₀, by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hs).1; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun s₁ hs₁ s₂ hs₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hs₁).2
        have h2 := (Finset.mem_filter.mp hs₂).2
        have hv : s₁ - r₀ = s₂ - r₀ := Fin.mk.inj h
        omega)
      (fun r' _ ↦ ⟨r₀ + r'.val, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega⟩, Fin.ext (by simp)⟩)
      (fun s hs ↦ ?_)
    have hs_lt : s < m := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hs_ge : r₀ ≤ s := (Finset.mem_filter.mp hs).2
    have hsub_add : r₀ + (s - r₀) = s := Nat.add_sub_of_le hs_ge
    have ha_sub : a ⟨r₀ + (s - r₀), by omega⟩ = a ⟨s, hs_lt⟩ := by
      congr 1; exact Fin.ext hsub_add
    have hb_sub : b ⟨r₀ + (s - r₀), by omega⟩ = b ⟨s, hs_lt⟩ := by
      congr 1; exact Fin.ext hsub_add
    have hden : ((n + s : ℕ) : ℝ) = ((n + r₀ + (s - r₀) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + s = n + r₀ + (s - r₀))
    simp only [hs_lt, ↓reduceDIte, a', b', w, ha_sub, hb_sub, hden, div_eq_mul_inv, one_mul]
  exact h_lhs.trans_le hslice

theorem shifted_singleton_le {d : ℕ} {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (f : (Fin d → ℝ) → ℝ) (k : Fin d) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : indexSetVariation (fun _ ↦ Λ) {k} f ≤ ENNReal.ofReal M)
    {n : ℕ} (hn : 1 ≤ n)
    (hb_sum : Summable (fun r : ℕ ↦
      (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) * (1 / ((1 + r : ℕ) : ℝ)))) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {k} k n f ≤
      ENNReal.ofReal (M * ∑' r : ℕ,
        (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) * (1 / ((n + r : ℕ) : ℝ))) := by
  change LambdaVariation.shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {k} k n f ≤ _
  rw [LambdaVariation.shiftedIndexSetVariation_def, LambdaVariation.indexSetVariation_def]
  refine iSup₂_le fun x hx ↦ ?_
  rw [LambdaVariation.sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
  rw [LambdaVariation.variationFiniteSum_def]
  have hsum_major : Summable (fun r : ℕ ↦
      (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) * (1 / ((n + r : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun r ↦ ?_) (fun r ↦ ?_) hb_sum
    · have := (meanHarmonicWeight_pos hΛ (Nat.succ_pos r)).le; positivity
    · have hμ_div : 0 ≤ meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ) :=
        div_nonneg (meanHarmonicWeight_pos hΛ (Nat.succ_pos r)).le (by positivity)
      have hle : ((1 + r : ℕ) : ℝ) ≤ ((n + r : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 + r ≤ n + r)
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hle) hμ_div
  let emb : ℕ → (Fin d → ℕ) := fun s j ↦ if j = k then s else 0
  have hemb_inj : Function.Injective emb := fun s₁ s₂ h ↦ by simpa [emb] using congrFun h k
  have hbox : boxIndexFinset ({k} : Finset (Fin d)) m = (Finset.range (m k)).image emb := by
    ext g; simp only [mem_boxIndexFinset_iff, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨g k, h1 k rfl, ?_⟩
      ext j; by_cases hj : j = k <;> simp [emb, hj, h2]
    · rintro ⟨s, hs, rfl⟩
      exact ⟨fun j hj ↦ by subst hj; simp [emb, hs], fun j hj ↦ by simp [emb, hj]⟩
  have hterm_eq : ∀ s ∈ Finset.range (m k),
      |mixedDiff f {k} (selectEndpoint a (emb s)) (selectEndpoint b (emb s)) x| /
          ∏ j ∈ ({k} : Finset (Fin d)),
            |Function.update (fun _ : Fin d ↦ harmonicSeq) k (shiftSeq harmonicSeq n) j (emb s j +
              1)| =
        |mixedDiff f {k} (fun _ ↦ if h : s < m k then a k ⟨s, h⟩ else 0)
            (fun _ ↦ if h : s < m k then b k ⟨s, h⟩ else 0) x| / ((n + s : ℕ) : ℝ) := by
    intro s hs
    have hs_lt : s < m k := Finset.mem_range.mp hs
    rw [Finset.prod_singleton, Function.update_self]
    change |mixedDiff f {k} (selectEndpoint a (emb s)) (selectEndpoint b (emb s)) x| /
      |LambdaVariation.shiftSeq LambdaVariation.harmonicSeq n (emb s k + 1)| = _
    rw [LambdaVariation.shiftSeq_apply, LambdaVariation.harmonicSeq_apply]
    have hnat : n + (emb s k + 1) - 1 = n + s := by simp [emb]
    rw [hnat, abs_of_pos (by positivity : (0 : ℝ) < ((n + s : ℕ) : ℝ))]
    have ha_eq : selectEndpoint a (emb s) k = a k ⟨s, hs_lt⟩ := by
      change LambdaVariation.selectEndpoint a (emb s) k = _
      rw [LambdaVariation.selectEndpoint_apply_of_lt a (emb s) (by simp [emb, hs_lt])]
      simp [emb]
    have hb_eq : selectEndpoint b (emb s) k = b k ⟨s, hs_lt⟩ := by
      change LambdaVariation.selectEndpoint b (emb s) k = _
      rw [LambdaVariation.selectEndpoint_apply_of_lt b (emb s) (by simp [emb, hs_lt])]
      simp [emb]
    simp only [mixedDiff_singleton, ha_eq, hb_eq, hs_lt, ↓reduceDIte]
  have hsum_real :
      ∑ s ∈ Finset.range (m k),
        |mixedDiff f {k} (selectEndpoint a (emb s)) (selectEndpoint b (emb s)) x| /
          ∏ j ∈ ({k} : Finset (Fin d)),
            |Function.update (fun _ : Fin d ↦ harmonicSeq) k (shiftSeq harmonicSeq n) j (emb s j +
              1)| ≤
      M * ∑' r : ℕ,
        (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) * (1 / ((n + r : ℕ) : ℝ)) := by
    calc ∑ s ∈ Finset.range (m k),
          |mixedDiff f {k} (selectEndpoint a (emb s)) (selectEndpoint b (emb s)) x| /
            ∏ j ∈ ({k} : Finset (Fin d)),
              |Function.update (fun _ : Fin d ↦ harmonicSeq) k (shiftSeq harmonicSeq n) j
                (emb s j + 1)|
        = ∑ s ∈ (Finset.range (m k)).filter (fun s ↦ 0 ≤ s),
            |mixedDiff f {k} (fun _ ↦ if h : s < m k then a k ⟨s, h⟩ else 0)
                (fun _ ↦ if h : s < m k then b k ⟨s, h⟩ else 0) x| / ((n + s : ℕ) : ℝ) := by
          rw [Finset.filter_true_of_mem (fun _ _ ↦ Nat.zero_le _)]
          exact Finset.sum_congr rfl hterm_eq
      _ ≤ M * ∑ r ∈ Finset.range (m k - 0),
            (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              (1 / ((n + 0 + r : ℕ) : ℝ)) :=
          slice_tail_inv_sum_le hΛ f k hx hM_nn hM (hab k) 0 n hn
      _ ≤ M * ∑' r : ℕ,
            (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) * (1 / ((n + r : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM_nn
          simp only [Nat.sub_zero, add_zero]
          exact hsum_major.sum_le_tsum (Finset.range (m k)) fun r _ ↦
            mul_nonneg (div_nonneg (meanHarmonicWeight_pos hΛ (Nat.succ_pos r)).le (by positivity))
              (by positivity)
  have hbox' : LambdaVariation.boxIndexFinset ({k} : Finset (Fin d)) m =
      (Finset.range (m k)).image emb := hbox
  rw [hbox', Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal hsum_real

end Papers.arxiv_1210_4440

end
end
