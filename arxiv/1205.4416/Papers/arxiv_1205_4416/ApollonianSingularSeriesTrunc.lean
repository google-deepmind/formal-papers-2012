/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianPrimePowerVanishing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Truncated Singular-Series Lower Bound (Moduli Coprime to 6)

Combines the prime-modulus Euler product lower bound (`ApollonianSingularSeries.lean`),
CRT multiplicativity (`ApollonianSingularSeriesCRT.lean`), and prime-power / non-squarefree
vanishing (`ApollonianPrimePowerVanishing.lean`) with Rankin's trick at $\alpha = 1/2$ to
prove the **unconditional truncated singular-series lower bound** for all moduli coprime to 6:

- `apollonian_singularSeries_coprime_six_tail_bound`:
  $$\left\|\sum_{\substack{1 \le q < Q_0 \\ \gcd(q, 6) = 1}} \lambda(q) -
    \prod_{\substack{5 \le p < Q_0 \\ p \text{ prime}}} (1 + \lambda(p))\right\|
    \le C_{\mathrm{tail}} \cdot \frac{n^\varepsilon}{\sqrt{Q_0}}.$$
- `apollonian_singularSeries_coprime_six_lower`:
  whenever $Q_0 \ge C_Q \cdot n^{4\varepsilon}$,
  $$c_S \cdot n^{-\varepsilon} \le
    \mathrm{Re}\!\left(\sum_{\substack{1 \le q < Q_0 \\ \gcd(q, 6) = 1}} \lambda(q)\right).$$
-/

public section

namespace Papers.arxiv_1205_4416

open Finset

/-! ### 1. Elementary Telescoping and Rankin-Product Bounds -/

private lemma prod_one_add_le_exp_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∏ x ∈ s, (1 + f x) ≤ Real.exp (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h1 : 1 + f a ≤ Real.exp (f a) := by linarith [Real.add_one_le_exp (f a)]
    have h2 : ∏ x ∈ s, (1 + f x) ≤ Real.exp (∑ x ∈ s, f x) :=
      ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul h1 h2
      (Finset.prod_nonneg fun x hx ↦ by linarith [hf x (Finset.mem_insert_of_mem hx)])
      (Real.exp_nonneg _)

/-- Elementary telescoping bound: `∑ k ∈ S, 2 / (k * √k) ≤ 4` for any `S : Finset ℕ`
whose elements are all `≥ 2`. -/
theorem sum_two_div_mul_sqrt_le_four (S : Finset ℕ) (hS : ∀ k ∈ S, 2 ≤ k) :
    ∑ k ∈ S, (2 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 4 := by
  by_cases hne : S.Nonempty
  · let N : ℕ := S.max' hne + 1
    have hsub : S ⊆ Finset.Ico 2 N := by
      intro k hk
      rw [Finset.mem_Ico]
      exact ⟨hS k hk, Nat.lt_succ_of_le (Finset.le_max' S k hk)⟩
    have hmono : ∑ k ∈ S, (2 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
        ∑ k ∈ Finset.Ico 2 N, (2 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    have hterm : ∀ k ∈ Finset.Ico 2 N,
        (2 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
          4 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 4 / Real.sqrt (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hs1_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
      have hs_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hdiff_sq : Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le]
        have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        linarith
      have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
      have hdiff : Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) =
          1 / (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
        rw [eq_div_iff hsum_pos.ne']
        linarith [hdiff_sq]
      have hsum_le : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        have : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (show k - 1 ≤ k by omega))
        linarith
      have hs1_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show k - 1 ≤ k by omega))
      have hprod_le : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
          2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        have h1 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
          calc Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)
              ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
                mul_le_mul_of_nonneg_right hs1_le hs_pos.le
            _ = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
        calc Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
              (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))
            ≤ (k : ℝ) * (2 * Real.sqrt (k : ℝ)) :=
              mul_le_mul h1 hsum_le hsum_pos.le hk_pos.le
          _ = 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring
      have hrhs : 4 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 4 / Real.sqrt (k : ℝ) =
          4 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
        field_simp [hs1_pos.ne', hs_pos.ne', hsum_pos.ne']
        linear_combination hdiff_sq
      rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have htele : ∀ M : ℕ, 2 ≤ M →
        ∑ k ∈ Finset.Ico 2 M, (4 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 4 / Real.sqrt (k : ℝ)) =
          4 - 4 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      intro M hM
      induction M with
      | zero => omega
      | succ m ih =>
        by_cases hm2 : 2 ≤ m
        · have hIco : Finset.Ico 2 (m + 1) = insert m (Finset.Ico 2 m) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih hm2]
          have hsub1 : m + 1 - 1 = m := by omega
          rw [hsub1]
          ring
        · have hm : m = 1 := by omega
          subst hm
          simp
    have hN2 : 2 ≤ N := by
      obtain ⟨x, hx⟩ := hne
      have := hS x hx
      have := Finset.le_max' S x hx
      omega
    calc ∑ k ∈ S, (2 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))
        ≤ ∑ k ∈ Finset.Ico 2 N, (2 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := hmono
      _ ≤ ∑ k ∈ Finset.Ico 2 N, (4 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 4 / Real.sqrt (k : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 4 - 4 / Real.sqrt ((N - 1 : ℕ) : ℝ) := htele N hN2
      _ ≤ 4 := by
          have : 0 ≤ 4 / Real.sqrt ((N - 1 : ℕ) : ℝ) := by positivity
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    norm_num

/-- Divisor-prime Rankin product bound: for every `ε > 0`, there exists `C_div > 0` such that
for all `n ≥ 1` and all `S ⊆ n.primeFactors`,
`∏ p ∈ S, (1 + 1 / √p) ≤ C_div * n ^ ε`. -/
theorem prod_one_add_inv_sqrt_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C_div : ℝ, 0 < C_div ∧ ∀ (n : ℕ) (S : Finset ℕ), 1 ≤ n → S ⊆ n.primeFactors →
      ∏ p ∈ S, (1 + 1 / Real.sqrt (p : ℝ)) ≤ C_div * (n : ℝ) ^ ε := by
  let M : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε)) + 1
  refine ⟨(2 : ℝ) ^ M, by positivity, fun n S hn hS ↦ ?_⟩
  let S₁ := S.filter (fun p ↦ p < M)
  let S₂ := S.filter (fun p ↦ ¬ p < M)
  have hsplit : S = S₁ ∪ S₂ := by
    ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hS₁_card : S₁.card ≤ M := by
    have hsub : S₁ ⊆ Finset.range M := fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hS₁_prod : ∏ p ∈ S₁, (1 + 1 / Real.sqrt (p : ℝ)) ≤ (2 : ℝ) ^ M := by
    have hle2 : ∀ p ∈ S₁, 1 + 1 / Real.sqrt (p : ℝ) ≤ 2 := by
      intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (hS (Finset.mem_filter.mp hp).1)
      have hp1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hp_prime.one_le)
      have hinv : 1 / Real.sqrt (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith
    calc ∏ p ∈ S₁, (1 + 1 / Real.sqrt (p : ℝ))
        ≤ ∏ _p ∈ S₁, (2 : ℝ) := by
          gcongr with p hp
          exact hle2 p hp
      _ = (2 : ℝ) ^ S₁.card := by simp
      _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hS₁_card
  have hS₂_prod : ∏ p ∈ S₂, (1 + 1 / Real.sqrt (p : ℝ)) ≤ (n : ℝ) ^ ε := by
    have hle_rpow : ∀ p ∈ S₂, 1 + 1 / Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ ε := by
      intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (hS (Finset.mem_filter.mp hp).1)
      have hp_geM : M ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
      have hp_ge : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have hceil : (2 : ℝ) ^ (1 / ε) ≤ (Nat.ceil ((2 : ℝ) ^ (1 / ε)) : ℝ) := Nat.le_ceil _
        have hM_le : (Nat.ceil ((2 : ℝ) ^ (1 / ε)) : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (show Nat.ceil ((2 : ℝ) ^ (1 / ε)) ≤ p by omega)
        exact hceil.trans hM_le
      have h2_le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have hpow := Real.rpow_le_rpow (by positivity) hp_ge hε.le
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne',
          Real.rpow_one] at hpow
        exact hpow
      have hp1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hp_prime.one_le)
      have hinv : 1 / Real.sqrt (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith
    have hprod_S₂_le : (∏ p ∈ S₂, (p : ℝ)) ≤ (n : ℝ) := by
      have hsub_pf : S₂ ⊆ n.primeFactors := (Finset.filter_subset _ _).trans hS
      have hdvd : (∏ p ∈ S₂, p) ∣ n :=
        Finset.prod_primes_dvd _ (fun p hp ↦ (Nat.prime_of_mem_primeFactors (hsub_pf hp)).prime)
          (fun p hp ↦ Nat.dvd_of_mem_primeFactors (hsub_pf hp))
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hn hdvd
    have hprod_rpow : ∏ p ∈ S₂, (p : ℝ) ^ ε = (∏ p ∈ S₂, (p : ℝ)) ^ ε := by
      induction S₂ using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (Nat.cast_nonneg a) (Finset.prod_nonneg fun p _ ↦ Nat.cast_nonneg p), ih]
    calc ∏ p ∈ S₂, (1 + 1 / Real.sqrt (p : ℝ))
        ≤ ∏ p ∈ S₂, (p : ℝ) ^ ε := by
          gcongr with p hp
          exact hle_rpow p hp
      _ = (∏ p ∈ S₂, (p : ℝ)) ^ ε := hprod_rpow
      _ ≤ (n : ℝ) ^ ε :=
          Real.rpow_le_rpow (Finset.prod_nonneg fun p _ ↦ Nat.cast_nonneg p) hprod_S₂_le hε.le
  rw [hsplit, Finset.prod_union hdisj]
  exact mul_le_mul hS₁_prod hS₂_prod (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)

/-! ### 2. Unconditional Truncated Singular-Series Tail Bound and Lower Bound -/

/-- **Unconditional Coprime-to-6 Truncated Singular-Series Tail Bound**:
for every $\varepsilon > 0$, there exists $C_{\mathrm{tail}} > 0$ such that for all $n \ge 1$,
$Q_0 \ge 1$, every Descartes quadruple $v_0$ primitive at all primes $5 \le p < Q_0$, and
every curvature coordinate $i \in \mathrm{Fin}\ 4$,
$$\left\|\sum_{\substack{1 \le q < Q_0 \\ \gcd(q, 6) = 1}} \lambda(q) -
  \prod_{\substack{5 \le p < Q_0 \\ p \text{ prime}}} (1 + \lambda(p))\right\|
  \le C_{\mathrm{tail}} \cdot \frac{n^\varepsilon}{\sqrt{Q_0}}.$$ -/
theorem apollonian_singularSeries_coprime_six_tail_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ (n Q₀ : ℕ) (v₀ : Fin 4 → ℤ) (i : Fin 4),
        1 ≤ n → 1 ≤ Q₀ →
        descartesForm v₀ = 0 →
        (∀ p, Nat.Prime p → 5 ≤ p → p < Q₀ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) →
        let P := (Finset.Ico 5 Q₀).filter Nat.Prime
        ‖(∑ q ∈ (Finset.Ico 1 Q₀).filter (fun q ↦ Nat.Coprime q 6),
            apollonianLocalDensity0 v₀ i (n : ℤ) q) -
          ∏ p ∈ P, (1 + apollonianLocalDensity0 v₀ i (n : ℤ) p)‖ ≤
          C_tail * (n : ℝ) ^ ε / Real.sqrt (Q₀ : ℝ) := by
  obtain ⟨C_div, hC_div_pos, hdiv⟩ := prod_one_add_inv_sqrt_le_rpow ε hε
  refine ⟨Real.exp 4 * C_div, by positivity, fun n Q₀ v₀ i hn hQ₀ hdesc hprim ↦ ?_⟩
  intro P
  have hP_prop : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p := fun p hp ↦
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  have hP_lt : ∀ p ∈ P, p < Q₀ := fun p hp ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
  -- Expand Euler product as sum over subsets S ⊆ P
  rw [apollonian_squarefree_euler_product_eq v₀ i (n : ℤ) P hP_prop]
  -- Split powerset P into S_lt (∏ S < Q₀) and S_ge (Q₀ ≤ ∏ S)
  let S_lt := P.powerset.filter (fun S ↦ ∏ p ∈ S, p < Q₀)
  let S_ge := P.powerset.filter (fun S ↦ ¬ ∏ p ∈ S, p < Q₀)
  have hpow_split : P.powerset = S_lt ∪ S_ge := by
    ext S; simp only [S_lt, S_ge, Finset.mem_union, Finset.mem_filter]; tauto
  have hpow_disj : Disjoint S_lt S_ge := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  -- Bijection between S_lt and squarefree q ∈ [1, Q₀) coprime to 6
  have hsum_eq :
      ∑ q ∈ (Finset.Ico 1 Q₀).filter (fun q ↦ Nat.Coprime q 6),
        apollonianLocalDensity0 v₀ i (n : ℤ) q =
      ∑ S ∈ S_lt, apollonianLocalDensity0 v₀ i (n : ℤ) (∏ p ∈ S, p) := by
    let Q_all := (Finset.Ico 1 Q₀).filter (fun q ↦ Nat.Coprime q 6)
    let Q_sqf := Q_all.filter Squarefree
    have hdrop_nsq : ∑ q ∈ Q_all, apollonianLocalDensity0 v₀ i (n : ℤ) q =
        ∑ q ∈ Q_sqf, apollonianLocalDensity0 v₀ i (n : ℤ) q := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnsq ↦ ?_
      have hq_mem := Finset.mem_filter.mp hq
      have hq_ico := Finset.mem_Ico.mp hq_mem.1
      have hnsq' : ¬ Squarefree q := fun hs ↦ hnsq (Finset.mem_filter.mpr ⟨hq, hs⟩)
      refine apollonianLocalDensity_eq_zero_of_not_squarefree hq_ico.1 hq_mem.2 hnsq' v₀
        hdesc (fun p hp hp_dvd ↦ ?_) i (n : ℤ)
      have hcop_p6 : Nat.Coprime p 6 := hq_mem.2.coprime_dvd_left hp_dvd
      have hp5 : 5 ≤ p := by
        have h2 : p ≠ 2 := fun h ↦ by subst h; norm_num at hcop_p6
        have h3 : p ≠ 3 := fun h ↦ by subst h; norm_num at hcop_p6
        have h4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
        have := hp.two_le; omega
      have hp_lt : p < Q₀ := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hp_dvd) hq_ico.2
      exact hprim p hp hp5 hp_lt
    rw [hdrop_nsq]
    symm
    refine Finset.sum_bij (fun S _ ↦ ∏ p ∈ S, p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro S hS
      have hS_pow := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hS_lt := (Finset.mem_filter.mp hS).2
      have hpos : 1 ≤ ∏ p ∈ S, p :=
        Nat.succ_le_of_lt (Finset.prod_pos fun p hp ↦ (hP_prop p (hS_pow hp)).1.pos)
      have hcop6 : Nat.Coprime (∏ p ∈ S, p) 6 := by
        refine Nat.Coprime.prod_left fun p hp ↦ ?_
        obtain ⟨hp_prime, hp5⟩ := hP_prop p (hS_pow hp)
        refine hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
        have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
        have : p = 5 ∨ p = 6 := by omega
        rcases this with rfl | rfl
        · norm_num at hdvd
        · exact absurd hp_prime (by decide)
      have hsqf : Squarefree (∏ p ∈ S, p) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hpp
        have hp_mem : p ∈ S := by
          have hp_dvd : p ∣ ∏ r ∈ S, r := dvd_trans (dvd_mul_left p p) hpp
          obtain ⟨r, hrS, hpr⟩ := hp.prime.exists_mem_finset_dvd hp_dvd
          have hr_eq : p = r :=
            (Nat.prime_dvd_prime_iff_eq hp (hP_prop r (hS_pow hrS)).1).mp hpr
          exact hr_eq ▸ hrS
        have hsplit_p : ∏ r ∈ S, r = p * ∏ r ∈ S.erase p, r :=
          (Finset.mul_prod_erase S id hp_mem).symm
        rw [hsplit_p] at hpp
        have hp_dvd_rest : p ∣ ∏ r ∈ S.erase p, r := (mul_dvd_mul_iff_left hp.ne_zero).mp hpp
        obtain ⟨r, hrE, hpr⟩ := hp.prime.exists_mem_finset_dvd hp_dvd_rest
        have hr_ne : r ≠ p := Finset.ne_of_mem_erase hrE
        have hr_eq : p = r :=
          (Nat.prime_dvd_prime_iff_eq hp
            (hP_prop r (hS_pow (Finset.mem_of_mem_erase hrE))).1).mp hpr
        exact hr_ne hr_eq.symm
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, hS_lt⟩, hcop6⟩, hsqf⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1_pow := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
      have h2_pow := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
      ext p
      constructor
      · intro hp1
        have hp_prime := (hP_prop p (h1_pow hp1)).1
        have hp_dvd : p ∣ ∏ r ∈ S₂, r := by rw [← heq]; exact Finset.dvd_prod_of_mem id hp1
        obtain ⟨r, hr2, hpr⟩ := hp_prime.prime.exists_mem_finset_dvd hp_dvd
        have : p = r := (Nat.prime_dvd_prime_iff_eq hp_prime (hP_prop r (h2_pow hr2)).1).mp hpr
        exact this ▸ hr2
      · intro hp2
        have hp_prime := (hP_prop p (h2_pow hp2)).1
        have hp_dvd : p ∣ ∏ r ∈ S₁, r := by rw [heq]; exact Finset.dvd_prod_of_mem id hp2
        obtain ⟨r, hr1, hpr⟩ := hp_prime.prime.exists_mem_finset_dvd hp_dvd
        have : p = r := (Nat.prime_dvd_prime_iff_eq hp_prime (hP_prop r (h1_pow hr1)).1).mp hpr
        exact this ▸ hr1
    · intro q hq
      have hq_mem := Finset.mem_filter.mp hq
      have hq_all := Finset.mem_filter.mp hq_mem.1
      have hq_ico := Finset.mem_Ico.mp hq_all.1
      have hq_cop6 := hq_all.2
      have hq_sqf := hq_mem.2
      refine ⟨q.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hq_sqf⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hcop_p6 : Nat.Coprime p 6 := hq_cop6.coprime_dvd_left hp_dvd
        have hp5 : 5 ≤ p := by
          have h2 : p ≠ 2 := fun h ↦ by subst h; norm_num at hcop_p6
          have h3 : p ≠ 3 := fun h ↦ by subst h; norm_num at hcop_p6
          have h4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp_prime (by decide)
          have := hp_prime.two_le; omega
        have hp_lt : p < Q₀ := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hp_dvd) hq_ico.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp5, hp_lt⟩, hp_prime⟩
      · rw [Nat.prod_primeFactors_of_squarefree hq_sqf]
        exact hq_ico.2
  rw [hsum_eq, hpow_split, Finset.sum_union hpow_disj, sub_add_cancel_left, norm_neg]
  -- Now apply Rankin's trick at α = 1/2 to ∑ S ∈ S_ge, ‖λ(∏ S)‖
  have hQ₀_pos : (0 : ℝ) < Real.sqrt (Q₀ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hQ₀)
  have hprod_norm : ∀ S ∈ P.powerset,
      ‖apollonianLocalDensity0 v₀ i (n : ℤ) (∏ p ∈ S, p)‖ =
        ∏ p ∈ S, ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖ := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      have : Finite (varjuGammaBar 1) := finite_varjuGammaBar_of_neZero 1
      let : Fintype (varjuGammaBar 1) := Fintype.ofFinite _
      simp only [Finset.prod_empty]
      rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) one_ne_zero,
        apollonianLocalDensity_one v₀ i (n : ℤ) _, norm_one]
    | @insert a S ha ih =>
      have haP : a ∈ P := Finset.mem_powerset.mp hS (Finset.mem_insert_self a S)
      have hSsub : S ∈ P.powerset :=
        Finset.mem_powerset.mpr fun p hp ↦ Finset.mem_powerset.mp hS (Finset.mem_insert_of_mem hp)
      have hcop6_p : ∀ p ∈ P, 1 ≤ p ∧ Nat.Coprime p 6 := by
        intro p hp
        obtain ⟨hp_prime, hp5⟩ := hP_prop p hp
        refine ⟨hp_prime.pos, hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_⟩
        have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
        have : p = 5 ∨ p = 6 := by omega
        rcases this with rfl | rfl
        · norm_num at hdvd
        · exact absurd hp_prime (by decide)
      have hcop_aS : Nat.Coprime a (∏ p ∈ S, p) := by
        refine Nat.Coprime.prod_right fun p hp ↦ ?_
        have hpP : p ∈ P := Finset.mem_powerset.mp hSsub hp
        have hne : a ≠ p := fun h ↦ ha (h ▸ hp)
        exact (hP_prop a haP).1.coprime_iff_not_dvd.mpr fun hdvd ↦
          hne ((Nat.prime_dvd_prime_iff_eq (hP_prop a haP).1 (hP_prop p hpP).1).mp hdvd)
      have hS_pos : 1 ≤ ∏ p ∈ S, p :=
        Nat.succ_le_of_lt
          (Finset.prod_pos fun p hp ↦ (hcop6_p p (Finset.mem_powerset.mp hSsub hp)).1)
      have hS_cop6 : Nat.Coprime (∏ p ∈ S, p) 6 :=
        Nat.Coprime.prod_left fun p hp ↦ (hcop6_p p (Finset.mem_powerset.mp hSsub hp)).2
      have ha_pos : 1 ≤ a := (hcop6_p a haP).1
      have : NeZero a := ⟨by omega⟩
      have : NeZero (∏ p ∈ S, p) := ⟨by omega⟩
      have : NeZero (a * ∏ p ∈ S, p) := ⟨by have := Nat.mul_pos ha_pos hS_pos; omega⟩
      have : Finite (varjuGammaBar a) := finite_varjuGammaBar_of_neZero a
      have : Finite (varjuGammaBar (∏ p ∈ S, p)) := finite_varjuGammaBar_of_neZero _
      have : Finite (varjuGammaBar (a * ∏ p ∈ S, p)) := finite_varjuGammaBar_of_neZero _
      let : Fintype (varjuGammaBar a) := Fintype.ofFinite _
      let : Fintype (varjuGammaBar (∏ p ∈ S, p)) := Fintype.ofFinite _
      let : Fintype (varjuGammaBar (a * ∏ p ∈ S, p)) := Fintype.ofFinite _
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        apollonianLocalDensity0_eq v₀ i (n : ℤ) (by have := Nat.mul_pos ha_pos hS_pos; omega),
        apollonianLocalDensity_mul_coprime_six v₀ i (n : ℤ) ha_pos hS_pos
          hcop_aS (hcop6_p a haP).2 hS_cop6,
        norm_mul,
        ← apollonianLocalDensity0_eq v₀ i (n : ℤ) (by omega : a ≠ 0),
        ← apollonianLocalDensity0_eq v₀ i (n : ℤ) (by omega : ∏ p ∈ S, p ≠ 0),
        ih hSsub]
  have hrankin_step : ∀ S ∈ S_ge,
      ‖apollonianLocalDensity0 v₀ i (n : ℤ) (∏ p ∈ S, p)‖ ≤
        (∏ p ∈ S, (Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖)) /
          Real.sqrt (Q₀ : ℝ) := by
    intro S hS
    have hS_pow := (Finset.mem_filter.mp hS).1
    have hS_ge : Q₀ ≤ ∏ p ∈ S, p := Nat.le_of_not_lt (Finset.mem_filter.mp hS).2
    have hsqrt_ge : Real.sqrt (Q₀ : ℝ) ≤ Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hS_ge)
    have hsqrt_prod : Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, Real.sqrt (p : ℝ) := by
      clear hS hS_pow hS_ge hsqrt_ge
      rw [Nat.cast_prod]
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.sqrt_mul (Nat.cast_nonneg a), ih]
    rw [hprod_norm S hS_pow, Finset.prod_mul_distrib, ← hsqrt_prod, le_div_iff₀ hQ₀_pos]
    calc (∏ p ∈ S, ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖) * Real.sqrt (Q₀ : ℝ)
        ≤ (∏ p ∈ S, ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖) *
            Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ = Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) *
            ∏ p ∈ S, ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖ := mul_comm _ _
  have hsum_rankin :
      ‖∑ S ∈ S_ge, apollonianLocalDensity0 v₀ i (n : ℤ) (∏ p ∈ S, p)‖ ≤
        (∏ p ∈ P, (1 + Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖)) /
          Real.sqrt (Q₀ : ℝ) := by
    calc ‖∑ S ∈ S_ge, apollonianLocalDensity0 v₀ i (n : ℤ) (∏ p ∈ S, p)‖
        ≤ ∑ S ∈ S_ge, ‖apollonianLocalDensity0 v₀ i (n : ℤ) (∏ p ∈ S, p)‖ := norm_sum_le _ _
      _ ≤ ∑ S ∈ S_ge,
            (∏ p ∈ S, (Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖)) /
              Real.sqrt (Q₀ : ℝ) := Finset.sum_le_sum hrankin_step
      _ = (∑ S ∈ S_ge,
            ∏ p ∈ S, (Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖)) /
            Real.sqrt (Q₀ : ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ S ∈ P.powerset,
            ∏ p ∈ S, (Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖)) /
            Real.sqrt (Q₀ : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hQ₀_pos.le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = (∏ p ∈ P, (1 + Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖)) /
            Real.sqrt (Q₀ : ℝ) := by
          rw [Finset.prod_one_add]
  -- Split P into P_div (p ∣ n) and P_ndiv (p ∤ n)
  let P_div := P.filter (fun p ↦ p ∈ n.primeFactors)
  let P_ndiv := P.filter (fun p ↦ p ∉ n.primeFactors)
  have hP_split : P = P_div ∪ P_ndiv := by
    ext p; simp only [P_div, P_ndiv, Finset.mem_union, Finset.mem_filter]; tauto
  have hP_disj : Disjoint P_div P_ndiv := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hP_div_bd :
      ∏ p ∈ P_div, (1 + Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖) ≤
        C_div * (n : ℝ) ^ ε := by
    have hstep : ∀ p ∈ P_div,
        1 + Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖ ≤
          1 + 1 / Real.sqrt (p : ℝ) := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      obtain ⟨hp_prime, hp5⟩ := hP_prop p hpP
      have : NeZero p := ⟨hp_prime.ne_zero⟩
      have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
      let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
      rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) hp_prime.ne_zero]
      have hp_dvd_int : (p : ℤ) ∣ (n : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).2)
      have hnbd := apollonianLocalDensity_norm_le_prime_dvd hp_prime hp5 v₀ hdesc
        (hprim p hp_prime hp5 (hP_lt p hpP)) i hp_dvd_int
      have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp_prime.pos)
      have hmul : Real.sqrt (p : ℝ) * ‖apollonianLocalDensity v₀ i (n : ℤ) p‖ ≤
          1 / Real.sqrt (p : ℝ) := by
        calc Real.sqrt (p : ℝ) * ‖apollonianLocalDensity v₀ i (n : ℤ) p‖
            ≤ Real.sqrt (p : ℝ) * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_left hnbd hsqrt_pos.le
          _ = 1 / Real.sqrt (p : ℝ) := by
              rw [mul_one_div,
                div_eq_div_iff (Nat.cast_pos.mpr hp_prime.pos).ne' hsqrt_pos.ne',
                one_mul, Real.mul_self_sqrt (Nat.cast_nonneg p)]
      linarith
    calc ∏ p ∈ P_div, (1 + Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖)
        ≤ ∏ p ∈ P_div, (1 + 1 / Real.sqrt (p : ℝ)) := by
          gcongr with p hp
          linarith [hstep p hp]
      _ ≤ C_div * (n : ℝ) ^ ε :=
          hdiv n P_div hn (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hP_ndiv_bd :
      ∏ p ∈ P_ndiv, (1 + Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖) ≤
        Real.exp 4 := by
    have hstep : ∀ p ∈ P_ndiv,
        1 + Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖ ≤
          1 + 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      obtain ⟨hp_prime, hp5⟩ := hP_prop p hpP
      have : NeZero p := ⟨hp_prime.ne_zero⟩
      have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
      let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
      rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) hp_prime.ne_zero]
      have hp_ndvd_int : ¬ (p : ℤ) ∣ (n : ℤ) := by
        intro hdvd
        exact (Finset.mem_filter.mp hp).2
          (Nat.mem_primeFactors.mpr ⟨hp_prime, Int.natCast_dvd_natCast.mp hdvd, by omega⟩)
      have hnbd := apollonianLocalDensity_norm_le_prime_not_dvd hp_prime hp5 v₀ hdesc
        (hprim p hp_prime hp5 (hP_lt p hpP)) i hp_ndvd_int
      have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp_prime.pos)
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hmul : Real.sqrt (p : ℝ) * ‖apollonianLocalDensity v₀ i (n : ℤ) p‖ ≤
          2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
        calc Real.sqrt (p : ℝ) * ‖apollonianLocalDensity v₀ i (n : ℤ) p‖
            ≤ Real.sqrt (p : ℝ) * (2 / ((p : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hnbd hsqrt_pos.le
          _ = 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
              have hsq : (p : ℝ) ^ 2 = (p : ℝ) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by
                rw [Real.mul_self_sqrt hp_pos.le]; ring
              rw [hsq]
              field_simp [hp_pos.ne', hsqrt_pos.ne']
      linarith
    calc ∏ p ∈ P_ndiv, (1 + Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖)
        ≤ ∏ p ∈ P_ndiv, (1 + 2 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
          gcongr with p hp
          linarith [hstep p hp]
      _ ≤ Real.exp (∑ p ∈ P_ndiv, (2 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
          prod_one_add_le_exp_sum P_ndiv _ (fun _ _ ↦ by positivity)
      _ ≤ Real.exp 4 := Real.exp_le_exp.mpr
          (sum_two_div_mul_sqrt_le_four P_ndiv fun p hp ↦
            (hP_prop p (Finset.mem_filter.mp hp).1).1.two_le)
  have hprod_tot :
      ∏ p ∈ P, (1 + Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖) ≤
        Real.exp 4 * C_div * (n : ℝ) ^ ε := by
    rw [hP_split, Finset.prod_union hP_disj]
    calc (∏ p ∈ P_div, (1 + Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖)) *
          (∏ p ∈ P_ndiv, (1 + Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖))
        ≤ (C_div * (n : ℝ) ^ ε) * Real.exp 4 :=
          mul_le_mul hP_div_bd hP_ndiv_bd (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (by positivity)
      _ = Real.exp 4 * C_div * (n : ℝ) ^ ε := by ring
  exact hsum_rankin.trans (div_le_div_of_nonneg_right hprod_tot hQ₀_pos.le)

/-- **Unconditional Truncated Singular-Series Lower Bound (Moduli Coprime to 6)**:
for every $\varepsilon > 0$, there exist explicit constants $c_S > 0$ and $C_Q > 0$ (depending
only on $\varepsilon$) such that for all $n \ge 1$, all $Q_0 \ge 1$ with
$C_Q \cdot n^{4\varepsilon} \le Q_0$, every Descartes quadruple $v_0$ primitive at all primes
$5 \le p < Q_0$, and every curvature coordinate $i \in \mathrm{Fin}\ 4$,
$$c_S \cdot n^{-\varepsilon} \le
  \mathrm{Re}\!\left(\sum_{\substack{1 \le q < Q_0 \\ \gcd(q, 6) = 1}}
    \mathrm{apollonianLocalDensity}(v_0, i, n, q)\right).$$ -/
theorem apollonian_singularSeries_coprime_six_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ c_S C_Q : ℝ, 0 < c_S ∧ 0 < C_Q ∧
      ∀ (n Q₀ : ℕ) (v₀ : Fin 4 → ℤ) (i : Fin 4),
        1 ≤ n → 1 ≤ Q₀ →
        C_Q * (n : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) →
        descartesForm v₀ = 0 →
        (∀ p, Nat.Prime p → 5 ≤ p → p < Q₀ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) →
        c_S * (n : ℝ) ^ (-ε) ≤
          (∑ q ∈ (Finset.Ico 1 Q₀).filter (fun q ↦ Nat.Coprime q 6),
            apollonianLocalDensity0 v₀ i (n : ℤ) q).re := by
  obtain ⟨c₂, hc₂_pos, heuler⟩ := apollonian_euler_product_rpow_lower ε hε
  obtain ⟨C_tail, hC_tail_pos, htail⟩ := apollonian_singularSeries_coprime_six_tail_bound ε hε
  let c_S : ℝ := (1 / 2 : ℝ) * c₂
  let C_Q : ℝ := (C_tail / c_S) ^ 2
  have hc_S_pos : 0 < c_S := by positivity
  have hC_Q_pos : 0 < C_Q := by positivity
  refine ⟨c_S, C_Q, hc_S_pos, hC_Q_pos, fun n Q₀ v₀ i hn hQ₀ hQ₀_ge hdesc hprim ↦ ?_⟩
  let P := (Finset.Ico 5 Q₀).filter Nat.Prime
  have hP_hyp : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p ∧ ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_Ico.mp h1.1
    exact ⟨h1.2, h2.1, hprim p h1.2 h2.1 h2.2⟩
  have heul := heuler n P v₀ i hn hdesc hP_hyp
  have htl := htail n Q₀ v₀ i hn hQ₀ hdesc hprim
  have hprod_re : (∏ p ∈ P, (1 + apollonianLocalDensity0 v₀ i (n : ℤ) p)).re =
      ∏ p ∈ P, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re) := by
    have hprod_eq : (∏ p ∈ P, (1 + apollonianLocalDensity0 v₀ i (n : ℤ) p)) =
        ((∏ p ∈ P, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re) : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_prime := (hP_hyp p hp).1
      have : NeZero p := ⟨hp_prime.ne_zero⟩
      have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
      let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
      rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) hp_prime.ne_zero]
      apply Complex.ext
      · simp
      · simp [apollonianLocalDensity_prime_im_eq_zero hp_prime]
    rw [hprod_eq, Complex.ofReal_re]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsqrt_lb : (C_tail / c_S) * (n : ℝ) ^ (2 * ε) ≤ Real.sqrt (Q₀ : ℝ) := by
    have hlhs_nn : 0 ≤ (C_tail / c_S) * (n : ℝ) ^ (2 * ε) := by positivity
    rw [← Real.sqrt_sq hlhs_nn]
    refine Real.sqrt_le_sqrt ?_
    have hsq : ((C_tail / c_S) * (n : ℝ) ^ (2 * ε)) ^ 2 = C_Q * (n : ℝ) ^ (4 * ε) := by
      dsimp only [C_Q]
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 * ε)) 2, ← Real.rpow_mul hn_pos.le]
      congr 2; ring
    rw [hsq]
    exact hQ₀_ge
  have htail_le : C_tail * (n : ℝ) ^ ε / Real.sqrt (Q₀ : ℝ) ≤ c_S * (n : ℝ) ^ (-ε) := by
    have hQ_pos : 0 < Real.sqrt (Q₀ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hQ₀)
    rw [div_le_iff₀ hQ_pos]
    have hmul : c_S * (n : ℝ) ^ (-ε) * ((C_tail / c_S) * (n : ℝ) ^ (2 * ε)) =
        C_tail * (n : ℝ) ^ ε := by
      have hpow : (n : ℝ) ^ (-ε) * (n : ℝ) ^ (2 * ε) = (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      calc c_S * (n : ℝ) ^ (-ε) * ((C_tail / c_S) * (n : ℝ) ^ (2 * ε))
          = (c_S * (C_tail / c_S)) * ((n : ℝ) ^ (-ε) * (n : ℝ) ^ (2 * ε)) := by ring
        _ = C_tail * (n : ℝ) ^ ε := by rw [mul_div_cancel₀ _ hc_S_pos.ne', hpow]
    calc C_tail * (n : ℝ) ^ ε
        = c_S * (n : ℝ) ^ (-ε) * ((C_tail / c_S) * (n : ℝ) ^ (2 * ε)) := hmul.symm
      _ ≤ c_S * (n : ℝ) ^ (-ε) * Real.sqrt (Q₀ : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_lb (by positivity)
  have hre_diff :
      (∏ p ∈ P, (1 + apollonianLocalDensity0 v₀ i (n : ℤ) p)).re -
        (∑ q ∈ (Finset.Ico 1 Q₀).filter (fun q ↦ Nat.Coprime q 6),
          apollonianLocalDensity0 v₀ i (n : ℤ) q).re ≤
      ‖(∑ q ∈ (Finset.Ico 1 Q₀).filter (fun q ↦ Nat.Coprime q 6),
          apollonianLocalDensity0 v₀ i (n : ℤ) q) -
        ∏ p ∈ P, (1 + apollonianLocalDensity0 v₀ i (n : ℤ) p)‖ := by
    have h1 : (∏ p ∈ P, (1 + apollonianLocalDensity0 v₀ i (n : ℤ) p)).re -
        (∑ q ∈ (Finset.Ico 1 Q₀).filter (fun q ↦ Nat.Coprime q 6),
          apollonianLocalDensity0 v₀ i (n : ℤ) q).re =
        -((∑ q ∈ (Finset.Ico 1 Q₀).filter (fun q ↦ Nat.Coprime q 6),
            apollonianLocalDensity0 v₀ i (n : ℤ) q) -
          ∏ p ∈ P, (1 + apollonianLocalDensity0 v₀ i (n : ℤ) p)).re := by
      simp [Complex.sub_re]
    rw [h1]
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  rw [hprod_re] at hre_diff
  dsimp only [c_S] at htail_le ⊢
  linarith

end Papers.arxiv_1205_4416
