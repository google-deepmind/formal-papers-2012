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

public import PaperLib.Analysis.Fourier.MultipleFourier.LambdaConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_1210_4440.Defs
public import Papers.arxiv_1210_4440.MuVariationRearrangement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Order.Monotone.Basic
import Papers.arxiv_1210_4440.MuVariationBridge
import Papers.arxiv_1210_4440.VariationInclusions

/-!
# Convergence Theorems for Multiple Fourier Series in $PBV_\Lambda$

This module formalizes the positive convergence theorems from Section 2 of U. Goginava and
A. Sahakian, *"On the convergence of multiple Fourier series of functions of bounded partial
generalized variation"* (`arXiv:1210.4440v1`):

* **Theorem WS** (`theorem_WS`, `main.tex`, lines 512–515): Waterman–Sahakian theorem for $BV_H$
  in dimensions $d \in \{1, 2\}$.
* **Theorem B** (`theorem_B`, `main.tex`, lines 520–523): Bakhvalov's theorem for
  $CV_H$ in every dimension $d \ge 1$.
* Mean harmonic weight summability transfer (`mu_summable_of_lambda_summable`, proved under
  standard Lean axioms only via dyadic-in-$\log_2$ Cauchy–Schwarz without monotonicity of
  $\lambda_n / n$).
* **Theorem 3(a)** (`theorem_3_a`, `main.tex`, lines 532–539): if $d \ge 2$ and
  $\sum_{n=1}^\infty \lambda_n \log^{d-2} n / n^2 < \infty$, then $PBV_\Lambda$ is a class of
  convergence on $T^d$.
* **Corollary 2(a)** (`corollary_2_a`, `main.tex`, lines 673–679) and non-vacuity
  existence (`exists_properLambdaSeq_log_pow_eps`): for $d \ge 1$ and $\varepsilon > 0$,
  weights eventually equal to $n / \log^{d - 1 + \varepsilon} n$ yield a class of convergence.
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset LambdaVariation MultipleFourier

private theorem isClassOfConvergence_mono {d : ℕ} {V W : Set ((Fin d → ℝ) → ℝ)}
    (hVW : V ⊆ W) (hW : IsClassOfConvergence W) : IsClassOfConvergence V := by
  rw [isClassOfConvergence_def] at hW ⊢
  exact fun f hf ↦ hW f (hVW hf)

/-! ## Theorem WS and Theorem B -/

/-- **Theorem WS** (Waterman–Sahakian, `main.tex`, lines 512–515):
for $d = 1$ or $d = 2$, $BV_H$ is a class of convergence on $T^d$. -/
theorem theorem_WS {d : ℕ} (hd : d = 1 ∨ d = 2) :
    IsClassOfConvergence (torusClass (BVH d)) :=
  MultipleFourier.waterman_sahakian_bvH_isClassOfConvergence hd

/-- **Theorem B** (Bakhvalov, `main.tex`, lines 520–523, `\label{B}`):
for every dimension $d \ge 1$, $CV_H$ is a class of convergence on $T^d$. -/
theorem theorem_B {d : ℕ} (hd : 1 ≤ d) :
    IsClassOfConvergence (torusClass (CVH d)) :=
  MultipleFourier.bakhvalov_cvH_isClassOfConvergence hd

/-! ## Mean Harmonic Weight Summability Transfer (Standard Lean Axioms Only) -/

private theorem inv_sum_pos_of_pos {Λ : ℕ → ℝ} (hΛ : ∀ n ≥ 1, 0 < Λ n)
    {m : ℕ} (hm : 1 ≤ m) : 0 < ∑ s ∈ Finset.Icc 1 m, 1 / Λ s :=
  Finset.sum_pos (fun s hs ↦ one_div_pos.mpr (hΛ s (Finset.mem_Icc.mp hs).1))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩

private theorem meanHarmonicWeight_pos_of_pos {Λ : ℕ → ℝ} (hΛ : ∀ n ≥ 1, 0 < Λ n)
    {m : ℕ} (hm : 1 ≤ m) : 0 < meanHarmonicWeight Λ m := by
  rw [meanHarmonicWeight_def]
  exact div_pos (by positivity) (inv_sum_pos_of_pos hΛ hm)

private def doubleExp (k : ℕ) : ℕ := 2 ^ (2 ^ k)

private theorem doubleExp_zero : doubleExp 0 = 2 := by norm_num [doubleExp]

private theorem doubleExp_one : doubleExp 1 = 4 := by norm_num [doubleExp]

private theorem two_le_doubleExp (k : ℕ) : 2 ≤ doubleExp k := by
  unfold doubleExp
  simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.one_le_two_pow (n := k))

private theorem doubleExp_strictMono : StrictMono doubleExp :=
  strictMono_nat_of_lt_succ fun k ↦
    Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k))

private theorem succ_le_doubleExp : ∀ k : ℕ, k + 1 ≤ doubleExp k
  | 0 => by norm_num [doubleExp]
  | k + 1 => by
    have ih := succ_le_doubleExp k
    have h2 : 2 ≤ doubleExp k := two_le_doubleExp k
    have hsq : doubleExp (k + 1) = doubleExp k * doubleExp k := by
      unfold doubleExp; rw [pow_succ, pow_mul, sq]
    nlinarith

private theorem dyadic_inv_sum_bounds (r : ℕ) :
    (1 / 2 : ℝ) ≤ ∑ s ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), 1 / (s : ℝ) ∧
      ∑ s ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), 1 / (s : ℝ) ≤ 1 := by
  have hcard : (Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1))).card = 2 ^ r := by
    rw [Nat.card_Ico, pow_succ]; omega
  have hpos_r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  refine ⟨?_, ?_⟩
  · calc
      (1 / 2 : ℝ) = (2 : ℝ) ^ r * (1 / (2 : ℝ) ^ (r + 1)) := by rw [pow_succ]; field_simp
      _ = ∑ _s ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), (1 / (2 : ℝ) ^ (r + 1)) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_cast
      _ ≤ ∑ s ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), 1 / (s : ℝ) :=
        Finset.sum_le_sum fun s hs ↦ one_div_le_one_div_of_le
          (by exact_mod_cast (Nat.pow_pos (by norm_num : 0 < 2)).trans_le (Finset.mem_Ico.mp hs).1)
          (by exact_mod_cast (Finset.mem_Ico.mp hs).2.le)
  · calc
      ∑ s ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), 1 / (s : ℝ)
        ≤ ∑ _s ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), (1 / (2 : ℝ) ^ r) :=
          Finset.sum_le_sum fun s hs ↦
            one_div_le_one_div_of_le hpos_r (by exact_mod_cast (Finset.mem_Ico.mp hs).1)
      _ = (2 : ℝ) ^ r * (1 / (2 : ℝ) ^ r) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_cast
      _ = 1 := mul_one_div_cancel hpos_r.ne'

private theorem ico_doubleExp_eq_biUnion (k : ℕ) :
    Finset.Ico (doubleExp k) (doubleExp (k + 1)) =
      (Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1))).biUnion fun r ↦
        Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)) := by
  ext s
  simp only [Finset.mem_Ico, Finset.mem_biUnion, doubleExp]
  constructor
  · rintro ⟨hs1, hs2⟩
    have hs_pos : s ≠ 0 := by have := Nat.one_le_two_pow (n := 2 ^ k); omega
    refine ⟨Nat.log 2 s,
      ⟨(Nat.le_log_iff_pow_le one_lt_two hs_pos).mpr hs1,
       (Nat.log_lt_iff_lt_pow one_lt_two hs_pos).mpr hs2⟩,
      Nat.pow_log_le_self 2 hs_pos, Nat.lt_pow_succ_log_self one_lt_two s⟩
  · rintro ⟨r, ⟨hr1, hr2⟩, hs1, hs2⟩
    exact ⟨(Nat.pow_le_pow_right (by norm_num : 0 < 2) hr1).trans hs1,
      hs2.trans_le (Nat.pow_le_pow_right (by norm_num : 0 < 2) hr2)⟩

private theorem block_inv_sum_bounds (k : ℕ) :
    (2 : ℝ) ^ k / 2 ≤ ∑ s ∈ Finset.Ico (doubleExp k) (doubleExp (k + 1)), 1 / (s : ℝ) ∧
      ∑ s ∈ Finset.Ico (doubleExp k) (doubleExp (k + 1)), 1 / (s : ℝ) ≤ (2 : ℝ) ^ k := by
  rw [ico_doubleExp_eq_biUnion k, Finset.sum_biUnion]
  · have hcard : (Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1))).card = 2 ^ k := by
      rw [Nat.card_Ico, pow_succ]; omega
    refine ⟨?_, ?_⟩
    · calc
        (2 : ℝ) ^ k / 2 = (2 : ℝ) ^ k * (1 / 2) := by ring
        _ = ∑ _r ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (1 / 2 : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_cast
        _ ≤ ∑ r ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
              ∑ s ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), 1 / (s : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ (dyadic_inv_sum_bounds r).1
    · calc
        ∑ r ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
            ∑ s ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), 1 / (s : ℝ)
          ≤ ∑ _r ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ (dyadic_inv_sum_bounds r).2
        _ = (2 : ℝ) ^ k := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]; norm_cast
  · intro r₁ _ r₂ _ hr
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_Ico] at hs1 hs2
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hlt; omega
    · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hgt; omega

private theorem log_ge_block (k s : ℕ) (hs : s ∈ Finset.Ico (doubleExp k) (doubleExp (k + 1))) :
    (2 : ℝ) ^ k * Real.log 2 ≤ Real.log (s : ℝ) := by
  have hlog : Real.log ((2 : ℝ) ^ (2 ^ k)) ≤ Real.log (s : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp hs).1)
  rwa [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at hlog

private theorem log_le_block (k m : ℕ) (hm : m ∈ Finset.Ico (doubleExp k) (doubleExp (k + 1))) :
    Real.log (m : ℝ) ≤ (2 : ℝ) ^ (k + 1) * Real.log 2 := by
  have hm1 : 2 ≤ m := (two_le_doubleExp k).trans (Finset.mem_Ico.mp hm).1
  have hlog : Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 ^ (k + 1))) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp hm).2.le)
  rwa [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at hlog

private theorem mu_block_sum_le {d : ℕ} (hd : 2 ≤ d) {Λ : ℕ → ℝ}
    (hΛ : ∀ n ≥ 1, 0 < Λ n) (k : ℕ) :
    let a : ℕ → ℝ := fun s ↦ Λ s * Real.log (s : ℝ) ^ (d - 2) / (s : ℝ) ^ 2
    let b : ℕ → ℝ := fun m ↦
      meanHarmonicWeight Λ m * Real.log (m : ℝ) ^ (d - 1) / (m : ℝ) ^ 2
    ∑ m ∈ Finset.Ico (doubleExp (k + 1)) (doubleExp (k + 2)), b m ≤
      (2 * (4 : ℝ) ^ d * Real.log 2) *
        ∑ s ∈ Finset.Ico (doubleExp k) (doubleExp (k + 1)), a s := by
  intro a b
  let B₀ := Finset.Ico (doubleExp k) (doubleExp (k + 1))
  let B₁ := Finset.Ico (doubleExp (k + 1)) (doubleExp (k + 2))
  let T : ℝ := ∑ s ∈ B₀, a s
  let L : ℝ := Real.log 2
  have hL_pos : 0 < L := Real.log_pos one_lt_two
  have hs1_of_mem : ∀ s ∈ B₀, 1 ≤ s := fun s hs ↦
    (by norm_num : 1 ≤ 2).trans ((two_le_doubleExp k).trans (Finset.mem_Ico.mp hs).1)
  have hCS : (∑ s ∈ B₀, (1 : ℝ) / (s : ℝ)) ^ 2 ≤
      (∑ s ∈ B₀, Λ s / (s : ℝ) ^ 2) * (∑ s ∈ B₀, 1 / Λ s) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq B₀
      (fun s ↦ Real.sqrt (Λ s) / (s : ℝ)) (fun s ↦ 1 / Real.sqrt (Λ s))
    have hlhs : ∑ s ∈ B₀, (Real.sqrt (Λ s) / (s : ℝ)) * (1 / Real.sqrt (Λ s)) =
        ∑ s ∈ B₀, (1 : ℝ) / (s : ℝ) := Finset.sum_congr rfl fun s hs ↦ by
      have hsr : Real.sqrt (Λ s) ≠ 0 := (Real.sqrt_pos.mpr (hΛ s (hs1_of_mem s hs))).ne'
      field_simp [hsr]
    have hr1 : ∑ s ∈ B₀, (Real.sqrt (Λ s) / (s : ℝ)) ^ 2 = ∑ s ∈ B₀, Λ s / (s : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun s hs ↦ by rw [div_pow, Real.sq_sqrt (hΛ s (hs1_of_mem s hs)).le]
    have hr2 : ∑ s ∈ B₀, (1 / Real.sqrt (Λ s)) ^ 2 = ∑ s ∈ B₀, 1 / Λ s :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [div_pow, one_pow, Real.sq_sqrt (hΛ s (hs1_of_mem s hs)).le]
    rwa [hlhs, hr1, hr2] at h1
  have hT_ge : ((2 : ℝ) ^ k * L) ^ (d - 2) * ∑ s ∈ B₀, Λ s / (s : ℝ) ^ 2 ≤ T := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hpow : ((2 : ℝ) ^ k * L) ^ (d - 2) ≤ Real.log (s : ℝ) ^ (d - 2) :=
      pow_le_pow_left₀ (by positivity) (log_ge_block k s hs) (d - 2)
    have hΛ_nn : 0 ≤ Λ s := (hΛ s (hs1_of_mem s hs)).le
    calc
      ((2 : ℝ) ^ k * L) ^ (d - 2) * (Λ s / (s : ℝ) ^ 2)
        = Λ s * ((2 : ℝ) ^ k * L) ^ (d - 2) / (s : ℝ) ^ 2 := by ring
      _ ≤ Λ s * Real.log (s : ℝ) ^ (d - 2) / (s : ℝ) ^ 2 := by gcongr
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun s hs ↦ by
    have hΛ_nn : 0 ≤ Λ s := (hΛ s (hs1_of_mem s hs)).le
    have hlog_nn : 0 ≤ Real.log (s : ℝ) := Real.log_natCast_nonneg s
    positivity
  let D : ℝ := ((2 : ℝ) ^ k * L) ^ (d - 2) * ((2 : ℝ) ^ k / 2) ^ 2
  have hD_pos : 0 < D := by positivity
  have hD_le : D ≤ T * ∑ s ∈ B₀, 1 / Λ s := by
    have hinv_ge : ((2 : ℝ) ^ k / 2) ^ 2 ≤ (∑ s ∈ B₀, (1 : ℝ) / (s : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (block_inv_sum_bounds k).1 2
    have hinv_nn : 0 ≤ ∑ s ∈ B₀, 1 / Λ s := Finset.sum_nonneg fun s hs ↦
      one_div_nonneg.mpr (hΛ s (hs1_of_mem s hs)).le
    calc
      D ≤ ((2 : ℝ) ^ k * L) ^ (d - 2) *
            ((∑ s ∈ B₀, Λ s / (s : ℝ) ^ 2) * (∑ s ∈ B₀, 1 / Λ s)) :=
          mul_le_mul_of_nonneg_left (hinv_ge.trans hCS) (by positivity)
      _ = (((2 : ℝ) ^ k * L) ^ (d - 2) * ∑ s ∈ B₀, Λ s / (s : ℝ) ^ 2) *
            (∑ s ∈ B₀, 1 / Λ s) := by ring
      _ ≤ T * ∑ s ∈ B₀, 1 / Λ s := mul_le_mul_of_nonneg_right hT_ge hinv_nn
  have hb_pt : ∀ m ∈ B₁, b m ≤ ((4 : ℝ) ^ d * L * T / (2 : ℝ) ^ k) * (1 / (m : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (by norm_num : 1 ≤ 2).trans ((two_le_doubleExp (k + 1)).trans
      (Finset.mem_Ico.mp hm).1)
    have hS_pos := inv_sum_pos_of_pos hΛ hm1
    have hS_ge : ∑ s ∈ B₀, 1 / Λ s ≤ ∑ s ∈ Finset.Icc 1 m, 1 / Λ s :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ Finset.mem_Icc.mpr
        ⟨hs1_of_mem s hs, (Finset.mem_Ico.mp hs).2.le.trans (Finset.mem_Ico.mp hm).1⟩)
        fun s hs _ ↦ one_div_nonneg.mpr (hΛ s (Finset.mem_Icc.mp hs).1).le
    have hmu_le : meanHarmonicWeight Λ m ≤ (m : ℝ) * T / D := by
      rw [meanHarmonicWeight_def, le_div_iff₀ hD_pos, div_mul_eq_mul_div, div_le_iff₀ hS_pos]
      have hD_le_m := hD_le.trans (mul_le_mul_of_nonneg_left hS_ge hT_nn)
      calc
        (m : ℝ) * D ≤ (m : ℝ) * (T * ∑ s ∈ Finset.Icc 1 m, 1 / Λ s) :=
          mul_le_mul_of_nonneg_left hD_le_m (Nat.cast_nonneg m)
        _ = (m : ℝ) * T * ∑ s ∈ Finset.Icc 1 m, 1 / Λ s := by ring
    have hlog_m : Real.log (m : ℝ) ^ (d - 1) ≤ ((2 : ℝ) ^ (k + 2) * L) ^ (d - 1) :=
      pow_le_pow_left₀ (Real.log_natCast_nonneg m) (log_le_block (k + 1) m hm) (d - 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hcalc : ((m : ℝ) * T / D) * (((2 : ℝ) ^ (k + 2) * L) ^ (d - 1)) / (m : ℝ) ^ 2 =
        ((4 : ℝ) ^ d * L * T / (2 : ℝ) ^ k) * (1 / (m : ℝ)) := by
      dsimp [D]
      have hpow_d : ((2 : ℝ) ^ k) ^ (d - 2) * ((2 : ℝ) ^ k) ^ 2 = ((2 : ℝ) ^ k) ^ (d - 1) *
          (2 : ℝ) ^ k := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      have hL_eq : L ^ (d - 1) = L ^ (d - 2) * L := by
        conv_lhs => rw [show d - 1 = d - 2 + 1 by omega, pow_succ]
      have h4_eq : (4 : ℝ) ^ d = 4 * (4 : ℝ) ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      rw [mul_pow, mul_pow, div_pow, show (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k by ring,
        mul_pow, hL_eq, h4_eq,
        show ((2 : ℝ) ^ k) ^ (d - 2) * L ^ (d - 2) * (((2 : ℝ) ^ k) ^ 2 / (2 : ℝ) ^ 2) =
          (((2 : ℝ) ^ k) ^ (d - 2) * ((2 : ℝ) ^ k) ^ 2) * L ^ (d - 2) / 4 by ring, hpow_d]
      field_simp [hL_pos.ne', hm_pos.ne']
    calc
      b m = meanHarmonicWeight Λ m * Real.log (m : ℝ) ^ (d - 1) / (m : ℝ) ^ 2 := rfl
      _ ≤ ((m : ℝ) * T / D) * (((2 : ℝ) ^ (k + 2) * L) ^ (d - 1)) / (m : ℝ) ^ 2 := by
          have hmu_nn := (meanHarmonicWeight_pos_of_pos hΛ hm1).le
          have hlog_nn : 0 ≤ Real.log (m : ℝ) ^ (d - 1) :=
            pow_nonneg (Real.log_natCast_nonneg m) _
          gcongr
      _ = ((4 : ℝ) ^ d * L * T / (2 : ℝ) ^ k) * (1 / (m : ℝ)) := hcalc
  calc
    ∑ m ∈ B₁, b m
      ≤ ∑ m ∈ B₁, ((4 : ℝ) ^ d * L * T / (2 : ℝ) ^ k) * (1 / (m : ℝ)) :=
        Finset.sum_le_sum hb_pt
    _ = ((4 : ℝ) ^ d * L * T / (2 : ℝ) ^ k) * ∑ m ∈ B₁, (1 / (m : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((4 : ℝ) ^ d * L * T / (2 : ℝ) ^ k) * (2 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (block_inv_sum_bounds (k + 1)).2 (by positivity)
    _ = (2 * (4 : ℝ) ^ d * L) * T := by
        rw [pow_succ]
        have h2p : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h2p]

/-- **Mean Harmonic Weight Summability Transfer** (proved under standard Lean axioms only):
for any $d \ge 2$ and any positive sequence $\Lambda = \{\lambda_n\}_{n=1}^\infty$, if
$\sum_{n=1}^\infty \lambda_n \log^{d-2} n / n^2 < \infty$, then the mean harmonic weights
$\mu_m = m / \sum_{s=1}^m \lambda_s^{-1}$ satisfy
$\sum_{m=1}^\infty \mu_m \log^{d-1} m / m^2 < \infty$, without assuming monotonicity of
$\lambda_n / n$. -/
theorem mu_summable_of_lambda_summable {d : ℕ} (hd : 2 ≤ d) {Λ : ℕ → ℝ}
    (hΛ : ∀ n ≥ 1, 0 < Λ n)
    (hsum : Summable (fun n : ℕ ↦
      Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2)) :
    Summable (fun m : ℕ ↦
      meanHarmonicWeight Λ (m + 1) * Real.log ((m + 1 : ℕ) : ℝ) ^ (d - 1) /
        ((m + 1 : ℕ) : ℝ) ^ 2) := by
  let a : ℕ → ℝ := fun s ↦ Λ s * Real.log (s : ℝ) ^ (d - 2) / (s : ℝ) ^ 2
  let b : ℕ → ℝ := fun m ↦
    meanHarmonicWeight Λ m * Real.log (m : ℝ) ^ (d - 1) / (m : ℝ) ^ 2
  let C : ℝ := 2 * (4 : ℝ) ^ d * Real.log 2
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have ha_nn : ∀ s ≥ 1, 0 ≤ a s := fun s hs ↦ by
    have := (hΛ s hs).le; have := Real.log_natCast_nonneg s; dsimp [a]; positivity
  have hb_nn : ∀ m ≥ 1, 0 ≤ b m := fun m hm ↦ by
    have := (meanHarmonicWeight_pos_of_pos hΛ hm).le
    have := Real.log_natCast_nonneg m; dsimp [b]; positivity
  have hind : ∀ N : ℕ,
      ∑ m ∈ Finset.Ico (doubleExp 1) (doubleExp (N + 1)), b m ≤
        C * ∑ s ∈ Finset.Ico (doubleExp 0) (doubleExp N), a s := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [← Finset.sum_Ico_consecutive b (doubleExp_strictMono.monotone (by omega : 1 ≤ N + 1))
          (doubleExp_strictMono.monotone (by omega : N + 1 ≤ N + 2)),
        ← Finset.sum_Ico_consecutive a (doubleExp_strictMono.monotone (Nat.zero_le N))
          (doubleExp_strictMono.monotone (Nat.le_succ N)), mul_add]
      exact add_le_add ih (mu_block_sum_le hd hΛ N)
  let B : ℝ := (∑ m ∈ Finset.Ico 1 (doubleExp 1), b m) + C * ∑' n : ℕ, a (n + 1)
  refine summable_of_sum_range_le (c := B) (fun m ↦ hb_nn (m + 1) (Nat.succ_pos m)) fun N ↦ ?_
  have h1_le : 1 ≤ doubleExp 1 := (by norm_num : 1 ≤ 4).trans_eq doubleExp_one.symm
  have h0_ge : 1 ≤ doubleExp 0 := (by norm_num : 1 ≤ 2).trans_eq doubleExp_zero.symm
  have htail_le : ∑ s ∈ Finset.Ico (doubleExp 0) (doubleExp N), a s ≤ ∑' n : ℕ, a (n + 1) := by
    have h1 : ∑ s ∈ Finset.Ico (doubleExp 0) (doubleExp N), a s ≤
        ∑ s ∈ Finset.Ico 1 (doubleExp N), a s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h0_ge le_rfl)
        fun s hs _ ↦ ha_nn s (Finset.mem_Ico.mp hs).1
    have hde_pos : 1 ≤ doubleExp N := h0_ge.trans (doubleExp_strictMono.monotone (Nat.zero_le N))
    have h2 : ∑ s ∈ Finset.Ico 1 (doubleExp N), a s =
        ∑ n ∈ Finset.range (doubleExp N - 1), a (n + 1) := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add']; simp [Nat.sub_add_cancel hde_pos]
    rw [h2] at h1
    exact h1.trans (hsum.sum_le_tsum _ fun n _ ↦ ha_nn (n + 1) (Nat.succ_pos n))
  calc
    ∑ m ∈ Finset.range N, b (m + 1) = ∑ m ∈ Finset.Ico 1 (N + 1), b m := by
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add']
    _ ≤ ∑ m ∈ Finset.Ico 1 (doubleExp (N + 1)), b m :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right
            ((succ_le_doubleExp N).trans (doubleExp_strictMono.monotone (Nat.le_succ N))))
          fun m hm _ ↦ hb_nn m (Finset.mem_Ico.mp hm).1
    _ = (∑ m ∈ Finset.Ico 1 (doubleExp 1), b m) +
          ∑ m ∈ Finset.Ico (doubleExp 1) (doubleExp (N + 1)), b m :=
        (Finset.sum_Ico_consecutive b h1_le (doubleExp_strictMono.monotone (by omega))).symm
    _ ≤ (∑ m ∈ Finset.Ico 1 (doubleExp 1), b m) +
          C * ∑ s ∈ Finset.Ico (doubleExp 0) (doubleExp N), a s :=
        add_le_add le_rfl (hind N)
    _ ≤ B := add_le_add le_rfl (mul_le_mul_of_nonneg_left htail_le hC_nn)

/-! ## Theorem 3(a) and Corollary 2(a) -/

/-- **Theorem 3(a)** (`main.tex`, lines 532–539, `\label{t3}`):
for any $d \ge 2$ and proper weight sequence $\Lambda = \{\lambda_n\}_{n=1}^\infty$, if
$\sum_{n=1}^\infty \lambda_n \log^{d-2} n / n^2 < \infty$, then $PBV_\Lambda$ is a class of
convergence on $T^d$. -/
theorem theorem_3_a {d : ℕ} (hd : 2 ≤ d) {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hsum : Summable (fun n : ℕ ↦
      Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2)) :
    IsClassOfConvergence (torusClass (PBVLambda d Λ)) := by
  have hmu := mu_summable_of_lambda_summable hd (fun _ hn ↦ hΛ.pos hn) hsum
  have hsub : torusClass (PBVLambda d Λ) ⊆ torusClass (CVH d) := fun f hf ↦ by
    rw [mem_torusClass_iff] at hf ⊢
    exact ⟨pbvLambda_subset_cvH_of_mu_summable hd hΛ hmu hf.1, hf.2⟩
  exact isClassOfConvergence_mono hsub (theorem_B (by omega : 1 ≤ d))

private theorem summable_one_div_nat_mul_log_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) * Real.log (n : ℝ) ^ (1 + ε))) := by
  let f : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) * Real.log (n : ℝ) ^ (1 + ε))
  have hnn : 0 ≤ᶠ[atTop] f := Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ by
    have : (0 : ℝ) < (n : ℝ) := by positivity
    have := Real.log_natCast_nonneg n; dsimp [f]; positivity⟩
  have hmono : ∀ᶠ k in atTop, f (k + 1) ≤ f k := Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ by
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hpow_le : Real.log (k : ℝ) ^ (1 + ε) ≤ Real.log ((k + 1 : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow hlog_pos.le
        (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)) (by linarith)
    exact one_div_le_one_div_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hlog_pos _))
      (mul_le_mul (by exact_mod_cast Nat.le_succ k) hpow_le (by positivity) (by positivity))⟩
  refine (summable_condensed_iff_of_eventually_nonneg hnn hmono).mp ?_
  rw [← summable_nat_add_iff 1]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbase : Summable (fun k : ℕ ↦
      (Real.log 2 ^ (1 + ε))⁻¹ * (((k + 1 : ℕ) : ℝ) ^ (1 + ε))⁻¹) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith))).mul_left _
  refine hbase.congr fun k ↦ ?_
  have h2k : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by norm_cast
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  dsimp [f]
  rw [h2k, Real.log_pow, Real.mul_rpow hk_pos.le hlog2_pos.le]
  field_simp [h2k_pos.ne', (Real.rpow_pos_of_pos hk_pos (1 + ε)).ne',
    (Real.rpow_pos_of_pos hlog2_pos (1 + ε)).ne']

private theorem one_le_log_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    simpa using inv_le_of_inv_le₀ (by norm_num) h1
  have hexp1 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
    calc (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by gcongr
      _ = 4 := by norm_num
  exact (Real.le_log_iff_exp_le (by positivity)).mpr (hexp1.trans (by exact_mod_cast hn))

/-- **Corollary 2(a)** (`main.tex`, lines 673–679):
for every dimension $d \ge 1$, every $\varepsilon > 0$, and every proper weight sequence $\Lambda$
eventually equal to $n / \log^{d - 1 + \varepsilon} n$, the class $PBV_\Lambda$ is a class of
convergence on $T^d$. -/
theorem corollary_2_a {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hΛ_eq : ∃ N₀ : ℕ, ∀ n ≥ N₀, Λ n = (n : ℝ) / Real.log (n : ℝ) ^ ((d : ℝ) - 1 + ε)) :
    IsClassOfConvergence (torusClass (PBVLambda d Λ)) := by
  rcases hΛ_eq with ⟨N₀, hN₀⟩
  rcases eq_or_lt_of_le hd with rfl | hd2
  · let M : ℕ := max N₀ 4
    let C : ℝ := 1 + ∑ r ∈ Finset.range (M + 1), |Λ r|
    have hC_ge : 1 ≤ C := by
      linarith [Finset.sum_nonneg (s := Finset.range (M + 1)) (fun r _ ↦ abs_nonneg (Λ r))]
    have hsub_pbv : PBVLambda 1 Λ ⊆ PBVLambda 1 harmonicSeq := by
      refine pbvLambda_subset_of_le (C := C)
        (fun s hs ↦ abs_pos.mpr (hΛ.pos hs).ne') fun s hs ↦ ?_
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      change |Λ s| ≤ C * |LambdaVariation.harmonicSeq s|
      rw [abs_of_pos (hΛ.pos hs), LambdaVariation.harmonicSeq_apply, abs_of_pos hs_pos]
      by_cases hsM : M ≤ s
      · have hpow1 : 1 ≤ Real.log (s : ℝ) ^ ε :=
          Real.one_le_rpow (one_le_log_of_four_le ((le_max_right N₀ 4).trans hsM)) hε.le
        have heq : Λ s = (s : ℝ) / Real.log (s : ℝ) ^ ε := by
          simpa using hN₀ s ((le_max_left N₀ 4).trans hsM)
        have hle_s : Λ s ≤ (s : ℝ) := by rw [heq]; exact div_le_self hs_pos.le hpow1
        exact hle_s.trans (le_mul_of_one_le_left hs_pos.le hC_ge)
      · have hle_sum : Λ s ≤ ∑ r ∈ Finset.range (M + 1), |Λ r| := (le_abs_self _).trans
          (Finset.single_le_sum (f := fun r ↦ |Λ r|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_range.mpr (by omega)))
        exact (by linarith : Λ s ≤ C).trans
          (le_mul_of_one_le_right (by linarith) (by exact_mod_cast hs))
    have hpbv_eq : PBVLambda 1 harmonicSeq ⊆ BVH 1 := fun f hf ↦ by
      rw [mem_pbvLambda_iff_forall] at hf; rw [mem_bvH_iff, mem_bvLambda_iff_forall_nonempty]
      intro α hα
      have hα0 : α = {0} := by
        ext i; rw [Finset.mem_singleton, Subsingleton.elim i 0]
        exact ⟨fun _ ↦ rfl, fun _ ↦ by obtain ⟨j, hj⟩ := hα; rwa [Subsingleton.elim 0 j]⟩
      rw [hα0]; exact hf 0
    have hsub : torusClass (PBVLambda 1 Λ) ⊆ torusClass (BVH 1) := fun f hf ↦ by
      rw [mem_torusClass_iff] at hf ⊢; exact ⟨hpbv_eq (hsub_pbv hf.1), hf.2⟩
    exact isClassOfConvergence_mono hsub (theorem_WS (Or.inl rfl))
  · have hd2' : 2 ≤ d := hd2
    let M : ℕ := max N₀ 2
    have hbase : Summable (fun n : ℕ ↦
        1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ^ (1 + ε))) :=
      (summable_nat_add_iff 1).mpr (summable_one_div_nat_mul_log_rpow hε)
    have hsum : Summable (fun n : ℕ ↦
        Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← summable_nat_add_iff M] at hbase ⊢
      refine hbase.congr fun n ↦ ?_
      have hnM : M ≤ n + M := Nat.le_add_left M n
      have hN0 : N₀ ≤ n + M + 1 := (le_max_left N₀ 2).trans (hnM.trans (Nat.le_succ _))
      have h2 : 2 ≤ n + M + 1 := (le_max_right N₀ 2).trans (hnM.trans (Nat.le_succ _))
      have hlog_pos : 0 < Real.log ((n + M + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + M + 1))
      have hexp : (d : ℝ) - 1 + ε = ((d - 2 : ℕ) : ℝ) + (1 + ε) := by
        have : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub hd2']; norm_num
        linarith
      have hsplit : Real.log ((n + M + 1 : ℕ) : ℝ) ^ ((d : ℝ) - 1 + ε) =
          Real.log ((n + M + 1 : ℕ) : ℝ) ^ (d - 2) *
            Real.log ((n + M + 1 : ℕ) : ℝ) ^ (1 + ε) := by
        rw [hexp, Real.rpow_add hlog_pos, Real.rpow_natCast]
      rw [hN₀ (n + M + 1) hN0, hsplit]
      field_simp [(pow_pos hlog_pos (d - 2)).ne',
        (Real.rpow_pos_of_pos hlog_pos (1 + ε)).ne',
        (by positivity : ((n + M + 1 : ℕ) : ℝ) ≠ 0)]
    exact theorem_3_a hd2' hΛ hsum

private theorem log_pow_ratio_le_succ {p : ℝ} (hp : 0 < p) {n : ℕ}
    (hn4 : 4 ≤ n) (hlog : max (2 * p) 2 ≤ Real.log (n : ℝ)) :
    (n : ℝ) / Real.log (n : ℝ) ^ p ≤
      ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [le_max_right (2 * p) 2]
  have hlog1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
    hlog_pos.trans_le (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n))
  have hlog_step : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    have : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)]
  have hratio_le :
      Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) ≤ 1 + 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [div_le_iff₀ hlog_pos]
    calc Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 / (n : ℝ) := by linarith
      _ = (1 + 1 / ((n : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ) := by
          field_simp [hlog_pos.ne', hn_pos.ne']
  let u : ℝ := p / ((n : ℝ) * Real.log (n : ℝ))
  have hu_le : 2 * u ≤ 1 / (n : ℝ) := by
    dsimp [u]
    calc 2 * (p / ((n : ℝ) * Real.log (n : ℝ))) = (2 * p / Real.log (n : ℝ)) * (1 / (n : ℝ)) := by
          ring
      _ ≤ 1 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right
          ((div_le_one hlog_pos).mpr ((le_max_left (2 * p) 2).trans hlog)) (by positivity)
      _ = 1 / (n : ℝ) := one_mul _
  have hu_half : u ≤ 1 / 2 := by
    have h1n : 1 / (n : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn4)
    linarith
  have hexp_u : Real.exp u ≤ 1 + 2 * u := by
    have h1u_pos : 0 < 1 - u := by linarith
    have hneg : 1 - u ≤ (Real.exp u)⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-u)]
    have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [← inv_inv (Real.exp u)]; exact inv_anti₀ h1u_pos hneg
    have hinv2 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
      rw [inv_eq_one_div, div_le_iff₀ h1u_pos]
      have : (1 + 2 * u) * (1 - u) = 1 + u * (1 - 2 * u) := by ring
      rw [this]; have : 0 ≤ u := by dsimp [u]; positivity
      nlinarith
    exact hinv.trans hinv2
  have hrpow_le : (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) ^ p ≤
      ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    calc (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) ^ p
        ≤ (1 + 1 / ((n : ℝ) * Real.log (n : ℝ))) ^ p :=
          Real.rpow_le_rpow (div_nonneg hlog1_pos.le hlog_pos.le) hratio_le hp.le
      _ ≤ (Real.exp (1 / ((n : ℝ) * Real.log (n : ℝ)))) ^ p := Real.rpow_le_rpow (by positivity)
          (by linarith [Real.add_one_le_exp (1 / ((n : ℝ) * Real.log (n : ℝ)))]) hp.le
      _ = Real.exp u := by rw [← Real.exp_mul]; congr 1; dsimp [u]; ring
      _ ≤ 1 + 2 * u := hexp_u
      _ ≤ 1 + 1 / (n : ℝ) := by linarith
      _ = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by push_cast; field_simp [hn_pos.ne']
  rw [Real.div_rpow hlog1_pos.le hlog_pos.le] at hrpow_le
  have hp1 : 0 < Real.log (n : ℝ) ^ p := Real.rpow_pos_of_pos hlog_pos p
  rw [div_le_div_iff₀ hp1 (Real.rpow_pos_of_pos hlog1_pos p)]
  rw [div_le_div_iff₀ hp1 hn_pos] at hrpow_le
  nlinarith

/-- Non-vacuity existence theorem for `corollary_2_a`: for every $d \ge 1$ and $\varepsilon > 0$,
there exists a proper weight sequence $\Lambda$ satisfying `IsProperLambdaSeq Λ` that eventually
equals $n / \log^{d - 1 + \varepsilon} n$. -/
theorem exists_properLambdaSeq_log_pow_eps (d : ℕ) {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) :
    ∃ Λ : ℕ → ℝ, IsProperLambdaSeq Λ ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, Λ n = (n : ℝ) / Real.log (n : ℝ) ^ ((d : ℝ) - 1 + ε) := by
  let p : ℝ := (d : ℝ) - 1 + ε
  have hp : 0 < p := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [p]; linarith
  let g : ℝ → ℝ := fun x ↦ x / Real.log x ^ p
  have hlow : ∀ x : ℝ, 2 ≤ x → x ^ (1 / 2 : ℝ) / (2 * p) ^ p ≤ g x := fun x hx ↦ by
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    let δ : ℝ := 1 / (2 * p)
    have hlog_le' : Real.log x ≤ (2 * p) * x ^ δ := by
      have h1 := Real.log_le_rpow_div hx_pos.le (by positivity : 0 < δ)
      have : x ^ δ / δ = (2 * p) * x ^ δ := by dsimp [δ]; rw [div_div_eq_mul_div, div_one, mul_comm]
      linarith
    have hpow_le : Real.log x ^ p ≤ (2 * p) ^ p * x ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog_pos.le hlog_le' hp.le
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx_pos.le] at h1
      rwa [show δ * p = 1 / 2 by dsimp [δ]; field_simp [hp.ne']] at h1
    dsimp [g]
    rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlog_pos p)]
    calc x ^ (1 / 2 : ℝ) * Real.log x ^ p
        ≤ x ^ (1 / 2 : ℝ) * ((2 * p) ^ p * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) * (2 * p) ^ p := by ring
      _ = x * (2 * p) ^ p := by rw [← Real.rpow_add hx_pos]; norm_num
  have hgtend : Tendsto (fun n : ℕ ↦ g (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop
      (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ hlow (n : ℝ) (by exact_mod_cast hn)⟩)
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const (by positivity))
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (Real.exp (max (2 * p) 2))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hgtend.eventually_ge_atTop 2)
  let N₀ : ℕ := max 4 (max N₁ N₂)
  let Λ : ℕ → ℝ := fun n ↦ if n < N₀ then 3 / 2 else g (n : ℝ)
  have hN₀_ge4 : 4 ≤ N₀ := le_max_left _ _
  have hlog_ge : ∀ n ≥ N₀, max (2 * p) 2 ≤ Real.log (n : ℝ) := fun n hn ↦
    (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < n))).mpr
      (hN₁.trans (by exact_mod_cast ((le_max_left N₁ N₂).trans (le_max_right 4 _)).trans hn))
  have hΛ_step : ∀ n ≥ 1, Λ n ≤ Λ (n + 1) := fun n _ ↦ by
    by_cases h1 : n + 1 < N₀
    · simp [Λ, show n < N₀ by omega, h1]
    · by_cases h0 : n < N₀
      · have hge2 : 2 ≤ g (N₀ : ℝ) := hN₂ N₀ ((le_max_right N₁ N₂).trans (le_max_right 4 _))
        simp only [Λ, h0, ↓reduceIte, show n + 1 = N₀ by omega, lt_self_iff_false]
        linarith
      · have hn_ge : N₀ ≤ n := Nat.le_of_not_lt h0
        simp only [Λ, h0, h1, ↓reduceIte, g]
        exact log_pow_ratio_le_succ hp (hN₀_ge4.trans hn_ge) (hlog_ge n hn_ge)
  refine ⟨Λ, (isProperLambdaSeq_iff Λ).mpr
      ⟨?_, monotoneOn_nat_Ici_of_le_succ hΛ_step, ?_⟩, N₀, fun n hn ↦ ?_⟩
  · simp only [Λ, show 1 < N₀ by omega, ↓reduceIte]; norm_num
  · exact hgtend.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ by
      simp [Λ, Nat.not_lt.mpr hn]⟩)
  · simp [Λ, Nat.not_lt.mpr hn, g, p]

end Papers.arxiv_1210_4440

end
end
