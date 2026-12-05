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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_1210_4440.Defs
public import Papers.arxiv_1210_4440.MuVariationRearrangement

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Counterexample Weight Sequence for the Literal Two-Dimensional Theorem 3(b)

This module constructs an explicit dyadically piecewise constant weight sequence
`counterexampleLambda : ℕ → ℝ` using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for U. Goginava and A. Sahakian, *"On the convergence of multiple Fourier series of
functions of bounded partial generalized variation"* (`arXiv:1210.4440v1`), satisfying:

* `isProperLambdaSeq_counterexampleLambda`: `counterexampleLambda` is a proper weight sequence.
* `counterexampleLambda_bigO_sq`: `λ_n / n = O(λ_{⌊n^2⌋} / ⌊n^2⌋)` as `n → ∞`.
* `not_summable_counterexampleLambda_div_sq`: `∑_{n=1}^\infty λ_n / n^2 = ∞`.
* `summable_meanHarmonicWeight_counterexampleLambda_log5`:
  `∑_{m=1}^\infty μ_m (1 + log m)^5 / m^2 < ∞`, where `μ_m = m / ∑_{s=1}^m λ_s⁻¹`.
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset LambdaVariation Asymptotics

/-! ## Dyadic Scale, Block Index, Denominator, and Weight Sequence -/

/-- Super-exponentially growing dyadic scale indices `2^(12 * 3^r)` separating the flat-valley
blocks of the counterexample weight sequence. -/
def ceScale (r : ℕ) : ℕ :=
  2 ^ (12 * 3 ^ r)

theorem ceScale_def (r : ℕ) : ceScale r = 2 ^ (12 * 3 ^ r) := by
  rfl

/-- Active block index `r ≥ 1` with `ceScale r ≤ k < ceScale (r + 1)` for `k ≥ ceScale 1`. -/
def ceBlockIdx (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter (fun r ↦ ceScale r ≤ k)).sup id

theorem ceBlockIdx_def (k : ℕ) :
    ceBlockIdx k = ((Finset.Icc 1 k).filter (fun r ↦ ceScale r ≤ k)).sup id := by
  rfl

/-- Dyadic denominator `d_k` controlling `counterexampleLambda n = 2^k / d_k` on
`[2^k, 2^(k + 1))`. -/
def ceDenom (k : ℕ) : ℝ :=
  if k < 1024 then
    1 / 2
  else if k < ceScale 1 then
    min ((k : ℝ) ^ 12) (((k : ℝ) / 1024) ^ 24 / 2)
  else
    min ((k : ℝ) ^ 12) ((k : ℝ) ^ 24 / ((ceScale (ceBlockIdx k) : ℝ) ^ 23))

theorem ceDenom_def (k : ℕ) :
    ceDenom k =
      if k < 1024 then
        1 / 2
      else if k < ceScale 1 then
        min ((k : ℝ) ^ 12) (((k : ℝ) / 1024) ^ 24 / 2)
      else
        min ((k : ℝ) ^ 12) ((k : ℝ) ^ 24 / ((ceScale (ceBlockIdx k) : ℝ) ^ 23)) := by
  rfl

/-- Concrete dyadically piecewise constant weight sequence `λ_n` separating the two-dimensional
ratio growth condition from the summability of `λ_n / n^2` while keeping `PBV_Λ(T^2) ⊆ CV_H(T^2)`.
-/
def counterexampleLambda (n : ℕ) : ℝ :=
  if n = 0 then 1 else (2 : ℝ) ^ (Nat.log 2 n) / ceDenom (Nat.log 2 n)

theorem counterexampleLambda_def (n : ℕ) :
    counterexampleLambda n =
      if n = 0 then 1 else (2 : ℝ) ^ (Nat.log 2 n) / ceDenom (Nat.log 2 n) := by
  rfl

theorem counterexampleLambda_eq_of_log {n : ℕ} (hn : 1 ≤ n) :
    counterexampleLambda n = (2 : ℝ) ^ (Nat.log 2 n) / ceDenom (Nat.log 2 n) := by
  rw [counterexampleLambda_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-! ## Properties of `ceScale` and `ceBlockIdx` -/

private theorem ceScale_one : ceScale 1 = 2 ^ 36 := by
  simp [ceScale_def]

private theorem ceScale_succ (r : ℕ) : ceScale (r + 1) = ceScale r ^ 3 := by
  rw [ceScale_def, ceScale_def, ← pow_mul]
  congr 1
  ring

private theorem le_twelve_mul_three_pow (r : ℕ) : r ≤ 12 * 3 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have hpow : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
    rw [pow_succ]
    omega

private theorem two_pow_le_ceScale (r : ℕ) : 2 ^ r ≤ ceScale r := by
  rw [ceScale_def]
  exact Nat.pow_le_pow_right (by norm_num) (le_twelve_mul_three_pow r)

private theorem lt_ceScale (r : ℕ) : r < ceScale r :=
  lt_of_lt_of_le Nat.lt_two_pow_self (two_pow_le_ceScale r)

private theorem ceScale_ge_pow12 (r : ℕ) : 2 ^ 12 ≤ ceScale r := by
  rw [ceScale_def]
  have hpow : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem ceScale_pos (r : ℕ) : 0 < ceScale r :=
  lt_of_lt_of_le (by norm_num) (ceScale_ge_pow12 r)

private theorem ceScale_pos_real (r : ℕ) : (0 : ℝ) < (ceScale r : ℝ) := by
  exact_mod_cast ceScale_pos r

private theorem two_mul_ceScale_lt_succ (r : ℕ) : 2 * ceScale r < ceScale (r + 1) := by
  rw [ceScale_succ]
  have h2 : 2 < ceScale r := lt_of_lt_of_le (by norm_num) (ceScale_ge_pow12 r)
  have hpos : 0 < ceScale r := ceScale_pos r
  have hmul : 2 * ceScale r < ceScale r * ceScale r := Nat.mul_lt_mul_of_pos_right h2 hpos
  have hcube : ceScale r * ceScale r ≤ ceScale r ^ 3 := by
    calc
      ceScale r * ceScale r = ceScale r * ceScale r * 1 := (mul_one _).symm
      _ ≤ ceScale r * ceScale r * ceScale r := Nat.mul_le_mul_left _ hpos
      _ = ceScale r ^ 3 := by ring
  exact lt_of_lt_of_le hmul hcube

private theorem ceScale_strictMono : StrictMono ceScale :=
  strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (by omega) (two_mul_ceScale_lt_succ r)

private theorem ceScale_ge_pow36 {r : ℕ} (hr : 1 ≤ r) : 2 ^ 36 ≤ ceScale r := by
  rw [← ceScale_one]
  exact ceScale_strictMono.monotone hr

private theorem ceScale_even (r : ℕ) : 2 * (ceScale r / 2) = ceScale r := by
  have hpos : 1 ≤ 12 * 3 ^ r := by
    have := Nat.one_le_pow r 3 (by norm_num)
    omega
  exact Nat.mul_div_cancel' (by rw [ceScale_def]; exact dvd_pow_self 2 (by omega))

private theorem two_pow_succ_sub (k : ℕ) : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
  rw [pow_succ]
  omega

private theorem ceBlockIdx_eq_of_mem {r k : ℕ} (hr : 1 ≤ r) (hlo : ceScale r ≤ k)
    (hhi : k < ceScale (r + 1)) : ceBlockIdx k = r := by
  rw [ceBlockIdx_def]
  apply le_antisymm
  · refine Finset.sup_le fun r' hr' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr'
    have hlt : ceScale r' < ceScale (r + 1) := lt_of_le_of_lt hr'.2 hhi
    have : r' < r + 1 := ceScale_strictMono.lt_iff_lt.mp hlt
    change r' ≤ r
    omega
  · have hmem : r ∈ (Finset.Icc 1 k).filter (fun s ↦ ceScale s ≤ k) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hr, le_trans (lt_ceScale r).le hlo⟩, hlo⟩
    exact Finset.le_sup (f := id) hmem

private theorem ceBlockIdx_spec {k : ℕ} (hk : ceScale 1 ≤ k) :
    1 ≤ ceBlockIdx k ∧ ceScale (ceBlockIdx k) ≤ k ∧ k < ceScale (ceBlockIdx k + 1) := by
  set S : Finset ℕ := (Finset.Icc 1 k).filter (fun r ↦ ceScale r ≤ k)
  have h1 : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, le_trans (lt_ceScale 1).le hk⟩, hk⟩
  have hsup_mem : S.sup id ∈ S := by
    obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_sup S ⟨1, h1⟩ id
    simpa [hreq] using hr
  have hge1 : 1 ≤ ceBlockIdx k := by
    rw [ceBlockIdx_def]
    exact Finset.le_sup (f := id) h1
  have hle : ceScale (ceBlockIdx k) ≤ k := by
    rw [ceBlockIdx_def]
    exact (Finset.mem_filter.mp hsup_mem).2
  have hlt : k < ceScale (ceBlockIdx k + 1) := by
    by_contra hcontra
    push Not at hcontra
    have hmem : ceBlockIdx k + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, le_trans (lt_ceScale _).le hcontra⟩, hcontra⟩
    have hle' : ceBlockIdx k + 1 ≤ ceBlockIdx k := by
      rw [ceBlockIdx_def]
      exact Finset.le_sup (f := id) hmem
    omega
  exact ⟨hge1, hle, hlt⟩

/-! ## Elementary Bounds on `ceDenom` -/

private theorem ceDenom_of_lt1024 {k : ℕ} (h : k < 1024) : ceDenom k = 1 / 2 := by
  rw [ceDenom_def]
  exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc

private theorem ceDenom_of_mid {k : ℕ} (h1 : 1024 ≤ k) (h2 : k < ceScale 1) :
    ceDenom k = min ((k : ℝ) ^ 12) (((k : ℝ) / 1024) ^ 24 / 2) := by
  rw [ceDenom_def]
  split_ifs <;> first | rfl | omega

private theorem ceDenom_of_ge_scale1 {k : ℕ} (h : ceScale 1 ≤ k) :
    ceDenom k = min ((k : ℝ) ^ 12) ((k : ℝ) ^ 24 / ((ceScale (ceBlockIdx k) : ℝ) ^ 23)) := by
  have h1024 : 1024 ≤ ceScale 1 := by rw [ceScale_one]; norm_num
  rw [ceDenom_def]
  split_ifs <;> first | rfl | omega

private theorem half_le_ceDenom (k : ℕ) : (1 / 2 : ℝ) ≤ ceDenom k := by
  rw [ceDenom_def]
  split_ifs with h1 h2
  · exact le_rfl
  · have hk1024 : (1024 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1024 ≤ k by omega)
    refine le_min ?_ ?_
    · have hpow : (1 : ℝ) ≤ (k : ℝ) ^ 12 := one_le_pow₀ (by linarith)
      linarith
    · have hdiv : (1 : ℝ) ≤ (k : ℝ) / 1024 := (one_le_div (by norm_num)).mpr hk1024
      have hpow : (1 : ℝ) ≤ ((k : ℝ) / 1024) ^ 24 := one_le_pow₀ hdiv
      linarith
  · have hspec := ceBlockIdx_spec (by omega : ceScale 1 ≤ k)
    have hsc_pos : (1 : ℝ) ≤ (ceScale (ceBlockIdx k) : ℝ) := by
      exact_mod_cast le_trans (by norm_num : 1 ≤ 2 ^ 12) (ceScale_ge_pow12 (ceBlockIdx k))
    have hsc_le : (ceScale (ceBlockIdx k) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hspec.2.1
    refine le_min ?_ ?_
    · have hpow : (1 : ℝ) ≤ (k : ℝ) ^ 12 := one_le_pow₀ (le_trans hsc_pos hsc_le)
      linarith
    · have hsc0 : (0 : ℝ) < (ceScale (ceBlockIdx k) : ℝ) := ceScale_pos_real _
      have hratio : (ceScale (ceBlockIdx k) : ℝ) ≤
          (k : ℝ) ^ 24 / (ceScale (ceBlockIdx k) : ℝ) ^ 23 := by
        rw [le_div_iff₀ (pow_pos hsc0 23)]
        calc
          (ceScale (ceBlockIdx k) : ℝ) * (ceScale (ceBlockIdx k) : ℝ) ^ 23
              = (ceScale (ceBlockIdx k) : ℝ) ^ 24 := by ring
          _ ≤ (k : ℝ) ^ 24 := pow_le_pow_left₀ hsc0.le hsc_le 24
      linarith

private theorem ceDenom_pos (k : ℕ) : 0 < ceDenom k :=
  lt_of_lt_of_le (by norm_num) (half_le_ceDenom k)

private theorem ceDenom_le_pow12 (k : ℕ) : ceDenom k ≤ ((k + 1 : ℕ) : ℝ) ^ 12 := by
  rw [ceDenom_def]
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  split_ifs
  · have hpow : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 12 := one_le_pow₀ hk1
    linarith
  · exact le_trans (min_le_left _ _) (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 12)
  · exact le_trans (min_le_left _ _) (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 12)

private theorem ceDenom_eq_pow12_of_lt_scale1 {k : ℕ} (hlo : 2 ^ 21 ≤ k) (hhi : k < ceScale 1) :
    ceDenom k = (k : ℝ) ^ 12 := by
  rw [ceDenom_of_mid (by omega) hhi]
  refine min_eq_left ?_
  have hk : ((2 ^ 21 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlo
  have h12 : (2 : ℝ) * (1024 : ℝ) ^ 24 ≤ (k : ℝ) ^ 12 := by
    have hnum : (2 : ℝ) * (1024 : ℝ) ^ 24 ≤ ((2 ^ 21 : ℕ) : ℝ) ^ 12 := by norm_num
    exact le_trans hnum (pow_le_pow_left₀ (by positivity) hk 12)
  have h24 : (k : ℝ) ^ 12 * (2 * (1024 : ℝ) ^ 24) ≤ (k : ℝ) ^ 24 := by
    calc
      (k : ℝ) ^ 12 * (2 * (1024 : ℝ) ^ 24) ≤ (k : ℝ) ^ 12 * (k : ℝ) ^ 12 :=
        mul_le_mul_of_nonneg_left h12 (by positivity)
      _ = (k : ℝ) ^ 24 := by ring
  rw [div_pow, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem ceDenom_eq_pow12_of_scale_sq_half {r k : ℕ} (hr : 1 ≤ r)
    (hlo : ceScale r ^ 2 / 2 ≤ k) (hhi : k < ceScale (r + 1)) :
    ceDenom k = (k : ℝ) ^ 12 := by
  have hsc36 : 2 ^ 36 ≤ ceScale r := ceScale_ge_pow36 hr
  have hsc_le_k : ceScale r ≤ k := by
    have hmul : 2 * ceScale r ≤ ceScale r * ceScale r :=
      Nat.mul_le_mul_right _ (le_trans (by norm_num) hsc36)
    rw [sq] at hlo
    omega
  have hsc1_le_k : ceScale 1 ≤ k := le_trans (ceScale_strictMono.monotone hr) hsc_le_k
  have hidx : ceBlockIdx k = r := ceBlockIdx_eq_of_mem hr hsc_le_k hhi
  rw [ceDenom_of_ge_scale1 hsc1_le_k, hidx]
  refine min_eq_left ?_
  have hsc_pos : (0 : ℝ) < (ceScale r : ℝ) := ceScale_pos_real r
  have hsc_ge : (2 : ℝ) ^ 12 ≤ (ceScale r : ℝ) := by exact_mod_cast ceScale_ge_pow12 r
  have hsq_even : 2 * (ceScale r ^ 2 / 2) = ceScale r ^ 2 := by
    have hev := ceScale_even r
    exact Nat.mul_div_cancel' (dvd_pow (by omega : 2 ∣ ceScale r) (by norm_num))
  have hk_ge : (ceScale r : ℝ) ^ 2 / 2 ≤ (k : ℝ) := by
    have hreal : (ceScale r : ℝ) ^ 2 ≤ 2 * (k : ℝ) := by
      exact_mod_cast (show ceScale r ^ 2 ≤ 2 * k by omega)
    linarith
  have hk12 : (ceScale r : ℝ) ^ 23 ≤ (k : ℝ) ^ 12 := by
    have h1 : ((ceScale r : ℝ) ^ 2 / 2) ^ 12 ≤ (k : ℝ) ^ 12 :=
      pow_le_pow_left₀ (by positivity) hk_ge 12
    have h2 : (ceScale r : ℝ) ^ 23 ≤ ((ceScale r : ℝ) ^ 2 / 2) ^ 12 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc
        (ceScale r : ℝ) ^ 23 * (2 : ℝ) ^ 12 ≤ (ceScale r : ℝ) ^ 23 * (ceScale r : ℝ) :=
          mul_le_mul_of_nonneg_left hsc_ge (by positivity)
        _ = ((ceScale r : ℝ) ^ 2) ^ 12 := by ring
    exact le_trans h2 h1
  rw [le_div_iff₀ (pow_pos hsc_pos 23)]
  calc
    (k : ℝ) ^ 12 * (ceScale r : ℝ) ^ 23 ≤ (k : ℝ) ^ 12 * (k : ℝ) ^ 12 :=
      mul_le_mul_of_nonneg_left hk12 (by positivity)
    _ = (k : ℝ) ^ 24 := by ring

private theorem ceDenom_le_mul_ceScale_of_block {r m : ℕ} (hr : 1 ≤ r) (hlo : ceScale r ≤ m)
    (hhi : m ≤ 2 * ceScale r) : ceDenom m ≤ (2 : ℝ) ^ 24 * (ceScale r : ℝ) := by
  have hsc1 : ceScale 1 ≤ m := le_trans (ceScale_strictMono.monotone hr) hlo
  have hidx : ceBlockIdx m = r :=
    ceBlockIdx_eq_of_mem hr hlo (lt_of_le_of_lt hhi (two_mul_ceScale_lt_succ r))
  rw [ceDenom_of_ge_scale1 hsc1, hidx]
  refine le_trans (min_le_right _ _) ?_
  have hpos : (0 : ℝ) < (ceScale r : ℝ) := ceScale_pos_real r
  have hm2 : (m : ℝ) ≤ 2 * (ceScale r : ℝ) := by exact_mod_cast hhi
  rw [div_le_iff₀ (pow_pos hpos 23)]
  calc
    (m : ℝ) ^ 24 ≤ (2 * (ceScale r : ℝ)) ^ 24 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm2 24
    _ = (2 : ℝ) ^ 24 * (ceScale r : ℝ) * (ceScale r : ℝ) ^ 23 := by ring

private theorem succ_pow_le_two_mul_of_ge1024 {k n : ℕ} (hk : 1024 ≤ k) (hn : n ≤ 24) :
    ((k + 1 : ℕ) : ℝ) ^ n ≤ 2 * (k : ℝ) ^ n := by
  have hk_ge : (1024 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hstep : ((k + 1 : ℕ) : ℝ) ≤ (1 + (1 : ℝ) / 1024) * (k : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (k : ℝ) / 1024 := (one_le_div (by norm_num)).mpr hk_ge
    linarith
  have hpow : ((k + 1 : ℕ) : ℝ) ^ n ≤ (1 + (1 : ℝ) / 1024) ^ n * (k : ℝ) ^ n := by
    calc
      ((k + 1 : ℕ) : ℝ) ^ n ≤ ((1 + (1 : ℝ) / 1024) * (k : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) hstep n
      _ = (1 + (1 : ℝ) / 1024) ^ n * (k : ℝ) ^ n := mul_pow _ _ _
  have hcoef : (1 + (1 : ℝ) / 1024) ^ n ≤ 2 :=
    le_trans (pow_le_pow_right₀ (by norm_num) hn) (by norm_num : (1 + (1 : ℝ) / 1024) ^ 24 ≤ 2)
  exact le_trans hpow (mul_le_mul_of_nonneg_right hcoef (by positivity))

private theorem ceDenom_succ_le_two_mul (k : ℕ) : ceDenom (k + 1) ≤ 2 * ceDenom k := by
  by_cases h1 : k + 1 < 1024
  · rw [ceDenom_of_lt1024 h1, ceDenom_of_lt1024 (by omega)]
    norm_num
  · by_cases h1024 : k + 1 = 1024
    · have hk : k = 1023 := by omega
      subst hk
      have hlt : 1024 < ceScale 1 := by rw [ceScale_one]; norm_num
      rw [ceDenom_of_mid le_rfl hlt, ceDenom_of_lt1024 (by omega)]
      exact le_trans (min_le_right _ _) (by norm_num)
    · have hk1024 : 1024 ≤ k := by omega
      by_cases h2 : k + 1 < ceScale 1
      · rw [ceDenom_of_mid (by omega) h2, ceDenom_of_mid hk1024 (by omega),
          mul_min_of_nonneg _ _ (by norm_num)]
        refine min_le_min (succ_pow_le_two_mul_of_ge1024 hk1024 (by norm_num)) ?_
        have h24 := succ_pow_le_two_mul_of_ge1024 hk1024 (n := 24) le_rfl
        rw [div_pow, div_pow, div_div, div_div, mul_div_assoc']
        exact div_le_div_of_nonneg_right h24 (by positivity)
      · by_cases hsc1 : k + 1 = ceScale 1
        · have hk_eq : ceDenom k = (k : ℝ) ^ 12 :=
            ceDenom_eq_pow12_of_lt_scale1 (by rw [ceScale_one] at hsc1; omega) (by omega)
          have hsucc_le : ceDenom (k + 1) ≤ (ceScale 1 : ℝ) := by
            rw [ceDenom_of_ge_scale1 (by omega), hsc1,
              ceBlockIdx_eq_of_mem le_rfl le_rfl (ceScale_strictMono (by norm_num))]
            refine le_trans (min_le_right _ _) ?_
            have hpos := ceScale_pos_real 1
            rw [div_le_iff₀ (pow_pos hpos 23)]
            ring_nf
            exact le_rfl
          rw [hk_eq]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have hkl : (ceScale 1 : ℝ) ≤ 2 * (k : ℝ) := by
            exact_mod_cast (by omega : ceScale 1 ≤ 2 * k)
          have hk_pow : (k : ℝ) ≤ (k : ℝ) ^ 12 := le_self_pow₀ hk1 (by norm_num)
          linarith
        · have hspec := ceBlockIdx_spec (by omega : ceScale 1 ≤ k)
          set r := ceBlockIdx k
          by_cases hjump : k + 1 = ceScale (r + 1)
          · have hk_ge : ceScale r ^ 2 / 2 ≤ k := by
              have hsc36 := ceScale_ge_pow36 hspec.1
              have h3 := ceScale_succ r
              have hmul : ceScale r ^ 2 * 2 ≤ ceScale r ^ 2 * ceScale r :=
                Nat.mul_le_mul_left _ (le_trans (by norm_num) hsc36)
              have hsq_ge : 1 ≤ ceScale r ^ 2 := by nlinarith
              have hpow3 : ceScale r ^ 3 = ceScale r ^ 2 * ceScale r := by ring
              omega
            have hk_eq : ceDenom k = (k : ℝ) ^ 12 :=
              ceDenom_eq_pow12_of_scale_sq_half hspec.1 hk_ge hspec.2.2
            have hsucc_le : ceDenom (k + 1) ≤ (ceScale (r + 1) : ℝ) := by
              rw [ceDenom_of_ge_scale1 (by omega), hjump,
                ceBlockIdx_eq_of_mem (by omega) le_rfl (ceScale_strictMono (Nat.lt_succ_self _))]
              refine le_trans (min_le_right _ _) ?_
              have hpos := ceScale_pos_real (r + 1)
              rw [div_le_iff₀ (pow_pos hpos 23)]
              ring_nf
              exact le_rfl
            rw [hk_eq]
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
            have hkl : (ceScale (r + 1) : ℝ) ≤ 2 * (k : ℝ) := by
              exact_mod_cast (by omega : ceScale (r + 1) ≤ 2 * k)
            have hk_pow : (k : ℝ) ≤ (k : ℝ) ^ 12 := le_self_pow₀ hk1 (by norm_num)
            linarith
          · have hidx1 : ceBlockIdx (k + 1) = r :=
              ceBlockIdx_eq_of_mem hspec.1 (le_trans hspec.2.1 (Nat.le_succ k)) (by omega)
            rw [ceDenom_of_ge_scale1 (by omega), hidx1, ceDenom_of_ge_scale1 (by omega),
              mul_min_of_nonneg _ _ (by norm_num)]
            refine min_le_min (succ_pow_le_two_mul_of_ge1024 hk1024 (by norm_num)) ?_
            have h24 := succ_pow_le_two_mul_of_ge1024 hk1024 (n := 24) le_rfl
            rw [mul_div_assoc']
            exact div_le_div_of_nonneg_right h24 (by positivity)

private theorem ceDenom_le_mul_of_le_two_mul_add_one {k m : ℕ} (hkm : k ≤ m)
    (hm : m ≤ 2 * k + 1) : ceDenom m ≤ (3 : ℝ) ^ 24 * ceDenom k := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [ceDenom_of_lt1024 (by omega), ceDenom_of_lt1024 (by omega)]
    norm_num
  · have hm3k : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (show m ≤ 3 * k by omega)
    have h3_12_le : (3 : ℝ) ^ 12 ≤ (3 : ℝ) ^ 24 := by norm_num
    have h2_24_le : (2 : ℝ) ^ 24 ≤ (3 : ℝ) ^ 24 := by norm_num
    by_cases hk1024 : k < 1024
    · rw [ceDenom_of_lt1024 hk1024]
      by_cases hm1024 : m < 1024
      · rw [ceDenom_of_lt1024 hm1024]
        norm_num
      · have hm_lt : m < ceScale 1 := by rw [ceScale_one]; omega
        rw [ceDenom_of_mid (by omega) hm_lt]
        refine le_trans (min_le_right _ _) ?_
        have hm_div : (m : ℝ) / 1024 ≤ 3 := by
          have hreal : (m : ℝ) ≤ 3 * 1024 := by exact_mod_cast (show m ≤ 3 * 1024 by omega)
          linarith
        have hpow : ((m : ℝ) / 1024) ^ 24 ≤ (3 : ℝ) ^ 24 :=
          pow_le_pow_left₀ (by positivity) hm_div 24
        linarith
    · by_cases hk_sc1 : k < ceScale 1
      · by_cases hm_sc1 : m < ceScale 1
        · rw [ceDenom_of_mid (by omega) hm_sc1, ceDenom_of_mid (by omega) hk_sc1,
            mul_min_of_nonneg _ _ (by positivity)]
          refine min_le_min ?_ ?_
          · calc
              (m : ℝ) ^ 12 ≤ (3 * (k : ℝ)) ^ 12 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm3k 12
              _ = (3 : ℝ) ^ 12 * (k : ℝ) ^ 12 := mul_pow _ _ _
              _ ≤ (3 : ℝ) ^ 24 * (k : ℝ) ^ 12 := mul_le_mul_of_nonneg_right h3_12_le (by positivity)
          · calc
              ((m : ℝ) / 1024) ^ 24 / 2 ≤ ((3 * (k : ℝ)) / 1024) ^ 24 / 2 := by gcongr
              _ = (3 : ℝ) ^ 24 * (((k : ℝ) / 1024) ^ 24 / 2) := by ring
        · have hk_ge21 : 2 ^ 21 ≤ k := by rw [ceScale_one] at hm_sc1; omega
          have hk_eq : ceDenom k = (k : ℝ) ^ 12 := ceDenom_eq_pow12_of_lt_scale1 hk_ge21 hk_sc1
          have hm_le : ceDenom m ≤ (2 : ℝ) ^ 24 * (ceScale 1 : ℝ) :=
            ceDenom_le_mul_ceScale_of_block le_rfl (by omega) (by omega)
          have hsc_le_k12 : (ceScale 1 : ℝ) ≤ (k : ℝ) ^ 12 := by
            have hnum : (ceScale 1 : ℝ) ≤ ((2 ^ 21 : ℕ) : ℝ) ^ 12 := by rw [ceScale_one]; norm_num
            exact le_trans hnum (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk_ge21) 12)
          rw [hk_eq]
          exact le_trans hm_le (mul_le_mul h2_24_le hsc_le_k12 (by positivity) (by positivity))
      · have hspec := ceBlockIdx_spec (by omega : ceScale 1 ≤ k)
        set r := ceBlockIdx k
        by_cases hm_same : m < ceScale (r + 1)
        · have hidx_m : ceBlockIdx m = r :=
            ceBlockIdx_eq_of_mem hspec.1 (le_trans hspec.2.1 hkm) hm_same
          rw [ceDenom_of_ge_scale1 (by omega), hidx_m, ceDenom_of_ge_scale1 (by omega),
            mul_min_of_nonneg _ _ (by positivity)]
          refine min_le_min ?_ ?_
          · calc
              (m : ℝ) ^ 12 ≤ (3 * (k : ℝ)) ^ 12 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm3k 12
              _ = (3 : ℝ) ^ 12 * (k : ℝ) ^ 12 := mul_pow _ _ _
              _ ≤ (3 : ℝ) ^ 24 * (k : ℝ) ^ 12 := mul_le_mul_of_nonneg_right h3_12_le (by positivity)
          · calc
              (m : ℝ) ^ 24 / (ceScale r : ℝ) ^ 23
                  ≤ (3 * (k : ℝ)) ^ 24 / (ceScale r : ℝ) ^ 23 := by gcongr
              _ = (3 : ℝ) ^ 24 * ((k : ℝ) ^ 24 / (ceScale r : ℝ) ^ 23) := by ring
        · have hk_ge_sq : ceScale r ^ 2 ≤ k := by
            have h3 := ceScale_succ r
            have h36 := ceScale_ge_pow36 hspec.1
            have hle3 : 3 * ceScale r ^ 2 ≤ ceScale r ^ 3 := by
              calc
                3 * ceScale r ^ 2 ≤ ceScale r * ceScale r ^ 2 :=
                  Nat.mul_le_mul_right _ (le_trans (by norm_num) h36)
                _ = ceScale r ^ 3 := by ring
            have h1 : 1 ≤ ceScale r ^ 2 := by nlinarith
            omega
          have hk_eq : ceDenom k = (k : ℝ) ^ 12 :=
            ceDenom_eq_pow12_of_scale_sq_half hspec.1 (le_trans (Nat.div_le_self _ 2) hk_ge_sq)
              hspec.2.2
          have hm_le : ceDenom m ≤ (2 : ℝ) ^ 24 * (ceScale (r + 1) : ℝ) :=
            ceDenom_le_mul_ceScale_of_block (by omega) (by omega) (by omega)
          have hsc_le_k12 : (ceScale (r + 1) : ℝ) ≤ (k : ℝ) ^ 12 := by
            have h3 : (ceScale (r + 1) : ℝ) = (ceScale r : ℝ) ^ 3 := by
              exact_mod_cast ceScale_succ r
            have hk_r : (ceScale r : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hk_ge_sq
            have h1 : (1 : ℝ) ≤ (ceScale r : ℝ) := by
              exact_mod_cast le_trans (by norm_num : 1 ≤ 2 ^ 12) (ceScale_ge_pow12 r)
            rw [h3]
            calc
              (ceScale r : ℝ) ^ 3 ≤ (ceScale r : ℝ) ^ 24 := pow_le_pow_right₀ h1 (by norm_num)
              _ = ((ceScale r : ℝ) ^ 2) ^ 12 := by ring
              _ ≤ (k : ℝ) ^ 12 := pow_le_pow_left₀ (by positivity) hk_r 12
          rw [hk_eq]
          exact le_trans hm_le (mul_le_mul h2_24_le hsc_le_k12 (by positivity) (by positivity))

/-! ## Main Theorem 1: Properness of `counterexampleLambda` -/

private theorem pow13_le_two_pow {k : ℕ} (hk : 100 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ 13 ≤ (2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : ((k + 1 + 1 : ℕ) : ℝ) ≤ ((102 : ℝ) / 101) * ((k + 1 : ℕ) : ℝ) := by
      have hk_r : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast
      linarith
    have hcoef : ((102 : ℝ) / 101) ^ 13 ≤ 2 := by norm_num
    calc
      ((k + 1 + 1 : ℕ) : ℝ) ^ 13
          ≤ (((102 : ℝ) / 101) * ((k + 1 : ℕ) : ℝ)) ^ 13 :=
        pow_le_pow_left₀ (by positivity) hstep 13
      _ = ((102 : ℝ) / 101) ^ 13 * ((k + 1 : ℕ) : ℝ) ^ 13 := mul_pow _ _ _
      _ ≤ 2 * (2 : ℝ) ^ k := mul_le_mul hcoef ih (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (k + 1) := by ring

private theorem tendsto_natLog_two : Tendsto (fun n : ℕ ↦ Nat.log 2 n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  exact fun b ↦ ⟨2 ^ b, fun _ hn ↦ Nat.le_log_of_pow_le (by norm_num) hn⟩

/-- `counterexampleLambda` is a proper weight sequence (`1 < λ₁`, monotone on `[1, ∞)`, and
diverging to `+∞`). -/
theorem isProperLambdaSeq_counterexampleLambda : IsProperLambdaSeq counterexampleLambda := by
  change LambdaVariation.IsProperLambdaSeq counterexampleLambda
  rw [isProperLambdaSeq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [counterexampleLambda_eq_of_log le_rfl, Nat.log_one_right, ceDenom_of_lt1024 (by norm_num)]
    norm_num
  · have hmono_k : Monotone (fun k : ℕ ↦ (2 : ℝ) ^ k / ceDenom k) := by
      refine monotone_nat_of_le_succ fun k ↦ ?_
      rw [div_le_div_iff₀ (ceDenom_pos k) (ceDenom_pos (k + 1))]
      calc
        (2 : ℝ) ^ k * ceDenom (k + 1) ≤ (2 : ℝ) ^ k * (2 * ceDenom k) :=
          mul_le_mul_of_nonneg_left (ceDenom_succ_le_two_mul k) (by positivity)
        _ = (2 : ℝ) ^ (k + 1) * ceDenom k := by ring
    intro m hm n hn hmn
    rw [counterexampleLambda_eq_of_log (Set.mem_Ici.mp hm),
      counterexampleLambda_eq_of_log (Set.mem_Ici.mp hn)]
    exact hmono_k (Nat.log_mono_right hmn)
  · have hge : ∀ᶠ n : ℕ in atTop, ((Nat.log 2 n : ℕ) : ℝ) ≤ counterexampleLambda n := by
      filter_upwards [tendsto_atTop.mp tendsto_natLog_two 100,
        Filter.eventually_ge_atTop 1] with n hlog hn1
      rw [counterexampleLambda_eq_of_log hn1, le_div_iff₀ (ceDenom_pos _)]
      calc
        ((Nat.log 2 n : ℕ) : ℝ) * ceDenom (Nat.log 2 n)
            ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 12 := by
          refine mul_le_mul ?_ (ceDenom_le_pow12 _) (ceDenom_pos _).le (by positivity)
          exact_mod_cast Nat.le_succ (Nat.log 2 n)
        _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 13 := by ring
        _ ≤ (2 : ℝ) ^ (Nat.log 2 n) := pow13_le_two_pow hlog
    exact tendsto_atTop_mono' atTop hge (tendsto_natCast_atTop_atTop.comp tendsto_natLog_two)

/-! ## Main Theorem 2: The Big-O Growth Condition `λ_n / n = O(λ_{⌊n^2⌋} / ⌊n^2⌋)` -/

private theorem floor_rpow_two_eq_sq (n : ℕ) : Nat.floor ((n : ℝ) ^ (2 : ℝ)) = n ^ 2 := by
  rw [Real.rpow_two, ← Nat.cast_pow, Nat.floor_natCast]

private theorem natLog_two_sq_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 * Nat.log 2 n ≤ Nat.log 2 (n ^ 2) ∧ Nat.log 2 (n ^ 2) ≤ 2 * Nat.log 2 n + 1 := by
  have hlo : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hhi : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  constructor
  · refine Nat.le_log_of_pow_le (by norm_num) ?_
    calc
      2 ^ (2 * Nat.log 2 n) = (2 ^ Nat.log 2 n) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hlo 2
  · have hlt : Nat.log 2 (n ^ 2) < 2 * Nat.log 2 n + 2 := by
      refine Nat.log_lt_of_lt_pow (by positivity) ?_
      calc
        n ^ 2 < (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_lt_pow_left hhi (by norm_num)
        _ = 2 ^ (2 * Nat.log 2 n + 2) := by rw [← pow_mul]; congr 1; ring
    omega

/-- The counterexample weight sequence satisfies the two-dimensional ratio condition
`λ_n / n = O(λ_{⌊n^2⌋} / ⌊n^2⌋)` as `n → ∞`. -/
theorem counterexampleLambda_bigO_sq :
    (fun n : ℕ ↦ counterexampleLambda n / (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦
        counterexampleLambda (Nat.floor ((n : ℝ) ^ (2 : ℝ))) /
          ((Nat.floor ((n : ℝ) ^ (2 : ℝ)) : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (3 : ℝ) ^ 24, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [floor_rpow_two_eq_sq n]
  have hnsq : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
  set k := Nat.log 2 n
  set m := Nat.log 2 (n ^ 2)
  have hbounds := natLog_two_sq_bounds hn
  have hden_rel : ceDenom m ≤ (3 : ℝ) ^ 24 * ceDenom k :=
    ceDenom_le_mul_of_le_two_mul_add_one (by omega) hbounds.2
  have hdk_pos : 0 < ceDenom k := ceDenom_pos k
  have hdm_pos : 0 < ceDenom m := ceDenom_pos m
  have hn_ge : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hnsq_lt : ((n ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) (n ^ 2)).le
  have hlam_n_pos : 0 ≤ counterexampleLambda n / (n : ℝ) := by
    rw [counterexampleLambda_eq_of_log hn]; positivity
  have hlam_sq_pos : 0 ≤ counterexampleLambda (n ^ 2) / ((n ^ 2 : ℕ) : ℝ) := by
    rw [counterexampleLambda_eq_of_log hnsq]; positivity
  rw [Real.norm_of_nonneg hlam_n_pos, Real.norm_of_nonneg hlam_sq_pos]
  have h_lhs : counterexampleLambda n / (n : ℝ) ≤ 1 / ceDenom k := by
    rw [counterexampleLambda_eq_of_log hn, div_div, div_le_div_iff₀ (by positivity) hdk_pos]
    calc
      (2 : ℝ) ^ k * ceDenom k ≤ (n : ℝ) * ceDenom k :=
        mul_le_mul_of_nonneg_right hn_ge hdk_pos.le
      _ = 1 * (ceDenom k * (n : ℝ)) := by ring
  have h_rhs : 1 / (2 * ceDenom m) ≤ counterexampleLambda (n ^ 2) / ((n ^ 2 : ℕ) : ℝ) := by
    rw [counterexampleLambda_eq_of_log hnsq, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      1 * (ceDenom m * ((n ^ 2 : ℕ) : ℝ)) ≤ ceDenom m * (2 : ℝ) ^ (m + 1) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_left hnsq_lt hdm_pos.le
      _ = (2 : ℝ) ^ m * (2 * ceDenom m) := by ring
  have h_mid : 1 / ceDenom k ≤ 2 * (3 : ℝ) ^ 24 * (1 / (2 * ceDenom m)) := by
    rw [mul_one_div, div_le_div_iff₀ hdk_pos (by positivity)]
    linarith
  exact le_trans h_lhs (le_trans h_mid (mul_le_mul_of_nonneg_left h_rhs (by positivity)))

/-! ## Dyadic Block Partition Helpers -/

private theorem sum_dyadic_Ico_between (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico (2 ^ a) (2 ^ b), f n =
      ∑ k ∈ Finset.Ico a b, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
    have h2 : 2 ^ b ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ b)
    rw [← Finset.sum_Ico_consecutive f h1 h2, ih, Finset.sum_Ico_succ_top hab]

private theorem sum_dyadic_Ico (f : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ Finset.Ico 1 (2 ^ K), f n =
      ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n := by
  simpa [Nat.Ico_zero_eq_range] using sum_dyadic_Ico_between f (Nat.zero_le K)

private theorem natLog_two_eq_of_mem_Ico {k n : ℕ} (hn : n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1))) :
    Nat.log 2 n = k := by
  rcases Finset.mem_Ico.mp hn with ⟨hlo, hhi⟩
  have hpos : n ≠ 0 := by have := Nat.one_le_pow k 2 (by norm_num); omega
  have hge : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hlo
  have hlt : Nat.log 2 n < k + 1 := Nat.log_lt_of_lt_pow hpos hhi
  omega

private theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hsplit := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ ↦ hf a
    linarith

/-! ## Main Theorem 3: Divergence of `∑ λ_n / n^2` -/

private theorem dyadic_valley_block_ge {r : ℕ} (hr : 1 ≤ r) :
    (1 / (2 : ℝ) ^ 26) ≤
      ∑ n ∈ Finset.Ico (2 ^ (ceScale r)) (2 ^ (2 * ceScale r)),
        counterexampleLambda n / (n : ℝ) ^ 2 := by
  rw [sum_dyadic_Ico_between _ (by omega : ceScale r ≤ 2 * ceScale r)]
  have hsc_pos : (0 : ℝ) < (ceScale r : ℝ) := ceScale_pos_real r
  have hterm : ∀ k ∈ Finset.Ico (ceScale r) (2 * ceScale r),
      1 / ((2 : ℝ) ^ 26 * (ceScale r : ℝ)) ≤
        ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), counterexampleLambda n / (n : ℝ) ^ 2 := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk_lo, hk_hi⟩
    have hden_le : ceDenom k ≤ (2 : ℝ) ^ 24 * (ceScale r : ℝ) :=
      ceDenom_le_mul_ceScale_of_block hr hk_lo hk_hi.le
    have hpt : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        1 / ((2 : ℝ) ^ 26 * (ceScale r : ℝ) * (2 : ℝ) ^ k) ≤
          counterexampleLambda n / (n : ℝ) ^ 2 := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow k 2 (by norm_num)) (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hden_pos := ceDenom_pos k
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast (Finset.mem_Ico.mp hn).2.le
      rw [counterexampleLambda_eq_of_log hn1, natLog_two_eq_of_mem_Ico hn, div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        1 * (ceDenom k * (n : ℝ) ^ 2)
            ≤ ((2 : ℝ) ^ 24 * (ceScale r : ℝ)) * ((2 : ℝ) ^ (k + 1)) ^ 2 := by
          rw [one_mul]
          exact mul_le_mul hden_le (pow_le_pow_left₀ hn_pos.le hn_le 2)
            (by positivity) (by positivity)
        _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ 26 * (ceScale r : ℝ) * (2 : ℝ) ^ k) := by ring
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, Nat.card_Ico, two_pow_succ_sub k, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat] at hsum
    have hsimp : (2 : ℝ) ^ k * (1 / ((2 : ℝ) ^ 26 * (ceScale r : ℝ) * (2 : ℝ) ^ k)) =
        1 / ((2 : ℝ) ^ 26 * (ceScale r : ℝ)) := by
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    rwa [hsimp] at hsum
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, show 2 * ceScale r - ceScale r = ceScale r by omega,
    nsmul_eq_mul] at hsum
  have hsimp : (ceScale r : ℝ) * (1 / ((2 : ℝ) ^ 26 * (ceScale r : ℝ))) =
      1 / (2 : ℝ) ^ 26 := by
    have hne : (ceScale r : ℝ) ≠ 0 := hsc_pos.ne'
    field_simp
  rwa [hsimp] at hsum

/-- The two-dimensional series `∑_{n=1}^\infty λ_n / n^2` diverges for `counterexampleLambda`. -/
theorem not_summable_counterexampleLambda_div_sq :
    ¬ Summable (fun n : ℕ ↦
      counterexampleLambda (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (2 - 2) /
        ((n + 1 : ℕ) : ℝ) ^ 2) := by
  intro hsum
  have hsum' : Summable (fun n : ℕ ↦ counterexampleLambda (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    simpa using hsum
  have hnonneg : ∀ n : ℕ, 0 ≤ counterexampleLambda (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    intro n
    rw [counterexampleLambda_eq_of_log (Nat.succ_pos n)]
    have hden := ceDenom_pos (Nat.log 2 (n + 1))
    positivity
  set L : ℝ := ∑' n : ℕ, counterexampleLambda (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2
  obtain ⟨R, hR⟩ := exists_nat_gt (L * (2 : ℝ) ^ 26)
  let B : ℕ → Finset ℕ := fun r ↦ Finset.Ico (2 ^ (ceScale r)) (2 ^ (2 * ceScale r))
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 R : Set ℕ) B := by
    intro r _ s _ hrs
    change Disjoint (B r) (B s)
    rw [Finset.disjoint_left]
    intro n hnr hns
    rcases Finset.mem_Ico.mp hnr with ⟨hr_lo, hr_hi⟩
    rcases Finset.mem_Ico.mp hns with ⟨hs_lo, hs_hi⟩
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · have hle : 2 * ceScale r ≤ ceScale s :=
        le_trans (two_mul_ceScale_lt_succ r).le (ceScale_strictMono.monotone (by omega))
      have hpow : 2 ^ (2 * ceScale r) ≤ 2 ^ (ceScale s) := Nat.pow_le_pow_right (by norm_num) hle
      omega
    · have hle : 2 * ceScale s ≤ ceScale r :=
        le_trans (two_mul_ceScale_lt_succ s).le (ceScale_strictMono.monotone (by omega))
      have hpow : 2 ^ (2 * ceScale s) ≤ 2 ^ (ceScale r) := Nat.pow_le_pow_right (by norm_num) hle
      omega
  have hlower : (R : ℝ) / (2 : ℝ) ^ 26 ≤
      ∑ n ∈ (Finset.Icc 1 R).biUnion B, counterexampleLambda n / (n : ℝ) ^ 2 := by
    rw [Finset.sum_biUnion hdisj]
    have hsum_r := Finset.sum_le_sum (s := Finset.Icc 1 R)
      (f := fun _ ↦ (1 / (2 : ℝ) ^ 26))
      (g := fun r ↦ ∑ n ∈ B r, counterexampleLambda n / (n : ℝ) ^ 2)
      fun r hr ↦ dyadic_valley_block_ge (Finset.mem_Icc.mp hr).1
    simpa [div_eq_mul_inv] using hsum_r
  have hsub : (Finset.Icc 1 R).biUnion B ⊆ Finset.Ico 1 (2 ^ (2 * ceScale R)) := by
    intro n hn
    rcases Finset.mem_biUnion.mp hn with ⟨r, hr, hnr⟩
    rcases Finset.mem_Ico.mp hnr with ⟨hlo, hhi⟩
    refine Finset.mem_Ico.mpr ⟨le_trans (Nat.one_le_pow _ 2 (by norm_num)) hlo, ?_⟩
    have hrR : ceScale r ≤ ceScale R := ceScale_strictMono.monotone (Finset.mem_Icc.mp hr).2
    exact lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hnn_g : ∀ n ∈ Finset.Ico 1 (2 ^ (2 * ceScale R)),
      0 ≤ counterexampleLambda n / (n : ℝ) ^ 2 := by
    intro n hn
    rw [counterexampleLambda_eq_of_log (Finset.mem_Ico.mp hn).1]
    have hden := ceDenom_pos (Nat.log 2 n)
    positivity
  have hupper : ∑ n ∈ (Finset.Icc 1 R).biUnion B, counterexampleLambda n / (n : ℝ) ^ 2 ≤ L := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ hnn_g n hn
    have hshift : ∑ n ∈ Finset.Ico 1 (2 ^ (2 * ceScale R)), counterexampleLambda n / (n : ℝ) ^ 2 =
        ∑ m ∈ Finset.range (2 ^ (2 * ceScale R) - 1),
          counterexampleLambda (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      refine Finset.sum_nbij (fun n ↦ n - 1) ?_ ?_ ?_ ?_
      · intro n hn
        rcases Finset.mem_Ico.mp hn with ⟨hlo, hhi⟩
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        rcases Finset.mem_Ico.mp ha with ⟨ha1, _⟩
        rcases Finset.mem_Ico.mp hb with ⟨hb1, _⟩
        dsimp only at hab
        omega
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        refine ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        dsimp only
        omega
      · intro n hn
        have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel (Finset.mem_Ico.mp hn).1
        simp [hsub1]
    rw [hshift] at h1
    exact le_trans h1 (hsum'.sum_le_tsum _ fun m _ ↦ hnonneg m)
  have hcontra : (R : ℝ) ≤ L * (2 : ℝ) ^ 26 :=
    (div_le_iff₀ (by positivity)).mp (le_trans hlower hupper)
  linarith

/-! ## Main Theorem 4: Summability of `∑ μ_m (1 + log m)^5 / m^2` -/

private theorem inv_sum_dyadic_eq (k : ℕ) :
    ∑ s ∈ Finset.Ico 1 (2 ^ k), 1 / counterexampleLambda s =
      ∑ j ∈ Finset.range k, ceDenom j := by
  rw [sum_dyadic_Ico]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpt : ∀ s ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      1 / counterexampleLambda s = ceDenom j / (2 : ℝ) ^ j := by
    intro s hs
    have hs1 : 1 ≤ s := le_trans (Nat.one_le_pow j 2 (by norm_num)) (Finset.mem_Ico.mp hs).1
    rw [counterexampleLambda_eq_of_log hs1, natLog_two_eq_of_mem_Ico hs, one_div_div]
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, Nat.card_Ico, two_pow_succ_sub j, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp

private theorem ceDenom_sum_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < ∑ j ∈ Finset.range k, ceDenom j :=
  lt_of_lt_of_le (ceDenom_pos 0)
    (Finset.single_le_sum (fun j _ ↦ (ceDenom_pos j).le) (Finset.mem_range.mpr (by omega)))

private theorem dyadic_block_meanHarmonic_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        meanHarmonicWeight counterexampleLambda n * (1 + Real.log (n : ℝ)) ^ 5 / (n : ℝ) ^ 2 ≤
      ((k + 2 : ℕ) : ℝ) ^ 5 / ∑ j ∈ Finset.range k, ceDenom j := by
  set S : ℝ := ∑ j ∈ Finset.range k, ceDenom j
  have hS_pos : 0 < S := ceDenom_sum_pos hk
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hpt : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      meanHarmonicWeight counterexampleLambda n * (1 + Real.log (n : ℝ)) ^ 5 / (n : ℝ) ^ 2 ≤
        ((k + 2 : ℕ) : ℝ) ^ 5 / ((2 : ℝ) ^ k * S) := by
    intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨hn_lo, hn_hi⟩
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow k 2 (by norm_num)) hn_lo
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hlog_le : 1 + Real.log (n : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) :=
        Real.log_le_log hn_pos (by exact_mod_cast hn_hi.le)
      rw [Real.log_pow] at h1
      have h2 : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((k + 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2_le (by positivity)
      push_cast at h1 h2 ⊢
      linarith
    have hS_le : S ≤ ∑ s ∈ Finset.Icc 1 n, 1 / counterexampleLambda s := by
      dsimp only [S]
      rw [← inv_sum_dyadic_eq k]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro s hs
        rcases Finset.mem_Ico.mp hs with ⟨hs1, hsk⟩
        exact Finset.mem_Icc.mpr ⟨hs1, le_trans hsk.le hn_lo⟩
      · intro s hs _
        rw [counterexampleLambda_eq_of_log (Finset.mem_Icc.mp hs).1]
        have hden := ceDenom_pos (Nat.log 2 s)
        positivity
    have hsum_pos : 0 < ∑ s ∈ Finset.Icc 1 n, 1 / counterexampleLambda s :=
      lt_of_lt_of_le hS_pos hS_le
    rw [meanHarmonicWeight_def]
    have hrew : ((n : ℝ) / ∑ s ∈ Finset.Icc 1 n, 1 / counterexampleLambda s) *
        (1 + Real.log (n : ℝ)) ^ 5 / (n : ℝ) ^ 2 =
        (1 + Real.log (n : ℝ)) ^ 5 /
          ((n : ℝ) * ∑ s ∈ Finset.Icc 1 n, 1 / counterexampleLambda s) := by
      field_simp
    rw [hrew]
    refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (by linarith) hlog_le 5)
      (by positivity) ?_
    exact mul_le_mul (by exact_mod_cast hn_lo) hS_le hS_pos.le hn_pos.le
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, Nat.card_Ico, two_pow_succ_sub k, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] at hsum
  have hsimp : (2 : ℝ) ^ k * (((k + 2 : ℕ) : ℝ) ^ 5 / ((2 : ℝ) ^ k * S)) =
      ((k + 2 : ℕ) : ℝ) ^ 5 / S := by
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  rwa [hsimp] at hsum

private theorem ceDenom_sum_ge_of_pow12 {k : ℕ} (hk : 4 ≤ k)
    (hpow : ∀ j ∈ Finset.Ico (k / 2) k, ceDenom j = (j : ℝ) ^ 12) :
    (k : ℝ) ^ 13 / (2 * (4 : ℝ) ^ 12) ≤ ∑ j ∈ Finset.range k, ceDenom j := by
  have hsub : Finset.Ico (k / 2) k ⊆ Finset.range k := fun j hj ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (ceDenom_pos j).le
  have hpt : ∀ j ∈ Finset.Ico (k / 2) k, ((k : ℝ) / 4) ^ 12 ≤ ceDenom j := by
    intro j hj
    rw [hpow j hj]
    have hj_ge : (k : ℝ) / 4 ≤ (j : ℝ) := by
      have hj_lo := (Finset.mem_Ico.mp hj).1
      have hj_r : (k : ℝ) ≤ 4 * (j : ℝ) := by exact_mod_cast (show k ≤ 4 * j by omega)
      linarith
    exact pow_le_pow_left₀ (by positivity) hj_ge 12
  have h2 := Finset.sum_le_sum hpt
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
  have hcard : (k : ℝ) / 2 ≤ ((k - k / 2 : ℕ) : ℝ) := by
    have hr : (k : ℝ) ≤ 2 * ((k - k / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ 2 * (k - k / 2) by omega)
    linarith
  have h3 : (k : ℝ) ^ 13 / (2 * (4 : ℝ) ^ 12) ≤
      ((k - k / 2 : ℕ) : ℝ) * ((k : ℝ) / 4) ^ 12 := by
    calc
      (k : ℝ) ^ 13 / (2 * (4 : ℝ) ^ 12) = ((k : ℝ) / 2) * ((k : ℝ) / 4) ^ 12 := by ring
      _ ≤ ((k - k / 2 : ℕ) : ℝ) * ((k : ℝ) / 4) ^ 12 :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
  exact le_trans h3 (le_trans h2 h1)

private theorem ceDenom_sum_ceScale_ge {r : ℕ} (hr : 1 ≤ r) :
    (ceScale r : ℝ) ^ 13 / (2 : ℝ) ^ 13 ≤ ∑ j ∈ Finset.range (ceScale r), ceDenom j := by
  have hsub : Finset.Ico (ceScale r / 2) (ceScale r) ⊆ Finset.range (ceScale r) := fun j hj ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (ceDenom_pos j).le
  have hpow : ∀ j ∈ Finset.Ico (ceScale r / 2) (ceScale r), ceDenom j = (j : ℝ) ^ 12 := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hj_lo, hj_hi⟩
    by_cases hr1 : r = 1
    · subst hr1
      exact ceDenom_eq_pow12_of_lt_scale1 (by rw [ceScale_one] at hj_lo; omega) hj_hi
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hr'1 : 1 ≤ r' := by omega
      apply ceDenom_eq_pow12_of_scale_sq_half hr'1 _ hj_hi
      have hle : ceScale r' ^ 2 ≤ ceScale (r' + 1) := by
        rw [ceScale_succ]
        have hpos := ceScale_pos r'
        calc
          ceScale r' ^ 2 = ceScale r' ^ 2 * 1 := (mul_one _).symm
          _ ≤ ceScale r' ^ 2 * ceScale r' := Nat.mul_le_mul_left _ hpos
          _ = ceScale r' ^ 3 := by ring
      exact le_trans (Nat.div_le_div_right hle) hj_lo
  have hev := ceScale_even r
  have hpt : ∀ j ∈ Finset.Ico (ceScale r / 2) (ceScale r),
      ((ceScale r : ℝ) / 2) ^ 12 ≤ ceDenom j := by
    intro j hj
    rw [hpow j hj]
    have hj_lo := (Finset.mem_Ico.mp hj).1
    have hj_ge : (ceScale r : ℝ) / 2 ≤ (j : ℝ) := by
      have hr' : (ceScale r : ℝ) ≤ 2 * (j : ℝ) := by
        exact_mod_cast (show ceScale r ≤ 2 * j by omega)
      linarith
    exact pow_le_pow_left₀ (by positivity) hj_ge 12
  have h2 := Finset.sum_le_sum hpt
  rw [Finset.sum_const, Nat.card_Ico, show ceScale r - ceScale r / 2 = ceScale r / 2 by omega,
    nsmul_eq_mul] at h2
  have hhalf : ((ceScale r / 2 : ℕ) : ℝ) = (ceScale r : ℝ) / 2 := by
    have hr' : 2 * ((ceScale r / 2 : ℕ) : ℝ) = (ceScale r : ℝ) := by exact_mod_cast hev
    linarith
  rw [hhalf] at h2
  have h3 : (ceScale r : ℝ) ^ 13 / (2 : ℝ) ^ 13 =
      ((ceScale r : ℝ) / 2) * ((ceScale r : ℝ) / 2) ^ 12 := by ring
  rw [h3]
  exact le_trans h2 h1

private theorem summable_gap_bound :
    Summable (fun k : ℕ ↦
      if ceScale 1 ≤ k ∧ k < ceScale (ceBlockIdx k) ^ 2 then
        (2 : ℝ) ^ 18 / (ceScale (ceBlockIdx k) : ℝ) ^ 3
      else 0) := by
  set v : ℕ → ℝ := fun k ↦
    if ceScale 1 ≤ k ∧ k < ceScale (ceBlockIdx k) ^ 2 then
      (2 : ℝ) ^ 18 / (ceScale (ceBlockIdx k) : ℝ) ^ 3
    else 0
  have hv_nn : ∀ k, 0 ≤ v k := by
    intro k; dsimp only [v]; split_ifs <;> positivity
  refine summable_of_sum_range_le hv_nn (c := (2 : ℝ) ^ 19) fun K ↦ ?_
  let U : Finset ℕ := (Finset.Icc 1 K).biUnion (fun r ↦ Finset.Ico (ceScale r) (ceScale r ^ 2))
  have hsub : (Finset.range K).filter (fun k ↦ ceScale 1 ≤ k ∧ k < ceScale (ceBlockIdx k) ^ 2) ⊆
      U := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkK, hsc1, hlt_sq⟩
    have hk_lt : k < K := Finset.mem_range.mp hkK
    have hspec := ceBlockIdx_spec hsc1
    have hlt_r : ceBlockIdx k < ceScale (ceBlockIdx k) := lt_ceScale _
    exact Finset.mem_biUnion.mpr ⟨ceBlockIdx k, Finset.mem_Icc.mpr ⟨hspec.1, by omega⟩,
      Finset.mem_Ico.mpr ⟨hspec.2.1, hlt_sq⟩⟩
  have hstep1 : ∑ k ∈ Finset.range K, v k =
      ∑ k ∈ (Finset.range K).filter (fun k ↦ ceScale 1 ≤ k ∧ k < ceScale (ceBlockIdx k) ^ 2),
        v k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [v]; split_ifs <;> rfl
  have hstep2 : ∑ k ∈ Finset.range K, v k ≤ ∑ k ∈ U, v k := by
    rw [hstep1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hv_nn k
  have hstep3 := sum_biUnion_le_of_nonneg (Finset.Icc 1 K)
    (fun r ↦ Finset.Ico (ceScale r) (ceScale r ^ 2)) v hv_nn
  have hblock : ∀ r ∈ Finset.Icc 1 K,
      ∑ k ∈ Finset.Ico (ceScale r) (ceScale r ^ 2), v k ≤
        (2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ r := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hpos : (0 : ℝ) < (ceScale r : ℝ) := ceScale_pos_real r
    have hpt : ∀ k ∈ Finset.Ico (ceScale r) (ceScale r ^ 2),
        v k ≤ (2 : ℝ) ^ 18 / (ceScale r : ℝ) ^ 3 := by
      intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk_lo, hk_hi⟩
      have hsc_lt : ceScale r ^ 2 < ceScale (r + 1) := by
        rw [ceScale_succ]
        have h2 : 1 < ceScale r := lt_of_lt_of_le (by norm_num) (ceScale_ge_pow36 hr1)
        have hsq_pos : 0 < ceScale r ^ 2 := Nat.pow_pos (ceScale_pos r)
        calc
          ceScale r ^ 2 = ceScale r ^ 2 * 1 := (mul_one _).symm
          _ < ceScale r ^ 2 * ceScale r := Nat.mul_lt_mul_of_pos_left h2 hsq_pos
          _ = ceScale r ^ 3 := by ring
      have hidx : ceBlockIdx k = r := ceBlockIdx_eq_of_mem hr1 hk_lo (lt_trans hk_hi hsc_lt)
      dsimp only [v]
      split_ifs
      · rw [hidx]
      · positivity
    have hsum_k := Finset.sum_le_sum hpt
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_k
    have hcard : ((ceScale r ^ 2 - ceScale r : ℕ) : ℝ) ≤ (ceScale r : ℝ) ^ 2 := by
      exact_mod_cast Nat.sub_le (ceScale r ^ 2) (ceScale r)
    have h1 : ((ceScale r ^ 2 - ceScale r : ℕ) : ℝ) *
        ((2 : ℝ) ^ 18 / (ceScale r : ℝ) ^ 3) ≤ (2 : ℝ) ^ 18 / (ceScale r : ℝ) := by
      calc
        ((ceScale r ^ 2 - ceScale r : ℕ) : ℝ) * ((2 : ℝ) ^ 18 / (ceScale r : ℝ) ^ 3)
            ≤ (ceScale r : ℝ) ^ 2 * ((2 : ℝ) ^ 18 / (ceScale r : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (2 : ℝ) ^ 18 / (ceScale r : ℝ) := by field_simp
    have h2 : (2 : ℝ) ^ 18 / (ceScale r : ℝ) ≤ (2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ r := by
      have hpow : (2 : ℝ) ^ r ≤ (ceScale r : ℝ) := by exact_mod_cast two_pow_le_ceScale r
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    exact le_trans hsum_k (le_trans h1 h2)
  have hstep4 : ∑ r ∈ Finset.Icc 1 K, ∑ k ∈ Finset.Ico (ceScale r) (ceScale r ^ 2), v k ≤
      ∑ r ∈ Finset.range (K + 1), (2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ r := by
    refine le_trans (Finset.sum_le_sum hblock) ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
    exact fun r hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2)
  have hgeom : ∑ r ∈ Finset.range (K + 1), (2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ r ≤ (2 : ℝ) ^ 19 := by
    rw [← Finset.mul_sum]
    have hsum_half : ∑ r ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ r ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]
      have hrew : ((1 / 2 : ℝ) ^ (K + 1) - 1) / ((1 / 2 : ℝ) - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (K + 1) := by ring
      rw [hrew]
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
      linarith
    calc
      (2 : ℝ) ^ 18 * ∑ r ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ r
          ≤ (2 : ℝ) ^ 18 * 2 := mul_le_mul_of_nonneg_left hsum_half (by positivity)
      _ = (2 : ℝ) ^ 19 := by ring
  exact le_trans hstep2 (le_trans hstep3 (le_trans hstep4 hgeom))

/-- The associated mean harmonic weight sequence `μ_m` satisfies
`∑_{m=1}^\infty μ_m (1 + log m)^5 / m^2 < ∞`, ensuring `PBV_Λ(T^2) ⊆ CV_H(T^2)`. -/
theorem summable_meanHarmonicWeight_counterexampleLambda_log5 :
    Summable (fun m : ℕ ↦
      meanHarmonicWeight counterexampleLambda (m + 1) *
        (1 + Real.log ((m + 1 : ℕ) : ℝ)) ^ 5 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
  let g : ℕ → ℝ := fun n ↦
    meanHarmonicWeight counterexampleLambda n * (1 + Real.log (n : ℝ)) ^ 5 / (n : ℝ) ^ 2
  let blockSum : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), g n
  have hg_nn : ∀ n, 1 ≤ n → 0 ≤ g n := by
    intro n hn
    dsimp only [g]
    have hpos := meanHarmonicWeight_pos isProperLambdaSeq_counterexampleLambda hn
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  have hblock_nn : ∀ k, 0 ≤ blockSum k := fun k ↦
    Finset.sum_nonneg fun n hn ↦
      hg_nn n (le_trans (Nat.one_le_pow k 2 (by norm_num)) (Finset.mem_Ico.mp hn).1)
  let v0 : ℕ → ℝ := fun k ↦ if k < 2 ^ 22 then blockSum k else 0
  let v1 : ℕ → ℝ := fun k ↦ (64 * (4 : ℝ) ^ 12) * (1 / (k : ℝ) ^ 2)
  let v2 : ℕ → ℝ := fun k ↦
    if ceScale 1 ≤ k ∧ k < ceScale (ceBlockIdx k) ^ 2 then
      (2 : ℝ) ^ 18 / (ceScale (ceBlockIdx k) : ℝ) ^ 3
    else 0
  have hv0_sum : Summable v0 := by
    refine summable_of_ne_finset_zero (s := Finset.range (2 ^ 22)) fun k hk ↦ ?_
    dsimp only [v0]
    exact ite_eq_right_iff.mpr fun hlt ↦ absurd (Finset.mem_range.mpr hlt) hk
  have hv1_sum : Summable v1 :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (64 * (4 : ℝ) ^ 12)
  have hblock_le : ∀ k : ℕ, blockSum k ≤ v0 k + v1 k + v2 k := by
    intro k
    have hv0_nn : 0 ≤ v0 k := by
      dsimp only [v0]; split_ifs
      · exact hblock_nn k
      · exact le_rfl
    have hv1_nn : 0 ≤ v1 k := by dsimp only [v1]; positivity
    have hv2_nn : 0 ≤ v2 k := by dsimp only [v2]; split_ifs <;> positivity
    by_cases hk22 : k < 2 ^ 22
    · have : v0 k = blockSum k := ite_eq_left_iff.mpr fun h ↦ absurd hk22 h
      linarith
    · have hk1 : 1 ≤ k := by omega
      have hdyad := dyadic_block_meanHarmonic_le hk1
      by_cases hgap : ceScale 1 ≤ k ∧ k < ceScale (ceBlockIdx k) ^ 2
      · have hv2_eq : v2 k = (2 : ℝ) ^ 18 / (ceScale (ceBlockIdx k) : ℝ) ^ 3 :=
          ite_eq_left_iff.mpr fun h ↦ absurd hgap h
        set r := ceBlockIdx k
        have hspec := ceBlockIdx_spec hgap.1
        have hsc_pos : (0 : ℝ) < (ceScale r : ℝ) := ceScale_pos_real r
        have hS_ge : (ceScale r : ℝ) ^ 13 / (2 : ℝ) ^ 13 ≤
            ∑ j ∈ Finset.range k, ceDenom j :=
          le_trans (ceDenom_sum_ceScale_ge hspec.1)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hspec.2.1)
              fun j _ _ ↦ (ceDenom_pos j).le)
        have hnum_le : ((k + 2 : ℕ) : ℝ) ≤ 2 * (ceScale r : ℝ) ^ 2 := by
          have hsc36 := ceScale_ge_pow36 hspec.1
          have hsq2 : 2 ≤ ceScale r ^ 2 := by nlinarith
          exact_mod_cast (show k + 2 ≤ 2 * ceScale r ^ 2 by omega)
        have hbound : ((k + 2 : ℕ) : ℝ) ^ 5 / ∑ j ∈ Finset.range k, ceDenom j ≤
            (2 : ℝ) ^ 18 / (ceScale r : ℝ) ^ 3 := by
          calc
            ((k + 2 : ℕ) : ℝ) ^ 5 / ∑ j ∈ Finset.range k, ceDenom j
                ≤ (2 * (ceScale r : ℝ) ^ 2) ^ 5 / ((ceScale r : ℝ) ^ 13 / (2 : ℝ) ^ 13) :=
              div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hnum_le 5)
                (by positivity) hS_ge
            _ = (2 : ℝ) ^ 18 / (ceScale r : ℝ) ^ 3 := by field_simp
        have hle_v2 : blockSum k ≤ v2 k := by rw [hv2_eq]; exact le_trans hdyad hbound
        linarith
      · have hpow : ∀ j ∈ Finset.Ico (k / 2) k, ceDenom j = (j : ℝ) ^ 12 := by
          intro j hj
          rcases Finset.mem_Ico.mp hj with ⟨hj_lo, hj_hi⟩
          by_cases hk_sc1 : k < ceScale 1
          · exact ceDenom_eq_pow12_of_lt_scale1 (by omega) (lt_trans hj_hi hk_sc1)
          · have hspec := ceBlockIdx_spec (by omega : ceScale 1 ≤ k)
            have hsq_le : ceScale (ceBlockIdx k) ^ 2 ≤ k := by omega
            exact ceDenom_eq_pow12_of_scale_sq_half hspec.1
              (le_trans (Nat.div_le_div_right hsq_le) hj_lo) (lt_trans hj_hi hspec.2.2)
        have hS_ge := ceDenom_sum_ge_of_pow12 (by omega) hpow
        have hnum_le : ((k + 2 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
          exact_mod_cast (show k + 2 ≤ 2 * k by omega)
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hbound : ((k + 2 : ℕ) : ℝ) ^ 5 / ∑ j ∈ Finset.range k, ceDenom j ≤ v1 k := by
          dsimp only [v1]
          calc
            ((k + 2 : ℕ) : ℝ) ^ 5 / ∑ j ∈ Finset.range k, ceDenom j
                ≤ (2 * (k : ℝ)) ^ 5 / ((k : ℝ) ^ 13 / (2 * (4 : ℝ) ^ 12)) :=
              div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hnum_le 5)
                (by positivity) hS_ge
            _ = (64 * (4 : ℝ) ^ 12) * (1 / (k : ℝ) ^ 8) := by field_simp; norm_num
            _ ≤ (64 * (4 : ℝ) ^ 12) * (1 / (k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hk1_r (by norm_num)))
                (by positivity)
        have hle_v1 : blockSum k ≤ v1 k := le_trans hdyad hbound
        linarith
  have hblock_sum : Summable blockSum :=
    Summable.of_nonneg_of_le hblock_nn hblock_le ((hv0_sum.add hv1_sum).add summable_gap_bound)
  refine summable_of_sum_range_le (fun m ↦ hg_nn (m + 1) (Nat.succ_pos m))
    (c := ∑' k : ℕ, blockSum k) fun N ↦ ?_
  have hshift : ∑ m ∈ Finset.range N, g (m + 1) = ∑ n ∈ Finset.Ico 1 (N + 1), g n := by
    refine Finset.sum_nbij (fun m ↦ m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_Ico.mpr ⟨Nat.succ_pos m, Nat.succ_lt_succ (Finset.mem_range.mp hm)⟩
    · intro a _ b _ hab
      dsimp only at hab
      omega
    · intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨hn1, hnN⟩
      exact ⟨n - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hn1⟩
    · intro _ _
      rfl
  have hsub : Finset.Ico 1 (N + 1) ⊆ Finset.Ico 1 (2 ^ (N + 1)) :=
    Finset.Ico_subset_Ico_right Nat.lt_two_pow_self.le
  calc
    ∑ m ∈ Finset.range N, g (m + 1)
        = ∑ n ∈ Finset.Ico 1 (N + 1), g n := hshift
    _ ≤ ∑ n ∈ Finset.Ico 1 (2 ^ (N + 1)), g n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ hg_nn n (Finset.mem_Ico.mp hn).1
    _ = ∑ k ∈ Finset.range (N + 1), blockSum k := sum_dyadic_Ico g (N + 1)
    _ ≤ ∑' k : ℕ, blockSum k := hblock_sum.sum_le_tsum _ fun k _ ↦ hblock_nn k

end Papers.arxiv_1210_4440

end
end
