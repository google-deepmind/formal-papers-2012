module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lily Briggs and Mukkai Krishnamoorthy,
   "Exploration of Network Scaling: Variations on Optimal Channel Networks", arXiv:1210.7572,
   https://arxiv.org/abs/1210.7572 (DOI: 10.1073/pnas.1313866110). Original preprint copyright
   (c) 2012 Lily Briggs and Mukkai Krishnamoorthy (retained under CC BY 3.0), licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties.
   Modifications: mathematical definitions, theorems, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Analysis.Convex.Majorization
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Concave Power-Sum Minimization for Bounded-Below Sums

This module formalizes concave power-sum minimization (`\label{lem3}`, Lemma 1 of Briggs and
Krishnamoorthy, `Analytical_Results.tex`) via majorization and
Karamata's inequality (`TauCeti.MajorizedBy.sum_comp_ge_of_concaveOn`).

Given `0 < n`, a lower bound `b`, and a target sum `s ≥ n * b`, concentrating all excess mass
`s - n * b` into a single coordinate defines `extremeSumVec n hn b s`, which majorizes every
vector `A : Fin n → ℝ` satisfying `∀ i, b ≤ A i` and `∑ i, A i = s`. For `0 ≤ γ ≤ 1`, concavity
of `x ↦ x ^ γ` on `[0, ∞)` yields the lower bound
`((n : ℝ) - 1) * b ^ γ + (s - ((n : ℝ) - 1) * b) ^ γ ≤ ∑ i, (A i) ^ γ`, extending monotonically
when only `s ≤ ∑ i, A i` is assumed and transferring to arbitrary nonempty `Finset`s and the
exact integer optimization problem of Lemma 1.

## Main declarations

* `Papers.arxiv_1210_7572.extremeSumVec`,
  `Papers.arxiv_1210_7572.extremeSumVec_def`,
  `Papers.arxiv_1210_7572.sum_comp_extremeSumVec`,
  `Papers.arxiv_1210_7572.sum_extremeSumVec`,
  `Papers.arxiv_1210_7572.sum_rpow_extremeSumVec`,
  `Papers.arxiv_1210_7572.extremeSumVec_ge`,
  `Papers.arxiv_1210_7572.extremeSumVec_monotone`,
  `Papers.arxiv_1210_7572.majorizedBy_extremeSumVec`
* `Papers.arxiv_1210_7572.sum_rpow_ge_of_ge_sum_eq`,
  `Papers.arxiv_1210_7572.sum_rpow_ge_of_ge_le_sum`,
  `Papers.arxiv_1210_7572.sum_rpow_ge_of_one_le_sum_ge`
* `Papers.arxiv_1210_7572.optimalVecLem3`,
  `Papers.arxiv_1210_7572.optimalVecLem3_def`,
  `Papers.arxiv_1210_7572.optimalVecLem3_ge_one`,
  `Papers.arxiv_1210_7572.sum_optimalVecLem3`,
  `Papers.arxiv_1210_7572.sum_rpow_optimalVecLem3`,
  `Papers.arxiv_1210_7572.lem3_int_optimal`,
  `Papers.arxiv_1210_7572.lem3_int_optimal_bound`
* `Papers.arxiv_1210_7572.finset_sum_rpow_ge_of_ge_le_sum`,
  `Papers.arxiv_1210_7572.finset_sum_rpow_ge_of_one_le_sum_ge`
* `Papers.arxiv_1210_7572.lem3_witness_fin3`,
  `Papers.arxiv_1210_7572.not_lem3_at_gamma_two`

## Source correspondence

* `\label{lem3}` (`Analytical_Results.tex`, lines 7–32):
  `Papers.arxiv_1210_7572.optimalVecLem3`,
  `Papers.arxiv_1210_7572.optimalVecLem3_ge_one`,
  `Papers.arxiv_1210_7572.sum_optimalVecLem3`,
  `Papers.arxiv_1210_7572.sum_rpow_optimalVecLem3`,
  `Papers.arxiv_1210_7572.lem3_int_optimal`,
  `Papers.arxiv_1210_7572.lem3_int_optimal_bound`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_1210_7572

/-! ### 1. Extreme concentrated vector and majorization -/

/-- The extreme concentrated vector in `Fin n → ℝ` of total sum `s` and baseline `b`, taking the
value `s - ((n : ℝ) - 1) * b` at the final coordinate `⟨n - 1, _⟩` and `b` everywhere else. -/
def extremeSumVec (n : ℕ) (hn : 0 < n) (b s : ℝ) : Fin n → ℝ :=
  fun i ↦ if i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then s - ((n : ℝ) - 1) * b else b

/-- Defining formula for `extremeSumVec`. -/
theorem extremeSumVec_def (n : ℕ) (hn : 0 < n) (b s : ℝ) :
    extremeSumVec n hn b s =
      fun i ↦ if i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then s - ((n : ℝ) - 1) * b else b :=
  rfl

@[simp, grind =]
theorem extremeSumVec_last (n : ℕ) (hn : 0 < n) (b s : ℝ) :
    extremeSumVec n hn b s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = s - ((n : ℝ) - 1) * b := by
  simp [extremeSumVec]

@[simp, grind =]
theorem extremeSumVec_of_ne {n : ℕ} {hn : 0 < n} (b s : ℝ) {i : Fin n}
    (hi : i ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :
    extremeSumVec n hn b s i = b := by
  simp [extremeSumVec, hi]

/-- Sum of `f` evaluated along `extremeSumVec n hn b s`. -/
theorem sum_comp_extremeSumVec (n : ℕ) (hn : 0 < n) (b s : ℝ) (f : ℝ → ℝ) :
    ∑ i, f (extremeSumVec n hn b s i) =
      ((n : ℝ) - 1) * f b + f (s - ((n : ℝ) - 1) * b) := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ f (extremeSumVec n hn b s i))
    (Finset.mem_univ lastIdx)]
  have hlast : extremeSumVec n hn b s lastIdx = s - ((n : ℝ) - 1) * b :=
    extremeSumVec_last n hn b s
  have hrest : ∑ i ∈ Finset.univ.erase lastIdx, f (extremeSumVec n hn b s i) =
      ((n : ℝ) - 1) * f b := by
    have hcongr : ∑ i ∈ Finset.univ.erase lastIdx, f (extremeSumVec n hn b s i) =
        ∑ _i ∈ Finset.univ.erase lastIdx, f b :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [extremeSumVec_of_ne b s (Finset.mem_erase.mp hi).1]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ lastIdx),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
  rw [hlast, hrest, add_comm]

/-- The entries of `extremeSumVec n hn b s` sum to `s`. -/
@[simp, grind =]
theorem sum_extremeSumVec (n : ℕ) (hn : 0 < n) (b s : ℝ) :
    ∑ i, extremeSumVec n hn b s i = s := by
  have h := sum_comp_extremeSumVec n hn b s id
  dsimp only [id_eq] at h
  linarith

/-- The `γ`-th power sum of `extremeSumVec n hn b s`. -/
theorem sum_rpow_extremeSumVec (n : ℕ) (hn : 0 < n) (b s γ : ℝ) :
    ∑ i, (extremeSumVec n hn b s i) ^ γ =
      ((n : ℝ) - 1) * b ^ γ + (s - ((n : ℝ) - 1) * b) ^ γ :=
  sum_comp_extremeSumVec n hn b s (fun x ↦ x ^ γ)

/-- When `(n : ℝ) * b ≤ s`, every entry of `extremeSumVec n hn b s` is at least `b`. -/
theorem extremeSumVec_ge {n : ℕ} (hn : 0 < n) {b s : ℝ} (hnb : (n : ℝ) * b ≤ s) (i : Fin n) :
    b ≤ extremeSumVec n hn b s i := by
  by_cases hi : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  · subst hi
    rw [extremeSumVec_last]
    linarith
  · rw [extremeSumVec_of_ne b s hi]

/-- When `(n : ℝ) * b ≤ s`, `extremeSumVec n hn b s` is monotone (nondecreasing). -/
theorem extremeSumVec_monotone {n : ℕ} (hn : 0 < n) {b s : ℝ} (hnb : (n : ℝ) * b ≤ s) :
    Monotone (extremeSumVec n hn b s) := by
  intro i j hij
  by_cases hj : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  · by_cases hi : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    · rw [hi, hj]
    · rw [extremeSumVec_of_ne b s hi, hj, extremeSumVec_last]
      linarith
  · have hij_val : i.val ≤ j.val := hij
    have hj_lt : j.val < n - 1 :=
      lt_of_le_of_ne (Nat.le_pred_of_lt j.isLt) fun h ↦ hj (Fin.ext h)
    have hi : i ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
      fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
    rw [extremeSumVec_of_ne b s hi, extremeSumVec_of_ne b s hj]

/-- Every tuple `A : Fin n → ℝ` bounded below by `b` with sum `s` is majorized by
`extremeSumVec n hn b s`. -/
theorem majorizedBy_extremeSumVec {n : ℕ} (hn : 0 < n) {b s : ℝ} {A : Fin n → ℝ}
    (hA : ∀ i, b ≤ A i) (hsum : ∑ i, A i = s) :
    TauCeti.MajorizedBy A (extremeSumVec n hn b s) := by
  have hnb : (n : ℝ) * b ≤ s := by
    have hle : ∑ _i : Fin n, b ≤ ∑ i : Fin n, A i := Finset.sum_le_sum fun i _ ↦ hA i
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum] using hle
  have hmono : Monotone (extremeSumVec n hn b s) := extremeSumVec_monotone hn hnb
  have hinc : TauCeti.incSort (extremeSumVec n hn b s) = extremeSumVec n hn b s :=
    TauCeti.incSort_eq_self_of_monotone hmono
  rw [TauCeti.majorizedBy_def, TauCeti.weaklySupermajorizedBy_def]
  refine ⟨fun k ↦ ?_, hsum.trans (sum_extremeSumVec n hn b s).symm⟩
  rcases le_or_gt n k with hnk | hkn
  · rw [TauCeti.prefixSum_of_le hnk, TauCeti.prefixSum_of_le hnk,
      TauCeti.sum_incSort, TauCeti.sum_incSort, sum_extremeSumVec, hsum]
  · rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i.val < k := (Finset.mem_filter.mp hi).2
    have hi_ne : i ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
      fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
    rw [hinc, extremeSumVec_of_ne b s hi_ne]
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_incSort A
    rw [hσ]
    exact hA (σ i)

/-! ### 2. Concave power-sum minimization -/

/-- **Concave power-sum minimization (fixed sum):** for `0 < n`, `0 ≤ b`, and `0 ≤ γ ≤ 1`,
every `A : Fin n → ℝ` with `∀ i, b ≤ A i` and `∑ i, A i = s` satisfies
`((n : ℝ) - 1) * b ^ γ + (s - ((n : ℝ) - 1) * b) ^ γ ≤ ∑ i, (A i) ^ γ`. -/
theorem sum_rpow_ge_of_ge_sum_eq {n : ℕ} (hn : 0 < n) {b s γ : ℝ} (hb : 0 ≤ b)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {A : Fin n → ℝ} (hA : ∀ i, b ≤ A i) (hsum : ∑ i, A i = s) :
    ((n : ℝ) - 1) * b ^ γ + (s - ((n : ℝ) - 1) * b) ^ γ ≤ ∑ i : Fin n, (A i) ^ γ := by
  have hnb : (n : ℝ) * b ≤ s := by
    have hle : ∑ _i : Fin n, b ≤ ∑ i : Fin n, A i := Finset.sum_le_sum fun i _ ↦ hA i
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum] using hle
  have hy_nonneg : ∀ i, extremeSumVec n hn b s i ∈ Set.Ici (0 : ℝ) := fun i ↦
    hb.trans (extremeSumVec_ge hn hnb i)
  have hmaj := majorizedBy_extremeSumVec hn hA hsum
  have hle := hmaj.sum_comp_ge_of_concaveOn (Real.concaveOn_rpow hγ0 hγ1) hy_nonneg
  rwa [sum_rpow_extremeSumVec] at hle

/-- **Concave power-sum minimization (lower-bounded sum):** for `0 < n`, `0 ≤ b`, `0 ≤ γ ≤ 1`,
and `(n : ℝ) * b ≤ s`, every `A : Fin n → ℝ` with `∀ i, b ≤ A i` and `s ≤ ∑ i, A i` satisfies
`((n : ℝ) - 1) * b ^ γ + (s - ((n : ℝ) - 1) * b) ^ γ ≤ ∑ i, (A i) ^ γ`. -/
theorem sum_rpow_ge_of_ge_le_sum {n : ℕ} (hn : 0 < n) {b s γ : ℝ} (hb : 0 ≤ b)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hnb : (n : ℝ) * b ≤ s) {A : Fin n → ℝ}
    (hA : ∀ i, b ≤ A i) (hsum : s ≤ ∑ i, A i) :
    ((n : ℝ) - 1) * b ^ γ + (s - ((n : ℝ) - 1) * b) ^ γ ≤ ∑ i : Fin n, (A i) ^ γ := by
  have hmain := sum_rpow_ge_of_ge_sum_eq hn hb hγ0 hγ1 hA rfl
  have hbase_nonneg : 0 ≤ s - ((n : ℝ) - 1) * b := by linarith
  have hrpow_le : (s - ((n : ℝ) - 1) * b) ^ γ ≤ (∑ i, A i - ((n : ℝ) - 1) * b) ^ γ :=
    Real.rpow_le_rpow hbase_nonneg (by linarith) hγ0
  linarith

/-- Specialization of `sum_rpow_ge_of_ge_le_sum` to unit lower bound `b = 1`. -/
theorem sum_rpow_ge_of_one_le_sum_ge {n : ℕ} (hn : 0 < n) {s γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hns : (n : ℝ) ≤ s) {A : Fin n → ℝ}
    (hA : ∀ i, 1 ≤ A i) (hsum : s ≤ ∑ i, A i) :
    ((n : ℝ) - 1) + (s - ((n : ℝ) - 1)) ^ γ ≤ ∑ i : Fin n, (A i) ^ γ := by
  have h := sum_rpow_ge_of_ge_le_sum hn zero_le_one hγ0 hγ1 (by simpa using hns) hA hsum
  simpa only [Real.one_rpow, mul_one] using h

/-! ### 3. Integer optimization lemma -/

/-- The optimal integer configuration `(1, ..., 1, m + 1)` in `Fin n → ℤ` of sum `(n : ℤ) + m`. -/
def optimalVecLem3 (n : ℕ) (hn : 0 < n) (m : ℕ) : Fin n → ℤ :=
  fun i ↦ if i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then (m : ℤ) + 1 else 1

/-- Defining formula for `optimalVecLem3`. -/
theorem optimalVecLem3_def (n : ℕ) (hn : 0 < n) (m : ℕ) :
    optimalVecLem3 n hn m =
      fun i ↦ if i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then (m : ℤ) + 1 else 1 :=
  rfl

@[simp, grind =]
theorem optimalVecLem3_last (n : ℕ) (hn : 0 < n) (m : ℕ) :
    optimalVecLem3 n hn m ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = (m : ℤ) + 1 := by
  simp [optimalVecLem3]

@[simp, grind =]
theorem optimalVecLem3_of_ne {n : ℕ} {hn : 0 < n} (m : ℕ) {i : Fin n}
    (hi : i ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :
    optimalVecLem3 n hn m i = 1 := by
  simp [optimalVecLem3, hi]

/-- Every entry of `optimalVecLem3 n hn m` is at least `1`. -/
theorem optimalVecLem3_ge_one (n : ℕ) (hn : 0 < n) (m : ℕ) (i : Fin n) :
    1 ≤ optimalVecLem3 n hn m i := by
  by_cases hi : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  · subst hi
    rw [optimalVecLem3_last]
    omega
  · rw [optimalVecLem3_of_ne m hi]

/-- The entries of `optimalVecLem3 n hn m` sum to `(n : ℤ) + m`. -/
@[simp, grind =]
theorem sum_optimalVecLem3 (n : ℕ) (hn : 0 < n) (m : ℕ) :
    ∑ i, optimalVecLem3 n hn m i = (n : ℤ) + m := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [← Finset.add_sum_erase Finset.univ (optimalVecLem3 n hn m) (Finset.mem_univ lastIdx)]
  have hlast : optimalVecLem3 n hn m lastIdx = (m : ℤ) + 1 := optimalVecLem3_last n hn m
  have hrest : ∑ i ∈ Finset.univ.erase lastIdx, optimalVecLem3 n hn m i = (n : ℤ) - 1 := by
    have hcongr : ∑ i ∈ Finset.univ.erase lastIdx, optimalVecLem3 n hn m i =
        ∑ _i ∈ Finset.univ.erase lastIdx, (1 : ℤ) :=
      Finset.sum_congr rfl fun i hi ↦ optimalVecLem3_of_ne m (Finset.mem_erase.mp hi).1
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ lastIdx),
      Finset.card_fin, nsmul_eq_mul, mul_one, Int.ofNat_sub (Nat.succ_le_of_lt hn),
      Int.ofNat_one]
  rw [hlast, hrest]
  ring

private theorem cast_optimalVecLem3_eq_extremeSumVec (n : ℕ) (hn : 0 < n) (m : ℕ) (i : Fin n) :
    (optimalVecLem3 n hn m i : ℝ) = extremeSumVec n hn 1 ((n : ℝ) + m) i := by
  by_cases hi : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  · subst hi
    rw [optimalVecLem3_last, extremeSumVec_last]
    push_cast
    ring
  · rw [optimalVecLem3_of_ne m hi, extremeSumVec_of_ne 1 ((n : ℝ) + m) hi]
    norm_num

/-- Closed form for the `γ`-th power sum of `optimalVecLem3 n hn m`. -/
@[simp]
theorem sum_rpow_optimalVecLem3 (n : ℕ) (hn : 0 < n) (m : ℕ) (γ : ℝ) :
    ∑ i, (optimalVecLem3 n hn m i : ℝ) ^ γ = ((n : ℝ) - 1) + ((m : ℝ) + 1) ^ γ := by
  simp_rw [cast_optimalVecLem3_eq_extremeSumVec, sum_rpow_extremeSumVec, Real.one_rpow, mul_one]
  ring_nf

/-- Explicit lower bound for integer concave power-sum minimization: for `0 < n`, `m : ℕ`,
`0 ≤ γ ≤ 1`, and `A : Fin n → ℤ` with `∀ i, 1 ≤ A i` and `∑ i, A i = (n : ℤ) + m`, we have
`((n : ℝ) - 1) + ((m : ℝ) + 1) ^ γ ≤ ∑ i, (A i : ℝ) ^ γ`. -/
theorem lem3_int_optimal_bound {n : ℕ} (hn : 0 < n) {m : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {A : Fin n → ℤ} (hA : ∀ i, 1 ≤ A i) (hsum : ∑ i, A i = (n : ℤ) + m) :
    ((n : ℝ) - 1) + ((m : ℝ) + 1) ^ γ ≤ ∑ i : Fin n, (A i : ℝ) ^ γ := by
  have hA' : ∀ i, (1 : ℝ) ≤ (A i : ℝ) := fun i ↦ by exact_mod_cast hA i
  have hsum' : ∑ i, (A i : ℝ) = (n : ℝ) + m := by exact_mod_cast hsum
  have h := sum_rpow_ge_of_ge_sum_eq hn zero_le_one hγ0 hγ1 hA' hsum'
  simp only [Real.one_rpow, mul_one] at h
  have hrhs : (n : ℝ) + m - ((n : ℝ) - 1) = (m : ℝ) + 1 := by ring
  rwa [hrhs] at h

/-- Optimality of `optimalVecLem3 n hn m` for integer concave power-sum minimization: for `0 < n`,
`m : ℕ`, `0 ≤ γ ≤ 1`, and any `A : Fin n → ℤ` with `∀ i, 1 ≤ A i` and `∑ i, A i = (n : ℤ) + m`,
`∑ i, (optimalVecLem3 n hn m i : ℝ) ^ γ ≤ ∑ i, (A i : ℝ) ^ γ`. -/
theorem lem3_int_optimal {n : ℕ} (hn : 0 < n) {m : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {A : Fin n → ℤ} (hA : ∀ i, 1 ≤ A i) (hsum : ∑ i, A i = (n : ℤ) + m) :
    ∑ i : Fin n, (optimalVecLem3 n hn m i : ℝ) ^ γ ≤ ∑ i : Fin n, (A i : ℝ) ^ γ := by
  rw [sum_rpow_optimalVecLem3]
  exact lem3_int_optimal_bound hn hγ0 hγ1 hA hsum

/-! ### 4. `Finset` versions -/

/-- Concave power-sum minimization over any nonempty `Finset`:
for `S : Finset α` nonempty, `0 ≤ b`, `0 ≤ γ ≤ 1`, `(S.card : ℝ) * b ≤ s`,
`∀ i ∈ S, b ≤ A i`, and `s ≤ ∑ i ∈ S, A i`, we have
`((S.card : ℝ) - 1) * b ^ γ + (s - ((S.card : ℝ) - 1) * b) ^ γ ≤ ∑ i ∈ S, (A i) ^ γ`. -/
theorem finset_sum_rpow_ge_of_ge_le_sum {α : Type*} (S : Finset α) (hS : S.Nonempty)
    {b s γ : ℝ} (hb : 0 ≤ b) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hnb : (S.card : ℝ) * b ≤ s)
    {A : α → ℝ} (hA : ∀ i ∈ S, b ≤ A i) (hsum : s ≤ ∑ i ∈ S, A i) :
    ((S.card : ℝ) - 1) * b ^ γ + (s - ((S.card : ℝ) - 1) * b) ^ γ ≤ ∑ i ∈ S, (A i) ^ γ := by
  let e : S ≃ Fin S.card := S.equivFin
  let A' : Fin S.card → ℝ := fun k ↦ A (e.symm k).1
  have hA' : ∀ k, b ≤ A' k := fun k ↦ hA (e.symm k).1 (e.symm k).2
  have hsumA' : ∑ k : Fin S.card, A' k = ∑ i ∈ S, A i := by
    change ∑ k : Fin S.card, A (e.symm k).1 = ∑ i ∈ S, A i
    rw [Equiv.sum_comp e.symm (fun x : S ↦ A x.1), Finset.sum_coe_sort S A]
  have hsumPow' : ∑ k : Fin S.card, (A' k) ^ γ = ∑ i ∈ S, (A i) ^ γ := by
    change ∑ k : Fin S.card, (A (e.symm k).1) ^ γ = ∑ i ∈ S, (A i) ^ γ
    rw [Equiv.sum_comp e.symm (fun x : S ↦ (A x.1) ^ γ),
      Finset.sum_coe_sort S (fun i ↦ (A i) ^ γ)]
  rw [← hsumPow']
  exact sum_rpow_ge_of_ge_le_sum hS.card_pos hb hγ0 hγ1 hnb hA' (hsum.trans_eq hsumA'.symm)

/-- Specialization of `finset_sum_rpow_ge_of_ge_le_sum` to unit lower bound `b = 1`. -/
theorem finset_sum_rpow_ge_of_one_le_sum_ge {α : Type*} (S : Finset α) (hS : S.Nonempty)
    {s γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hns : (S.card : ℝ) ≤ s)
    {A : α → ℝ} (hA : ∀ i ∈ S, 1 ≤ A i) (hsum : s ≤ ∑ i ∈ S, A i) :
    ((S.card : ℝ) - 1) + (s - ((S.card : ℝ) - 1)) ^ γ ≤ ∑ i ∈ S, (A i) ^ γ := by
  have h := finset_sum_rpow_ge_of_ge_le_sum S hS zero_le_one hγ0 hγ1
    (by simpa using hns) hA hsum
  simpa only [Real.one_rpow, mul_one] using h

/-! ### 5. Concrete attainment and sharpness witnesses -/

/-- Attainment witness for `n = 3`, `m = 4`, `γ = 1 / 2`: `optimalVecLem3` evaluates to
`![1, 1, 5]`, is feasible of sum `7`, achieves `2 + √5`, and minimizes `∑ i, (A i) ^ (1 / 2)`
over all feasible integer vectors of length `3` and sum `7`. -/
theorem lem3_witness_fin3 :
    optimalVecLem3 3 (by decide) 4 = ![1, 1, 5] ∧
      (∀ i, 1 ≤ optimalVecLem3 3 (by decide) 4 i) ∧
      ∑ i, optimalVecLem3 3 (by decide) 4 i = (3 : ℤ) + (4 : ℕ) ∧
      ∑ i, (optimalVecLem3 3 (by decide) 4 i : ℝ) ^ (1 / 2 : ℝ) = 2 + Real.sqrt 5 ∧
      ∀ A : Fin 3 → ℤ, (∀ i, 1 ≤ A i) → ∑ i, A i = (3 : ℤ) + (4 : ℕ) →
        2 + Real.sqrt 5 ≤ ∑ i, (A i : ℝ) ^ (1 / 2 : ℝ) := by
  have hvec : optimalVecLem3 3 (by decide) 4 = ![1, 1, 5] := by
    ext i
    fin_cases i <;> simp [optimalVecLem3_def]
  have hval : ∑ i, (optimalVecLem3 3 (by decide) 4 i : ℝ) ^ (1 / 2 : ℝ) = 2 + Real.sqrt 5 := by
    rw [sum_rpow_optimalVecLem3, Real.sqrt_eq_rpow]
    norm_num
  refine ⟨hvec, optimalVecLem3_ge_one 3 (by decide) 4, sum_optimalVecLem3 3 (by decide) 4, hval,
    fun A hA hsum ↦ ?_⟩
  rw [← hval]
  exact lem3_int_optimal (by decide) (by norm_num) (by norm_num) hA hsum

/-- Sharpness counterexample showing the concavity hypothesis `γ ≤ 1` cannot be dropped:
at `γ = 2`, `n = 2`, `m = 2`, the balanced vector `A = ![2, 2]` satisfies `∀ i, 1 ≤ A i` and
`∑ i, A i = 4`, yet `2 ^ 2 + 2 ^ 2 = 8 < 10 = 1 ^ 2 + 3 ^ 2`. -/
theorem not_lem3_at_gamma_two :
    ∃ A : Fin 2 → ℤ,
      (∀ i, 1 ≤ A i) ∧ ∑ i, A i = (2 : ℤ) + (2 : ℕ) ∧
        ∑ i, (A i : ℝ) ^ (2 : ℝ) = 8 ∧
        ∑ i, (optimalVecLem3 2 (by decide) 2 i : ℝ) ^ (2 : ℝ) = 10 ∧
        ∑ i, (A i : ℝ) ^ (2 : ℝ) < ∑ i, (optimalVecLem3 2 (by decide) 2 i : ℝ) ^ (2 : ℝ) := by
  refine ⟨![2, 2], fun i ↦ by fin_cases i <;> decide, by simp [Fin.sum_univ_two], ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat]
    norm_num
  · rw [sum_rpow_optimalVecLem3]
    norm_num
  · rw [sum_rpow_optimalVecLem3]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat]
    norm_num

end Papers.arxiv_1210_7572
