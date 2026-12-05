module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Allouch, Idriss Chana, Mostafa
   Belkasmi, "Iterative decoding of Generalized Parallel Concatenated Block codes using cyclic
   permutations", arXiv:1211.2960, https://arxiv.org/abs/1211.2960. Original paper copyright (c)
   2012 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.ZMod.Basic
public import PaperLib.InformationTheory.Coding.CyclicCode

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Component SIHO Decoder, Reliability Sorting, and Complexity Bounds

Formalization of Sections 1–2 of Allouch, Chana, and Belkasmi, *Iterative decoding of Generalized
Parallel Concatenated Block codes using cyclic permutations* (`arXiv:1211.2960`, `paper.md`
lines 17–98):

1. Binary antipodal (BPSK) modulation `bpskSign : ZMod 2 → ℝ` (`0 ↦ 1`, `1 ↦ -1`), group
   homomorphism into `{±1}`, channel modulation `bpskModulate`, and hard-decision demodulation
   `hardDecisionBit` / `hardDecision`.
2. Cyclic permutation stabilization of cyclic linear codes (`TauCeti.IsCyclicCode`,
   `TauCeti.cyclicShiftEquiv`, `TauCeti.permutationAut`) and optimal `k`-window reliability cyclic
   shift selection (Section 2.1, line 35).
3. Reliability magnitude sorting permutation `reliabilitySortPerm` realizing Equation (1)
   (`|q_0| ≥ |q_1| ≥ ⋯ ≥ |q_{n-1}|`, `paper.md` lines 42–48).
4. Exhaustive vs. threshold-stopping light SIHO component decoder (`lightThresholdDecode`,
   `lightEvalCount`), codeword membership, early-exit evaluation count bounds, and fallback
   equivalence (Section 2.1, lines 36–38).
5. Complexity expressions and strict dominance comparisons for the three SIHO variants in Table 1
   (`paper.md` lines 79–98).

## Main definitions

- `Papers.arxiv_1211_2960.bpskSign`, `bpskWord`, `bpskModulate`, `hardDecisionBit`,
  `hardDecision`
- `Papers.arxiv_1211_2960.cyclicWindowScore`
- `Papers.arxiv_1211_2960.reliabilitySortPerm`, `reliabilitySortedWord`
- `Papers.arxiv_1211_2960.exhaustiveDecode`, `lightStopIndex`, `lightThresholdDecode`,
  `lightEvalCount`
- `Papers.arxiv_1211_2960.sihoUnitCost`, `sihoComplexityV5`, `sihoComplexityV6`,
  `sihoComplexityLight`

## Main results

- `Papers.arxiv_1211_2960.cyclicShiftEquiv_pow_mem_permutationAut`: every power of the cyclic
  shift stabilizes any cyclic linear code.
- `Papers.arxiv_1211_2960.reliabilitySortedWord_antitone`: Equation (1) descending reliability
  ordering.
- `Papers.arxiv_1211_2960.lightThresholdDecode_cost_lt_of_exists` and
  `lightThresholdDecode_eq_exhaustive_of_forall_ge`: correctness and evaluation count of the light
  threshold-stopping component decoder.
- `Papers.arxiv_1211_2960.sihoComplexityLight_lt_v5`, `sihoComplexityLight_lt_v6`, and
  `sihoComplexityGain_v5`: Table 1 complexity dominance and percentage reduction.
-/

public section

namespace Papers.arxiv_1211_2960

open Finset TauCeti

/-! ### BPSK Antipodal Modulation and Hard Decisions -/

section BPSK

/-- Antipodal BPSK mapping from `ZMod 2` to `{-1, +1} ⊆ ℝ`, sending `0 ↦ 1` and `1 ↦ -1`. -/
def bpskSign (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

/-- Coordinatewise BPSK modulation of a binary word `x : ι → ZMod 2`. -/
def bpskWord {ι : Type*} (x : ι → ZMod 2) (i : ι) : ℝ :=
  bpskSign (x i)

/-- Coordinatewise sign modulation of a real vector `r` by a binary word `c`. -/
def bpskModulate {ι : Type*} (c : ι → ZMod 2) (r : ι → ℝ) (i : ι) : ℝ :=
  bpskSign (c i) * r i

private lemma zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  match b with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

@[simp]
theorem bpskSign_zero : bpskSign 0 = 1 := by
  unfold bpskSign
  simp

@[simp]
theorem bpskSign_one : bpskSign 1 = -1 := by
  unfold bpskSign
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [h]

@[simp]
theorem bpskWord_apply {ι : Type*} (x : ι → ZMod 2) (i : ι) :
    bpskWord x i = bpskSign (x i) := by
  rfl

@[simp]
theorem bpskModulate_apply {ι : Type*} (c : ι → ZMod 2) (r : ι → ℝ) (i : ι) :
    bpskModulate c r i = bpskSign (c i) * r i := by
  rfl

/-- Every BPSK symbol takes value `1` or `-1`. -/
theorem bpskSign_eq_one_or_neg_one (b : ZMod 2) : bpskSign b = 1 ∨ bpskSign b = -1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · exact Or.inl bpskSign_zero
  · exact Or.inr bpskSign_one

/-- Every BPSK symbol squares to `1`. -/
@[simp]
theorem bpskSign_sq (b : ZMod 2) : bpskSign b ^ 2 = 1 := by
  rcases bpskSign_eq_one_or_neg_one b with h | h <;> rw [h] <;> norm_num

/-- Multiplying a BPSK symbol by itself gives `1`. -/
@[simp]
theorem bpskSign_mul_self (b : ZMod 2) : bpskSign b * bpskSign b = 1 := by
  simpa only [sq] using bpskSign_sq b

/-- Every BPSK symbol is nonzero. -/
theorem bpskSign_ne_zero (b : ZMod 2) : bpskSign b ≠ 0 := by
  rcases bpskSign_eq_one_or_neg_one b with h | h <;> rw [h] <;> norm_num

/-- BPSK modulation is a group homomorphism from `(ZMod 2, +)` to `(ℝ, *)`. -/
theorem bpskSign_add (a b : ZMod 2) : bpskSign (a + b) = bpskSign a * bpskSign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 : ZMod 2) + 1 = 0 by decide]
    simp

/-- `bpskSign` is injective on `ZMod 2`. -/
theorem bpskSign_injective : Function.Injective bpskSign := by
  intro a b h
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rfl
  · rw [bpskSign_zero, bpskSign_one] at h; norm_num at h
  · rw [bpskSign_one, bpskSign_zero] at h; norm_num at h
  · rfl

/-- `bpskWord` is injective on binary words. -/
theorem bpskWord_injective {ι : Type*} : Function.Injective (bpskWord (ι := ι)) := by
  intro x y h
  ext i
  exact bpskSign_injective (congrFun h i)

/-- Hard-decision BPSK demodulation `1_{r < 0}` mapping soft real values to `ZMod 2`. -/
noncomputable def hardDecisionBit (r : ℝ) : ZMod 2 :=
  if r < 0 then 1 else 0

/-- Coordinatewise hard-decision BPSK demodulation of a real received vector. -/
noncomputable def hardDecision {ι : Type*} (r : ι → ℝ) (i : ι) : ZMod 2 :=
  hardDecisionBit (r i)

@[simp]
theorem hardDecision_apply {ι : Type*} (r : ι → ℝ) (i : ι) :
    hardDecision r i = hardDecisionBit (r i) := by
  rfl

/-- `hardDecisionBit r = 1` if and only if `r < 0`. -/
theorem hardDecisionBit_eq_one_iff (r : ℝ) : hardDecisionBit r = 1 ↔ r < 0 := by
  unfold hardDecisionBit
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `hardDecisionBit r = 0` if and only if `0 ≤ r`. -/
theorem hardDecisionBit_eq_zero_iff (r : ℝ) : hardDecisionBit r = 0 ↔ 0 ≤ r := by
  unfold hardDecisionBit
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

/-- Hard-decision demodulation recovers any noiseless BPSK symbol. -/
@[simp]
theorem hardDecisionBit_bpskSign (b : ZMod 2) :
    hardDecisionBit (bpskSign b) = b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [bpskSign_zero, hardDecisionBit_eq_zero_iff]
    norm_num
  · rw [bpskSign_one, hardDecisionBit_eq_one_iff]
    norm_num

/-- Any received value `r` strictly agreeing in sign with `bpskSign b` demodulates to `b`. -/
theorem hardDecisionBit_eq_of_mul_bpskSign_pos {r : ℝ} {b : ZMod 2}
    (h : 0 < bpskSign b * r) :
    hardDecisionBit r = b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [bpskSign_zero, one_mul] at h
    exact (hardDecisionBit_eq_zero_iff r).mpr h.le
  · rw [bpskSign_one, neg_one_mul] at h
    exact (hardDecisionBit_eq_one_iff r).mpr (by linarith)

/-- Hard-decision demodulation of a sign-modulated real value shifts the bit by `c` in `ZMod 2`
whenever `r ≠ 0`. -/
theorem hardDecisionBit_bpskSign_mul (c : ZMod 2) {r : ℝ} (hr : r ≠ 0) :
    hardDecisionBit (bpskSign c * r) = c + hardDecisionBit r := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp
  · rw [bpskSign_one, neg_one_mul]
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have h1 : hardDecisionBit r = 1 := (hardDecisionBit_eq_one_iff r).mpr hlt
      have h2 : hardDecisionBit (-r) = 0 := (hardDecisionBit_eq_zero_iff (-r)).mpr (by linarith)
      rw [h1, h2]
      decide
    · have h1 : hardDecisionBit r = 0 := (hardDecisionBit_eq_zero_iff r).mpr hgt.le
      have h2 : hardDecisionBit (-r) = 1 := (hardDecisionBit_eq_one_iff (-r)).mpr (by linarith)
      rw [h1, h2]
      decide

/-- Modulating by the all-zero binary word leaves any real vector unchanged. -/
@[simp]
theorem bpskModulate_zero {ι : Type*} (r : ι → ℝ) :
    bpskModulate (0 : ι → ZMod 2) r = r := by
  ext i
  simp

/-- Modulating successively by `c₁` and `c₂` equals modulating by `c₁ + c₂`. -/
theorem bpskModulate_bpskModulate {ι : Type*} (c₁ c₂ : ι → ZMod 2) (r : ι → ℝ) :
    bpskModulate c₁ (bpskModulate c₂ r) = bpskModulate (c₁ + c₂) r := by
  ext i
  simp only [bpskModulate_apply, Pi.add_apply, bpskSign_add, mul_assoc]

/-- Modulating a BPSK codeword `bpskWord x` by `c` yields `bpskWord (c + x)`. -/
theorem bpskModulate_bpskWord {ι : Type*} (c x : ι → ZMod 2) :
    bpskModulate c (bpskWord x) = bpskWord (c + x) := by
  ext i
  simp only [bpskModulate_apply, bpskWord_apply, Pi.add_apply, bpskSign_add]

end BPSK

/-! ### Cyclic Permutation Stabilization and Optimal `k`-Position Window (Sections 1 & 2.1) -/

section CyclicStabilization

/-- Every power of the cyclic shift linear equivalence belongs to `permutationAut C` whenever `C`
is a cyclic linear code (`paper.md` line 19: "the cyclic permutation which stabilizes all cyclic
codes"). -/
theorem cyclicShiftEquiv_pow_mem_permutationAut {R : Type*} [Semiring R] {n : ℕ}
    {C : LinearCode R (Fin n)} (hC : IsCyclicCode C) (t : ℕ) :
    (cyclicShiftEquiv R n) ^ t ∈ permutationAut C :=
  pow_mem (isCyclicCode_iff_mem_permutationAut.mp hC) t

/-- Every `t`-fold right cyclic shift maps a cyclic code `C` into itself. -/
theorem cyclicShiftEquiv_pow_mem {R : Type*} [Semiring R] {n : ℕ}
    {C : LinearCode R (Fin n)} (hC : IsCyclicCode C) (t : ℕ) {v : Fin n → R} (hv : v ∈ C) :
    ((cyclicShiftEquiv R n) ^ t) v ∈ C := by
  induction t with
  | zero => simpa using hv
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hC _ ih

/-- Every `t`-fold inverse (left) cyclic shift maps a cyclic code `C` into itself. -/
theorem cyclicShiftEquiv_symm_pow_mem {R : Type*} [Semiring R] {n : ℕ}
    {C : LinearCode R (Fin n)} (hC : IsCyclicCode C) (t : ℕ) {v : Fin n → R} (hv : v ∈ C) :
    ((cyclicShiftEquiv R n).symm ^ t) v ∈ C := by
  have hsymm : (cyclicShiftEquiv R n).symm ∈ permutationAut C :=
    inv_mem (isCyclicCode_iff_mem_permutationAut.mp hC)
  have hpow : (cyclicShiftEquiv R n).symm ^ t ∈ permutationAut C := pow_mem hsymm t
  have hmap : C.map (((cyclicShiftEquiv R n).symm ^ t).toLinearMap) = C :=
    (mem_permutationAut.mp hpow).2
  rw [← hmap]
  exact Submodule.mem_map_of_mem hv

/-- Permuting a received vector by a `t`-fold cyclic shift, applying any `C`-valued component
decoder, and shifting back produces a valid codeword in any cyclic code `C`. -/
theorem cyclicShift_decode_mem {R : Type*} [Semiring R] {n : ℕ}
    {C : LinearCode R (Fin n)} (hC : IsCyclicCode C)
    (dec : (Fin n → ℝ) → (Fin n → R)) (hdec : ∀ y, dec y ∈ C)
    (t : ℕ) (r : Fin n → ℝ) :
    ((cyclicShiftEquiv R n).symm ^ t) (dec (r ∘ ((cyclicShiftPerm n) ^ t).symm)) ∈ C :=
  cyclicShiftEquiv_symm_pow_mem hC t (hdec _)

/-- Sum of soft reliability magnitudes over the first `k` coordinates after a `t`-fold cyclic shift
of a received vector `r : Fin n → ℝ` (Section 2.1, `paper.md` line 35). -/
def cyclicWindowScore {n k : ℕ} (hk : k ≤ n) (r : Fin n → ℝ) (t : Fin n) : ℝ :=
  ∑ j : Fin k, |r (((cyclicShiftPerm n) ^ t.val) (Fin.castLE hk j))|

/-- The `k`-window reliability score is nonnegative. -/
theorem cyclicWindowScore_nonneg {n k : ℕ} (hk : k ≤ n) (r : Fin n → ℝ) (t : Fin n) :
    0 ≤ cyclicWindowScore hk r t :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Whenever `0 < n`, there exists a cyclic shift index `t₀ : Fin n` maximizing the `k`-position
reliability sum `cyclicWindowScore hk r t` over all `n` cyclic permutations (Section 2.1,
`paper.md` line 35). -/
theorem exists_max_cyclicWindowScore {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (r : Fin n → ℝ) :
    ∃ t₀ : Fin n, ∀ t : Fin n, cyclicWindowScore hk r t ≤ cyclicWindowScore hk r t₀ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨t₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (cyclicWindowScore hk r) hne
  exact ⟨t₀, fun t ↦ hmax t (Finset.mem_univ t)⟩

end CyclicStabilization

/-! ### Reliability Magnitude Sorting — Equation (1) (`paper.md` lines 42–48) -/

section ReliabilitySorting

/-- The permutation `σ : Equiv.Perm (Fin n)` sorting a received word `r : Fin n → ℝ` in descending
order of reliability magnitude `|r_i|` (Equation (1), `paper.md` lines 42–48). -/
noncomputable def reliabilitySortPerm {n : ℕ} (r : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i : Fin n ↦ OrderDual.toDual |r i|)

/-- The reliability-sorted received vector `q = σ(r)` with `q_i = r_{σ(i)}` (Equation (1)). -/
noncomputable def reliabilitySortedWord {n : ℕ} (r : Fin n → ℝ) : Fin n → ℝ :=
  r ∘ reliabilitySortPerm r

/-- Pointwise coordinate formula `q_i = r_{σ(i)}` from Equation (1). -/
theorem reliabilitySortedWord_apply {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    reliabilitySortedWord r i = r (reliabilitySortPerm r i) := by
  rfl

/-- **Equation (1)** (`paper.md` lines 43–48): the sorted vector `q = reliabilitySortedWord r`
satisfies `|q_0| ≥ |q_1| ≥ ⋯ ≥ |q_{n-1}|`. -/
theorem reliabilitySortedWord_antitone {n : ℕ} (r : Fin n → ℝ) :
    Antitone (fun i : Fin n ↦ |reliabilitySortedWord r i|) := by
  intro i j hij
  exact Tuple.monotone_sort (fun t : Fin n ↦ OrderDual.toDual |r t|) hij

/-- Reliability sorting preserves the squared Euclidean norm `∑ i, (q_i)^2 = ∑ i, (r_i)^2`. -/
theorem sum_sq_reliabilitySortedWord {n : ℕ} (r : Fin n → ℝ) :
    ∑ i : Fin n, (reliabilitySortedWord r i) ^ 2 = ∑ i : Fin n, (r i) ^ 2 :=
  Equiv.sum_comp (reliabilitySortPerm r) (fun i ↦ (r i) ^ 2)

/-- Reliability sorting preserves the sum of absolute magnitudes `∑ i, |q_i| = ∑ i, |r_i|`. -/
theorem sum_abs_reliabilitySortedWord {n : ℕ} (r : Fin n → ℝ) :
    ∑ i : Fin n, |reliabilitySortedWord r i| = ∑ i : Fin n, |r i| :=
  Equiv.sum_comp (reliabilitySortPerm r) (fun i ↦ |r i|)

end ReliabilitySorting

/-! ### Light Threshold-Stopping SIHO Component Decoder (Section 2.1, Fig. 1) -/

section ThresholdStopping

/-- Exhaustive minimum-cost decoder over a nonempty finite candidate list `cands : Fin K → α`. -/
noncomputable def exhaustiveDecode {α : Type*} {K : ℕ} (hK : 0 < K)
    (cands : Fin K → α) (cost : α → ℝ) : α :=
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  cands (Finset.exists_min_image Finset.univ (fun i ↦ cost (cands i)) hne).choose

/-- First candidate index achieving `cost (cands i) < threshold`, if one exists (`E_i^j < Threshold`
stopping criterion of Section 2.1, `paper.md` lines 36–38). -/
noncomputable def lightStopIndex {α : Type*} {K : ℕ}
    (cands : Fin K → α) (cost : α → ℝ) (threshold : ℝ) : Option (Fin K) := by
  classical
  exact if hex : ∃ n : ℕ, ∃ hn : n < K, cost (cands ⟨n, hn⟩) < threshold then
    some ⟨Nat.find hex, (Nat.find_spec hex).1⟩
  else
    none

/-- Light SIHO component decoder with early stopping: returns the first candidate satisfying
`cost (cands i) < threshold`, and otherwise falls back to `exhaustiveDecode`. -/
noncomputable def lightThresholdDecode {α : Type*} {K : ℕ} (hK : 0 < K)
    (cands : Fin K → α) (cost : α → ℝ) (threshold : ℝ) : α :=
  match lightStopIndex cands cost threshold with
  | some i => cands i
  | none => exhaustiveDecode hK cands cost

/-- Number `K_a` of candidate test sequences evaluated by `lightThresholdDecode` before stopping
(Table 1, `paper.md` lines 81–96). -/
noncomputable def lightEvalCount {α : Type*} {K : ℕ}
    (cands : Fin K → α) (cost : α → ℝ) (threshold : ℝ) : ℕ :=
  match lightStopIndex cands cost threshold with
  | some i => i.val + 1
  | none => K

/-- `exhaustiveDecode` always returns one of the input candidates. -/
theorem exhaustiveDecode_mem_range {α : Type*} {K : ℕ} (hK : 0 < K)
    (cands : Fin K → α) (cost : α → ℝ) :
    exhaustiveDecode hK cands cost ∈ Set.range cands :=
  ⟨_, rfl⟩

/-- `exhaustiveDecode` achieves minimum cost among all candidates. -/
theorem exhaustiveDecode_cost_le {α : Type*} {K : ℕ} (hK : 0 < K)
    (cands : Fin K → α) (cost : α → ℝ) (i : Fin K) :
    cost (exhaustiveDecode hK cands cost) ≤ cost (cands i) := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  exact (Finset.exists_min_image Finset.univ (fun j ↦ cost (cands j)) hne).choose_spec.2
    i (Finset.mem_univ i)

/-- `lightThresholdDecode` always returns one of the input candidates. -/
theorem lightThresholdDecode_mem_range {α : Type*} {K : ℕ} (hK : 0 < K)
    (cands : Fin K → α) (cost : α → ℝ) (threshold : ℝ) :
    lightThresholdDecode hK cands cost threshold ∈ Set.range cands := by
  unfold lightThresholdDecode
  cases lightStopIndex cands cost threshold with
  | some i => exact ⟨i, rfl⟩
  | none => exact exhaustiveDecode_mem_range hK cands cost

/-- If every candidate lies in a code `S`, then `lightThresholdDecode` outputs a codeword in `S`. -/
theorem lightThresholdDecode_mem_of_forall_mem {α : Type*} {K : ℕ} (hK : 0 < K)
    (cands : Fin K → α) (cost : α → ℝ) (threshold : ℝ) {S : Set α}
    (hS : ∀ i : Fin K, cands i ∈ S) :
    lightThresholdDecode hK cands cost threshold ∈ S := by
  obtain ⟨i, hi⟩ := lightThresholdDecode_mem_range hK cands cost threshold
  exact hi ▸ hS i

/-- Whenever `0 < K`, the evaluated candidate count `K_a` is at least `1`. -/
theorem lightEvalCount_pos {α : Type*} {K : ℕ} (hK : 0 < K)
    (cands : Fin K → α) (cost : α → ℝ) (threshold : ℝ) :
    0 < lightEvalCount cands cost threshold := by
  unfold lightEvalCount
  cases lightStopIndex cands cost threshold with
  | some i => exact Nat.succ_pos i.val
  | none => exact hK

/-- The evaluated candidate count `K_a` never exceeds the total candidate budget `K`. -/
theorem lightEvalCount_le {α : Type*} {K : ℕ}
    (cands : Fin K → α) (cost : α → ℝ) (threshold : ℝ) :
    lightEvalCount cands cost threshold ≤ K := by
  unfold lightEvalCount
  cases lightStopIndex cands cost threshold with
  | some i => exact i.isLt
  | none => exact le_rfl

/-- If some candidate satisfies `cost (cands i) < threshold`, then `lightThresholdDecode` stops
early and outputs a candidate whose cost is strictly below `threshold`. -/
theorem lightThresholdDecode_cost_lt_of_exists {α : Type*} {K : ℕ} (hK : 0 < K)
    (cands : Fin K → α) (cost : α → ℝ) (threshold : ℝ)
    (hex : ∃ i : Fin K, cost (cands i) < threshold) :
    cost (lightThresholdDecode hK cands cost threshold) < threshold := by
  classical
  have hnat : ∃ n : ℕ, ∃ hn : n < K, cost (cands ⟨n, hn⟩) < threshold :=
    let ⟨i, hi⟩ := hex; ⟨i.val, i.isLt, hi⟩
  unfold lightThresholdDecode lightStopIndex
  rw [dite_eq_left hnat]
  exact (Nat.find_spec hnat).2

/-- If index `i₀` is a candidate with `cost (cands i₀) < threshold`, then `lightEvalCount` is at
most `i₀.val + 1` (early exit occurs at or before `i₀`). -/
theorem lightEvalCount_le_succ_of_cost_lt {α : Type*} {K : ℕ}
    (cands : Fin K → α) (cost : α → ℝ) (threshold : ℝ) {i₀ : Fin K}
    (hi₀ : cost (cands i₀) < threshold) :
    lightEvalCount cands cost threshold ≤ i₀.val + 1 := by
  classical
  have hnat : ∃ n : ℕ, ∃ hn : n < K, cost (cands ⟨n, hn⟩) < threshold :=
    ⟨i₀.val, i₀.isLt, hi₀⟩
  unfold lightEvalCount lightStopIndex
  rw [dite_eq_left hnat]
  exact Nat.succ_le_succ (Nat.find_min' hnat ⟨i₀.isLt, hi₀⟩)

/-- When no candidate achieves `cost (cands i) < threshold`, `lightThresholdDecode` coincides with
`exhaustiveDecode` and evaluates all `K` candidates. -/
theorem lightThresholdDecode_eq_exhaustive_of_forall_ge {α : Type*} {K : ℕ} (hK : 0 < K)
    (cands : Fin K → α) (cost : α → ℝ) (threshold : ℝ)
    (hge : ∀ i : Fin K, threshold ≤ cost (cands i)) :
    lightThresholdDecode hK cands cost threshold = exhaustiveDecode hK cands cost ∧
      lightEvalCount cands cost threshold = K := by
  classical
  have hnone : ¬ ∃ n : ℕ, ∃ hn : n < K, cost (cands ⟨n, hn⟩) < threshold := by
    rintro ⟨n, hn, hlt⟩
    exact not_lt.mpr (hge ⟨n, hn⟩) hlt
  constructor
  · unfold lightThresholdDecode lightStopIndex
    rw [dite_eq_right hnone]
  · unfold lightEvalCount lightStopIndex
    rw [dite_eq_right hnone]

end ThresholdStopping

/-! ### Computational Complexity Comparison — Table 1 (`paper.md` lines 79–98) -/

section ComplexityTable1

/-- Common per-test-sequence complexity factor `log(n) * (n + log(n - k))` shared by all three
rows of Table 1 (`paper.md` lines 85–97). -/
noncomputable def sihoUnitCost (n k : ℕ) : ℝ :=
  Real.log (n : ℝ) * ((n : ℝ) + Real.log ((n - k : ℕ) : ℝ))

/-- Computational complexity `2^p · n · log(n) · (n + log(n - k))` of SIHO Variant [5]
(Table 1, row 1, `paper.md` line 88). -/
noncomputable def sihoComplexityV5 (n k p : ℕ) : ℝ :=
  (2 : ℝ) ^ p * (n : ℝ) * sihoUnitCost n k

/-- Computational complexity `2^(p'+1) · k · log(n) · (n + log(n - k))` of SIHO Variant [6]
(Table 1, row 2, `paper.md` line 89). -/
noncomputable def sihoComplexityV6 (n k p' : ℕ) : ℝ :=
  (2 : ℝ) ^ (p' + 1) * (k : ℝ) * sihoUnitCost n k

/-- Computational complexity `K_a · log(n) · (n + log(n - k))` of the proposed light algorithm
(Table 1, row 3, `paper.md` lines 90–95). -/
noncomputable def sihoComplexityLight (n k Ka : ℕ) : ℝ :=
  (Ka : ℝ) * sihoUnitCost n k

/-- For any nontrivial block code with `2 ≤ n` and `k < n`, the common factor
`sihoUnitCost n k = log(n) * (n + log(n - k))` is strictly positive. -/
theorem sihoUnitCost_pos {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    0 < sihoUnitCost n k := by
  unfold sihoUnitCost
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hdiff1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - k by omega)
  have hlogd : 0 ≤ Real.log ((n - k : ℕ) : ℝ) := Real.log_nonneg hdiff1
  have hpos : 0 < (n : ℝ) + Real.log ((n - k : ℕ) : ℝ) := by linarith
  exact mul_pos hlogn hpos

/-- Exact complexity ratio between the proposed light algorithm and Variant [5] (Table 1). -/
theorem sihoComplexityLight_div_v5 {n k p Ka : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    sihoComplexityLight n k Ka / sihoComplexityV5 n k p =
      (Ka : ℝ) / ((2 : ℝ) ^ p * (n : ℝ)) := by
  have hpos : sihoUnitCost n k ≠ 0 := (sihoUnitCost_pos hn hk).ne'
  unfold sihoComplexityLight sihoComplexityV5
  exact mul_div_mul_right _ _ hpos

/-- Exact complexity ratio between the proposed light algorithm and Variant [6] (Table 1). -/
theorem sihoComplexityLight_div_v6 {n k p' Ka : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    sihoComplexityLight n k Ka / sihoComplexityV6 n k p' =
      (Ka : ℝ) / ((2 : ℝ) ^ (p' + 1) * (k : ℝ)) := by
  have hpos : sihoUnitCost n k ≠ 0 := (sihoUnitCost_pos hn hk).ne'
  unfold sihoComplexityLight sihoComplexityV6
  exact mul_div_mul_right _ _ hpos

/-- Whenever `K_a < 2^p * n` (with `2 ≤ n` and `k < n`), the proposed light algorithm has strictly
lower Table 1 complexity than SIHO Variant [5]. -/
theorem sihoComplexityLight_lt_v5 {n k p Ka : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (hKa : Ka < 2 ^ p * n) :
    sihoComplexityLight n k Ka < sihoComplexityV5 n k p := by
  unfold sihoComplexityLight sihoComplexityV5
  have hcast : (Ka : ℝ) < (2 : ℝ) ^ p * (n : ℝ) := by exact_mod_cast hKa
  exact mul_lt_mul_of_pos_right hcast (sihoUnitCost_pos hn hk)

/-- Whenever `K_a < 2^(p'+1) * k` (with `2 ≤ n` and `k < n`), the proposed light algorithm has
strictly lower Table 1 complexity than SIHO Variant [6]. -/
theorem sihoComplexityLight_lt_v6 {n k p' Ka : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (hKa : Ka < 2 ^ (p' + 1) * k) :
    sihoComplexityLight n k Ka < sihoComplexityV6 n k p' := by
  unfold sihoComplexityLight sihoComplexityV6
  have hcast : (Ka : ℝ) < (2 : ℝ) ^ (p' + 1) * (k : ℝ) := by exact_mod_cast hKa
  exact mul_lt_mul_of_pos_right hcast (sihoUnitCost_pos hn hk)

/-- Fractional test-sequence complexity gain `1 - T_light / T_v5` equals `1 - K_a / (2^p * n)`
(Section 2.2, Fig. 3, `paper.md` line 58). -/
theorem sihoComplexityGain_v5 {n k p Ka : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    1 - sihoComplexityLight n k Ka / sihoComplexityV5 n k p =
      1 - (Ka : ℝ) / ((2 : ℝ) ^ p * (n : ℝ)) := by
  rw [sihoComplexityLight_div_v5 hn hk]

end ComplexityTable1

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Concrete non-degenerate witness for Section 2: cyclic single-parity-check code of length `7`
over `ZMod 2`, reliability sorting of a non-monotone vector, early stopping at candidate `2` out
of `4`, and Table 1 complexity dominance at `BCH(63, 51)` parameters (`K_a = 51`, `p = 6`). -/
theorem componentDecoder_nonvacuity_witness :
    let C : LinearCode (ZMod 2) (Fin 7) := singleParityCheckCode (ZMod 2) (Fin 7)
    let r : Fin 4 → ℝ := ![-0.2, 1.5, -0.9, 0.4]
    let cands : Fin 4 → Fin 3 → ZMod 2 := ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![0, 1, 1]]
    let cost : (Fin 3 → ZMod 2) → ℝ := fun v ↦ if v = 0 then 0.25 else 2.0
    (cyclicShiftEquiv (ZMod 2) 7) ^ 3 ∈ permutationAut C ∧
      |reliabilitySortedWord r 3| ≤ |reliabilitySortedWord r 0| ∧
      lightThresholdDecode (by decide : 0 < 4) cands cost 1.0 = ![0, 0, 0] ∧
      lightEvalCount cands cost 1.0 = 2 ∧
      sihoComplexityLight 63 51 51 < sihoComplexityV5 63 51 6 ∧
      sihoComplexityLight 63 51 51 < sihoComplexityV6 63 51 2 := by
  have hfind : lightStopIndex
      (![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ZMod 2)
      (fun v ↦ if v = 0 then (0.25 : ℝ) else 2.0) 1.0 = some ⟨1, by decide⟩ := by
    classical
    have h0 : (![0, 0, 0] : Fin 3 → ZMod 2) = 0 := by ext i; fin_cases i <;> rfl
    have hne : (![1, 1, 0] : Fin 3 → ZMod 2) ≠ 0 := by
      intro h; have h0' := congrFun h 0; simp at h0'
    have h1 : (if (![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ZMod 2)
        ⟨1, by decide⟩ = 0 then (0.25 : ℝ) else 2.0) < 1.0 := by
      have hc1 : (![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ZMod 2)
          ⟨1, by decide⟩ = 0 := h0
      rw [ite_eq_left hc1]
      norm_num
    have hnat : ∃ n : ℕ, ∃ hn : n < 4,
        (if (![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ZMod 2)
          ⟨n, hn⟩ = 0 then (0.25 : ℝ) else 2.0) < 1.0 :=
      ⟨1, by decide, h1⟩
    unfold lightStopIndex
    rw [dite_eq_left hnat]
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.find_eq_iff]
    refine ⟨⟨by decide, h1⟩, fun n hn ↦ ?_⟩
    have hn0 : n = 0 := by omega
    subst hn0
    rintro ⟨_, hlt⟩
    have hc0 : (![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ZMod 2)
        ⟨0, by decide⟩ ≠ 0 := hne
    rw [ite_eq_right hc0] at hlt
    norm_num at hlt
  refine ⟨cyclicShiftEquiv_pow_mem_permutationAut (isCyclicCode_singleParityCheckCode 7) 3,
    reliabilitySortedWord_antitone ![-0.2, 1.5, -0.9, 0.4] (by decide : (0 : Fin 4) ≤ 3),
    ?_, ?_,
    sihoComplexityLight_lt_v5 (by decide) (by decide) (by decide),
    sihoComplexityLight_lt_v6 (by decide) (by decide) (by decide)⟩
  · unfold lightThresholdDecode
    rw [hfind]
    rfl
  · unfold lightEvalCount
    rw [hfind]

end Witnesses

end Papers.arxiv_1211_2960
