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

import Mathlib.Algebra.Field.ZMod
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
   `lightEvalCount`), codeword membership, early-exit evaluation count bounds, fallback
   equivalence, and concrete cyclic-permutation light SIHO composition (`cyclicWindowOrder`,
   `leastRelErrorPattern`, `cyclicLightDecode`, `cyclicGenSysEncode`) with codeword membership
   and BPSK codeword equivariance (Section 2.1, Fig. 1, lines 36–38).
5. Complexity expressions and strict dominance comparisons for the three SIHO variants in Table 1
   (`paper.md` lines 79–98).

## Main definitions

- `Papers.arxiv_1211_2960.bpskSign`, `bpskWord`, `bpskModulate`, `hardDecisionBit`,
  `hardDecision`
- `Papers.arxiv_1211_2960.cyclicWindowScore`, `cyclicWindowOrder`, `leastRelErrorPattern`
- `Papers.arxiv_1211_2960.reliabilitySortPerm`, `reliabilitySortedWord`
- `Papers.arxiv_1211_2960.exhaustiveDecode`, `lightStopIndex`, `lightThresholdDecode`,
  `lightEvalCount`, `cyclicLightCandidate`, `cyclicLightDecode`, `cyclicLightEvalCount`,
  `cyclicGenSysEncode`
- `Papers.arxiv_1211_2960.sihoUnitCost`, `sihoComplexityV5`, `sihoComplexityV6`,
  `sihoComplexityLight`

## Main results

- `Papers.arxiv_1211_2960.cyclicShiftEquiv_pow_mem_permutationAut`: every power of the cyclic
  shift stabilizes any cyclic linear code.
- `Papers.arxiv_1211_2960.sum_abs_cyclicShift_sys_eq_cyclicWindowScore` and
  `cyclicWindowOrder_zero_max_sys_sum`: exact alignment between `cyclicWindowScore` and the
  systematic window extracted by `cyclicLightCandidate`.
- `Papers.arxiv_1211_2960.reliabilitySortedWord_antitone`: Equation (1) descending reliability
  ordering.
- `Papers.arxiv_1211_2960.lightThresholdDecode_cost_lt_of_exists` and
  `lightThresholdDecode_eq_exhaustive_of_forall_ge`: correctness and evaluation count of the light
  threshold-stopping component decoder.
- `Papers.arxiv_1211_2960.cyclicLightDecode_mem`, `cyclicLightDecode_bpskModulate`,
  `cyclicGenSysEncode_mem`, `cyclicGenSysEncode_reencode`, and
  `cyclicLightDecode_nonzero_shift_witness`: codeword membership, BPSK equivariance, and non-`t = 0`
  optimal-window recovery of the cyclic-permutation light SIHO decoder.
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
`(cyclicShiftEquiv ℝ n) ^ t.val` of `r : Fin n → ℝ` (`r ∘ ((cyclicShiftPerm n) ^ t.val).symm`;
Section 2.1, `paper.md` line 35). -/
def cyclicWindowScore {n k : ℕ} (hk : k ≤ n) (r : Fin n → ℝ) (t : Fin n) : ℝ :=
  ∑ j : Fin k, |r (((cyclicShiftPerm n) ^ t.val).symm (Fin.castLE hk j))|

/-- Defining equation for `cyclicWindowScore`. -/
theorem cyclicWindowScore_apply {n k : ℕ} (hk : k ≤ n) (r : Fin n → ℝ) (t : Fin n) :
    cyclicWindowScore hk r t =
      ∑ j : Fin k, |r (((cyclicShiftPerm n) ^ t.val).symm (Fin.castLE hk j))| := by
  unfold cyclicWindowScore
  rfl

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

/-! ### Cyclic-Permutation Light SIHO Decoder (Section 2.1, Fig. 1) -/

section CyclicLightDecoder

open Polynomial

/-- Permutation of cyclic shift indices `Fin n` ordered by descending `k`-window reliability sum
`cyclicWindowScore hk r t` (Section 2.1, `paper.md` line 35). -/
noncomputable def cyclicWindowOrder {n k : ℕ} (hk : k ≤ n) (r : Fin n → ℝ) :
    Equiv.Perm (Fin n) :=
  Tuple.sort (fun t : Fin n ↦ OrderDual.toDual (cyclicWindowScore hk r t))

/-- `cyclicWindowOrder` orders cyclic shifts in descending order of `cyclicWindowScore`. -/
theorem cyclicWindowOrder_antitone {n k : ℕ} (hk : k ≤ n) (r : Fin n → ℝ) :
    Antitone (fun s : Fin n ↦ cyclicWindowScore hk r (cyclicWindowOrder hk r s)) :=
  fun _ _ h ↦ Tuple.monotone_sort (fun t : Fin n ↦ OrderDual.toDual (cyclicWindowScore hk r t)) h

/-- `cyclicWindowScore` is invariant under coordinatewise BPSK sign modulation. -/
theorem cyclicWindowScore_bpskModulate {n k : ℕ} (hk : k ≤ n) (c : Fin n → ZMod 2)
    (r : Fin n → ℝ) (t : Fin n) :
    cyclicWindowScore hk (bpskModulate c r) t = cyclicWindowScore hk r t := by
  unfold cyclicWindowScore
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bpskModulate_apply, abs_mul]
  have h1 : |bpskSign (c (((cyclicShiftPerm n ^ t.val).symm (Fin.castLE hk j))))| = 1 := by
    rcases bpskSign_eq_one_or_neg_one
        (c (((cyclicShiftPerm n ^ t.val).symm (Fin.castLE hk j)))) with h | h <;>
      rw [h] <;> norm_num
  rw [h1, one_mul]

/-- `cyclicWindowOrder` is invariant under coordinatewise BPSK sign modulation. -/
theorem cyclicWindowOrder_bpskModulate {n k : ℕ} (hk : k ≤ n) (c : Fin n → ZMod 2)
    (r : Fin n → ℝ) :
    cyclicWindowOrder hk (bpskModulate c r) = cyclicWindowOrder hk r := by
  unfold cyclicWindowOrder
  congr 1
  ext t
  exact congrArg OrderDual.toDual (cyclicWindowScore_bpskModulate hk c r t)

/-- Alignment identity: the systematic window
`y_sys j = (y ∘ ((cyclicShiftPerm (k + r)) ^ t.val).symm) (Fin.castAdd r j)`
extracted by `cyclicLightCandidate` has total reliability magnitude equal to
`cyclicWindowScore (Nat.le_add_right k r) y t`. -/
theorem sum_abs_cyclicShift_sys_eq_cyclicWindowScore {k r : ℕ} (y : Fin (k + r) → ℝ)
    (t : Fin (k + r)) :
    ∑ j : Fin k, |(y ∘ ((cyclicShiftPerm (k + r)) ^ t.val).symm) (Fin.castAdd r j)| =
      cyclicWindowScore (Nat.le_add_right k r) y t := by
  unfold cyclicWindowScore
  rfl

/-- For `0 < k + r`, the rank-`0` shift `cyclicWindowOrder (Nat.le_add_right k r) y ⟨0, hkr⟩`
selected first by `cyclicLightCandidate` maximizes the extracted systematic reliability sum
`∑ j : Fin k, |y_sys j|` over all `k + r` cyclic shifts (Section 2.1, `paper.md` line 35). -/
theorem cyclicWindowOrder_zero_max_sys_sum {k r : ℕ} (hkr : 0 < k + r) (y : Fin (k + r) → ℝ)
    (t : Fin (k + r)) :
    ∑ j : Fin k, |(y ∘ ((cyclicShiftPerm (k + r)) ^ t.val).symm) (Fin.castAdd r j)| ≤
      ∑ j : Fin k,
        |(y ∘ ((cyclicShiftPerm (k + r)) ^
            (cyclicWindowOrder (Nat.le_add_right k r) y ⟨0, hkr⟩).val).symm)
          (Fin.castAdd r j)| := by
  rw [sum_abs_cyclicShift_sys_eq_cyclicWindowScore, sum_abs_cyclicShift_sys_eq_cyclicWindowScore]
  set σ := cyclicWindowOrder (Nat.le_add_right k r) y
  have hle : (⟨0, hkr⟩ : Fin (k + r)) ≤ σ.symm t := Nat.zero_le _
  simpa [σ] using cyclicWindowOrder_antitone (Nat.le_add_right k r) y hle

/-- `reliabilitySortPerm` is invariant under coordinatewise BPSK sign modulation. -/
theorem reliabilitySortPerm_bpskModulate {n : ℕ} (c : Fin n → ZMod 2) (r : Fin n → ℝ) :
    reliabilitySortPerm (bpskModulate c r) = reliabilitySortPerm r := by
  unfold reliabilitySortPerm
  congr 1
  ext i
  refine congrArg OrderDual.toDual ?_
  rw [bpskModulate_apply, abs_mul]
  have h1 : |bpskSign (c i)| = 1 := by
    rcases bpskSign_eq_one_or_neg_one (c i) with h | h <;> rw [h] <;> norm_num
  rw [h1, one_mul]

/-- Binary error pattern on `Fin k` flipping a subset (encoded by `e : Fin (2 ^ p)`) of the
`p` least reliable systematic coordinates according to `reliabilitySortPerm r_sys`
(Section 2, Eq. (1)). -/
noncomputable def leastRelErrorPattern {k : ℕ} (p : ℕ) (r_sys : Fin k → ℝ)
    (e : Fin (2 ^ p)) (i : Fin k) : ZMod 2 :=
  let rank := ((reliabilitySortPerm r_sys).symm i).val
  if k - p ≤ rank then
    if Nat.testBit e.val (rank - (k - p)) then 1 else 0
  else 0

/-- Coordinatewise characterization of `leastRelErrorPattern`. -/
theorem leastRelErrorPattern_apply {k : ℕ} (p : ℕ) (r_sys : Fin k → ℝ)
    (e : Fin (2 ^ p)) (i : Fin k) :
    leastRelErrorPattern p r_sys e i =
      if k - p ≤ ((reliabilitySortPerm r_sys).symm i).val then
        if Nat.testBit e.val (((reliabilitySortPerm r_sys).symm i).val - (k - p)) then 1 else 0
      else 0 := by
  rfl

/-- Error pattern `e = 0` is the all-zero error vector. -/
@[simp]
theorem leastRelErrorPattern_zero {k : ℕ} (p : ℕ) (r_sys : Fin k → ℝ) :
    leastRelErrorPattern p r_sys 0 = 0 := by
  ext i
  simp [leastRelErrorPattern]

/-- `leastRelErrorPattern` is invariant under coordinatewise BPSK sign modulation. -/
theorem leastRelErrorPattern_bpskModulate {k : ℕ} (p : ℕ) (c : Fin k → ZMod 2)
    (r_sys : Fin k → ℝ) (e : Fin (2 ^ p)) :
    leastRelErrorPattern p (bpskModulate c r_sys) e = leastRelErrorPattern p r_sys e := by
  unfold leastRelErrorPattern
  rw [reliabilitySortPerm_bpskModulate]

/-- Candidate codeword at shift rank `se.1 : Fin K_perm` and error pattern `se.2 : Fin (2 ^ p)`
generated by the cyclic-permutation light SIHO decoder (Section 2.1, Fig. 1). -/
noncomputable def cyclicLightCandidate {k r K_perm : ℕ} (p : ℕ) (hK_le : K_perm ≤ k + r)
    (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2))
    (y : Fin (k + r) → ℝ) (idx : Fin (K_perm * 2 ^ p)) : Fin (k + r) → ZMod 2 :=
  let se := finProdFinEquiv.symm idx
  let t : Fin (k + r) :=
    cyclicWindowOrder (Nat.le_add_right k r) y (Fin.castLE hK_le se.1)
  let y_t : Fin (k + r) → ℝ := y ∘ ((cyclicShiftPerm (k + r)) ^ t.val).symm
  let y_sys : Fin k → ℝ := fun j ↦ y_t (Fin.castAdd r j)
  let info_cand : Fin k → ZMod 2 := hardDecision y_sys + leastRelErrorPattern p y_sys se.2
  ((cyclicShiftEquiv (ZMod 2) (k + r)).symm ^ t.val) (enc info_cand)

/-- Formula for `cyclicLightCandidate` at `(se.1, se.2)` via `finProdFinEquiv`. -/
theorem cyclicLightCandidate_apply {k r K_perm : ℕ} (p : ℕ) (hK_le : K_perm ≤ k + r)
    (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2))
    (y : Fin (k + r) → ℝ) (se : Fin K_perm × Fin (2 ^ p)) :
    cyclicLightCandidate p hK_le enc y (finProdFinEquiv se) =
      let t : Fin (k + r) :=
        cyclicWindowOrder (Nat.le_add_right k r) y (Fin.castLE hK_le se.1)
      let y_t : Fin (k + r) → ℝ := y ∘ ((cyclicShiftPerm (k + r)) ^ t.val).symm
      let y_sys : Fin k → ℝ := fun j ↦ y_t (Fin.castAdd r j)
      ((cyclicShiftEquiv (ZMod 2) (k + r)).symm ^ t.val)
        (enc (hardDecision y_sys + leastRelErrorPattern p y_sys se.2)) := by
  simp [cyclicLightCandidate]

/-- Number of candidate evaluations performed by `cyclicLightDecode` before threshold stopping. -/
noncomputable def cyclicLightEvalCount {k r K_perm : ℕ} (p : ℕ) (hK_le : K_perm ≤ k + r)
    (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2))
    (cost : (Fin (k + r) → ℝ) → (Fin (k + r) → ZMod 2) → ℝ) (threshold : ℝ)
    (y : Fin (k + r) → ℝ) : ℕ :=
  lightEvalCount (cyclicLightCandidate p hK_le enc y) (cost y) threshold

/-- Concrete cyclic-permutation light SIHO decoder (Section 2.1, Fig. 1): searches up to
`K_perm` highest-score cyclic shifts and `2 ^ p` error patterns on the `p` least reliable
systematic bits, stopping early when `cost y cand < threshold` and otherwise picking the
minimum-cost candidate. -/
noncomputable def cyclicLightDecode {k r K_perm : ℕ} (p : ℕ) (hK_pos : 0 < K_perm)
    (hK_le : K_perm ≤ k + r) (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2))
    (cost : (Fin (k + r) → ℝ) → (Fin (k + r) → ZMod 2) → ℝ) (threshold : ℝ)
    (y : Fin (k + r) → ℝ) : Fin (k + r) → ZMod 2 :=
  lightThresholdDecode (Nat.mul_pos hK_pos (pow_pos (by decide : 0 < 2) p))
    (cyclicLightCandidate p hK_le enc y) (cost y) threshold

/-- Every candidate generated by `cyclicLightCandidate` belongs to any cyclic code `C` containing
the image of `enc`. -/
theorem cyclicLightCandidate_mem {k r K_perm : ℕ} (p : ℕ) (hK_le : K_perm ≤ k + r)
    {C : LinearCode (ZMod 2) (Fin (k + r))} (hC : IsCyclicCode C)
    (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2))
    (henc : ∀ u, enc u ∈ C) (y : Fin (k + r) → ℝ) (idx : Fin (K_perm * 2 ^ p)) :
    cyclicLightCandidate p hK_le enc y idx ∈ C :=
  cyclicShiftEquiv_symm_pow_mem hC _ (henc _)

/-- `cyclicLightDecode` always outputs a valid codeword in any cyclic code `C` containing `enc`. -/
theorem cyclicLightDecode_mem {k r K_perm : ℕ} (p : ℕ) (hK_pos : 0 < K_perm)
    (hK_le : K_perm ≤ k + r) {C : LinearCode (ZMod 2) (Fin (k + r))} (hC : IsCyclicCode C)
    (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2))
    (henc : ∀ u, enc u ∈ C) (cost : (Fin (k + r) → ℝ) → (Fin (k + r) → ZMod 2) → ℝ)
    (threshold : ℝ) (y : Fin (k + r) → ℝ) :
    cyclicLightDecode p hK_pos hK_le enc cost threshold y ∈ C :=
  lightThresholdDecode_mem_of_forall_mem _ _ _ _ fun idx ↦
    cyclicLightCandidate_mem p hK_le hC enc henc y idx

/-- If some candidate generated by `cyclicLightCandidate` achieves `cost y cand < threshold`, then
`cyclicLightDecode` returns a candidate whose cost is strictly below `threshold`. -/
theorem cyclicLightDecode_cost_lt_of_exists {k r K_perm : ℕ} (p : ℕ) (hK_pos : 0 < K_perm)
    (hK_le : K_perm ≤ k + r) (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2))
    (cost : (Fin (k + r) → ℝ) → (Fin (k + r) → ZMod 2) → ℝ) (threshold : ℝ)
    (y : Fin (k + r) → ℝ)
    (hex : ∃ idx : Fin (K_perm * 2 ^ p),
      cost y (cyclicLightCandidate p hK_le enc y idx) < threshold) :
    cost y (cyclicLightDecode p hK_pos hK_le enc cost threshold y) < threshold :=
  lightThresholdDecode_cost_lt_of_exists _ _ _ _ hex

private lemma cyclicShiftEquiv_pow_apply_eq {R : Type*} [Semiring R] {n : ℕ} (t : ℕ)
    (v : Fin n → R) (i : Fin n) :
    ((cyclicShiftEquiv R n) ^ t) v i = v (((cyclicShiftPerm n) ^ t).symm i) := by
  induction t generalizing v i with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, cyclicShiftEquiv_apply]
    have hperm : ((cyclicShiftPerm n) ^ (t + 1)).symm i =
        (cyclicShiftPerm n).symm (((cyclicShiftPerm n) ^ t).symm i) := by
      rw [pow_succ]
      change (((cyclicShiftPerm n ^ t * cyclicShiftPerm n)⁻¹) i) = _
      rw [mul_inv_rev]
      rfl
    rw [hperm]

private lemma cyclicShiftEquiv_pow_bpskModulate {n : ℕ} (t : ℕ)
    (v : Fin n → ZMod 2) (y : Fin n → ℝ) :
    (bpskModulate v y) ∘ ((cyclicShiftPerm n) ^ t).symm =
      bpskModulate (((cyclicShiftEquiv (ZMod 2) n) ^ t) v)
        (y ∘ ((cyclicShiftPerm n) ^ t).symm) := by
  ext i
  simp only [Function.comp_apply, bpskModulate_apply, cyclicShiftEquiv_pow_apply_eq]

private lemma cyclicShiftEquiv_symm_pow_cancel {R : Type*} [Semiring R] {n : ℕ} (t : ℕ)
    (v : Fin n → R) :
    ((cyclicShiftEquiv R n).symm ^ t) (((cyclicShiftEquiv R n) ^ t) v) = v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LinearEquiv.symm_apply_apply]
    exact ih

/-- Each candidate of `cyclicLightCandidate` shifts equivariantly by `+ v` under BPSK modulation
by any codeword `v ∈ C` off the coordinate hyperplanes `y i = 0`. -/
theorem cyclicLightCandidate_bpskModulate {k r K_perm : ℕ} (p : ℕ) (hK_le : K_perm ≤ k + r)
    {C : LinearCode (ZMod 2) (Fin (k + r))} (hC : IsCyclicCode C)
    (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2))
    (henc_reenc : ∀ w ∈ C, enc (fun j ↦ w (Fin.castAdd r j)) = w)
    {v : Fin (k + r) → ZMod 2} (hv : v ∈ C) {y : Fin (k + r) → ℝ} (hy : ∀ i, y i ≠ 0)
    (idx : Fin (K_perm * 2 ^ p)) :
    cyclicLightCandidate p hK_le enc (bpskModulate v y) idx =
      v + cyclicLightCandidate p hK_le enc y idx := by
  unfold cyclicLightCandidate
  dsimp only
  rw [cyclicWindowOrder_bpskModulate]
  set se := finProdFinEquiv.symm idx
  set t := cyclicWindowOrder (Nat.le_add_right k r) y (Fin.castLE hK_le se.1)
  set v_t := ((cyclicShiftEquiv (ZMod 2) (k + r)) ^ t.val) v
  set y_t := y ∘ ((cyclicShiftPerm (k + r)) ^ t.val).symm
  have hv_t : v_t ∈ C := cyclicShiftEquiv_pow_mem hC t.val hv
  have hshift_mod : (bpskModulate v y) ∘ ((cyclicShiftPerm (k + r)) ^ t.val).symm =
      bpskModulate v_t y_t := cyclicShiftEquiv_pow_bpskModulate t.val v y
  rw [hshift_mod]
  have hsys_mod :
      (fun j : Fin k ↦ bpskModulate v_t y_t (Fin.castAdd r j)) =
        bpskModulate (fun j : Fin k ↦ v_t (Fin.castAdd r j))
          (fun j : Fin k ↦ y_t (Fin.castAdd r j)) := rfl
  rw [hsys_mod, leastRelErrorPattern_bpskModulate]
  have hhd : hardDecision (bpskModulate (fun j : Fin k ↦ v_t (Fin.castAdd r j))
        (fun j : Fin k ↦ y_t (Fin.castAdd r j))) =
      (fun j : Fin k ↦ v_t (Fin.castAdd r j)) +
        hardDecision (fun j : Fin k ↦ y_t (Fin.castAdd r j)) := by
    ext j
    simp only [hardDecision_apply, bpskModulate_apply, Pi.add_apply]
    exact hardDecisionBit_bpskSign_mul (v_t (Fin.castAdd r j)) (hy _)
  rw [hhd, add_assoc, map_add, henc_reenc v_t hv_t, map_add,
    cyclicShiftEquiv_symm_pow_cancel t.val v]

private lemma choose_min_image_eq_of_cost_eq {K : ℕ} (hK : 0 < K)
    (cost₁ cost₂ : Fin K → ℝ) (hcost : ∀ i, cost₁ i = cost₂ i) :
    (Finset.exists_min_image Finset.univ cost₁ ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose =
      (Finset.exists_min_image Finset.univ cost₂ ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose := by
  have h : cost₁ = cost₂ := funext hcost
  subst h
  rfl

private lemma exhaustiveDecode_map_of_cost_eq {α β : Type*} {K : ℕ} (hK : 0 < K)
    (cands₁ : Fin K → α) (cands₂ : Fin K → β) (cost₁ : α → ℝ) (cost₂ : β → ℝ)
    (f : β → α) (hf : ∀ i, cands₁ i = f (cands₂ i))
    (hcost : ∀ i, cost₁ (cands₁ i) = cost₂ (cands₂ i)) :
    exhaustiveDecode hK cands₁ cost₁ = f (exhaustiveDecode hK cands₂ cost₂) := by
  unfold exhaustiveDecode
  dsimp only
  rw [choose_min_image_eq_of_cost_eq hK (fun i ↦ cost₁ (cands₁ i)) (fun i ↦ cost₂ (cands₂ i))
    hcost, hf]

/-- **Codeword equivariance of `cyclicLightDecode`**: for any cyclic code `C`, any systematic
linear encoder `enc` reconstructing codewords from their first `k` bits, and any cost function
invariant under `(bpskModulate v y, v + c)`, `cyclicLightDecode` translates by `+ v` and preserves
evaluation count `cyclicLightEvalCount` off the coordinate hyperplanes `y i = 0`. -/
theorem cyclicLightDecode_bpskModulate {k r K_perm : ℕ} (p : ℕ) (hK_pos : 0 < K_perm)
    (hK_le : K_perm ≤ k + r) {C : LinearCode (ZMod 2) (Fin (k + r))} (hC : IsCyclicCode C)
    (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2))
    (henc_reenc : ∀ w ∈ C, enc (fun j ↦ w (Fin.castAdd r j)) = w)
    (cost : (Fin (k + r) → ℝ) → (Fin (k + r) → ZMod 2) → ℝ)
    {v : Fin (k + r) → ZMod 2} (hv : v ∈ C) {y : Fin (k + r) → ℝ} (hy : ∀ i, y i ≠ 0)
    (hcost : ∀ c, cost (bpskModulate v y) (v + c) = cost y c) (threshold : ℝ) :
    cyclicLightDecode p hK_pos hK_le enc cost threshold (bpskModulate v y) =
        v + cyclicLightDecode p hK_pos hK_le enc cost threshold y ∧
      cyclicLightEvalCount p hK_le enc cost threshold (bpskModulate v y) =
        cyclicLightEvalCount p hK_le enc cost threshold y := by
  classical
  set K := K_perm * 2 ^ p
  have hK : 0 < K := Nat.mul_pos hK_pos (pow_pos (by decide : 0 < 2) p)
  set cands := cyclicLightCandidate p hK_le enc y
  set cands' := cyclicLightCandidate p hK_le enc (bpskModulate v y)
  have hcands' : ∀ idx : Fin K, cands' idx = v + cands idx :=
    fun idx ↦ cyclicLightCandidate_bpskModulate p hK_le hC enc henc_reenc hv hy idx
  have hcost_eq : ∀ idx : Fin K, cost (bpskModulate v y) (cands' idx) = cost y (cands idx) :=
    fun idx ↦ by rw [hcands' idx, hcost (cands idx)]
  have hstop : lightStopIndex cands' (cost (bpskModulate v y)) threshold =
      lightStopIndex cands (cost y) threshold := by
    unfold lightStopIndex
    have hex_iff : (∃ n : ℕ, ∃ hn : n < K, cost (bpskModulate v y) (cands' ⟨n, hn⟩) < threshold) ↔
        (∃ n : ℕ, ∃ hn : n < K, cost y (cands ⟨n, hn⟩) < threshold) := by
      constructor <;> rintro ⟨n, hn, hlt⟩ <;> refine ⟨n, hn, ?_⟩
      · rwa [← hcost_eq ⟨n, hn⟩]
      · rwa [hcost_eq ⟨n, hn⟩]
    by_cases hex : ∃ n : ℕ, ∃ hn : n < K, cost y (cands ⟨n, hn⟩) < threshold
    · have hex' : ∃ n : ℕ, ∃ hn : n < K, cost (bpskModulate v y) (cands' ⟨n, hn⟩) < threshold :=
        hex_iff.mpr hex
      rw [dite_eq_left hex', dite_eq_left hex]
      congr 1
      apply Fin.ext
      dsimp only
      rw [Nat.find_eq_iff]
      refine ⟨?_, fun n hn h' ↦ ?_⟩
      · obtain ⟨h0, hlt0⟩ := Nat.find_spec hex
        exact ⟨h0, by rwa [hcost_eq ⟨Nat.find hex, h0⟩]⟩
      · obtain ⟨hn', hlt'⟩ := h'
        exact Nat.find_min hex hn ⟨hn', by rwa [← hcost_eq ⟨n, hn'⟩]⟩
    · have hex' : ¬ ∃ n : ℕ, ∃ hn : n < K, cost (bpskModulate v y) (cands' ⟨n, hn⟩) < threshold :=
        mt hex_iff.mp hex
      rw [dite_eq_right hex', dite_eq_right hex]
  constructor
  · unfold cyclicLightDecode lightThresholdDecode
    rw [hstop]
    cases hst : lightStopIndex cands (cost y) threshold with
    | some i =>
      dsimp only
      exact hcands' i
    | none =>
      dsimp only
      exact exhaustiveDecode_map_of_cost_eq hK cands' cands (cost (bpskModulate v y)) (cost y)
        (fun w ↦ v + w) hcands' hcost_eq
  · unfold cyclicLightEvalCount lightEvalCount
    rw [hstop]

/-- Systematic `(ZMod 2)`-linear encoder for the cyclic code `cyclicCodeOfGenPoly (k + r) g`
associated to any monic polynomial `g : (ZMod 2)[X]` of degree `r`: maps `u : Fin k → ZMod 2` to
the cyclic left shift by `r` of `uPoly - uPoly %ₘ g` (`paper.md` line 37). -/
noncomputable def cyclicGenSysEncode {k r : ℕ} (g : (ZMod 2)[X]) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2) where
  toFun u :=
    let uPoly : (ZMod 2)[X] := ∑ j : Fin k, Polynomial.monomial (r + j.val) (u j)
    let cPoly : (ZMod 2)[X] := uPoly - uPoly %ₘ g
    ((cyclicShiftEquiv (ZMod 2) (k + r)).symm ^ r) (polyToCodeword (k + r) cPoly)
  map_add' u₁ u₂ := by
    dsimp only
    have hu : (∑ j : Fin k, Polynomial.monomial (r + j.val) (u₁ j + u₂ j)) =
        (∑ j : Fin k, Polynomial.monomial (r + j.val) (u₁ j)) +
          (∑ j : Fin k, Polynomial.monomial (r + j.val) (u₂ j)) := by
      simp only [map_add, Finset.sum_add_distrib]
    simp only [Pi.add_apply, hu]
    rw [Polynomial.add_modByMonic _ _]
    have hsub : ∀ a b c d : (ZMod 2)[X], a + b - (c + d) = (a - c) + (b - d) :=
      fun a b c d ↦ by ring
    rw [hsub, map_add, map_add]
  map_smul' a u := by
    dsimp only
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp [Polynomial.zero_modByMonic]
    · simp

private lemma cyclicGenSysEncode_poly_deg {k r : ℕ} (g : (ZMod 2)[X]) (hg_monic : g.Monic)
    (hg_deg : g.natDegree = r) (u : Fin k → ZMod 2) :
    let uPoly : (ZMod 2)[X] := ∑ j : Fin k, Polynomial.monomial (r + j.val) (u j)
    (uPoly - uPoly %ₘ g).degree < ((k + r : ℕ) : WithBot ℕ) := by
  intro uPoly
  have hu_deg : uPoly.degree < ((k + r : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe (k + r))).mpr fun j _ ↦
      (Polynomial.degree_monomial_le (r + j.val) (u j)).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.add_comm r k ▸ Nat.add_lt_add_left j.isLt r))
  have hrem_deg : (uPoly %ₘ g).degree < ((k + r : ℕ) : WithBot ℕ) := by
    by_cases hg0 : g.degree = 0
    · have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic
        (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hg0.le)
      rw [hg1, Polynomial.modByMonic_one]
      simp
    · refine (Polynomial.degree_modByMonic_lt uPoly hg_monic).trans_le ?_
      rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg]
      exact WithBot.coe_le_coe.mpr (Nat.le_add_left r k)
  exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hu_deg hrem_deg)

/-- Every codeword produced by `cyclicGenSysEncode g` belongs to `cyclicCodeOfGenPoly (k + r) g`. -/
theorem cyclicGenSysEncode_mem {k r : ℕ} {g : (ZMod 2)[X]} (hg_monic : g.Monic)
    (hg_dvd : g ∣ X ^ (k + r) - 1) (hg_deg : g.natDegree = r) (u : Fin k → ZMod 2) :
    cyclicGenSysEncode (r := r) g u ∈ cyclicCodeOfGenPoly (k + r) g := by
  rcases Nat.eq_zero_or_pos (k + r) with h0 | hpos
  · have h0' : cyclicGenSysEncode (r := r) g u = 0 := by
      ext i
      exact absurd i.isLt (by omega)
    rw [h0']
    exact (cyclicCodeOfGenPoly (k + r) g).zero_mem
  have : NeZero (k + r) := ⟨hpos.ne'⟩
  have hcyc : IsCyclicCode (cyclicCodeOfGenPoly (k + r) g) :=
    isCyclicCode_cyclicCodeOfGenPoly hg_dvd
  apply cyclicShiftEquiv_symm_pow_mem hcyc r
  apply polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
    (cyclicGenSysEncode_poly_deg g hg_monic hg_deg u)
  let uPoly : (ZMod 2)[X] := ∑ j : Fin k, Polynomial.monomial (r + j.val) (u j)
  have hdvd : uPoly - uPoly %ₘ g = g * (uPoly /ₘ g) := by
    have hdiv := Polynomial.modByMonic_add_div uPoly g
    exact sub_eq_of_eq_add' hdiv.symm
  rw [hdvd]
  exact dvd_mul_right g _

/-- On the first `k` coordinates `Fin.castAdd r j`, `cyclicGenSysEncode` recovers `u j`
systematically. -/
theorem cyclicGenSysEncode_apply_castAdd {k r : ℕ} {g : (ZMod 2)[X]} (hg_monic : g.Monic)
    (hg_deg : g.natDegree = r) (u : Fin k → ZMod 2) (j : Fin k) :
    cyclicGenSysEncode (r := r) g u (Fin.castAdd r j) = u j := by
  have hpos : 0 < k + r := by have := j.isLt; omega
  have : NeZero (k + r) := ⟨hpos.ne'⟩
  have hshift : ∀ (t : ℕ) (v : Fin (k + r) → ZMod 2) (i : Fin (k + r)),
      ((cyclicShiftEquiv (ZMod 2) (k + r)).symm ^ t) v i =
        v (((cyclicShiftPerm (k + r)) ^ t) i) := by
    intro t
    induction t with
    | zero => intro v i; simp
    | succ t ih =>
      intro v i
      rw [pow_succ', pow_succ, mul_apply_eq_comp]
      change ((cyclicShiftEquiv (ZMod 2) (k + r)).symm)
          (((cyclicShiftEquiv (ZMod 2) (k + r)).symm ^ t) v) i =
        v (((cyclicShiftPerm (k + r) ^ t * cyclicShiftPerm (k + r)) i))
      rw [cyclicShiftEquiv_symm_apply, Equiv.Perm.mul_apply, ih]
  unfold cyclicGenSysEncode
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hshift r, polyToCodeword_apply]
  have hpow_val : ∀ (t : ℕ) (i : Fin (k + r)),
      (((cyclicShiftPerm (k + r)) ^ t) i : ℕ) = ((i : ℕ) + t) % (k + r) := by
    intro t
    induction t with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ t ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih]
      simp [Nat.add_assoc, Nat.mod_add_mod]
  have hidx : (((cyclicShiftPerm (k + r)) ^ r) (Fin.castAdd r j) : ℕ) = r + j.val := by
    rw [hpow_val r (Fin.castAdd r j), Fin.val_castAdd, Nat.mod_eq_of_lt (by omega), add_comm]
  rw [hidx, Polynomial.coeff_sub]
  change (Polynomial.lcoeff (ZMod 2) (r + j.val))
      (∑ a : Fin k, Polynomial.monomial (r + a.val) (u a)) -
    ((∑ a : Fin k, Polynomial.monomial (r + a.val) (u a)) %ₘ g).coeff (r + j.val) = u j
  rw [map_sum]
  have hrem_zero :
      ((∑ a : Fin k, Polynomial.monomial (r + a.val) (u a)) %ₘ g).coeff (r + j.val) = 0 := by
    by_cases hg0 : g.degree = 0
    · have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic
        (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hg0.le)
      rw [hg1, Polynomial.modByMonic_one, Polynomial.coeff_zero]
    · apply Polynomial.coeff_eq_zero_of_degree_lt
      refine (Polynomial.degree_modByMonic_lt _ hg_monic).trans_le ?_
      rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg]
      exact WithBot.coe_le_coe.mpr (Nat.le_add_right r j.val)
  have hu_coeff :
      ∑ a : Fin k, (Polynomial.lcoeff (ZMod 2) (r + j.val))
          (Polynomial.monomial (r + a.val) (u a)) = u j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ ha
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      exact Finsupp.single_eq_of_ne (fun heq ↦ ha (Fin.ext (by omega)))
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hu_coeff, hrem_zero, sub_zero]

/-- Any codeword `w` in `cyclicCodeOfGenPoly (k + r) g` is reconstructed identically by
`cyclicGenSysEncode g` from its first `k` systematic coordinates. -/
theorem cyclicGenSysEncode_reencode {k r : ℕ} {g : (ZMod 2)[X]} (hg_monic : g.Monic)
    (hg_dvd : g ∣ X ^ (k + r) - 1) (hg_deg : g.natDegree = r)
    {w : Fin (k + r) → ZMod 2} (hw : w ∈ cyclicCodeOfGenPoly (k + r) g) :
    cyclicGenSysEncode (r := r) g (fun j ↦ w (Fin.castAdd r j)) = w := by
  rcases Nat.eq_zero_or_pos (k + r) with h0 | hpos
  · ext i
    exact absurd i.isLt (by omega)
  have : NeZero (k + r) := ⟨hpos.ne'⟩
  let enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2) := cyclicGenSysEncode (r := r) g
  have hinj : Function.Injective enc := by
    intro u₁ u₂ h
    ext j
    have hj := congrFun h (Fin.castAdd r j)
    simpa [enc, cyclicGenSysEncode_apply_castAdd hg_monic hg_deg] using hj
  have hle : LinearMap.range enc ≤ cyclicCodeOfGenPoly (k + r) g := by
    rintro _ ⟨u, rfl⟩
    exact cyclicGenSysEncode_mem hg_monic hg_dvd hg_deg u
  have hfin_range : Module.finrank (ZMod 2) (LinearMap.range enc) = k := by
    rw [← (LinearEquiv.ofInjective enc hinj).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hfin_code : Module.finrank (ZMod 2) (cyclicCodeOfGenPoly (k + r) g) = k := by
    have hfin := finrank_cyclicCodeOfGenPoly (F := ZMod 2) hg_dvd
    rw [hfin, hg_deg]
    omega
  have hrange : LinearMap.range enc = cyclicCodeOfGenPoly (k + r) g :=
    Submodule.eq_of_le_of_finrank_eq hle (hfin_range.trans hfin_code.symm)
  obtain ⟨u, rfl⟩ := hrange ▸ hw
  congr 1
  ext j
  exact cyclicGenSysEncode_apply_castAdd hg_monic hg_deg u j

/-- If the first candidate (`idx = 0`) already satisfies `cost y (cand 0) < threshold`, then
`cyclicLightDecode` terminates immediately after `1` evaluation and returns `cand 0`. -/
theorem cyclicLightDecode_eq_of_first_lt {k r K_perm : ℕ} (p : ℕ) (hK_pos : 0 < K_perm)
    (hK_le : K_perm ≤ k + r) (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2))
    (cost : (Fin (k + r) → ℝ) → (Fin (k + r) → ZMod 2) → ℝ) (threshold : ℝ)
    (y : Fin (k + r) → ℝ)
    (h0 : cost y (cyclicLightCandidate p hK_le enc y
      ⟨0, Nat.mul_pos hK_pos (pow_pos (by decide) p)⟩) < threshold) :
    cyclicLightDecode p hK_pos hK_le enc cost threshold y =
        cyclicLightCandidate p hK_le enc y ⟨0, Nat.mul_pos hK_pos (pow_pos (by decide) p)⟩ ∧
      cyclicLightEvalCount p hK_le enc cost threshold y = 1 := by
  classical
  set K := K_perm * 2 ^ p
  have hK : 0 < K := Nat.mul_pos hK_pos (pow_pos (by decide : 0 < 2) p)
  have hex : ∃ n : ℕ, ∃ hn : n < K,
      cost y (cyclicLightCandidate p hK_le enc y ⟨n, hn⟩) < threshold := ⟨0, hK, h0⟩
  have hstop : lightStopIndex (cyclicLightCandidate p hK_le enc y) (cost y) threshold =
      some ⟨0, hK⟩ := by
    unfold lightStopIndex
    rw [dite_eq_left hex]
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.find_eq_iff]
    exact ⟨⟨hK, h0⟩, fun _ hn ↦ absurd hn (Nat.not_lt_zero _)⟩
  constructor
  · unfold cyclicLightDecode lightThresholdDecode
    rw [hstop]
  · unfold cyclicLightEvalCount lightEvalCount
    rw [hstop]

end CyclicLightDecoder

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

open Polynomial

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

private lemma cyclicHamming74_dvd_cd :
    (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]) ∣ Polynomial.X ^ 7 - 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    change ((2 : ℕ) : (ZMod 2)[X]) = 0
    rw [← Polynomial.C_eq_natCast]
    have : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [this, map_zero]
  have hneg : (-1 : (ZMod 2)[X]) = 1 := by
    rw [← Polynomial.C_1, ← Polynomial.C_neg]
    congr 1
  refine ⟨Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1, ?_⟩
  calc (Polynomial.X ^ 7 - 1 : (ZMod 2)[X])
      = Polynomial.X ^ 7 + (-1 : (ZMod 2)[X]) := sub_eq_add_neg _ _
    _ = Polynomial.X ^ 7 + 1 := by rw [hneg]
    _ = Polynomial.X ^ 7 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 +
          2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
      rw [h2]; ring
    _ = (Polynomial.X ^ 3 + Polynomial.X + 1) *
          (Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1) := by ring

private lemma cyclicHamming74_monic_cd :
    (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]).Monic := by
  have hdeg :
      (Polynomial.X + 1 : (ZMod 2)[X]).degree < (Polynomial.X ^ 3 : (ZMod 2)[X]).degree := by
    have h1 : (Polynomial.X + 1 : (ZMod 2)[X]).degree ≤ 1 :=
      (Polynomial.degree_add_le _ _).trans
        (max_le Polynomial.degree_X_le (Polynomial.degree_one_le.trans (by norm_num)))
    rw [Polynomial.degree_X_pow]
    exact h1.trans_lt (by norm_num)
  simpa [add_assoc] using (Polynomial.monic_X_pow 3).add_of_left hdeg

private lemma cyclicHamming74_natDegree_cd :
    (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 3 := by
  have h1 : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
  have hlt : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree <
      (Polynomial.X ^ 3 : (ZMod 2)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    omega
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private lemma cyclicShiftPerm_fin7_pow_symm_val (t j : Fin 7) :
    (((cyclicShiftPerm 7) ^ t.val).symm j : ℕ) = (j.val + (7 - t.val)) % 7 := by
  have hpow : ∀ (m : ℕ) (i : Fin 7), (((cyclicShiftPerm 7) ^ m) i : ℕ) = (i.val + m) % 7 := by
    intro m
    induction m with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih]
      simp [Nat.add_assoc, Nat.mod_add_mod]
  let i' : Fin 7 := ⟨(j.val + (7 - t.val)) % 7, Nat.mod_lt _ (by decide)⟩
  have hfwd : ((cyclicShiftPerm 7) ^ t.val) i' = j := by
    apply Fin.ext
    rw [hpow]
    dsimp only [i']
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel t.isLt.le, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]
  have hsymm : ((cyclicShiftPerm 7) ^ t.val).symm j = i' :=
    ((cyclicShiftPerm 7) ^ t.val).symm_apply_eq.mpr hfwd.symm
  rw [hsymm]

/-- Non-`t = 0` witness for the cyclic-permutation light SIHO decoder on `[7, 4, 3]` cyclic
Hamming (`g = X ^ 3 + X + 1`): when transmitting a nonzero codeword `c₀` with three channel bit
errors at `{0, 5, 6}` and high-reliability error-free observations on `{1, 2, 3, 4}`,
`cyclicWindowOrder` uniquely selects the nonzero cyclic shift `t₀ = 6 ≠ 0` maximizing
`cyclicWindowScore`, and `cyclicLightDecode` (`K_perm = 4`, `p = 0`) recovers `c₀` in `1`
evaluation from the aligned error-free systematic window `{1, 2, 3, 4}`. -/
theorem cyclicLightDecode_nonzero_shift_witness :
    let g : (ZMod 2)[X] := Polynomial.X ^ 3 + Polynomial.X + 1
    let enc := cyclicGenSysEncode (r := 3) g
    let u₀ : Fin 4 → ZMod 2 := fun j ↦ if j = 0 then 1 else 0
    let c₀ := enc u₀
    let y₀ : Fin 7 → ℝ := ![-0.5, 10, 10, 10, 10, -0.5, -0.5]
    let y := bpskModulate c₀ y₀
    let cost : (Fin 7 → ℝ) → (Fin 7 → ZMod 2) → ℝ :=
      fun y' c ↦ ∑ i : Fin 7, if y' i * bpskWord c i < 0 then (y' i - bpskWord c i) ^ 2 else 0
    let t₀ := cyclicWindowOrder (Nat.le_add_right 4 3) y ⟨0, by decide⟩
    c₀ ∈ cyclicCodeOfGenPoly 7 g ∧
      c₀ ≠ 0 ∧
      t₀ = ⟨6, by decide⟩ ∧
      t₀ ≠ 0 ∧
      cyclicLightDecode 0 (by decide : 0 < 4) (by decide : 4 ≤ 4 + 3) enc cost 8.0 y = c₀ ∧
      cyclicLightEvalCount 0 (by decide : 4 ≤ 4 + 3) enc cost 8.0 y = 1 := by
  intro g enc u₀ c₀ y₀ y cost t₀
  have hc₀_mem : c₀ ∈ cyclicCodeOfGenPoly 7 g :=
    cyclicGenSysEncode_mem cyclicHamming74_monic_cd cyclicHamming74_dvd_cd
      cyclicHamming74_natDegree_cd u₀
  have hc₀_ne : c₀ ≠ 0 := by
    intro h
    have h0 := congrFun h (Fin.castAdd 3 0)
    dsimp only [c₀, enc] at h0
    rw [cyclicGenSysEncode_apply_castAdd cyclicHamming74_monic_cd cyclicHamming74_natDegree_cd]
      at h0
    simp [u₀] at h0
  have hscore_eq : ∀ t : Fin 7,
      cyclicWindowScore (Nat.le_add_right 4 3) y₀ t =
        ∑ j : Fin 4, |y₀ ⟨(j.val + (7 - t.val)) % 7, Nat.mod_lt _ (by decide)⟩| := by
    intro t
    rw [cyclicWindowScore_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    apply Fin.ext
    exact cyclicShiftPerm_fin7_pow_symm_val t (Fin.castLE (Nat.le_add_right 4 3) j)
  have hscore6 : cyclicWindowScore (Nat.le_add_right 4 3) y₀ ⟨6, by decide⟩ = 40 := by
    rw [hscore_eq, Fin.sum_univ_four]
    norm_num [y₀]
  have hscore_lt : ∀ t : Fin 7, t ≠ ⟨6, by decide⟩ →
      cyclicWindowScore (Nat.le_add_right 4 3) y₀ t < 40 := by
    intro t ht
    rw [hscore_eq]
    fin_cases t
    · rw [Fin.sum_univ_four]; norm_num [y₀]
    · rw [Fin.sum_univ_four]; norm_num [y₀]
    · rw [Fin.sum_univ_four]; norm_num [y₀]
    · rw [Fin.sum_univ_four]; norm_num [y₀]
    · rw [Fin.sum_univ_four]; norm_num [y₀]
    · rw [Fin.sum_univ_four]; norm_num [y₀]
    · exact absurd rfl ht
  have ht₀_y₀ : cyclicWindowOrder (Nat.le_add_right 4 3) y₀ ⟨0, by decide⟩ = ⟨6, by decide⟩ := by
    have hge : cyclicWindowScore (Nat.le_add_right 4 3) y₀ ⟨6, by decide⟩ ≤
        cyclicWindowScore (Nat.le_add_right 4 3) y₀
          (cyclicWindowOrder (Nat.le_add_right 4 3) y₀ ⟨0, by decide⟩) := by
      have hle : (⟨0, by decide⟩ : Fin 7) ≤
          (cyclicWindowOrder (Nat.le_add_right 4 3) y₀).symm ⟨6, by decide⟩ := Nat.zero_le _
      simpa using cyclicWindowOrder_antitone (Nat.le_add_right 4 3) y₀ hle
    by_contra hne
    linarith [hscore_lt _ hne, hscore6]
  have ht₀_eq : t₀ = ⟨6, by decide⟩ := by
    dsimp only [t₀, y]
    rw [cyclicWindowOrder_bpskModulate]
    exact ht₀_y₀
  have ht₀_ne : t₀ ≠ 0 := by
    rw [ht₀_eq]
    decide
  have hcand0 : cyclicLightCandidate 0 (by decide : 4 ≤ 4 + 3) enc y₀ ⟨0, by decide⟩ = 0 := by
    have hidx0 : (⟨0, by decide⟩ : Fin (4 * 2 ^ 0)) = finProdFinEquiv ((0 : Fin 4), 0) := by
      apply Fin.ext
      rfl
    have h0_eq : Fin.castLE (by decide : 4 ≤ 4 + 3) (0 : Fin 4) = ⟨0, by decide⟩ := rfl
    rw [hidx0, cyclicLightCandidate_apply]
    dsimp only
    rw [h0_eq, ht₀_y₀]
    set y_sys : Fin 4 → ℝ :=
      fun j ↦ (y₀ ∘ ((cyclicShiftPerm (4 + 3)) ^ 6).symm) (Fin.castAdd 3 j)
    have hhd : hardDecision y_sys = 0 := by
      ext j
      rw [hardDecision_apply, Pi.zero_apply, hardDecisionBit_eq_zero_iff]
      dsimp only [y_sys, Function.comp_apply]
      have hval : (((cyclicShiftPerm (4 + 3)) ^ 6).symm (Fin.castAdd 3 j) : ℕ) = j.val + 1 := by
        rw [cyclicShiftPerm_fin7_pow_symm_val ⟨6, by decide⟩ (Fin.castAdd 3 j)]
        simp only [Fin.val_castAdd]
        omega
      have hj : ((cyclicShiftPerm (4 + 3)) ^ 6).symm (Fin.castAdd 3 j) =
          ⟨j.val + 1, by omega⟩ := Fin.ext hval
      rw [hj]
      fin_cases j <;> norm_num [y₀]
    rw [hhd, leastRelErrorPattern_zero, add_zero, map_zero, map_zero]
  have hcost0 : cost y₀ (cyclicLightCandidate 0 (by decide : 4 ≤ 4 + 3) enc y₀
      ⟨0, by decide⟩) < 8.0 := by
    rw [hcand0]
    dsimp only [cost]
    rw [Fin.sum_univ_seven]
    norm_num [y₀, bpskWord_apply, bpskSign_zero]
  have hdec_y₀ := cyclicLightDecode_eq_of_first_lt 0 (by decide : 0 < 4) (by decide : 4 ≤ 4 + 3)
    enc cost 8.0 y₀ hcost0
  have hcost_inv : ∀ c : Fin 7 → ZMod 2, cost (bpskModulate c₀ y₀) (c₀ + c) = cost y₀ c := by
    intro c
    dsimp only [cost]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bpskModulate_apply, bpskWord_apply, Pi.add_apply, bpskSign_add, bpskWord_apply]
    have hmul : (bpskSign (c₀ i) * y₀ i) * (bpskSign (c₀ i) * bpskSign (c i)) =
        y₀ i * bpskSign (c i) := by
      calc (bpskSign (c₀ i) * y₀ i) * (bpskSign (c₀ i) * bpskSign (c i))
          = (bpskSign (c₀ i) * bpskSign (c₀ i)) * (y₀ i * bpskSign (c i)) := by ring
        _ = y₀ i * bpskSign (c i) := by rw [bpskSign_mul_self, one_mul]
    have hsq : (bpskSign (c₀ i) * y₀ i - bpskSign (c₀ i) * bpskSign (c i)) ^ 2 =
        (y₀ i - bpskSign (c i)) ^ 2 := by
      calc (bpskSign (c₀ i) * y₀ i - bpskSign (c₀ i) * bpskSign (c i)) ^ 2
          = (bpskSign (c₀ i)) ^ 2 * (y₀ i - bpskSign (c i)) ^ 2 := by ring
        _ = (y₀ i - bpskSign (c i)) ^ 2 := by rw [bpskSign_sq, one_mul]
    rw [hmul, hsq]
  have hy₀_ne : ∀ i : Fin 7, y₀ i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [y₀]
  have hbmod := cyclicLightDecode_bpskModulate 0 (by decide : 0 < 4) (by decide : 4 ≤ 4 + 3)
    (isCyclicCode_cyclicCodeOfGenPoly cyclicHamming74_dvd_cd) enc
    (fun _ hw ↦ cyclicGenSysEncode_reencode cyclicHamming74_monic_cd cyclicHamming74_dvd_cd
      cyclicHamming74_natDegree_cd hw)
    cost hc₀_mem hy₀_ne hcost_inv 8.0
  refine ⟨hc₀_mem, hc₀_ne, ht₀_eq, ht₀_ne, ?_, ?_⟩
  · dsimp only [y]
    rw [hbmod.1, hdec_y₀.1, hcand0, add_zero]
  · dsimp only [y]
    rw [hbmod.2, hdec_y₀.2]

end Witnesses

end Papers.arxiv_1211_2960
