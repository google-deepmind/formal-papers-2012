module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lemire, Owen Kaser, "Strongly
   universal string hashing is fast", arXiv:1202.4961, https://arxiv.org/abs/1202.4961, DOI:
   https://doi.org/10.1093/comjnl/bxt070. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.HashFamily
public import CslibFrontier.Probability.PairwiseIndependentHash
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_1202_4961.AlmostInvertible
public import Papers.arxiv_1202_4961.Multilinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable-Length Multilinear-HM Counterexample & Repairs, Folklore XOR, and NH Analysis

This module formalizes:
1. The disproof and sharp repairs for the variable-length **Multilinear-HM** claim in Theorem 1
   (`\label{thm:multilinearisstrong}`, `main.tex:310-316`) of Daniel Lemire and Owen Kaser,
   "Strongly universal string hashing is fast" (`arXiv:1202.4961`).
2. The Section 3 falsification of the folklore XOR scheme (`main.tex:415-426`,
   `576 / 4096 > 1 / 8`).
3. The Section 5.5 non-uniformity and least-significant-bit collision results for Black et al.'s
   NH family (`main.tex:1063-1070`).

## Main definitions

* `Papers.arxiv_1202_4961.multilinearHMVarHash`: literal variable-length **Multilinear-HM**.
* `Papers.arxiv_1202_4961.multilinearHMPaddedHash`,
  `Papers.arxiv_1202_4961.multilinearHMLengthKeyedHash`: two sharp variable-length repairs.
* `Papers.arxiv_1202_4961.folkloreXorHash`: Section 3 folklore XOR scheme.
* `Papers.arxiv_1202_4961.nhHash`: Section 5.5 NH family.

## Main results

* `Papers.arxiv_1202_4961.not_isPairwiseIndependentHash_multilinearHMVarHash`: literal
  variable-length **Multilinear-HM** fails strong universality for every `1 ≤ L ≤ K` and `2 ≤ N`.
* `Papers.arxiv_1202_4961.multilinearHMVarHash_counterexample_K2_L2`: explicit `K = 2, L = 2`
  joint-density witness (`20 / 64 = 5 / 16 ≠ 1 / 4`).
* `Papers.arxiv_1202_4961.isPairwiseIndependentHash_multilinearHMPaddedHash`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_multilinearHMLengthKeyedHash`: sharp
  variable-length repairs.
* `Papers.arxiv_1202_4961.folkloreXorHash_K6_L3_collision_card`,
  `Papers.arxiv_1202_4961.not_isTwoUniversal_folkloreXorHash_K6_L3`: exact count `576 / 4096`
  and failure of universality.
* `Papers.arxiv_1202_4961.nhHash_zero_card`,
  `Papers.arxiv_1202_4961.not_isPairwiseIndependentHash_nhHash`,
  `Papers.arxiv_1202_4961.nhHash_lsb_collision_iff_L6`,
  `Papers.arxiv_1202_4961.nhHash_lsb_collision_pairs_L6`,
  `Papers.arxiv_1202_4961.not_isUniversalHash_nhHash_lsb`: Section 5.5 NH non-uniformity and
  `96` unordered (`192` ordered) probability-`1` colliding pairs on the least two bits for `L = 6`.
-/

public section

namespace Papers.arxiv_1202_4961

open Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Variable-Length Multilinear-HM: Counterexample and Sharp Repairs -/

/-- Literal variable-length evaluation of **Multilinear-HM**, summing over the `⌈len / 2⌉` pairs of
the string `s` (padding an odd length with one trailing zero). -/
def multilinearHMVarHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K) (N : ℕ)
    (m : Fin (2 * N + 1) → Fin (2 ^ K)) (s : NonZeroEndingWord L (2 * N)) :
    Fin (2 ^ (K + 1 - L)) :=
  let pairs := (s.data.length + 1) / 2
  shiftModDiv K L hL hKL
    ((m 0).val + ∑ i : Fin pairs,
      ((m ⟨2 * i.val + 1, by have := s.length_le; omega⟩).val +
        (s.zeroPad ⟨2 * i.val, by have := s.length_le; omega⟩).val) *
      ((m ⟨2 * i.val + 2, by have := s.length_le; omega⟩).val +
        (s.zeroPad ⟨2 * i.val + 1, by have := s.length_le; omega⟩).val))

/-- Core strict counting inequality explaining why literal variable-length `Multilinear-HM` fails
strong universality for every `1 ≤ L ≤ K`: adding an uncancelled quadratic product `u * v` modulo
`2 ^ K` biases `(z < M ∧ (z + u * v) % 2 ^ K < M)` strictly above `2 ^ K * M ^ 2`. -/
private theorem card_filter_hm_extra_term_gt {K L : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K) :
    2 ^ K * (2 ^ (L - 1)) ^ 2 <
      #{t : Fin (2 ^ K) × Fin (2 ^ K) × Fin (2 ^ K) |
        t.1.val / 2 ^ (L - 1) = 0 ∧
        ((t.1.val + t.2.1.val * t.2.2.val) % 2 ^ K) / 2 ^ (L - 1) = 0} := by
  have hKL : L - 1 ≤ K := by omega
  have hM_pos : 0 < 2 ^ (L - 1) := by positivity
  have hsum :
      #{t : Fin (2 ^ K) × Fin (2 ^ K) × Fin (2 ^ K) |
        t.1.val / 2 ^ (L - 1) = 0 ∧
        ((t.1.val + t.2.1.val * t.2.2.val) % 2 ^ K) / 2 ^ (L - 1) = 0} =
      ∑ u : Fin (2 ^ K), ∑ z ∈ univ.filter (fun z : Fin (2 ^ K) => z.val / 2 ^ (L - 1) = 0),
        #{v : Fin (2 ^ K) | ((u.val * v.val + z.val) % 2 ^ K) / 2 ^ (L - 1) = 0} := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsplit_z :
        ∑ z : Fin (2 ^ K),
          ∑ v : Fin (2 ^ K),
            (if z.val / 2 ^ (L - 1) = 0 ∧
                ((z.val + u.val * v.val) % 2 ^ K) / 2 ^ (L - 1) = 0 then 1 else 0) =
        ∑ z : Fin (2 ^ K),
          if z.val / 2 ^ (L - 1) = 0 then
            #{v : Fin (2 ^ K) | ((u.val * v.val + z.val) % 2 ^ K) / 2 ^ (L - 1) = 0}
          else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz0 : z.val / 2 ^ (L - 1) = 0
      · simp only [hz0, true_and, ↓reduceIte, Finset.card_filter, Nat.add_comm]
      · simp [hz0]
    rw [hsplit_z, ← Finset.sum_filter]
  have hz_card : #{z : Fin (2 ^ K) | z.val / 2 ^ (L - 1) = 0} = 2 ^ (L - 1) := by
    simpa [Nat.mod_eq_of_lt] using
      card_filter_almostInvertible (K := K) (L := L) (a := 1) (b := 0) (c := 0)
        hL hKL le_rfl (Nat.one_lt_pow (by omega) (by norm_num)) (by positivity)
  have hrow_ge : ∀ u : Fin (2 ^ K),
      (2 ^ (L - 1)) ^ 2 ≤
        ∑ z ∈ univ.filter (fun z : Fin (2 ^ K) => z.val / 2 ^ (L - 1) = 0),
          #{v : Fin (2 ^ K) | ((u.val * v.val + z.val) % 2 ^ K) / 2 ^ (L - 1) = 0} := by
    intro u
    by_cases hdvd : 2 ^ L ∣ u.val
    · have hinner_ge : ∀ z ∈ univ.filter (fun z : Fin (2 ^ K) => z.val / 2 ^ (L - 1) = 0),
          2 ^ (L - 1) ≤
            #{v : Fin (2 ^ K) | ((u.val * v.val + z.val) % 2 ^ K) / 2 ^ (L - 1) = 0} := by
        intro z hz
        have hz0 : z.val / 2 ^ (L - 1) = 0 := (mem_filter.1 hz).2
        have h2L_ge : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        refine h2L_ge.trans ?_
        have h2K_eq : 2 ^ K = 2 ^ (K - L) * 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel hLK]
        let f : Fin (2 ^ L) → Fin (2 ^ K) := fun q =>
          ⟨2 ^ (K - L) * q.val, by
            rw [h2K_eq]; exact Nat.mul_lt_mul_of_pos_left q.isLt (by positivity)⟩
        have hf_inj : Function.Injective f := fun q₁ q₂ h => Fin.ext (by
          have hval : 2 ^ (K - L) * q₁.val = 2 ^ (K - L) * q₂.val := congrArg Fin.val h
          exact Nat.eq_of_mul_eq_mul_left (by positivity) hval)
        calc 2 ^ L = #(univ.image f) := by
              rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
          _ ≤ #{v : Fin (2 ^ K) | ((u.val * v.val + z.val) % 2 ^ K) / 2 ^ (L - 1) = 0} := by
            refine Finset.card_le_card fun v hv => ?_
            obtain ⟨q, -, rfl⟩ := mem_image.1 hv
            rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            obtain ⟨k, hk⟩ := hdvd
            have hmul : u.val * (f q).val = 2 ^ K * (k * q.val) := by
              simp only [f, hk]
              calc 2 ^ L * k * (2 ^ (K - L) * q.val)
                  = (2 ^ (K - L) * 2 ^ L) * (k * q.val) := by ring
                _ = 2 ^ K * (k * q.val) := by rw [← h2K_eq]
            rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt, hz0]
      calc (2 ^ (L - 1)) ^ 2 = #{z : Fin (2 ^ K) | z.val / 2 ^ (L - 1) = 0} * 2 ^ (L - 1) := by
            rw [hz_card, sq]
        _ = ∑ _z ∈ univ.filter (fun z : Fin (2 ^ K) => z.val / 2 ^ (L - 1) = 0), 2 ^ (L - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hinner_ge
    · have hu0 : 1 ≤ u.val := by
        by_contra h0
        have hu_zero : u.val = 0 := by omega
        exact hdvd (hu_zero ▸ dvd_zero _)
      have hτL : trailingZeros u.val ≤ L - 1 := by
        by_contra hgt
        have hge : L ≤ trailingZeros u.val := by omega
        exact hdvd ((two_pow_dvd_iff_le_trailingZeros (by omega)).2 hge)
      have hinner_eq : ∀ z : Fin (2 ^ K),
          #{v : Fin (2 ^ K) | ((u.val * v.val + z.val) % 2 ^ K) / 2 ^ (L - 1) = 0} =
            2 ^ (L - 1) := fun z =>
        card_filter_almostInvertible_of_trailingZeros_le hL hKL hu0 hτL (by positivity)
      rw [Finset.sum_congr rfl fun z _ => hinner_eq z, Finset.sum_const, smul_eq_mul, hz_card, sq]
  have hrow_zero :
      (2 ^ (L - 1)) ^ 2 <
        ∑ z ∈ univ.filter (fun z : Fin (2 ^ K) => z.val / 2 ^ (L - 1) = 0),
          #{v : Fin (2 ^ K) | (((⟨0, by positivity⟩ : Fin (2 ^ K)).val * v.val + z.val) % 2 ^ K) /
            2 ^ (L - 1) = 0} := by
    have hinner0 : ∀ z ∈ univ.filter (fun z : Fin (2 ^ K) => z.val / 2 ^ (L - 1) = 0),
        #{v : Fin (2 ^ K) | ((0 * v.val + z.val) % 2 ^ K) / 2 ^ (L - 1) = 0} = 2 ^ K := by
      intro z hz
      have hz0 : z.val / 2 ^ (L - 1) = 0 := (mem_filter.1 hz).2
      have hall : (univ.filter fun v : Fin (2 ^ K) =>
          ((0 * v.val + z.val) % 2 ^ K) / 2 ^ (L - 1) = 0) = univ := by
        ext v
        simp [Nat.mod_eq_of_lt z.isLt, hz0]
      change #(univ.filter fun v : Fin (2 ^ K) => _) = 2 ^ K
      rw [hall, card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun z hz => hinner0 z hz, Finset.sum_const, smul_eq_mul, hz_card, sq]
    have hlt_pow : 2 ^ (L - 1) < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact Nat.mul_lt_mul_of_pos_left hlt_pow hM_pos
  rw [hsum]
  calc 2 ^ K * (2 ^ (L - 1)) ^ 2
      = ∑ _u : Fin (2 ^ K), (2 ^ (L - 1)) ^ 2 := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ < ∑ u : Fin (2 ^ K),
          ∑ z ∈ univ.filter (fun z : Fin (2 ^ K) => z.val / 2 ^ (L - 1) = 0),
            #{v : Fin (2 ^ K) | ((u.val * v.val + z.val) % 2 ^ K) / 2 ^ (L - 1) = 0} :=
      Finset.sum_lt_sum (fun u _ => hrow_ge u) ⟨⟨0, by positivity⟩, mem_univ _, hrow_zero⟩

/-- **Disproof of literal variable-length `Multilinear-HM`** (Theorem 1, `main.tex:310-316`):
for every nontrivial bit-width (`1 ≤ L ≤ K`, i.e., output bit-width `K - L + 1 ≥ 1`) and every
`2 ≤ N`, the literal variable-length `Multilinear-HM` family summing up to `⌈len(s) / 2⌉` is NOT
strongly universal on variable-length strings not ending with zero (witnessed by `[0, 1]` and
`[0, 1, 0, 1]` at output `(0, 0)`). -/
theorem not_isPairwiseIndependentHash_multilinearHMVarHash {K L N : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K)
    (hN : 2 ≤ N) :
    ¬ IsPairwiseIndependentHash (multilinearHMVarHash K L hL (by omega) N) := by
  intro hh
  have hKL : L - 1 ≤ K := by omega
  let c0 : Fin (2 ^ L) := ⟨0, by positivity⟩
  let c1 : Fin (2 ^ L) := ⟨1, Nat.one_lt_pow (by omega) (by norm_num)⟩
  let s₁ : NonZeroEndingWord L (2 * N) :=
    ⟨[c0, c1], by simp; omega, by
      rw [List.getLast?_cons_cons, List.getLast?_singleton]
      simp [c1, Fin.ext_iff]⟩
  let s₂ : NonZeroEndingWord L (2 * N) :=
    ⟨[c0, c1, c0, c1], by simp; omega, by
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons, List.getLast?_cons_cons,
        List.getLast?_singleton]
      simp [c1, Fin.ext_iff]⟩
  have hne : s₁ ≠ s₂ := by
    intro h
    have hl : s₁.data.length = s₂.data.length := congrArg (fun s => s.data.length) h
    simp [s₁, s₂] at hl
  have hlen1 : (s₁.data.length + 1) / 2 = 1 := by simp [s₁]
  have hlen2 : (s₂.data.length + 1) / 2 = 2 := by simp [s₂]
  let idx0 : Fin (2 * N + 1) := ⟨0, by omega⟩
  let idx3 : Fin (2 * N + 1) := ⟨3, by omega⟩
  let idx4 : Fin (2 * N + 1) := ⟨4, by omega⟩
  have hval1 : ∀ m : Fin (2 * N + 1) → Fin (2 ^ K),
      multilinearHMVarHash K L hL hKL N m s₁ =
        shiftModDiv K L hL hKL
          ((m idx0).val + (m ⟨1, by omega⟩).val * ((m ⟨2, by omega⟩).val + 1)) := by
    intro m
    dsimp only [multilinearHMVarHash]
    congr 2
    refine (Fintype.sum_equiv (finCongr hlen1) _ (fun i : Fin 1 =>
        ((m ⟨2 * i.val + 1, by omega⟩).val + (s₁.zeroPad ⟨2 * i.val, by omega⟩).val) *
        ((m ⟨2 * i.val + 2, by omega⟩).val + (s₁.zeroPad ⟨2 * i.val + 1, by omega⟩).val))
        (fun _ => rfl)).trans ?_
    rw [Fin.sum_univ_one]
    have h0 : s₁.zeroPad ⟨0, by omega⟩ = c0 := by
      rw [NonZeroEndingWord.zeroPad_of_lt s₁ (by simp [s₁])]; rfl
    have h1 : s₁.zeroPad ⟨1, by omega⟩ = c1 := by
      rw [NonZeroEndingWord.zeroPad_of_lt s₁ (by simp [s₁])]; rfl
    simp [h0, h1, c0, c1]
  have hval2 : ∀ m : Fin (2 * N + 1) → Fin (2 ^ K),
      multilinearHMVarHash K L hL hKL N m s₂ =
        shiftModDiv K L hL hKL
          ((m idx0).val + (m ⟨1, by omega⟩).val * ((m ⟨2, by omega⟩).val + 1) +
            (m idx3).val * ((m idx4).val + 1)) := by
    intro m
    dsimp only [multilinearHMVarHash]
    congr 1
    have hsum :
        (∑ i : Fin ((s₂.data.length + 1) / 2),
          ((m ⟨2 * i.val + 1, by have := s₂.length_le; omega⟩).val +
            (s₂.zeroPad ⟨2 * i.val, by have := s₂.length_le; omega⟩).val) *
          ((m ⟨2 * i.val + 2, by have := s₂.length_le; omega⟩).val +
            (s₂.zeroPad ⟨2 * i.val + 1, by have := s₂.length_le; omega⟩).val)) =
        (m ⟨1, by omega⟩).val * ((m ⟨2, by omega⟩).val + 1) +
          (m idx3).val * ((m idx4).val + 1) := by
      refine (Fintype.sum_equiv (finCongr hlen2) _ (fun i : Fin 2 =>
          ((m ⟨2 * i.val + 1, by omega⟩).val + (s₂.zeroPad ⟨2 * i.val, by omega⟩).val) *
          ((m ⟨2 * i.val + 2, by omega⟩).val + (s₂.zeroPad ⟨2 * i.val + 1, by omega⟩).val))
          (fun _ => rfl)).trans ?_
      rw [Fin.sum_univ_two]
      have h0 : s₂.zeroPad ⟨0, by omega⟩ = c0 := by
        rw [NonZeroEndingWord.zeroPad_of_lt s₂ (by simp [s₂])]; rfl
      have h1 : s₂.zeroPad ⟨1, by omega⟩ = c1 := by
        rw [NonZeroEndingWord.zeroPad_of_lt s₂ (by simp [s₂])]; rfl
      have h2 : s₂.zeroPad ⟨2, by omega⟩ = c0 := by
        rw [NonZeroEndingWord.zeroPad_of_lt s₂ (by simp [s₂])]; rfl
      have h3 : s₂.zeroPad ⟨3, by omega⟩ = c1 := by
        rw [NonZeroEndingWord.zeroPad_of_lt s₂ (by simp [s₂])]; rfl
      simp [h0, h1, h2, h3, c0, c1, idx3, idx4]
    rw [hsum, add_assoc]
    rfl
  let Rest := {i : Fin (2 * N + 1) // i ≠ idx0 ∧ i ≠ idx3 ∧ i ≠ idx4} → Fin (2 ^ K)
  let base (r' : Rest) : ℕ :=
    (r' ⟨⟨1, by omega⟩, by simp [idx0, idx3, idx4, Fin.ext_iff]⟩).val *
      ((r' ⟨⟨2, by omega⟩, by simp [idx0, idx3, idx4, Fin.ext_iff]⟩).val + 1)
  let e : (Fin (2 * N + 1) → Fin (2 ^ K)) ≃
      (Fin (2 ^ K) × Fin (2 ^ K) × Fin (2 ^ K)) × Rest :=
    { toFun := fun m =>
        let r' : Rest := fun i => m i.val
        ((addModTwoPowEquiv K (base r') (m idx0),
          m idx3,
          addModTwoPowEquiv K 1 (m idx4)), r')
      invFun := fun p i =>
        if hi0 : i = idx0 then (addModTwoPowEquiv K (base p.2)).symm p.1.1
        else if hi3 : i = idx3 then p.1.2.1
        else if hi4 : i = idx4 then (addModTwoPowEquiv K 1).symm p.1.2.2
        else p.2 ⟨i, hi0, hi3, hi4⟩
      left_inv := fun m => funext fun i => by
        by_cases hi0 : i = idx0
        · subst hi0; simp [Equiv.symm_apply_apply]
        · by_cases hi3 : i = idx3
          · subst hi3; simp [hi0]
          · by_cases hi4 : i = idx4
            · subst hi4; simp [hi0, hi3, Equiv.symm_apply_apply]
            · simp [hi0, hi3, hi4]
      right_inv := fun ⟨⟨z, u, v⟩, r'⟩ => by
        have hrest : (fun i : {i : Fin (2 * N + 1) // i ≠ idx0 ∧ i ≠ idx3 ∧ i ≠ idx4} =>
            if hi0 : i.val = idx0 then (addModTwoPowEquiv K (base r')).symm z
            else if hi3 : i.val = idx3 then u
            else if hi4 : i.val = idx4 then (addModTwoPowEquiv K 1).symm v
            else r' ⟨i.val, hi0, hi3, hi4⟩) = r' := by
          funext ⟨i, hi0, hi3, hi4⟩
          simp [hi0, hi3, hi4]
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) hrest
        · dsimp only
          rw [hrest, dite_eq_left rfl, Equiv.apply_symm_apply]
        · have h30 : idx3 ≠ idx0 := by simp [idx3, idx0, Fin.ext_iff]
          simp [h30]
        · have h40 : idx4 ≠ idx0 := by simp [idx4, idx0, Fin.ext_iff]
          have h43 : idx4 ≠ idx3 := by simp [idx4, idx3, Fin.ext_iff]
          simp [h40, h43, Equiv.apply_symm_apply] }
  let y0 : Fin (2 ^ (K + 1 - L)) := ⟨0, by positivity⟩
  have hpred : ∀ m : Fin (2 * N + 1) → Fin (2 ^ K),
      (multilinearHMVarHash K L hL hKL N m s₁ = y0 ∧
       multilinearHMVarHash K L hL hKL N m s₂ = y0) ↔
      ((e m).1.1.val / 2 ^ (L - 1) = 0 ∧
       (((e m).1.1.val + (e m).1.2.1.val * (e m).1.2.2.val) % 2 ^ K) / 2 ^ (L - 1) = 0) := by
    intro m
    rw [hval1 m, hval2 m]
    have hz_eq : (e m).1.1.val =
        ((m idx0).val + (m ⟨1, by omega⟩).val * ((m ⟨2, by omega⟩).val + 1)) % 2 ^ K := by
      simp [e, base, addModTwoPowEquiv_val]
    have hu_eq : (e m).1.2.1.val = (m idx3).val := rfl
    have hv_eq : (e m).1.2.2.val = ((m idx4).val + 1) % 2 ^ K := by
      simp [e, addModTwoPowEquiv_val]
    have hm2 :
        ((m idx0).val + (m ⟨1, by omega⟩).val * ((m ⟨2, by omega⟩).val + 1) +
          (m idx3).val * ((m idx4).val + 1)) % 2 ^ K =
        ((e m).1.1.val + (e m).1.2.1.val * (e m).1.2.2.val) % 2 ^ K := by
      rw [hz_eq, hu_eq, hv_eq, Nat.mod_add_mod]
      calc ((m idx0).val + (m ⟨1, by omega⟩).val * ((m ⟨2, by omega⟩).val + 1) +
              (m idx3).val * ((m idx4).val + 1)) % 2 ^ K
          = ((m idx0).val + (m ⟨1, by omega⟩).val * ((m ⟨2, by omega⟩).val + 1) +
              ((m idx3).val * ((m idx4).val + 1)) % 2 ^ K) % 2 ^ K := (Nat.add_mod_mod _ _ _).symm
        _ = ((m idx0).val + (m ⟨1, by omega⟩).val * ((m ⟨2, by omega⟩).val + 1) +
              ((m idx3).val * (((m idx4).val + 1) % 2 ^ K)) % 2 ^ K) % 2 ^ K := by
              rw [Nat.mul_mod_mod]
        _ = ((m idx0).val + (m ⟨1, by omega⟩).val * ((m ⟨2, by omega⟩).val + 1) +
              (m idx3).val * (((m idx4).val + 1) % 2 ^ K)) % 2 ^ K := Nat.add_mod_mod _ _ _
    simp only [Fin.ext_iff, shiftModDiv_val, y0, hm2, ← hz_eq]
  have hcard_eq :
      #{m : Fin (2 * N + 1) → Fin (2 ^ K) |
          multilinearHMVarHash K L hL hKL N m s₁ = y0 ∧
          multilinearHMVarHash K L hL hKL N m s₂ = y0} =
      #{t : Fin (2 ^ K) × Fin (2 ^ K) × Fin (2 ^ K) |
          t.1.val / 2 ^ (L - 1) = 0 ∧
          ((t.1.val + t.2.1.val * t.2.2.val) % 2 ^ K) / 2 ^ (L - 1) = 0} *
        Fintype.card Rest := by
    have h1 :
        #{m : Fin (2 * N + 1) → Fin (2 ^ K) |
            multilinearHMVarHash K L hL hKL N m s₁ = y0 ∧
            multilinearHMVarHash K L hL hKL N m s₂ = y0} =
        #{p : (Fin (2 ^ K) × Fin (2 ^ K) × Fin (2 ^ K)) × Rest |
            p.1.1.val / 2 ^ (L - 1) = 0 ∧
            ((p.1.1.val + p.1.2.1.val * p.1.2.2.val) % 2 ^ K) / 2 ^ (L - 1) = 0} := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv e fun m => hpred m)
    rw [h1]
    have hprod :
        (univ.filter fun p : (Fin (2 ^ K) × Fin (2 ^ K) × Fin (2 ^ K)) × Rest =>
            p.1.1.val / 2 ^ (L - 1) = 0 ∧
            ((p.1.1.val + p.1.2.1.val * p.1.2.2.val) % 2 ^ K) / 2 ^ (L - 1) = 0) =
        (univ.filter fun t : Fin (2 ^ K) × Fin (2 ^ K) × Fin (2 ^ K) =>
            t.1.val / 2 ^ (L - 1) = 0 ∧
            ((t.1.val + t.2.1.val * t.2.2.val) % 2 ^ K) / 2 ^ (L - 1) = 0) ×ˢ univ := by
      ext ⟨t, r'⟩; simp
    change #(univ.filter fun p : (Fin (2 ^ K) × Fin (2 ^ K) × Fin (2 ^ K)) × Rest => _) = _
    rw [hprod, card_product, card_univ]
  have hd := hh.dens_filter_apply_eq_and_apply_eq hne y0 y0
  have htot : Fintype.card (Fin (2 * N + 1) → Fin (2 ^ K)) =
      (2 ^ K * 2 ^ K * 2 ^ K) * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin]
    ring
  have h2K_fac : 2 ^ K = 2 ^ (L - 1) * 2 ^ (K + 1 - L) := by rw [← pow_add]; congr 1; omega
  have hnat :
      #{m : Fin (2 * N + 1) → Fin (2 ^ K) |
          multilinearHMVarHash K L hL hKL N m s₁ = y0 ∧
          multilinearHMVarHash K L hL hKL N m s₂ = y0} *
        (2 ^ (K + 1 - L)) ^ 2 = Fintype.card (Fin (2 * N + 1) → Fin (2 ^ K)) := by
    have hι : (Fintype.card (Fin (2 * N + 1) → Fin (2 ^ K)) : ℚ≥0) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hY2 : (((2 ^ (K + 1 - L) : ℕ) : ℚ≥0) ^ 2) ≠ 0 := by positivity
    rw [dens, Fintype.card_fin, div_eq_iff hι] at hd
    have hq :
        (#{m : Fin (2 * N + 1) → Fin (2 ^ K) |
            multilinearHMVarHash K L hL hKL N m s₁ = y0 ∧
            multilinearHMVarHash K L hL hKL N m s₂ = y0} : ℚ≥0) *
          (((2 ^ (K + 1 - L) : ℕ) : ℚ≥0) ^ 2) =
        Fintype.card (Fin (2 * N + 1) → Fin (2 ^ K)) := by
      rw [hd, mul_comm, ← mul_assoc, mul_inv_cancel₀ hY2, one_mul]
    exact_mod_cast hq
  rw [hcard_eq, htot] at hnat
  have hgt := card_filter_hm_extra_term_gt hL hLK
  have hrest_pos : 0 < Fintype.card Rest := Fintype.card_pos
  have hY2_pos : 0 < (2 ^ (K + 1 - L)) ^ 2 := by positivity
  have hlt : (2 ^ K * 2 ^ K * 2 ^ K) * Fintype.card Rest <
      (#{t : Fin (2 ^ K) × Fin (2 ^ K) × Fin (2 ^ K) |
          t.1.val / 2 ^ (L - 1) = 0 ∧
          ((t.1.val + t.2.1.val * t.2.2.val) % 2 ^ K) / 2 ^ (L - 1) = 0} *
        Fintype.card Rest) * (2 ^ (K + 1 - L)) ^ 2 := by
    have hpow2 : 2 ^ K * 2 ^ K * 2 ^ K = 2 ^ K * (2 ^ (L - 1)) ^ 2 * (2 ^ (K + 1 - L)) ^ 2 := by
      have hsq : 2 ^ K * 2 ^ K = (2 ^ (L - 1)) ^ 2 * (2 ^ (K + 1 - L)) ^ 2 := by
        rw [h2K_fac]; ring
      calc 2 ^ K * 2 ^ K * 2 ^ K
          = 2 ^ K * (2 ^ K * 2 ^ K) := by ring
        _ = 2 ^ K * ((2 ^ (L - 1)) ^ 2 * (2 ^ (K + 1 - L)) ^ 2) := by rw [hsq]
        _ = 2 ^ K * (2 ^ (L - 1)) ^ 2 * (2 ^ (K + 1 - L)) ^ 2 := by ring
    calc (2 ^ K * 2 ^ K * 2 ^ K) * Fintype.card Rest
        = 2 ^ K * (2 ^ (L - 1)) ^ 2 * (Fintype.card Rest * (2 ^ (K + 1 - L)) ^ 2) := by
          rw [hpow2]; ring
      _ < #{t : Fin (2 ^ K) × Fin (2 ^ K) × Fin (2 ^ K) |
            t.1.val / 2 ^ (L - 1) = 0 ∧
            ((t.1.val + t.2.1.val * t.2.2.val) % 2 ^ K) / 2 ^ (L - 1) = 0} *
          (Fintype.card Rest * (2 ^ (K + 1 - L)) ^ 2) :=
        Nat.mul_lt_mul_of_pos_right hgt (Nat.mul_pos hrest_pos hY2_pos)
      _ = _ := by ring
  omega

/-- Concrete `K = 2, L = 2` witness for the failure of literal variable-length `Multilinear-HM`:
the `(z, u, v) ∈ (Fin 4) ^ 3` count for `z / 2 = 0 ∧ ((z + u * v) % 4) / 2 = 0` is `20` out of
`64` (`5 / 16 ≠ 1 / 4`), refuting strong universality on `[0, 1]` vs `[0, 1, 0, 1]`. -/
theorem multilinearHMVarHash_counterexample_K2_L2 :
    #{t : Fin 4 × Fin 4 × Fin 4 |
        t.1.val / 2 = 0 ∧ ((t.1.val + t.2.1.val * t.2.2.val) % 4) / 2 = 0} = 20 ∧
      ¬ IsPairwiseIndependentHash (multilinearHMVarHash 2 2 (by omega) (by omega) 2) :=
  ⟨by decide, not_isPairwiseIndependentHash_multilinearHMVarHash (by omega) (by omega) (by omega)⟩

/-- **Sharp Repair 1 for variable-length `Multilinear-HM`**: zero-padding every variable-length
`L`-bit word of length at most `2 * N` (not ending with `0`) to the common fixed even length
`2 * N` before summing all `N` pairs gives a strongly universal family. -/
def multilinearHMPaddedHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K) (N : ℕ)
    (m : Fin (2 * N + 1) → Fin (2 ^ K)) (s : NonZeroEndingWord L (2 * N)) :
    Fin (2 ^ (K + 1 - L)) :=
  multilinearHMHash K L hL hKL N m s.zeroPad

/-- **Sharp Repair 1**: `multilinearHMPaddedHash` is strongly universal over variable-length
`L`-bit strings not ending with zero. -/
theorem isPairwiseIndependentHash_multilinearHMPaddedHash (K L : ℕ) (hL : 1 ≤ L)
    (hKL : L - 1 ≤ K) (N : ℕ) :
    IsPairwiseIndependentHash (multilinearHMPaddedHash K L hL hKL N) :=
  (isPairwiseIndependentHash_multilinearHMHash K L hL hKL N).comp
    NonZeroEndingWord.zeroPad_injective

/-- **Sharp Repair 2 for variable-length `Multilinear-HM`**: keeping the literal variable-length
sum (never summing past `⌈len(s) / 2⌉`) and adding a single length-keyed term
`m_len * s.data.length` (when `2 * N < 2 ^ L`). -/
def multilinearHMLengthKeyedHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K) (N : ℕ)
    (p : Fin (2 ^ K) × (Fin (2 ^ K) × (Fin (2 * N) → Fin (2 ^ K))))
    (s : NonZeroEndingWord L (2 * N)) : Fin (2 ^ (K + 1 - L)) :=
  let pairs := (s.data.length + 1) / 2
  shiftModDiv K L hL hKL
    (p.1.val + (p.2.1.val * s.data.length + ∑ i : Fin pairs,
      ((p.2.2 ⟨2 * i.val, by have := s.length_le; omega⟩).val +
        (s.zeroPad ⟨2 * i.val, by have := s.length_le; omega⟩).val) *
      ((p.2.2 ⟨2 * i.val + 1, by have := s.length_le; omega⟩).val +
        (s.zeroPad ⟨2 * i.val + 1, by have := s.length_le; omega⟩).val)))

/-- **Sharp Repair 2**: when `2 * N < 2 ^ L`, the length-keyed variable-length `Multilinear-HM`
family is strongly universal over `NonZeroEndingWord L (2 * N)`. -/
theorem isPairwiseIndependentHash_multilinearHMLengthKeyedHash (K L : ℕ) (hL : 1 ≤ L)
    (hKL : L - 1 ≤ K) {N : ℕ} (hNL : 2 * N < 2 ^ L) :
    IsPairwiseIndependentHash (multilinearHMLengthKeyedHash K L hL hKL N) := by
  let F : (Fin (2 ^ K) × (Fin (2 * N) → Fin (2 ^ K))) → NonZeroEndingWord L (2 * N) → ℕ :=
    fun r s =>
      let pairs := (s.data.length + 1) / 2
      r.1.val * s.data.length + ∑ i : Fin pairs,
        ((r.2 ⟨2 * i.val, by have := s.length_le; omega⟩).val +
          (s.zeroPad ⟨2 * i.val, by have := s.length_le; omega⟩).val) *
        ((r.2 ⟨2 * i.val + 1, by have := s.length_le; omega⟩).val +
          (s.zeroPad ⟨2 * i.val + 1, by have := s.length_le; omega⟩).val)
  change IsPairwiseIndependentHash
    (fun (p : Fin (2 ^ K) × (Fin (2 ^ K) × (Fin (2 * N) → Fin (2 ^ K)))) s =>
      shiftModDiv K L hL hKL (p.1.val + F p.2 s))
  refine isPairwiseIndependentHash_of_almostLinear_diff hL hKL F ?_
  intro s₁ s₂ hs
  by_cases hlen : s₁.data.length = s₂.data.length
  · set k := (s₁.data.length + 1) / 2
    have hpad_ne : (fun i : Fin (2 * k) => s₁.zeroPad ⟨i.val, by have := s₁.length_le; omega⟩) ≠
        (fun i : Fin (2 * k) => s₂.zeroPad ⟨i.val, by have := s₁.length_le; omega⟩) := by
      intro heq
      apply hs
      apply NonZeroEndingWord.ext
      refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
      have hi2k : i < 2 * k := by omega
      have hval := congrFun heq ⟨i, hi2k⟩
      have hiN : i < 2 * N := hi₁.trans_le s₁.length_le
      simpa [NonZeroEndingWord.zeroPad_of_lt s₁ (i := ⟨i, hiN⟩) hi₁,
        NonZeroEndingWord.zeroPad_of_lt s₂ (i := ⟨i, hiN⟩) hi₂] using hval
    have hex : ∃ j : Fin (2 * k),
        s₁.zeroPad ⟨j.val, by have := s₁.length_le; omega⟩ ≠
          s₂.zeroPad ⟨j.val, by have := s₁.length_le; omega⟩ := by
      by_contra hall; push Not at hall; exact hpad_ne (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hne : (s₁.zeroPad ⟨j.val, by have := s₁.length_le; omega⟩).val ≠
        (s₂.zeroPad ⟨j.val, by have := s₁.length_le; omega⟩).val := fun h => hj (Fin.ext h)
    let p : Fin k := ⟨j.val / 2, by omega⟩
    have hdir : ∀ (t₁ t₂ : NonZeroEndingWord L (2 * N))
        (ht₁ : t₁.data.length = s₁.data.length) (ht₂ : t₂.data.length = s₁.data.length),
        (t₁.zeroPad ⟨j.val, by have := s₁.length_le; omega⟩).val <
          (t₂.zeroPad ⟨j.val, by have := s₁.length_le; omega⟩).val →
        ∃ (κ' : Type) (_ : Fintype κ')
          (e : Fin (2 ^ K) × κ' ≃ Fin (2 ^ K) × (Fin (2 * N) → Fin (2 ^ K)))
          (a : ℕ) (ρ : κ' → ℕ),
          1 ≤ a ∧ a < 2 ^ L ∧
          ∀ m r',
            (F (e (m, r')) t₁ + (a * m.val + ρ r')) % 2 ^ K = F (e (m, r')) t₂ % 2 ^ K := by
      intro t₁ t₂ ht₁ ht₂ hlt
      let u₁ : Fin (2 * k) → Fin (2 ^ L) :=
        fun i => t₁.zeroPad ⟨i.val, by have := s₁.length_le; omega⟩
      let u₂ : Fin (2 * k) → Fin (2 ^ L) :=
        fun i => t₂.zeroPad ⟨i.val, by have := s₁.length_le; omega⟩
      have hF_eq : ∀ (t : NonZeroEndingWord L (2 * N)) (ht : t.data.length = s₁.data.length)
          (m_len : Fin (2 ^ K)) (r : Fin (2 * N) → Fin (2 ^ K)),
          F (m_len, r) t = m_len.val * s₁.data.length +
            ∑ i : Fin k,
              ((r ⟨2 * i.val, by have := s₁.length_le; omega⟩).val +
                (t.zeroPad ⟨2 * i.val, by have := s₁.length_le; omega⟩).val) *
              ((r ⟨2 * i.val + 1, by have := s₁.length_le; omega⟩).val +
                (t.zeroPad ⟨2 * i.val + 1, by have := s₁.length_le; omega⟩).val) := by
        intro t ht m_len r
        have hkt : (t.data.length + 1) / 2 = k := by simp [k, ht]
        dsimp only [F]
        refine congrArg₂ (· + ·) (by rw [ht]) ?_
        exact Fintype.sum_equiv (finCongr hkt) _ _ fun _ => rfl
      by_cases hpar : j.val % 2 = 0
      · let idx : Fin (2 * N) := ⟨2 * p.val + 1, by have := s₁.length_le; omega⟩
        have heq_j : (⟨2 * p.val, by omega⟩ : Fin (2 * k)) = j := Fin.ext (by simp only [p]; omega)
        let eCoord : Fin (2 ^ K) × (Fin (2 ^ K) × ({i : Fin (2 * N) // i ≠ idx} → Fin (2 ^ K))) ≃
            Fin (2 ^ K) × (Fin (2 * N) → Fin (2 ^ K)) :=
          { toFun := fun q => (q.2.1, piSplitCoordEquiv idx (q.1, q.2.2))
            invFun := fun r => ((piSplitCoordEquiv idx).symm r.2 |>.1,
              (r.1, (piSplitCoordEquiv idx).symm r.2 |>.2))
            left_inv := fun ⟨m, mlen, r'⟩ => Prod.ext (by simp)
              (Prod.ext rfl (funext fun ⟨i, hi⟩ => by simp))
            right_inv := fun ⟨mlen, r⟩ =>
              Prod.ext rfl ((piSplitCoordEquiv idx).apply_symm_apply r) }
        let r0 (r' : {i : Fin (2 * N) // i ≠ idx} → Fin (2 ^ K)) : Fin (2 * N) → Fin (2 ^ K) :=
          piSplitCoordEquiv idx (⟨0, by positivity⟩, r')
        let term0 (r' : {i : Fin (2 * N) // i ≠ idx} → Fin (2 ^ K))
            (u : Fin (2 * k) → Fin (2 ^ L)) (i : Fin k) : ℕ :=
          ((r0 r' ⟨2 * i.val, by have := s₁.length_le; omega⟩).val +
            (u ⟨2 * i.val, by omega⟩).val) *
          ((r0 r' ⟨2 * i.val + 1, by have := s₁.length_le; omega⟩).val +
            (u ⟨2 * i.val + 1, by omega⟩).val)
        refine ⟨Fin (2 ^ K) × ({i : Fin (2 * N) // i ≠ idx} → Fin (2 ^ K)), inferInstance,
          eCoord, (u₂ j).val - (u₁ j).val,
          fun q =>
            let r' := q.2
            ((2 ^ K - ((r0 r' ⟨2 * p.val, by have := s₁.length_le; omega⟩).val *
                (u₁ ⟨2 * p.val + 1, by omega⟩).val +
                (u₁ j).val * (u₁ ⟨2 * p.val + 1, by omega⟩).val) % 2 ^ K) +
              ((r0 r' ⟨2 * p.val, by have := s₁.length_le; omega⟩).val *
                (u₂ ⟨2 * p.val + 1, by omega⟩).val +
                (u₂ j).val * (u₂ ⟨2 * p.val + 1, by omega⟩).val)) +
            ((2 ^ K - (∑ i ∈ univ.erase p, term0 r' u₁ i) % 2 ^ K) +
              ∑ i ∈ univ.erase p, term0 r' u₂ i),
          by dsimp only [u₁, u₂]; omega, by have := (u₂ j).isLt; omega, fun m ⟨mlen, r'⟩ => ?_⟩
        rw [hF_eq t₁ ht₁, hF_eq t₂ ht₂]
        set r := piSplitCoordEquiv idx (m, r')
        let rk : Fin (2 * k) → Fin (2 ^ K) := fun i => r ⟨i.val, by have := s₁.length_le; omega⟩
        have hr_even : rk ⟨2 * p.val, by omega⟩ =
            r0 r' ⟨2 * p.val, by have := s₁.length_le; omega⟩ := by
          have hne' : (⟨2 * p.val, by have := s₁.length_le; omega⟩ : Fin (2 * N)) ≠ idx := by
            intro h; have hv := congrArg Fin.val h; simp only [idx] at hv; omega
          simp [rk, r, r0, hne']
        have hr_odd : rk ⟨2 * p.val + 1, by omega⟩ = m := by
          simp [rk, r, idx]
        have hr_other : ∀ u : Fin (2 * k) → Fin (2 ^ L),
            ∑ i ∈ univ.erase p,
              ((rk ⟨2 * i.val, by omega⟩).val + (u ⟨2 * i.val, by omega⟩).val) *
              ((rk ⟨2 * i.val + 1, by omega⟩).val + (u ⟨2 * i.val + 1, by omega⟩).val) =
            ∑ i ∈ univ.erase p, term0 r' u i := by
          intro u
          refine Finset.sum_congr rfl fun i hi => ?_
          have hip : i ≠ p := (mem_erase.1 hi).1
          have hne1 : (⟨2 * i.val, by have := s₁.length_le; omega⟩ : Fin (2 * N)) ≠ idx := by
            intro h; have hv := congrArg Fin.val h; simp only [idx] at hv; omega
          have hne2 : (⟨2 * i.val + 1, by have := s₁.length_le; omega⟩ : Fin (2 * N)) ≠ idx := by
            intro h; have hv := congrArg Fin.val h; simp only [idx] at hv
            exact hip (Fin.ext (by omega))
          simp [rk, r, r0, term0, hne1, hne2]
        set δp : ℕ :=
          (2 ^ K - ((r0 r' ⟨2 * p.val, by have := s₁.length_le; omega⟩).val *
              (u₁ ⟨2 * p.val + 1, by omega⟩).val +
              (u₁ j).val * (u₁ ⟨2 * p.val + 1, by omega⟩).val) % 2 ^ K) +
            ((r0 r' ⟨2 * p.val, by have := s₁.length_le; omega⟩).val *
              (u₂ ⟨2 * p.val + 1, by omega⟩).val +
              (u₂ j).val * (u₂ ⟨2 * p.val + 1, by omega⟩).val)
        have hp_diff := hm_pair_diff_left K
          (r0 r' ⟨2 * p.val, by have := s₁.length_le; omega⟩).val m.val
          (u₁ j).val (u₂ j).val (u₁ ⟨2 * p.val + 1, by omega⟩).val
          (u₂ ⟨2 * p.val + 1, by omega⟩).val hlt
        have hp_diff' :
            (((rk ⟨2 * p.val, by omega⟩).val + (u₁ ⟨2 * p.val, by omega⟩).val) *
              ((rk ⟨2 * p.val + 1, by omega⟩).val + (u₁ ⟨2 * p.val + 1, by omega⟩).val) +
              (((u₂ j).val - (u₁ j).val) * m.val + δp)) % 2 ^ K =
            (((rk ⟨2 * p.val, by omega⟩).val + (u₂ ⟨2 * p.val, by omega⟩).val) *
              ((rk ⟨2 * p.val + 1, by omega⟩).val +
                (u₂ ⟨2 * p.val + 1, by omega⟩).val)) % 2 ^ K := by
          rw [hr_even, hr_odd]
          simpa only [heq_j] using hp_diff
        have htot := hm_sum_diff_mod K L k rk u₁ u₂ p ((u₂ j).val - (u₁ j).val) m.val δp hp_diff'
        dsimp only at htot
        rw [hr_other u₁, hr_other u₂] at htot
        have hsum_eq :
            ((mlen.val * s₁.data.length + ∑ i : Fin k,
                ((rk ⟨2 * i.val, by omega⟩).val + (u₁ ⟨2 * i.val, by omega⟩).val) *
                ((rk ⟨2 * i.val + 1, by omega⟩).val + (u₁ ⟨2 * i.val + 1, by omega⟩).val)) +
              (((u₂ j).val - (u₁ j).val) * m.val +
                (δp + ((2 ^ K - (∑ i ∈ univ.erase p, term0 r' u₁ i) % 2 ^ K) +
                  ∑ i ∈ univ.erase p, term0 r' u₂ i)))) % 2 ^ K =
            (mlen.val * s₁.data.length + ∑ i : Fin k,
                ((rk ⟨2 * i.val, by omega⟩).val + (u₂ ⟨2 * i.val, by omega⟩).val) *
                ((rk ⟨2 * i.val + 1, by omega⟩).val +
                  (u₂ ⟨2 * i.val + 1, by omega⟩).val)) % 2 ^ K := by
          rw [add_assoc, Nat.add_mod (mlen.val * s₁.data.length), htot, ← Nat.add_mod]
        simpa only [eCoord, Equiv.coe_fn_mk, rk, u₁, u₂, δp] using hsum_eq
      · let idx : Fin (2 * N) := ⟨2 * p.val, by have := s₁.length_le; omega⟩
        have heq_j : (⟨2 * p.val + 1, by omega⟩ : Fin (2 * k)) = j :=
          Fin.ext (by simp only [p]; omega)
        let eCoord : Fin (2 ^ K) × (Fin (2 ^ K) × ({i : Fin (2 * N) // i ≠ idx} → Fin (2 ^ K))) ≃
            Fin (2 ^ K) × (Fin (2 * N) → Fin (2 ^ K)) :=
          { toFun := fun q => (q.2.1, piSplitCoordEquiv idx (q.1, q.2.2))
            invFun := fun r => ((piSplitCoordEquiv idx).symm r.2 |>.1,
              (r.1, (piSplitCoordEquiv idx).symm r.2 |>.2))
            left_inv := fun ⟨m, mlen, r'⟩ => Prod.ext (by simp)
              (Prod.ext rfl (funext fun ⟨i, hi⟩ => by simp))
            right_inv := fun ⟨mlen, r⟩ =>
              Prod.ext rfl ((piSplitCoordEquiv idx).apply_symm_apply r) }
        let r0 (r' : {i : Fin (2 * N) // i ≠ idx} → Fin (2 ^ K)) : Fin (2 * N) → Fin (2 ^ K) :=
          piSplitCoordEquiv idx (⟨0, by positivity⟩, r')
        let term0 (r' : {i : Fin (2 * N) // i ≠ idx} → Fin (2 ^ K))
            (u : Fin (2 * k) → Fin (2 ^ L)) (i : Fin k) : ℕ :=
          ((r0 r' ⟨2 * i.val, by have := s₁.length_le; omega⟩).val +
            (u ⟨2 * i.val, by omega⟩).val) *
          ((r0 r' ⟨2 * i.val + 1, by have := s₁.length_le; omega⟩).val +
            (u ⟨2 * i.val + 1, by omega⟩).val)
        refine ⟨Fin (2 ^ K) × ({i : Fin (2 * N) // i ≠ idx} → Fin (2 ^ K)), inferInstance,
          eCoord, (u₂ j).val - (u₁ j).val,
          fun q =>
            let r' := q.2
            ((2 ^ K - ((u₁ ⟨2 * p.val, by omega⟩).val *
                (r0 r' ⟨2 * p.val + 1, by have := s₁.length_le; omega⟩).val +
                (u₁ ⟨2 * p.val, by omega⟩).val * (u₁ j).val) % 2 ^ K) +
              ((u₂ ⟨2 * p.val, by omega⟩).val *
                (r0 r' ⟨2 * p.val + 1, by have := s₁.length_le; omega⟩).val +
                (u₂ ⟨2 * p.val, by omega⟩).val * (u₂ j).val)) +
            ((2 ^ K - (∑ i ∈ univ.erase p, term0 r' u₁ i) % 2 ^ K) +
              ∑ i ∈ univ.erase p, term0 r' u₂ i),
          by dsimp only [u₁, u₂]; omega, by have := (u₂ j).isLt; omega, fun m ⟨mlen, r'⟩ => ?_⟩
        rw [hF_eq t₁ ht₁, hF_eq t₂ ht₂]
        set r := piSplitCoordEquiv idx (m, r')
        let rk : Fin (2 * k) → Fin (2 ^ K) := fun i => r ⟨i.val, by have := s₁.length_le; omega⟩
        have hr_even : rk ⟨2 * p.val, by omega⟩ = m := by
          simp [rk, r, idx]
        have hr_odd : rk ⟨2 * p.val + 1, by omega⟩ =
            r0 r' ⟨2 * p.val + 1, by have := s₁.length_le; omega⟩ := by
          have hne' : (⟨2 * p.val + 1, by have := s₁.length_le; omega⟩ : Fin (2 * N)) ≠ idx := by
            intro h; have hv := congrArg Fin.val h; simp only [idx] at hv; omega
          simp [rk, r, r0, hne']
        have hr_other : ∀ u : Fin (2 * k) → Fin (2 ^ L),
            ∑ i ∈ univ.erase p,
              ((rk ⟨2 * i.val, by omega⟩).val + (u ⟨2 * i.val, by omega⟩).val) *
              ((rk ⟨2 * i.val + 1, by omega⟩).val + (u ⟨2 * i.val + 1, by omega⟩).val) =
            ∑ i ∈ univ.erase p, term0 r' u i := by
          intro u
          refine Finset.sum_congr rfl fun i hi => ?_
          have hip : i ≠ p := (mem_erase.1 hi).1
          have hne1 : (⟨2 * i.val, by have := s₁.length_le; omega⟩ : Fin (2 * N)) ≠ idx := by
            intro h; have hv := congrArg Fin.val h; simp only [idx] at hv
            exact hip (Fin.ext (by omega))
          have hne2 : (⟨2 * i.val + 1, by have := s₁.length_le; omega⟩ : Fin (2 * N)) ≠ idx := by
            intro h; have hv := congrArg Fin.val h; simp only [idx] at hv; omega
          simp [rk, r, r0, term0, hne1, hne2]
        set δp : ℕ :=
          (2 ^ K - ((u₁ ⟨2 * p.val, by omega⟩).val *
              (r0 r' ⟨2 * p.val + 1, by have := s₁.length_le; omega⟩).val +
              (u₁ ⟨2 * p.val, by omega⟩).val * (u₁ j).val) % 2 ^ K) +
            ((u₂ ⟨2 * p.val, by omega⟩).val *
              (r0 r' ⟨2 * p.val + 1, by have := s₁.length_le; omega⟩).val +
              (u₂ ⟨2 * p.val, by omega⟩).val * (u₂ j).val)
        have hp_diff := hm_pair_diff_right K m.val
          (r0 r' ⟨2 * p.val + 1, by have := s₁.length_le; omega⟩).val
          (u₁ ⟨2 * p.val, by omega⟩).val (u₂ ⟨2 * p.val, by omega⟩).val
          (u₁ j).val (u₂ j).val hlt
        have hp_diff' :
            (((rk ⟨2 * p.val, by omega⟩).val + (u₁ ⟨2 * p.val, by omega⟩).val) *
              ((rk ⟨2 * p.val + 1, by omega⟩).val + (u₁ ⟨2 * p.val + 1, by omega⟩).val) +
              (((u₂ j).val - (u₁ j).val) * m.val + δp)) % 2 ^ K =
            (((rk ⟨2 * p.val, by omega⟩).val + (u₂ ⟨2 * p.val, by omega⟩).val) *
              ((rk ⟨2 * p.val + 1, by omega⟩).val +
                (u₂ ⟨2 * p.val + 1, by omega⟩).val)) % 2 ^ K := by
          rw [hr_even, hr_odd]
          simpa only [heq_j] using hp_diff
        have htot := hm_sum_diff_mod K L k rk u₁ u₂ p ((u₂ j).val - (u₁ j).val) m.val δp hp_diff'
        dsimp only at htot
        rw [hr_other u₁, hr_other u₂] at htot
        have hsum_eq :
            ((mlen.val * s₁.data.length + ∑ i : Fin k,
                ((rk ⟨2 * i.val, by omega⟩).val + (u₁ ⟨2 * i.val, by omega⟩).val) *
                ((rk ⟨2 * i.val + 1, by omega⟩).val + (u₁ ⟨2 * i.val + 1, by omega⟩).val)) +
              (((u₂ j).val - (u₁ j).val) * m.val +
                (δp + ((2 ^ K - (∑ i ∈ univ.erase p, term0 r' u₁ i) % 2 ^ K) +
                  ∑ i ∈ univ.erase p, term0 r' u₂ i)))) % 2 ^ K =
            (mlen.val * s₁.data.length + ∑ i : Fin k,
                ((rk ⟨2 * i.val, by omega⟩).val + (u₂ ⟨2 * i.val, by omega⟩).val) *
                ((rk ⟨2 * i.val + 1, by omega⟩).val +
                  (u₂ ⟨2 * i.val + 1, by omega⟩).val)) % 2 ^ K := by
          rw [add_assoc, Nat.add_mod (mlen.val * s₁.data.length), htot, ← Nat.add_mod]
        simpa only [eCoord, Equiv.coe_fn_mk, rk, u₁, u₂, δp] using hsum_eq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨κ', inst, e, a, ρ, ha0, haL, heq⟩ := hdir s₁ s₂ rfl hlen.symm hlt
      exact ⟨κ', inst, e, a, ρ, ha0, haL, Or.inl heq⟩
    · obtain ⟨κ', inst, e, a, ρ, ha0, haL, heq⟩ := hdir s₂ s₁ hlen.symm rfl hgt
      exact ⟨κ', inst, e, a, ρ, ha0, haL, Or.inr heq⟩
  · let hmSum (r : Fin (2 * N) → Fin (2 ^ K)) (s : NonZeroEndingWord L (2 * N)) : ℕ :=
      ∑ i : Fin ((s.data.length + 1) / 2),
        ((r ⟨2 * i.val, by have := s.length_le; omega⟩).val +
          (s.zeroPad ⟨2 * i.val, by have := s.length_le; omega⟩).val) *
        ((r ⟨2 * i.val + 1, by have := s.length_le; omega⟩).val +
          (s.zeroPad ⟨2 * i.val + 1, by have := s.length_le; omega⟩).val)
    have hdir : ∀ (t₁ t₂ : NonZeroEndingWord L (2 * N)), t₁.data.length < t₂.data.length →
        ∃ (a : ℕ) (ρ : (Fin (2 * N) → Fin (2 ^ K)) → ℕ),
          1 ≤ a ∧ a < 2 ^ L ∧
          ∀ m r, (F (m, r) t₁ + (a * m.val + ρ r)) % 2 ^ K = F (m, r) t₂ % 2 ^ K := by
      intro t₁ t₂ hlt
      refine ⟨t₂.data.length - t₁.data.length,
        fun r => (2 ^ K - hmSum r t₁ % 2 ^ K) + hmSum r t₂,
        by omega, by have := t₂.length_le; omega, fun m r => ?_⟩
      have hmul : m.val * t₁.data.length + (t₂.data.length - t₁.data.length) * m.val =
          m.val * t₂.data.length := by
        rw [mul_comm (t₂.data.length - t₁.data.length) m.val, ← mul_add, Nat.add_sub_cancel' hlt.le]
      change ((m.val * t₁.data.length + hmSum r t₁) +
          ((t₂.data.length - t₁.data.length) * m.val +
            ((2 ^ K - hmSum r t₁ % 2 ^ K) + hmSum r t₂))) % 2 ^ K =
        (m.val * t₂.data.length + hmSum r t₂) % 2 ^ K
      calc ((m.val * t₁.data.length + hmSum r t₁) +
              ((t₂.data.length - t₁.data.length) * m.val +
                ((2 ^ K - hmSum r t₁ % 2 ^ K) + hmSum r t₂))) % 2 ^ K
          = (m.val * t₂.data.length +
              (hmSum r t₁ + ((2 ^ K - hmSum r t₁ % 2 ^ K) + hmSum r t₂))) % 2 ^ K := by
            congr 1; linarith
        _ = (m.val * t₂.data.length +
              (hmSum r t₁ + ((2 ^ K - hmSum r t₁ % 2 ^ K) + hmSum r t₂)) % 2 ^ K) % 2 ^ K :=
            (Nat.add_mod_mod _ _ _).symm
        _ = (m.val * t₂.data.length + hmSum r t₂ % 2 ^ K) % 2 ^ K := by rw [add_modComplement_mod]
        _ = (m.val * t₂.data.length + hmSum r t₂) % 2 ^ K := Nat.add_mod_mod _ _ _
    rcases lt_or_gt_of_ne hlen with hlt | hgt
    · obtain ⟨a, ρ, ha0, haL, heq⟩ := hdir s₁ s₂ hlt
      exact ⟨Fin (2 * N) → Fin (2 ^ K), inferInstance, Equiv.refl _, a, ρ, ha0, haL, Or.inl heq⟩
    · obtain ⟨a, ρ, ha0, haL, heq⟩ := hdir s₂ s₁ hgt
      exact ⟨Fin (2 * N) → Fin (2 ^ K), inferInstance, Equiv.refl _, a, ρ, ha0, haL, Or.inr heq⟩

/-! ### Section 3: Falsification of the Folklore XOR Scheme -/

/-- Section 3 folklore XOR scheme (`main.tex:420`) over even-length strings
`Fin (2 * k) → Fin (2 ^ L)` with `K ≥ L`:
`h(s) = ((⨁_{i=0}^{k-1} (m (2i) + s (2i)) * (m (2i+1) + s (2i+1))) % 2 ^ K) / 2 ^ L`. -/
def folkloreXorHash (K L : ℕ) (hLK : L ≤ K) (k : ℕ)
    (m : Fin (2 * k) → Fin (2 ^ K)) (s : Fin (2 * k) → Fin (2 ^ L)) : Fin (2 ^ (K - L)) :=
  let acc := (List.finRange k).foldl
    (fun acc i => acc ^^^
      (((m ⟨2 * i.val, by omega⟩).val + (s ⟨2 * i.val, by omega⟩).val) *
       ((m ⟨2 * i.val + 1, by omega⟩).val + (s ⟨2 * i.val + 1, by omega⟩).val))) 0
  ⟨(acc % 2 ^ K) / 2 ^ L, by
    have h2K : 2 ^ K = 2 ^ L * 2 ^ (K - L) := by rw [← pow_add, Nat.add_sub_cancel' hLK]
    exact Nat.div_lt_of_lt_mul (h2K ▸ Nat.mod_lt acc (by positivity))⟩

/-- Shift-by-8 diagonal invariance of the `K = 6, L = 3` folklore collision predicate between
`(0, 0)` and `(2, 6)`. -/
private theorem folklore_shift8_iff (a b : ℕ) :
    (((a + 8) * (b + 8)) % 64) / 8 = ((((a + 8) + 2) * ((b + 8) + 6)) % 64) / 8 ↔
      ((a * b) % 64) / 8 = (((a + 2) * (b + 6)) % 64) / 8 := by
  have h1 : ((a + 8) * (b + 8)) % 64 = (a * b + 8 * (a + b)) % 64 := by
    have heq : (a + 8) * (b + 8) = (a * b + 8 * (a + b)) + 64 := by ring
    rw [heq, Nat.add_mod_right]
  have h2 : ((a + 8 + 2) * (b + 8 + 6)) % 64 = ((a + 2) * (b + 6) + 8 * (a + b)) % 64 := by
    have heq : (a + 8 + 2) * (b + 8 + 6) = ((a + 2) * (b + 6) + 8 * (a + b)) + 64 * 2 := by ring
    rw [heq, Nat.add_mul_mod_self_left]
  rw [h1, h2]
  have hshift : ∀ x d : ℕ, ((x + 8 * d) % 64) / 8 = ((x % 64) / 8 + d) % 8 := by
    intro x d; omega
  rw [hshift (a * b) (a + b), hshift ((a + 2) * (b + 6)) (a + b)]
  omega

/-- Period-32 invariance in `b` of the `K = 6, L = 3` folklore collision predicate. -/
private theorem folklore_shift32_iff (a b : ℕ) :
    ((a * (b + 32)) % 64) / 8 = (((a + 2) * (b + 32 + 6)) % 64) / 8 ↔
      ((a * b) % 64) / 8 = (((a + 2) * (b + 6)) % 64) / 8 := by
  have h1 : (a * (b + 32)) % 64 = (a * b + 32 * a) % 64 := by congr 1; ring
  have h2 : ((a + 2) * (b + 32 + 6)) % 64 = ((a + 2) * (b + 6) + 32 * a) % 64 := by
    have heq : (a + 2) * (b + 32 + 6) = ((a + 2) * (b + 6) + 32 * a) + 64 := by ring
    rw [heq, Nat.add_mod_right]
  rw [h1, h2]
  have hshift : ∀ x d : ℕ, ((x + 32 * d) % 64) / 8 = ((x % 64) / 8 + 4 * d) % 8 := by
    intro x d; omega
  rw [hshift (a * b) a, hshift ((a + 2) * (b + 6)) a]
  omega

/-- **Section 3 (`main.tex:422-423`)**: for `K = 6, L = 3`, the strings `![0, 0]` and `![2, 6]`
collide under `folkloreXorHash 6 3 _ 1` for exactly `576` out of `4096` key pairs. -/
theorem folkloreXorHash_K6_L3_collision_card :
    #{m : Fin 2 → Fin 64 |
      folkloreXorHash 6 3 (by omega) 1 m ![⟨0, by omega⟩, ⟨0, by omega⟩] =
      folkloreXorHash 6 3 (by omega) 1 m ![⟨2, by omega⟩, ⟨6, by omega⟩]} = 576 := by
  let P (a b : ℕ) : Prop := ((a * b) % 64) / 8 = (((a + 2) * (b + 6)) % 64) / 8
  have hP_mod : ∀ a b : ℕ, P (a % 64) (b % 64) ↔ P a b := by
    intro a b
    dsimp only [P]
    have h1 : (a % 64 * (b % 64)) % 64 = (a * b) % 64 := by
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
    have h2 : ((a % 64 + 2) * (b % 64 + 6)) % 64 = ((a + 2) * (b + 6)) % 64 := by
      rw [Nat.mul_mod, Nat.mod_add_mod, Nat.mod_add_mod, ← Nat.mul_mod]
    rw [h1, h2]
  have hP_shift8 : ∀ q a b : ℕ, P (a + 8 * q) (b + 8 * q) ↔ P a b := by
    intro q
    induction q with
    | zero => intro a b; simp
    | succ q ih =>
      intro a b
      have h1 : a + 8 * (q + 1) = (a + 8 * q) + 8 := by ring
      have h2 : b + 8 * (q + 1) = (b + 8 * q) + 8 := by ring
      dsimp only [P]
      rw [h1, h2, folklore_shift8_iff]
      exact ih a b
  let eKey : (Fin 2 → Fin 64) ≃ Fin 64 × Fin 64 :=
    { toFun := fun m => (m 0, m 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun m => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hstep1 :
      #{m : Fin 2 → Fin 64 |
          folkloreXorHash 6 3 (by omega) 1 m ![⟨0, by omega⟩, ⟨0, by omega⟩] =
          folkloreXorHash 6 3 (by omega) 1 m ![⟨2, by omega⟩, ⟨6, by omega⟩]} =
      ∑ a : Fin 64, #{b : Fin 64 | P a.val b.val} := by
    have heq :
        #{m : Fin 2 → Fin 64 |
            folkloreXorHash 6 3 (by omega) 1 m ![⟨0, by omega⟩, ⟨0, by omega⟩] =
            folkloreXorHash 6 3 (by omega) 1 m ![⟨2, by omega⟩, ⟨6, by omega⟩]} =
        #{p : Fin 64 × Fin 64 | P p.1.val p.2.val} := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquiv eKey fun m => ?_)
      simp [folkloreXorHash, List.finRange, Fin.ext_iff, P, eKey]
    rw [heq, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  have hrow_period8 : ∀ (q r : Fin 8),
      #{b : Fin 64 | P (r.val + 8 * q.val) b.val} = #{b : Fin 64 | P r.val b.val} := by
    intro q r
    let eB : Fin 64 ≃ Fin 64 := addModTwoPowEquiv 6 (8 * q.val)
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine (Fintype.card_congr (Equiv.subtypeEquiv eB fun b => ?_)).symm
    have heB : (eB b).val = (b.val + 8 * q.val) % 64 := addModTwoPowEquiv_val 6 (8 * q.val) b
    rw [heB]
    have hmod_b : P (r.val + 8 * q.val) ((b.val + 8 * q.val) % 64) ↔
        P (r.val + 8 * q.val) (b.val + 8 * q.val) := by
      rw [← hP_mod, Nat.mod_mod, hP_mod]
    rw [hmod_b, hP_shift8]
  have hrow_half : ∀ r : Fin 8,
      #{b : Fin 64 | P r.val b.val} = 2 * #{b : Fin 32 | P r.val b.val} := by
    intro r
    let eHalf : Fin 64 ≃ Fin 2 × Fin 32 :=
      { toFun := fun b => (⟨b.val / 32, by omega⟩, ⟨b.val % 32, Nat.mod_lt _ (by norm_num)⟩)
        invFun := fun p => ⟨32 * p.1.val + p.2.val, by omega⟩
        left_inv := fun b => Fin.ext (by dsimp only; omega)
        right_inv := fun ⟨c, d⟩ => Prod.ext (Fin.ext (by dsimp only; omega))
          (Fin.ext (by dsimp only; omega)) }
    have hpred : ∀ b : Fin 64, P r.val b.val ↔ P r.val (eHalf b).2.val := by
      intro b
      rcases lt_or_ge b.val 32 with hlt | hge
      · simp [eHalf, Nat.mod_eq_of_lt hlt]
      · have hsub : b.val = (b.val % 32) + 32 := by omega
        change P r.val b.val ↔ P r.val (b.val % 32)
        conv_lhs => rw [hsub]
        exact folklore_shift32_iff r.val (b.val % 32)
    rw [← Fintype.card_subtype]
    have hcard := Fintype.card_congr
      (Equiv.subtypeEquiv eHalf (q := fun p : Fin 2 × Fin 32 => P r.val p.2.val) hpred)
    rw [hcard, Fintype.card_subtype]
    have hprod : (univ.filter fun p : Fin 2 × Fin 32 => P r.val p.2.val) =
        (univ : Finset (Fin 2)) ×ˢ (univ.filter fun b : Fin 32 => P r.val b.val) := by
      ext ⟨c, b⟩; simp
    change #(univ.filter fun p : Fin 2 × Fin 32 => P r.val p.2.val) = _
    rw [hprod, card_product, card_univ, Fintype.card_fin]
  let eA : Fin 8 × Fin 8 ≃ Fin 64 :=
    { toFun := fun p => ⟨p.2.val + 8 * p.1.val, by omega⟩
      invFun := fun a => (⟨a.val / 8, by omega⟩, ⟨a.val % 8, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun ⟨q, r⟩ => Prod.ext (Fin.ext (by dsimp only; omega))
        (Fin.ext (by dsimp only; omega))
      right_inv := fun a => Fin.ext (by dsimp only; omega) }
  rw [hstep1, ← Fintype.sum_equiv eA (fun p => #{b : Fin 64 | P (p.2.val + 8 * p.1.val) b.val})
    (fun a => #{b : Fin 64 | P a.val b.val}) (fun _ => rfl), Fintype.sum_prod_type]
  have hinner : ∀ q : Fin 8,
      ∑ r : Fin 8, #{b : Fin 64 | P (r.val + 8 * q.val) b.val} =
        2 * ∑ r : Fin 8, #{b : Fin 32 | P r.val b.val} := by
    intro q
    simp_rw [hrow_period8 q, hrow_half, ← Finset.mul_sum]
  simp_rw [hinner, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum8 : ∑ r : Fin 8, #{b : Fin 32 | P r.val b.val} = 36 := by
    have hc0 : #{b : Fin 32 | P 0 b.val} = 4 := by decide
    have hc1 : #{b : Fin 32 | P 1 b.val} = 5 := by decide
    have hc2 : #{b : Fin 32 | P 2 b.val} = 4 := by decide
    have hc3 : #{b : Fin 32 | P 3 b.val} = 3 := by decide
    have hc4 : #{b : Fin 32 | P 4 b.val} = 4 := by decide
    have hc5 : #{b : Fin 32 | P 5 b.val} = 5 := by decide
    have hc6 : #{b : Fin 32 | P 6 b.val} = 4 := by decide
    have hc7 : #{b : Fin 32 | P 7 b.val} = 7 := by decide
    rw [Fin.sum_univ_eight]
    change #{b : Fin 32 | P 0 b.val} + #{b : Fin 32 | P 1 b.val} +
      #{b : Fin 32 | P 2 b.val} + #{b : Fin 32 | P 3 b.val} +
      #{b : Fin 32 | P 4 b.val} + #{b : Fin 32 | P 5 b.val} +
      #{b : Fin 32 | P 6 b.val} + #{b : Fin 32 | P 7 b.val} = 36
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  rw [hsum8]

/-- **Section 3 (`main.tex:422-423`)**: `folkloreXorHash 6 3 _ 1` is NOT universal (its collision
probability on `![0, 0]` and `![2, 6]` is `576 / 4096 = 9 / 64 > 1 / 8`). -/
theorem not_isTwoUniversal_folkloreXorHash_K6_L3 :
    ¬ IsTwoUniversal (PMF.uniformOfFintype (Fin 2 → Fin 64))
        (folkloreXorHash 6 3 (by omega) 1) := by
  intro hh
  let s₁ : Fin 2 → Fin 8 := ![⟨0, by omega⟩, ⟨0, by omega⟩]
  let s₂ : Fin 2 → Fin 8 := ![⟨2, by omega⟩, ⟨6, by omega⟩]
  have hne : s₁ ≠ s₂ := by
    intro h
    have h0 : (0 : ℕ) = 2 := congrArg Fin.val (congrFun h 0)
    omega
  have hbound := hh.sum_ite_le hne
  have hcard_tot : Fintype.card (Fin 2 → Fin 64) = 4096 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  simp_rw [PMF.uniformOfFintype_apply, hcard_tot, ENNReal.toReal_inv,
    ENNReal.toReal_natCast] at hbound
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, folkloreXorHash_K6_L3_collision_card,
    Fintype.card_fin] at hbound
  norm_num at hbound

/-! ### Section 5.5: NH Non-Uniformity and LSB Collisions -/

/-- Section 5.5 NH hash family (`main.tex:1065`, Black et al.) with `L = 2 * w` output bits and
even string length `2 * k`. -/
def nhHash (w k : ℕ) (m : Fin (2 * k) → Fin (2 ^ w)) (s : Fin (2 * k) → Fin (2 ^ w)) :
    Fin (2 ^ (2 * w)) :=
  ⟨(∑ i : Fin k,
      (((m ⟨2 * i.val, by omega⟩).val + (s ⟨2 * i.val, by omega⟩).val) % 2 ^ w) *
      (((m ⟨2 * i.val + 1, by omega⟩).val + (s ⟨2 * i.val + 1, by omega⟩).val) % 2 ^ w)) %
    2 ^ (2 * w), Nat.mod_lt _ (by positivity)⟩

/-- **Section 5.5 (`main.tex:1068`)**: for `n = 2` (`k = 1`) and any string `s`, exactly
`2 ^ (w + 1) - 1` of the `2 ^ (2 * w)` keys hash `s` to `0` under `nhHash w 1`. -/
theorem nhHash_zero_card (w : ℕ) (s : Fin 2 → Fin (2 ^ w)) :
    #{m : Fin 2 → Fin (2 ^ w) | nhHash w 1 m s = ⟨0, by positivity⟩} = 2 ^ (w + 1) - 1 := by
  let e : (Fin 2 → Fin (2 ^ w)) ≃ Fin (2 ^ w) × Fin (2 ^ w) :=
    { toFun := fun m =>
        (addModTwoPowEquiv w (s 0).val (m 0), addModTwoPowEquiv w (s 1).val (m 1))
      invFun := fun p =>
        ![(addModTwoPowEquiv w (s 0).val).symm p.1, (addModTwoPowEquiv w (s 1).val).symm p.2]
      left_inv := fun m => funext fun i => by
        fin_cases i <;> simp [Equiv.symm_apply_apply]
      right_inv := fun ⟨a, b⟩ => Prod.ext (by simp [Equiv.apply_symm_apply])
        (by simp [Equiv.apply_symm_apply]) }
  have hpred : ∀ m : Fin 2 → Fin (2 ^ w),
      nhHash w 1 m s = ⟨0, by positivity⟩ ↔ (e m).1.val = 0 ∨ (e m).2.val = 0 := by
    intro m
    have hlt : (e m).1.val * (e m).2.val < 2 ^ (2 * w) := by
      have h2w : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← pow_add, two_mul]
      rw [h2w]
      exact Nat.mul_lt_mul_of_lt_of_lt (e m).1.isLt (e m).2.isLt
    have hval : (nhHash w 1 m s).val = (e m).1.val * (e m).2.val := by
      have he1 : (e m).1.val = ((m 0).val + (s 0).val) % 2 ^ w :=
        addModTwoPowEquiv_val w (s 0).val (m 0)
      have he2 : (e m).2.val = ((m 1).val + (s 1).val) % 2 ^ w :=
        addModTwoPowEquiv_val w (s 1).val (m 1)
      simp only [nhHash, Fin.sum_univ_one, Fin.val_zero, mul_zero, zero_add]
      change (((m 0).val + (s 0).val) % 2 ^ w * (((m 1).val + (s 1).val) % 2 ^ w)) % 2 ^ (2 * w) =
        (e m).1.val * (e m).2.val
      rw [← he1, ← he2]
      exact Nat.mod_eq_of_lt hlt
    rw [Fin.ext_iff, hval]
    exact Nat.mul_eq_zero
  rw [← Fintype.card_subtype]
  have hcard := Fintype.card_congr
    (Equiv.subtypeEquiv e (q := fun p : Fin (2 ^ w) × Fin (2 ^ w) => p.1.val = 0 ∨ p.2.val = 0)
      hpred)
  rw [hcard, Fintype.card_subtype]
  have hunion :
      (univ.filter fun p : Fin (2 ^ w) × Fin (2 ^ w) => p.1.val = 0 ∨ p.2.val = 0) =
      (univ.filter fun p : Fin (2 ^ w) × Fin (2 ^ w) => p.1.val = 0) ∪
      (univ.filter fun p : Fin (2 ^ w) × Fin (2 ^ w) => p.2.val = 0) := by
    ext p; simp
  have hinter :
      (univ.filter fun p : Fin (2 ^ w) × Fin (2 ^ w) => p.1.val = 0) ∩
      (univ.filter fun p : Fin (2 ^ w) × Fin (2 ^ w) => p.2.val = 0) =
      {(⟨0, by positivity⟩, ⟨0, by positivity⟩)} := by
    ext ⟨a, b⟩
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton, Prod.ext_iff, Fin.ext_iff]
  have hc1 : #{p : Fin (2 ^ w) × Fin (2 ^ w) | p.1.val = 0} = 2 ^ w := by
    have h : (univ.filter fun p : Fin (2 ^ w) × Fin (2 ^ w) => p.1.val = 0) =
        {⟨0, by positivity⟩} ×ˢ (univ : Finset (Fin (2 ^ w))) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true, Fin.ext_iff]
    change #(univ.filter fun p : Fin (2 ^ w) × Fin (2 ^ w) => p.1.val = 0) = 2 ^ w
    rw [h, card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]
  have hc2 : #{p : Fin (2 ^ w) × Fin (2 ^ w) | p.2.val = 0} = 2 ^ w := by
    have h : (univ.filter fun p : Fin (2 ^ w) × Fin (2 ^ w) => p.2.val = 0) =
        (univ : Finset (Fin (2 ^ w))) ×ˢ {⟨0, by positivity⟩} := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, Fin.ext_iff]
    change #(univ.filter fun p : Fin (2 ^ w) × Fin (2 ^ w) => p.2.val = 0) = 2 ^ w
    rw [h, card_product, card_singleton, mul_one, card_univ, Fintype.card_fin]
  have hinc := Finset.card_union_add_card_inter
    (univ.filter fun p : Fin (2 ^ w) × Fin (2 ^ w) => p.1.val = 0)
    (univ.filter fun p : Fin (2 ^ w) × Fin (2 ^ w) => p.2.val = 0)
  rw [← hunion, hinter, card_singleton, hc1, hc2] at hinc
  have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [pow_succ, mul_two]
  change #(univ.filter fun p : Fin (2 ^ w) × Fin (2 ^ w) => p.1.val = 0 ∨ p.2.val = 0) = _
  omega

/-- **Section 5.5 (`main.tex:1068`)**: for `w ≥ 1`, `nhHash w 1` fails to be uniform (output `0`
occurs with probability `(2 ^ (w + 1) - 1) / 2 ^ (2 * w) > 1 / 2 ^ (2 * w)`) and is therefore not
strongly universal. -/
theorem not_isPairwiseIndependentHash_nhHash {w : ℕ} (hw : 1 ≤ w) :
    ¬ IsPairwiseIndependentHash (nhHash w 1) := by
  intro hh
  let s₀ : Fin 2 → Fin (2 ^ w) := fun _ => ⟨0, by positivity⟩
  let y₀ : Fin (2 ^ (2 * w)) := ⟨0, by positivity⟩
  have hd := hh.dens_filter_apply_eq s₀ y₀
  have htot : Fintype.card (Fin 2 → Fin (2 ^ w)) = 2 ^ (2 * w) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [dens, nhHash_zero_card, htot, Fintype.card_fin] at hd
  have h2w : ((2 ^ (2 * w) : ℕ) : ℚ≥0) ≠ 0 := by positivity
  rw [div_eq_iff h2w, inv_mul_cancel₀ h2w] at hd
  have hnat : 2 ^ (w + 1) - 1 = 1 := by exact_mod_cast hd
  have h4 : 4 ≤ 2 ^ (w + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Characterization of probability-`1` collisions on the least two significant bits of
`nhHash 3 1` (`L = 6`): two length-`2` strings of `3`-bit characters always collide mod `4` if and
only if their coordinates are congruent mod `4`. -/
theorem nhHash_lsb_collision_iff_L6 (s t : Fin 2 → Fin 8) :
    (∀ m : Fin 2 → Fin 8, (nhHash 3 1 m s).val % 4 = (nhHash 3 1 m t).val % 4) ↔
      (s 0).val % 4 = (t 0).val % 4 ∧ (s 1).val % 4 = (t 1).val % 4 := by
  have hval : ∀ (m u : Fin 2 → Fin 8),
      (nhHash 3 1 m u).val % 4 = (((m 0).val + (u 0).val) * ((m 1).val + (u 1).val)) % 4 := by
    intro m u
    change (((((m 0).val + (u 0).val) % 8) * (((m 1).val + (u 1).val) % 8)) % 64) % 4 = _
    have h64 : ((m 0).val + (u 0).val) % 8 * (((m 1).val + (u 1).val) % 8) < 64 :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    rw [Nat.mod_eq_of_lt h64]
    have h4dvd : 4 ∣ 8 := by norm_num
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ h4dvd, Nat.mod_mod_of_dvd _ h4dvd, ← Nat.mul_mod]
  constructor
  · intro h
    let m₁ : Fin 2 → Fin 8 :=
      ![⟨(8 - (s 0).val) % 8, Nat.mod_lt _ (by norm_num)⟩,
        ⟨(9 - (s 1).val) % 8, Nat.mod_lt _ (by norm_num)⟩]
    let m₂ : Fin 2 → Fin 8 :=
      ![⟨(9 - (s 0).val) % 8, Nat.mod_lt _ (by norm_num)⟩,
        ⟨(8 - (s 1).val) % 8, Nat.mod_lt _ (by norm_num)⟩]
    let m₃ : Fin 2 → Fin 8 :=
      ![⟨(9 - (s 0).val) % 8, Nat.mod_lt _ (by norm_num)⟩,
        ⟨(9 - (s 1).val) % 8, Nat.mod_lt _ (by norm_num)⟩]
    have hm1 := h m₁; have hm2 := h m₂; have hm3 := h m₃
    rw [hval, hval] at hm1 hm2 hm3
    have hs0 := (s 0).isLt; have hs1 := (s 1).isLt
    have ht0 := (t 0).isLt; have ht1 := (t 1).isLt
    simp only [m₁, m₂, m₃, Matrix.cons_val_zero, Matrix.cons_val_one] at hm1 hm2 hm3
    have h01 : (t 0).val % 4 = (s 0).val % 4 ∧ (t 1).val % 4 = (s 1).val % 4 := by
      have ha : ((8 - (s 0).val) % 8 + (s 0).val) % 4 = 0 := by omega
      have hb : ((9 - (s 1).val) % 8 + (s 1).val) % 4 = 1 := by omega
      have ha' : ((9 - (s 0).val) % 8 + (s 0).val) % 4 = 1 := by omega
      have hb' : ((8 - (s 1).val) % 8 + (s 1).val) % 4 = 0 := by omega
      have h1 :
          (((8 - (s 0).val) % 8 + (t 0).val) * ((9 - (s 1).val) % 8 + (t 1).val)) % 4 = 0 := by
        rw [← hm1, Nat.mul_mod, ha, hb]
      have h2 :
          (((9 - (s 0).val) % 8 + (t 0).val) * ((8 - (s 1).val) % 8 + (t 1).val)) % 4 = 0 := by
        rw [← hm2, Nat.mul_mod, ha', hb']
      have h3 :
          (((9 - (s 0).val) % 8 + (t 0).val) * ((9 - (s 1).val) % 8 + (t 1).val)) % 4 = 1 := by
        rw [← hm3, Nat.mul_mod, ha', hb]
      set d₀ := ((8 - (s 0).val) % 8 + (t 0).val) % 4
      set d₁ := ((8 - (s 1).val) % 8 + (t 1).val) % 4
      have hd₀_lt : d₀ < 4 := Nat.mod_lt _ (by norm_num)
      have hd₁_lt : d₁ < 4 := Nat.mod_lt _ (by norm_num)
      have he1 : (d₀ * (d₁ + 1)) % 4 = 0 := by
        have hrew : ((9 - (s 1).val) % 8 + (t 1).val) % 4 = (d₁ + 1) % 4 := by omega
        rw [Nat.mul_mod, hrew, ← Nat.mul_mod] at h1
        simpa [d₀] using h1
      have he2 : ((d₀ + 1) * d₁) % 4 = 0 := by
        have hrew : ((9 - (s 0).val) % 8 + (t 0).val) % 4 = (d₀ + 1) % 4 := by omega
        rw [Nat.mul_mod, hrew, ← Nat.mul_mod] at h2
        simpa [d₁] using h2
      have he3 : ((d₀ + 1) * (d₁ + 1)) % 4 = 1 := by
        have hrew0 : ((9 - (s 0).val) % 8 + (t 0).val) % 4 = (d₀ + 1) % 4 := by omega
        have hrew1 : ((9 - (s 1).val) % 8 + (t 1).val) % 4 = (d₁ + 1) % 4 := by omega
        rw [Nat.mul_mod, hrew0, hrew1, ← Nat.mul_mod] at h3
        exact h3
      have hzero : d₀ = 0 ∧ d₁ = 0 := by
        have : ∀ x y : Fin 4,
            (x.val * (y.val + 1)) % 4 = 0 → ((x.val + 1) * y.val) % 4 = 0 →
            ((x.val + 1) * (y.val + 1)) % 4 = 1 → x.val = 0 ∧ y.val = 0 := by
          decide
        exact this ⟨d₀, hd₀_lt⟩ ⟨d₁, hd₁_lt⟩ he1 he2 he3
      omega
    exact ⟨h01.1.symm, h01.2.symm⟩
  · rintro ⟨h0, h1⟩ m
    rw [hval, hval, Nat.mul_mod, Nat.add_mod (m 0).val, h0, ← Nat.add_mod,
      Nat.add_mod (m 1).val, h1, ← Nat.add_mod, ← Nat.mul_mod]

/-- **Section 5.5 (`main.tex:1069-1070`)**: for `L = 6` (`w = 3`), there are exactly `96` unordered
pairs of distinct length-`2` strings over `Fin 8` (i.e. `192` ordered pairs) colliding with
probability `1` on the least two significant bits of `nhHash 3 1`. -/
theorem nhHash_lsb_collision_pairs_L6 :
    #{p : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) |
        p.1 ≠ p.2 ∧ ∀ m : Fin 2 → Fin 8,
          (nhHash 3 1 m p.1).val % 4 = (nhHash 3 1 m p.2).val % 4} = 192 := by
  have hcongr :
      #{p : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) |
          p.1 ≠ p.2 ∧ ∀ m : Fin 2 → Fin 8,
            (nhHash 3 1 m p.1).val % 4 = (nhHash 3 1 m p.2).val % 4} =
      #{p : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) |
          p.1 ≠ p.2 ∧ (p.1 0).val % 4 = (p.2 0).val % 4 ∧ (p.1 1).val % 4 = (p.2 1).val % 4} := by
    refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
    rw [nhHash_lsb_collision_iff_L6]
  rw [hcongr]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ s : Fin 2 → Fin 8,
      ∑ t : Fin 2 → Fin 8,
        (if s ≠ t ∧ (s 0).val % 4 = (t 0).val % 4 ∧ (s 1).val % 4 = (t 1).val % 4 then 1 else 0) =
      3 := by
    intro s
    rw [← Finset.card_filter]
    have h4 :
        #{t : Fin 2 → Fin 8 |
            (s 0).val % 4 = (t 0).val % 4 ∧ (s 1).val % 4 = (t 1).val % 4} = 4 := by
      let eT : Fin 2 × Fin 2 ≃
          {t : Fin 2 → Fin 8 // (s 0).val % 4 = (t 0).val % 4 ∧ (s 1).val % 4 = (t 1).val % 4} :=
        { toFun := fun q =>
            ⟨![⟨(s 0).val % 4 + 4 * q.1.val, by omega⟩,
               ⟨(s 1).val % 4 + 4 * q.2.val, by omega⟩],
             by simp [Nat.add_mul_mod_self_left]⟩
          invFun := fun t => (⟨(t.1 0).val / 4, by omega⟩, ⟨(t.1 1).val / 4, by omega⟩)
          left_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
          right_inv := fun ⟨t, ht0, ht1⟩ => Subtype.ext (funext fun i => by
            fin_cases i
            · exact Fin.ext (by
                change (s 0).val % 4 + 4 * ((t 0).val / 4) = (t 0).val
                omega)
            · exact Fin.ext (by
                change (s 1).val % 4 + 4 * ((t 1).val / 4) = (t 1).val
                omega)) }
      rw [← Fintype.card_subtype, ← Fintype.card_congr eT, Fintype.card_prod, Fintype.card_fin]
    have hsplit :
        (univ.filter fun t : Fin 2 → Fin 8 =>
            s ≠ t ∧ (s 0).val % 4 = (t 0).val % 4 ∧ (s 1).val % 4 = (t 1).val % 4) =
        (univ.filter fun t : Fin 2 → Fin 8 =>
            (s 0).val % 4 = (t 0).val % 4 ∧ (s 1).val % 4 = (t 1).val % 4).erase s := by
      ext t; simp [ne_comm, and_comm]
    have hs_mem : s ∈ univ.filter (fun t : Fin 2 → Fin 8 =>
        (s 0).val % 4 = (t 0).val % 4 ∧ (s 1).val % 4 = (t 1).val % 4) := by
      simp
    change #(univ.filter fun t : Fin 2 → Fin 8 => _) = 3
    rw [hsplit, Finset.card_erase_of_mem hs_mem, h4]
  simp_rw [hrow, Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  norm_num

/-- **Section 5.5 (`main.tex:1069-1070`)**: keeping only the least two significant bits of
`nhHash 3 1` fails to be `ε`-almost universal for every `ε < 1`. -/
theorem not_isUniversalHash_nhHash_lsb {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ IsUniversalHash (PMF.uniformOfFintype (Fin 2 → Fin 8))
        (fun m (s : Fin 2 → Fin 8) =>
          (⟨(nhHash 3 1 m s).val % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4)) ε := by
  intro hh
  let s₁ : Fin 2 → Fin 8 := ![⟨0, by omega⟩, ⟨0, by omega⟩]
  let s₂ : Fin 2 → Fin 8 := ![⟨4, by omega⟩, ⟨0, by omega⟩]
  have hne : s₁ ≠ s₂ := by
    intro h
    have h0 : (0 : ℕ) = 4 := congrArg Fin.val (congrFun h 0)
    omega
  have hcoll : ∀ m : Fin 2 → Fin 8,
      (⟨(nhHash 3 1 m s₁).val % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) =
      ⟨(nhHash 3 1 m s₂).val % 4, Nat.mod_lt _ (by norm_num)⟩ := by
    intro m
    exact Fin.ext ((nhHash_lsb_collision_iff_L6 s₁ s₂).2 (by simp [s₁, s₂]) m)
  exact hε.not_ge (hh.one_le_of_forall_eq hne hcoll)

end Papers.arxiv_1202_4961
