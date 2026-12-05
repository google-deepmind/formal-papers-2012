module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hélio B. Macêdo Filho, Simone Dantas,
   Raphael C. S. Machado, Celina M. H. de Figueiredo, "Biclique-colouring verification
   complexity and biclique-colouring power graphs", arXiv:1203.2543,
   https://arxiv.org/abs/1203.2543. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_1203_2543.CyclePowers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Structure and Diophantine Characterization of `2`-Colourings of `C_n^k`

This module formalizes Lemma 11 and the monochromatic-block / Diophantine decomposition
equivalence of Section 5 of Macêdo Filho, Dantas, Machado, and de Figueiredo (`arXiv:1203.2543`,
`main.tex`):

* **Lemma 11** (`l:iff`, `main.tex:764-827`):
  - Forward direction (`no_mono_P3_of_allBlocksSizeKOrKAddOne`): for all `1 ≤ k` and
    `2 * k + 2 ≤ n`, if every monochromatic block of a `2`-colouring of `C_n^k` has size `k` or
    `k + 1`, then `C_n^k` has no monochromatic induced `P_3`.
  - Formalization note & compiling counterexample (`lemma_iff_boundary_counterexample`,
    `lemma_iff_counterexample_C6_2`): at the boundary `n = 2 * k + 2` with `k ≥ 2`, the converse
    fails (every such `C_{2k+2}^k` admits a `2`-colouring with a block of size `1 ∉ {k, k + 1}`
    and no monochromatic `P_3`).
  - Sharp repaired converse (`exists_mono_P3_reach_of_not_allBlocksSizeKOrKAddOne`,
    `exists_mono_P3_or_C4_of_eq_three_mul_add_two`): holds for all `2 * k + 3 ≤ n` (and
    `k = 1, n = 4`), with the `n = 3 * k + 2` strengthening to a monochromatic `P_3` of reach
    `k + 1` or a monochromatic `C_4`.
* **Diophantine block decomposition** (`cyclePowerBlockColoring`,
  `allBlocksSizeKOrKAddOne_cyclePowerBlockColoring`, `exists_allBlocksSizeKOrKAddOne_iff`):
  existence of a `2`-colouring whose monochromatic blocks all have size `k` or `k + 1` is
  equivalent to `∃ a b, n = a * k + b * (k + 1) ∧ Even (a + b) ∧ 2 ≤ a + b`.
-/

public section

namespace Papers.arxiv_1203_2543

open SimpleGraph Fin.NatCast

section BlockAndReachDefs

/-- A **monochromatic block** of a `2`-colouring `π : Fin n → Fin 2` starting at `i` of size `L`
(`main.tex:367-369`): either `π` is constant (`L = n`), or `1 ≤ L < n` and the cyclic arc
`i, i + 1, ..., i + (L - 1)` is maximal monochromatic. -/
def IsMonoBlock {n : ℕ} [NeZero n] (π : Fin n → Fin 2) (i : Fin n) (L : ℕ) : Prop :=
  (L = n ∧ ∀ j : Fin n, π j = π i) ∨
  (1 ≤ L ∧ L < n ∧ π (i - 1) ≠ π i ∧
    (∀ m : ℕ, m < L → π (i + (m : Fin n)) = π i) ∧
    π (i + (L : Fin n)) ≠ π i)

/-- Every monochromatic block of `π : Fin n → Fin 2` has size `k` or `k + 1`. -/
def AllBlocksSizeKOrKAddOne {n : ℕ} [NeZero n] (k : ℕ) (π : Fin n → Fin 2) : Prop :=
  ∀ (i : Fin n) (L : ℕ), IsMonoBlock π i L → L = k ∨ L = k + 1

/-- An induced `P_3` `{a, b, c}` in `C_n^k` with missing edge `{a, c}` and total reach
`cycleReach a b + cycleReach b c = r` (`main.tex:365-367`). -/
def IsInducedP3WithReach {n : ℕ} (k r : ℕ) (S : Set (Fin n)) : Prop :=
  ∃ a b c : Fin n,
    (cyclePower n k).Adj a b ∧ (cyclePower n k).Adj b c ∧
    a ≠ c ∧ ¬(cyclePower n k).Adj a c ∧
    cycleReach a b + cycleReach b c = r ∧ S = {a, b, c}

/-- Characterization of `IsMonoBlock`. -/
theorem isMonoBlock_iff {n : ℕ} [NeZero n] {π : Fin n → Fin 2} {i : Fin n} {L : ℕ} :
    IsMonoBlock π i L ↔
      (L = n ∧ ∀ j : Fin n, π j = π i) ∨
      (1 ≤ L ∧ L < n ∧ π (i - 1) ≠ π i ∧
        (∀ m : ℕ, m < L → π (i + (m : Fin n)) = π i) ∧
        π (i + (L : Fin n)) ≠ π i) :=
  Iff.rfl

/-- Characterization of `AllBlocksSizeKOrKAddOne`. -/
theorem allBlocksSizeKOrKAddOne_iff {n : ℕ} [NeZero n] {k : ℕ} {π : Fin n → Fin 2} :
    AllBlocksSizeKOrKAddOne k π ↔
      ∀ (i : Fin n) (L : ℕ), IsMonoBlock π i L → L = k ∨ L = k + 1 :=
  Iff.rfl

/-- Characterization of `IsInducedP3WithReach`. -/
theorem isInducedP3WithReach_iff {n k r : ℕ} {S : Set (Fin n)} :
    IsInducedP3WithReach k r S ↔
      ∃ a b c : Fin n,
        (cyclePower n k).Adj a b ∧ (cyclePower n k).Adj b c ∧
        a ≠ c ∧ ¬(cyclePower n k).Adj a c ∧
        cycleReach a b + cycleReach b c = r ∧ S = {a, b, c} :=
  Iff.rfl

/-- Every `IsInducedP3WithReach` is an `IsInducedP3`. -/
theorem IsInducedP3WithReach.isInducedP3 {n k r : ℕ} {S : Set (Fin n)}
    (h : IsInducedP3WithReach k r S) : IsInducedP3 (cyclePower n k) S := by
  obtain ⟨a, b, c, h1, h2, h3, h4, -, h5⟩ := isInducedP3WithReach_iff.mp h
  exact isInducedP3_iff.mpr ⟨a, b, c, h1, h2, h3, h4, h5⟩

end BlockAndReachDefs

section CyclicShiftHelpers

private lemma fin2_eq_of_ne_of_ne {a b c : Fin 2} (hab : a ≠ c) (hbc : b ≠ c) : a = b := by
  ext; omega

private lemma cycleReach_add_cast_self {n : ℕ} [NeZero n] (x : Fin n) (m : ℕ) (hm : m < n) :
    cycleReach x (x + (m : Fin n)) = min m (n - m) := by
  have hsub1 : (x + (m : Fin n)) - x = (m : Fin n) := add_sub_cancel_left x _
  have hsub2 : x - (x + (m : Fin n)) = -(m : Fin n) := by
    rw [sub_add_eq_sub_sub, sub_self, zero_sub]
  rw [cycleReach_eq_min, hsub1, hsub2, min_comm]
  have hm_val : ((m : Fin n) : ℕ) = m := by
    simp [Fin.val_natCast, Nat.mod_eq_of_lt hm]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm_ne : (m : Fin n) ≠ 0 := by
      intro h; have := congrArg Fin.val h; rw [hm_val, Fin.val_zero] at this; exact hm0 this
    have hneg_val : (-(m : Fin n) : Fin n).val = n - m := by
      rw [Fin.val_neg]; simp only [hm_ne, ↓reduceIte, hm_val]
    rw [hm_val, hneg_val]

private lemma cycleReach_shift {n : ℕ} [NeZero n] (i : Fin n) (a b : ℕ)
    (hab : a ≤ b) (hd : b - a < n) :
    cycleReach (i + (a : Fin n)) (i + (b : Fin n)) = min (b - a) (n - (b - a)) := by
  have h : i + (b : Fin n) = (i + (a : Fin n)) + ((b - a : ℕ) : Fin n) := by
    rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hab]
  rw [h, cycleReach_add_cast_self _ _ hd]

private lemma shift_ne_shift {n : ℕ} [NeZero n] (i : Fin n) (a b : ℕ)
    (hab : a < b) (hd : b - a < n) :
    i + (a : Fin n) ≠ i + (b : Fin n) := by
  intro heq
  have h1 : cycleReach (i + (a : Fin n)) (i + (b : Fin n)) = 0 := by
    rw [heq, cycleReach_self]
  rw [cycleReach_shift i a b hab.le hd] at h1
  omega

private lemma adj_shift_iff {n k : ℕ} [NeZero n] (i : Fin n) (a b : ℕ)
    (hab : a < b) (hd : b - a < n) :
    (cyclePower n k).Adj (i + (a : Fin n)) (i + (b : Fin n)) ↔ min (b - a) (n - (b - a)) ≤ k := by
  rw [cyclePower_adj_iff, cycleReach_shift i a b hab.le hd]
  exact and_iff_right (shift_ne_shift i a b hab hd)

private lemma add_sub_one_eq {n : ℕ} [NeZero n] (i : Fin n) (m : ℕ) (hm : 1 ≤ m) :
    (i - 1) + (m : Fin n) = i + ((m - 1 : ℕ) : Fin n) := by
  have h1 : (m : Fin n) = (1 : Fin n) + ((m - 1 : ℕ) : Fin n) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hm]
  rw [h1, ← add_assoc, sub_add_cancel]

private lemma shift_eq_of_eq_add_n {n : ℕ} [NeZero n] (i : Fin n) (a : ℕ) :
    i + ((a + n : ℕ) : Fin n) = i + (a : Fin n) := by
  rw [Nat.cast_add, Fin.natCast_self, add_zero]

private lemma cast_sub_one_add_one {n m : ℕ} [NeZero n] (hm : 1 ≤ m) :
    ((m - 1 : ℕ) : Fin n) + 1 = (m : Fin n) := by
  have h : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun t : ℕ ↦ (t : Fin n)) h

private lemma exists_monoBlock_of_start {n : ℕ} [NeZero n] (π : Fin n → Fin 2) (i : Fin n)
    (hstart : π (i - 1) ≠ π i) :
    ∃ L : ℕ, 1 ≤ L ∧ L < n ∧ IsMonoBlock π i L := by
  have hnm1 : i + ((n - 1 : ℕ) : Fin n) = i - 1 := by
    have h : ((n - 1 : ℕ) : Fin n) = -(1 : Fin n) := by
      apply eq_neg_of_add_eq_zero_left
      rw [cast_sub_one_add_one (NeZero.pos n), Fin.natCast_self]
    rw [h, sub_eq_add_neg]
  have hpos_nm1 : 0 < n - 1 := by
    by_contra hle
    have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1
    exact hstart (congrArg π (Subsingleton.elim (i - 1) i))
  have hex : ∃ m : ℕ, 0 < m ∧ π (i + (m : Fin n)) ≠ π i :=
    ⟨n - 1, hpos_nm1, by rwa [hnm1]⟩
  classical
  let L := Nat.find hex
  have hL : 0 < L ∧ π (i + (L : Fin n)) ≠ π i := Nat.find_spec hex
  have hL_le : L ≤ n - 1 := Nat.find_min' hex ⟨hpos_nm1, by rwa [hnm1]⟩
  have hL_lt : L < n := by have := NeZero.pos n; omega
  refine ⟨L, hL.1, hL_lt, Or.inr ⟨hL.1, hL_lt, hstart, fun m hm ↦ ?_, hL.2⟩⟩
  by_cases hm0 : m = 0
  · subst hm0; simp
  · by_contra hne
    exact Nat.find_min hex hm ⟨by omega, hne⟩

/-- Helper: in `C_n^k` with `2 * k + 2 ≤ n`, any induced `P_3` of reach `r` with
`r + 2 * k + 1 ≤ n` is a `P_3` biclique (`main.tex:880-886`). -/
theorem isBiclique_cyclePower_of_isInducedP3WithReach {n k r : ℕ}
    (hn : 2 * k + 2 ≤ n) (hr : r + 2 * k + 1 ≤ n) {S : Set (Fin n)}
    (hS : IsInducedP3WithReach k r S) :
    IsBiclique (cyclePower n k) S := by
  obtain ⟨a, b, c, hab, hbc, hac, hnac, hreach, rfl⟩ := isInducedP3WithReach_iff.mp hS
  obtain ⟨φ, hφreach, hφa, hsb1, hsb2, hrc1, hrc2⟩ :=
    exists_iso_P3_normal_form hn hab hbc hac hnac
  have hreach_ab : cycleReach a b = (φ b).val := by
    rw [← hφreach a b, hφa, cycleReach_eq_min_nat]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    omega
  have hreach_bc : cycleReach b c = (φ c).val - (φ b).val := by
    rw [← hφreach b c, cycleReach_eq_min_nat]
    have hlt : (φ b).val ≤ (φ c).val := by omega
    simp only [hlt, ↓reduceIte]
    omega
  have hrc_eq : (φ c).val = r := by omega
  have hset : ({a, b, c} : Set (Fin n)) = {b} ∪ {a, c} := by ext x; simp [or_comm]
  have hdisj : Disjoint ({b} : Set (Fin n)) {a, c} := by
    rw [Set.disjoint_singleton_left]
    rintro (h1 | h2)
    · exact hab.ne h1.symm
    · exact hbc.ne h2
  rw [hset, isBiclique_iff_no_extension ⟨b, rfl⟩ ⟨a, Or.inl rfl⟩ hdisj
    (by rintro _ rfl _ rfl; exact (cyclePower n k).loopless.irrefl _)
    (by rintro _ (rfl | rfl) _ (rfl | rfl)
        · exact (cyclePower n k).loopless.irrefl _
        · exact hnac
        · exact fun h ↦ hnac h.symm
        · exact (cyclePower n k).loopless.irrefl _)
    (by rintro _ rfl _ (rfl | rfl); exacts [hab.symm, hbc])]
  intro w hw
  have hwa : w ≠ a := fun h ↦ hw (Or.inr (Or.inl h))
  have hwb : w ≠ b := fun h ↦ hw (Or.inl h)
  have hwc : w ≠ c := fun h ↦ hw (Or.inr (Or.inr h))
  constructor
  · rintro ⟨hw_nb, hw_ac⟩
    have hw_a : (cyclePower n k).Adj (φ w) (φ a) := φ.map_rel_iff.mpr (hw_ac a (Or.inl rfl))
    have hw_c : (cyclePower n k).Adj (φ w) (φ c) := φ.map_rel_iff.mpr (hw_ac c (Or.inr rfl))
    have hw_nb' : ¬(cyclePower n k).Adj (φ w) (φ b) := fun h ↦
      hw_nb b rfl (φ.map_rel_iff.mp h)
    have hw0 : 0 < (φ w).val := by
      have hne : φ w ≠ φ a := φ.injective.ne hwa
      rw [hφa] at hne
      have : (φ w).val ≠ 0 := fun h ↦ hne (Fin.ext h)
      omega
    have hside := (cyclePower_adj_of_lt hw0).mp (hφa ▸ hw_a.symm)
    simp only [Nat.sub_zero] at hside
    rcases hside with hwL | hwR
    · apply hw_nb'
      rw [cyclePower_adj_iff, cycleReach_eq_min_nat]
      refine ⟨φ.injective.ne hwb, ?_⟩
      split_ifs <;> rw [min_le_iff] <;> left <;> omega
    · have hlt : (φ c).val < (φ w).val := by omega
      have hwc' := (cyclePower_adj_of_lt hlt).mp hw_c.symm
      omega
  · rintro ⟨hw_nac, hw_b⟩
    have hcl := (isClawFree_iff.mp (cyclePower_clawFree n k)) b a c w
      hab.symm hbc (hw_b b rfl).symm hac hwc.symm hwa.symm
    rcases hcl with h1 | h2 | h3
    · exact hnac h1
    · exact hw_nac c (Or.inr rfl) h2.symm
    · exact hw_nac a (Or.inl rfl) h3.symm

/-- When `3 * k + 2 ≤ n`, every induced `P_3` of reach `k + 1` in `C_n^k` is a biclique. -/
theorem isBiclique_cyclePower_of_reach_k_add_one {n k : ℕ} (hn : 3 * k + 2 ≤ n)
    {S : Set (Fin n)} (hS : IsInducedP3WithReach k (k + 1) S) :
    IsBiclique (cyclePower n k) S :=
  isBiclique_cyclePower_of_isInducedP3WithReach (by omega) (by omega) hS

/-- When `3 * k + 3 ≤ n`, every induced `P_3` of reach `k + 2` in `C_n^k` is a biclique. -/
theorem isBiclique_cyclePower_of_reach_k_add_two {n k : ℕ} (hn : 3 * k + 3 ≤ n)
    {S : Set (Fin n)} (hS : IsInducedP3WithReach k (k + 2) S) :
    IsBiclique (cyclePower n k) S :=
  isBiclique_cyclePower_of_isInducedP3WithReach (by omega) (by omega) hS

end CyclicShiftHelpers

section Lemma11

/-- **Lemma 11 (Forward direction, `l:iff`, `main.tex:764-786`)**: For `1 ≤ k` and `2 * k + 2 ≤ n`,
if every monochromatic block of a `2`-colouring `π` of `C_n^k` has size `k` or `k + 1`, then
`C_n^k` has no monochromatic induced `P_3`. -/
theorem no_mono_P3_of_allBlocksSizeKOrKAddOne {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hn : 2 * k + 2 ≤ n) {π : Fin n → Fin 2} (hblocks : AllBlocksSizeKOrKAddOne k π) :
    ∀ S : Set (Fin n), IsInducedP3 (cyclePower n k) S → ∃ u ∈ S, ∃ v ∈ S, π u ≠ π v := by
  intro S hS
  by_contra hmono
  push Not at hmono
  obtain ⟨a, b, c, hab, hbc, hac, hnac, rfl⟩ := isInducedP3_iff.mp hS
  have hpi_ab : π a = π b := hmono a (by simp) b (by simp)
  have hpi_bc : π b = π c := hmono b (by simp) c (by simp)
  have hpi_ac : π a = π c := hpi_ab.trans hpi_bc
  have harc : ∀ (x : Fin n) (d : ℕ), 1 ≤ d → d ≤ k → π (x + (d : Fin n)) = π x →
      ∀ m : ℕ, m ≤ d → π (x + (m : Fin n)) = π x := by
    intro x d hd1 hdk hxd m hm
    by_contra hne
    have hex : ∃ t : ℕ, 1 ≤ t ∧ t < d ∧ π (x + (t : Fin n)) ≠ π x := by
      refine ⟨m, ?_, ?_, hne⟩
      · by_contra hm0
        have : m = 0 := by omega
        subst this; exact hne (by simp)
      · by_contra hmd
        have : m = d := by omega
        subst this; exact hne hxd
    classical
    let t0 := Nat.find hex
    have ht0 : 1 ≤ t0 ∧ t0 < d ∧ π (x + (t0 : Fin n)) ≠ π x := Nat.find_spec hex
    have hprev : π (x + (t0 : Fin n) - 1) = π x := by
      have heq : x + (t0 : Fin n) - 1 = x + ((t0 - 1 : ℕ) : Fin n) := by
        rw [add_sub_assoc]
        congr 1
        symm; exact eq_sub_of_add_eq (cast_sub_one_add_one ht0.1)
      rw [heq]
      by_cases ht1 : t0 - 1 = 0
      · rw [ht1]; simp
      · by_contra hne'
        exact Nat.find_min hex (by omega : t0 - 1 < t0) ⟨by omega, by omega, hne'⟩
    have hstart : π ((x + (t0 : Fin n)) - 1) ≠ π (x + (t0 : Fin n)) := by
      rw [hprev]; exact ht0.2.2.symm
    obtain ⟨L, hL1, hLn, hLblock⟩ := exists_monoBlock_of_start π (x + (t0 : Fin n)) hstart
    have hLsize : L = k ∨ L = k + 1 := allBlocksSizeKOrKAddOne_iff.mp hblocks _ _ hLblock
    have hLle : L ≤ d - t0 := by
      rcases hLblock with ⟨rfl, _⟩ | ⟨_, _, _, hall, _⟩
      · omega
      · by_contra hgt
        have hlt : d - t0 < L := by omega
        have hcol := hall (d - t0) hlt
        have hsum : (x + (t0 : Fin n)) + ((d - t0 : ℕ) : Fin n) = x + (d : Fin n) := by
          rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' ht0.2.1.le]
        rw [hsum, hxd] at hcol
        exact ht0.2.2 hcol.symm
    omega
  have hno_long_arc : ∀ (x : Fin n) (M : ℕ), k + 2 ≤ M → M ≤ n →
      (∀ m : ℕ, m < M → π (x + (m : Fin n)) = π x) → False := by
    intro x M hM1 hMn hMall
    by_cases hconst : ∀ j : Fin n, π j = π x
    · have hblk : IsMonoBlock π x n := Or.inl ⟨rfl, hconst⟩
      have hsz := allBlocksSizeKOrKAddOne_iff.mp hblocks x n hblk
      omega
    · push Not at hconst
      obtain ⟨j, hj⟩ := hconst
      have hex_back : ∃ t : ℕ, t < n ∧ π (x - (t : Fin n)) ≠ π x := by
        refine ⟨(x - j).val, (x - j).isLt, ?_⟩
        have : x - ((x - j).val : Fin n) = j := by
          simp [Fin.cast_val_eq_self]
        rwa [this]
      classical
      let t := Nat.find hex_back
      have ht : t < n ∧ π (x - (t : Fin n)) ≠ π x := Nat.find_spec hex_back
      have ht_pos : 1 ≤ t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        have := ht.2
        rw [ht0] at this
        simp at this
      let i0 : Fin n := x - ((t - 1 : ℕ) : Fin n)
      have hi0_col : π i0 = π x := by
        by_contra hne
        exact Nat.find_min hex_back (by omega : t - 1 < t) ⟨by omega, hne⟩
      have hi0_start : π (i0 - 1) ≠ π i0 := by
        have h1 : i0 - 1 = x - (t : Fin n) := by
          dsimp only [i0]
          rw [sub_sub, cast_sub_one_add_one ht_pos]
        rw [h1, hi0_col]
        exact ht.2
      obtain ⟨L, hL1, hLn, hLblock⟩ := exists_monoBlock_of_start π i0 hi0_start
      have hLsize : L = k ∨ L = k + 1 := allBlocksSizeKOrKAddOne_iff.mp hblocks i0 L hLblock
      rcases hLblock with ⟨rfl, _⟩ | ⟨_, _, _, _, hLend⟩
      · omega
      · have hnot : ¬(L < t - 1 + M) := by
          intro hlt
          by_cases h1 : L < t - 1
          · have heq : i0 + (L : Fin n) = x - ((t - 1 - L : ℕ) : Fin n) := by
              dsimp only [i0]
              have hsub : ((t - 1 : ℕ) : Fin n) = ((t - 1 - L : ℕ) : Fin n) + (L : Fin n) := by
                rw [← Nat.cast_add, Nat.sub_add_cancel h1.le]
              rw [hsub, sub_add_eq_sub_sub, sub_add_cancel]
            have hcol : π (i0 + (L : Fin n)) = π x := by
              rw [heq]
              by_contra hne
              exact Nat.find_min hex_back (by omega : t - 1 - L < t) ⟨by omega, hne⟩
            exact hLend (hcol.trans hi0_col.symm)
          · have h2 : L - (t - 1) < M := by omega
            have heq : i0 + (L : Fin n) = x + ((L - (t - 1) : ℕ) : Fin n) := by
              dsimp only [i0]
              have hadd : (L : Fin n) = ((t - 1 : ℕ) : Fin n) + ((L - (t - 1) : ℕ) : Fin n) := by
                rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
              rw [hadd, ← add_assoc, sub_add_cancel]
            have hcol : π (i0 + (L : Fin n)) = π x := by
              rw [heq]; exact hMall (L - (t - 1)) h2
            exact hLend (hcol.trans hi0_col.symm)
        omega
  obtain ⟨φ, hφreach, hφa, hsb1, hsb2, hrc1, hrc2⟩ :=
    exists_iso_P3_normal_form hn hab hbc hac hnac
  have hreach_ab : cycleReach a b = (φ b).val := by
    rw [← hφreach a b, hφa, cycleReach_eq_min_nat]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; omega
  have hreach_bc : cycleReach b c = (φ c).val - (φ b).val := by
    rw [← hφreach b c, cycleReach_eq_min_nat]
    have hlt : (φ b).val ≤ (φ c).val := by omega
    simp only [hlt, ↓reduceIte]; omega
  obtain ⟨db, hdb⟩ : ∃ db : ℕ, db = (φ b).val := ⟨_, rfl⟩
  obtain ⟨dc, hdc⟩ : ∃ dc : ℕ, dc = (φ c).val := ⟨_, rfl⟩
  rw [← hdb] at hsb1 hsb2 hrc2 hreach_ab hreach_bc
  rw [← hdc] at hrc1 hrc2 hreach_bc
  have hstep_ab : b = a + (db : Fin n) ∨ a = b + (db : Fin n) := by
    have hmin : min (b - a).val (a - b).val = db := by
      rw [← cycleReach_eq_min, cycleReach_comm, hreach_ab]
    rcases min_eq_iff.mp hmin with ⟨h1, _⟩ | ⟨h1, _⟩
    · left
      have hba : b - a = (db : Fin n) := by
        apply Fin.ext; rw [h1, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [← hba, add_sub_cancel]
    · right
      have hab' : a - b = (db : Fin n) := by
        apply Fin.ext; rw [h1, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [← hab', add_sub_cancel]
  have hstep_bc : c = b + ((dc - db : ℕ) : Fin n) ∨ b = c + ((dc - db : ℕ) : Fin n) := by
    have hmin : min (c - b).val (b - c).val = dc - db := by
      rw [← cycleReach_eq_min, cycleReach_comm, hreach_bc]
    rcases min_eq_iff.mp hmin with ⟨h1, _⟩ | ⟨h1, _⟩
    · left
      have hcb : c - b = ((dc - db : ℕ) : Fin n) := by
        apply Fin.ext; rw [h1, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [← hcb, add_sub_cancel]
    · right
      have hbc' : b - c = ((dc - db : ℕ) : Fin n) := by
        apply Fin.ext; rw [h1, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [← hbc', add_sub_cancel]
  rcases hstep_ab with hab_eq | hab_eq <;> rcases hstep_bc with hbc_eq | hbc_eq
  · have harc1 := harc a db hsb1 hsb2 (by rw [← hab_eq]; exact hpi_ab.symm)
    have harc2 := harc (a + (db : Fin n)) (dc - db) (by omega) (by omega)
      (by rw [← hab_eq, ← hbc_eq]; exact hpi_bc.symm)
    refine hno_long_arc a (dc + 1) (by omega) (by omega) fun m hm ↦ ?_
    by_cases hmb : m ≤ db
    · exact harc1 m hmb
    · have h1 : a + (m : Fin n) = (a + (db : Fin n)) + ((m - db : ℕ) : Fin n) := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
      rw [h1, harc2 (m - db) (by omega), ← hab_eq, ← hpi_ab]
  · exfalso
    apply hnac
    have hdiff : cycleReach a c ≤ k := by
      have h1 : a + (db : Fin n) = c + ((dc - db : ℕ) : Fin n) := hab_eq.symm.trans hbc_eq
      by_cases hle : db ≤ dc - db
      · have hca : a = c + (((dc - db) - db : ℕ) : Fin n) := by
          have := congrArg (fun z ↦ z - (db : Fin n)) h1
          simp only [add_sub_cancel_right] at this
          rw [this, add_sub_assoc]; congr 1; symm
          exact eq_sub_of_add_eq (by rw [← Nat.cast_add, Nat.sub_add_cancel hle])
        rw [hca, cycleReach_comm, cycleReach_add_cast_self c _ (by omega)]
        omega
      · have hac' : c = a + ((db - (dc - db) : ℕ) : Fin n) := by
          have := congrArg (fun z ↦ z - ((dc - db : ℕ) : Fin n)) h1
          simp only [add_sub_cancel_right] at this
          rw [← this, add_sub_assoc]; congr 1; symm
          exact eq_sub_of_add_eq (by rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)])
        rw [hac', cycleReach_add_cast_self a _ (by omega)]
        omega
    exact cyclePower_adj_iff.mpr ⟨hac, hdiff⟩
  · exfalso
    apply hnac
    have hdiff : cycleReach a c ≤ k := by
      rw [hab_eq, hbc_eq]
      by_cases hle : db ≤ dc - db
      · rw [cycleReach_shift b _ _ hle (by omega)]; omega
      · rw [cycleReach_comm, cycleReach_shift b _ _ (by omega) (by omega)]; omega
    exact cyclePower_adj_iff.mpr ⟨hac, hdiff⟩
  · have harc1 := harc c (dc - db) (by omega) (by omega) (by rw [← hbc_eq]; exact hpi_bc)
    have harc2 := harc (c + ((dc - db : ℕ) : Fin n)) db hsb1 hsb2
      (by rw [← hbc_eq, ← hab_eq]; exact hpi_ab)
    refine hno_long_arc c (dc + 1) (by omega) (by omega) fun m hm ↦ ?_
    by_cases hmc : m ≤ dc - db
    · exact harc1 m hmc
    · have h1 : c + (m : Fin n) =
          (c + ((dc - db : ℕ) : Fin n)) + ((m - (dc - db) : ℕ) : Fin n) := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
      rw [h1, harc2 (m - (dc - db)) (by omega), ← hbc_eq, ← hpi_bc]

/-- **Formalization note / Disproof of the literal converse of Lemma 11 at `n = 2 * k + 2`
(`l:iff`, `main.tex:764-773`)**: For every `k ≥ 2`, `C_{2k+2}^k` admits a `2`-colouring having a
monochromatic block of size `1 ∉ {k, k + 1}` and yet containing **no** monochromatic induced `P_3`
(so the converse direction of Lemma 11 requires `n ≥ 2 * k + 3` for `k ≥ 2`). -/
theorem lemma_iff_boundary_counterexample (k : ℕ) (hk : 2 ≤ k) :
    ∃ π : Fin (2 * k + 2) → Fin 2,
      ¬AllBlocksSizeKOrKAddOne k π ∧
      (∀ S : Set (Fin (2 * k + 2)),
        IsInducedP3 (cyclePower (2 * k + 2) k) S → ∃ u ∈ S, ∃ v ∈ S, π u ≠ π v) := by
  let π : Fin (2 * k + 2) → Fin 2 := fun v ↦
    if v.val = 0 ∨ (2 ≤ v.val ∧ v.val ≤ k) ∨ v.val = k + 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  refine ⟨π, ?_, ?_⟩
  · intro hall
    have hblk : IsMonoBlock π 0 1 := by
      right
      refine ⟨le_rfl, by omega, ?_, ?_, ?_⟩
      · have hneg : ((0 : Fin (2 * k + 2)) - 1).val = 2 * k + 1 := by
          rw [zero_sub, Fin.val_neg]
          have h1ne : (1 : Fin (2 * k + 2)) ≠ 0 := by
            intro h; have := congrArg Fin.val h; simp at this
          simp only [h1ne, ↓reduceIte]; simp
        intro hcol
        have hcv := congrArg Fin.val hcol
        dsimp only [π] at hcv
        rw [hneg, Fin.val_zero] at hcv
        have hL : ¬(2 * k + 1 = 0 ∨ (2 ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ k) ∨ 2 * k + 1 = k + 2) := by
          omega
        simp only [hL, true_or, ↓reduceIte] at hcv
        omega
      · intro m hm
        have hm0 : m = 0 := by omega
        subst hm0; simp
      · intro hcol
        have hcv := congrArg Fin.val hcol
        dsimp only [π] at hcv
        have h01 : ((0 : Fin (2 * k + 2)) + ((1 : ℕ) : Fin (2 * k + 2))).val = 1 := by
          simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 2)]
        rw [h01, Fin.val_zero] at hcv
        have hL : ¬(1 = 0 ∨ (2 ≤ 1 ∧ 1 ≤ k) ∨ 1 = k + 2) := by omega
        simp only [hL, true_or, ↓reduceIte] at hcv
        omega
    have hsz := allBlocksSizeKOrKAddOne_iff.mp hall 0 1 hblk
    omega
  · intro S hS
    by_contra hmono
    push Not at hmono
    obtain ⟨a, b, c, -, -, hac, hnac, rfl⟩ := isInducedP3_iff.mp hS
    have hpi : π a = π c := hmono a (by simp) c (by simp)
    have hanti : (a.val + (k + 1) = c.val) ∨ (c.val + (k + 1) = a.val) := by
      have hgt : k < cycleReach a c := by
        by_contra hle
        exact hnac (cyclePower_adj_iff.mpr ⟨hac, by omega⟩)
      rw [cycleReach_eq_min_nat] at hgt
      split_ifs at hgt <;> rw [lt_min_iff] at hgt <;> omega
    have hcv := congrArg Fin.val hpi
    dsimp only [π] at hcv
    split_ifs at hcv <;> dsimp only at hcv <;> omega

/-- Concrete small witness for the Lemma 11 boundary counterexample on `C_6^2` (`k = 2, n = 6`)
with the alternating `2`-colouring `v ↦ v % 2`. -/
theorem lemma_iff_counterexample_C6_2 :
    ∃ π : Fin 6 → Fin 2,
      ¬AllBlocksSizeKOrKAddOne 2 π ∧
      (∀ S : Set (Fin 6), IsInducedP3 (cyclePower 6 2) S → ∃ u ∈ S, ∃ v ∈ S, π u ≠ π v) :=
  lemma_iff_boundary_counterexample 2 le_rfl

/-- **Lemma 11 (Sharp repaired converse, `l:iff`, `main.tex:764-806`)**: For `1 ≤ k` and
`2 * k + 3 ≤ n ∨ (k = 1 ∧ n = 4)`, if not every monochromatic block of `π : Fin n → Fin 2` has
size `k` or `k + 1`, then `C_n^k` has a monochromatic induced `P_3` with reach `k + 1` or
`k + 2`. -/
theorem exists_mono_P3_reach_of_not_allBlocksSizeKOrKAddOne {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hn : 2 * k + 3 ≤ n ∨ (k = 1 ∧ n = 4)) {π : Fin n → Fin 2}
    (hnot : ¬AllBlocksSizeKOrKAddOne k π) :
    ∃ S : Set (Fin n),
      (IsInducedP3WithReach k (k + 1) S ∨ IsInducedP3WithReach k (k + 2) S) ∧
      (∀ u ∈ S, ∀ v ∈ S, π u = π v) := by
  have hn2 : 2 * k + 2 ≤ n := by omega
  rw [allBlocksSizeKOrKAddOne_iff] at hnot
  push Not at hnot
  obtain ⟨i, L, hblk, hLk, hLk1⟩ := hnot
  by_cases hLbig : k + 2 ≤ L
  · have hcol : ∀ m : ℕ, m < k + 2 → π (i + (m : Fin n)) = π i := by
      intro m hm
      rcases hblk with ⟨_, hconst⟩ | ⟨_, _, _, hall, _⟩
      · exact hconst _
      · exact hall m (by omega)
    let u0 := i + ((0 : ℕ) : Fin n)
    let u1 := i + ((1 : ℕ) : Fin n)
    let uk1 := i + ((k + 1 : ℕ) : Fin n)
    refine ⟨{u0, u1, uk1}, Or.inl (isInducedP3WithReach_iff.mpr ⟨u0, u1, uk1, ?_, ?_, ?_, ?_, ?_,
      rfl⟩), ?_⟩
    · rw [adj_shift_iff i 0 1 (by omega) (by omega)]; omega
    · rw [adj_shift_iff i 1 (k + 1) (by omega) (by omega)]; omega
    · exact shift_ne_shift i 0 (k + 1) (by omega) (by omega)
    · rw [adj_shift_iff i 0 (k + 1) (by omega) (by omega)]; omega
    · rw [cycleReach_shift i 0 1 (by omega) (by omega),
        cycleReach_shift i 1 (k + 1) (by omega) (by omega)]
      omega
    · intro x hx y hy
      have hc0 : π u0 = π i := hcol 0 (by omega)
      have hc1 : π u1 = π i := hcol 1 (by omega)
      have hck : π uk1 = π i := hcol (k + 1) (by omega)
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [hc0, hc1, hck]
  · rcases hblk with ⟨rfl, _⟩ | ⟨hL1, hLn, hprev, hall, hnext⟩
    · omega
    · have hLlt : L < k := by omega
      have hk2 : 2 ≤ k := by omega
      have hn3 : 2 * k + 3 ≤ n := by omega
      have hcol_prev_next : π (i - 1) = π (i + (L : Fin n)) := fin2_eq_of_ne_of_ne hprev hnext
      by_cases hpk : π (i + (k : Fin n)) ≠ π i
      · have hcol_k : π (i + (k : Fin n)) = π (i - 1) := fin2_eq_of_ne_of_ne hpk hprev
        let u0 := (i - 1) + ((0 : ℕ) : Fin n)
        let u1 := (i - 1) + ((L + 1 : ℕ) : Fin n)
        let u2 := (i - 1) + ((k + 1 : ℕ) : Fin n)
        have hu0 : u0 = i - 1 := by simp [u0]
        have hu1 : u1 = i + (L : Fin n) := by
          dsimp only [u1]; rw [add_sub_one_eq i (L + 1) (by omega)]; simp
        have hu2 : u2 = i + (k : Fin n) := by
          dsimp only [u2]; rw [add_sub_one_eq i (k + 1) (by omega)]; simp
        refine ⟨{u0, u1, u2}, Or.inl (isInducedP3WithReach_iff.mpr ⟨u0, u1, u2, ?_, ?_, ?_, ?_,
          ?_, rfl⟩), ?_⟩
        · rw [adj_shift_iff (i - 1) 0 (L + 1) (by omega) (by omega)]; omega
        · rw [adj_shift_iff (i - 1) (L + 1) (k + 1) (by omega) (by omega)]; omega
        · exact shift_ne_shift (i - 1) 0 (k + 1) (by omega) (by omega)
        · rw [adj_shift_iff (i - 1) 0 (k + 1) (by omega) (by omega)]; omega
        · rw [cycleReach_shift (i - 1) 0 (L + 1) (by omega) (by omega),
            cycleReach_shift (i - 1) (L + 1) (k + 1) (by omega) (by omega)]
          omega
        · intro x hx y hy
          rw [hu0, hu1, hu2] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            simp [hcol_prev_next, hcol_k]
      · push Not at hpk
        by_cases hpk1 : π (i + ((k + 1 : ℕ) : Fin n)) = π i
        · let u0 := i + ((0 : ℕ) : Fin n)
          let u1 := i + ((k : ℕ) : Fin n)
          let u2 := i + ((k + 1 : ℕ) : Fin n)
          refine ⟨{u0, u1, u2}, Or.inl (isInducedP3WithReach_iff.mpr ⟨u0, u1, u2, ?_, ?_, ?_, ?_,
            ?_, rfl⟩), ?_⟩
          · rw [adj_shift_iff i 0 k (by omega) (by omega)]; omega
          · rw [adj_shift_iff i k (k + 1) (by omega) (by omega)]; omega
          · exact shift_ne_shift i 0 (k + 1) (by omega) (by omega)
          · rw [adj_shift_iff i 0 (k + 1) (by omega) (by omega)]; omega
          · rw [cycleReach_shift i 0 k (by omega) (by omega),
              cycleReach_shift i k (k + 1) (by omega) (by omega)]
            omega
          · intro x hx y hy
            have hc0 : π u0 = π i := by simp [u0]
            have hc1 : π u1 = π i := hpk
            have hc2 : π u2 = π i := hpk1
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              simp only [hc0, hc1, hc2]
        · have hcol_k1 : π (i + ((k + 1 : ℕ) : Fin n)) = π (i - 1) :=
            fin2_eq_of_ne_of_ne hpk1 hprev
          let u0 := (i - 1) + ((0 : ℕ) : Fin n)
          let u1 := (i - 1) + ((L + 1 : ℕ) : Fin n)
          let u2 := (i - 1) + ((k + 2 : ℕ) : Fin n)
          have hu0 : u0 = i - 1 := by simp [u0]
          have hu1 : u1 = i + (L : Fin n) := by
            dsimp only [u1]; rw [add_sub_one_eq i (L + 1) (by omega)]; simp
          have hu2 : u2 = i + ((k + 1 : ℕ) : Fin n) := by
            dsimp only [u2]; rw [add_sub_one_eq i (k + 2) (by omega)]; simp
          refine ⟨{u0, u1, u2}, Or.inr (isInducedP3WithReach_iff.mpr ⟨u0, u1, u2, ?_, ?_, ?_, ?_,
            ?_, rfl⟩), ?_⟩
          · rw [adj_shift_iff (i - 1) 0 (L + 1) (by omega) (by omega)]; omega
          · rw [adj_shift_iff (i - 1) (L + 1) (k + 2) (by omega) (by omega)]; omega
          · exact shift_ne_shift (i - 1) 0 (k + 2) (by omega) (by omega)
          · rw [adj_shift_iff (i - 1) 0 (k + 2) (by omega) (by omega)]; omega
          · rw [cycleReach_shift (i - 1) 0 (L + 1) (by omega) (by omega),
              cycleReach_shift (i - 1) (L + 1) (k + 2) (by omega) (by omega)]
            omega
          · intro x hx y hy
            have hc0 : π u0 = π (i - 1) := by rw [hu0]
            have hc1 : π u1 = π (i - 1) := by rw [hu1, ← hcol_prev_next]
            have hc2 : π u2 = π (i - 1) := by rw [hu2]; exact hcol_k1
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              simp only [hc0, hc1, hc2]

/-- **Lemma 11 (Special case `n = 3 * k + 2`, `l:iff`, `main.tex:770-773, 807-827`)**: When
`1 ≤ k` and `n = 3 * k + 2`, if not every monochromatic block of `π : Fin n → Fin 2` has size
`k` or `k + 1`, then `C_n^k` has a monochromatic induced `P_3` of reach `k + 1` or a
monochromatic induced `C_4`. -/
theorem exists_mono_P3_or_C4_of_eq_three_mul_add_two {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hn : n = 3 * k + 2) {π : Fin n → Fin 2} (hnot : ¬AllBlocksSizeKOrKAddOne k π) :
    ∃ S : Set (Fin n),
      (IsInducedP3WithReach k (k + 1) S ∨ IsInducedC4 (cyclePower n k) S) ∧
      (∀ u ∈ S, ∀ v ∈ S, π u = π v) := by
  rw [allBlocksSizeKOrKAddOne_iff] at hnot
  push Not at hnot
  obtain ⟨i, L, hblk, hLk, hLk1⟩ := hnot
  by_cases hLbig : k + 2 ≤ L
  · have hcol : ∀ m : ℕ, m < k + 2 → π (i + (m : Fin n)) = π i := by
      intro m hm
      rcases hblk with ⟨_, hconst⟩ | ⟨_, _, _, hall, _⟩
      · exact hconst _
      · exact hall m (by omega)
    let u0 := i + ((0 : ℕ) : Fin n)
    let u1 := i + ((1 : ℕ) : Fin n)
    let uk1 := i + ((k + 1 : ℕ) : Fin n)
    refine ⟨{u0, u1, uk1}, Or.inl (isInducedP3WithReach_iff.mpr ⟨u0, u1, uk1, ?_, ?_, ?_, ?_, ?_,
      rfl⟩), ?_⟩
    · rw [adj_shift_iff i 0 1 (by omega) (by omega)]; omega
    · rw [adj_shift_iff i 1 (k + 1) (by omega) (by omega)]; omega
    · exact shift_ne_shift i 0 (k + 1) (by omega) (by omega)
    · rw [adj_shift_iff i 0 (k + 1) (by omega) (by omega)]; omega
    · rw [cycleReach_shift i 0 1 (by omega) (by omega),
        cycleReach_shift i 1 (k + 1) (by omega) (by omega)]
      omega
    · intro x hx y hy
      have hc0 : π u0 = π i := hcol 0 (by omega)
      have hc1 : π u1 = π i := hcol 1 (by omega)
      have hck : π uk1 = π i := hcol (k + 1) (by omega)
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [hc0, hc1, hck]
  · rcases hblk with ⟨rfl, _⟩ | ⟨hL1, hLn, hprev, hall, hnext⟩
    · omega
    · have hLlt : L < k := by omega
      have hk2 : 2 ≤ k := by omega
      have hcol_prev_next : π (i - 1) = π (i + (L : Fin n)) := fin2_eq_of_ne_of_ne hprev hnext
      by_cases hpk : π (i + (k : Fin n)) ≠ π i
      · have hcol_k : π (i + (k : Fin n)) = π (i - 1) := fin2_eq_of_ne_of_ne hpk hprev
        let u0 := (i - 1) + ((0 : ℕ) : Fin n)
        let u1 := (i - 1) + ((L + 1 : ℕ) : Fin n)
        let u2 := (i - 1) + ((k + 1 : ℕ) : Fin n)
        have hu0 : u0 = i - 1 := by simp [u0]
        have hu1 : u1 = i + (L : Fin n) := by
          dsimp only [u1]; rw [add_sub_one_eq i (L + 1) (by omega)]; simp
        have hu2 : u2 = i + (k : Fin n) := by
          dsimp only [u2]; rw [add_sub_one_eq i (k + 1) (by omega)]; simp
        refine ⟨{u0, u1, u2}, Or.inl (isInducedP3WithReach_iff.mpr ⟨u0, u1, u2, ?_, ?_, ?_, ?_,
          ?_, rfl⟩), ?_⟩
        · rw [adj_shift_iff (i - 1) 0 (L + 1) (by omega) (by omega)]; omega
        · rw [adj_shift_iff (i - 1) (L + 1) (k + 1) (by omega) (by omega)]; omega
        · exact shift_ne_shift (i - 1) 0 (k + 1) (by omega) (by omega)
        · rw [adj_shift_iff (i - 1) 0 (k + 1) (by omega) (by omega)]; omega
        · rw [cycleReach_shift (i - 1) 0 (L + 1) (by omega) (by omega),
            cycleReach_shift (i - 1) (L + 1) (k + 1) (by omega) (by omega)]
          omega
        · intro x hx y hy
          rw [hu0, hu1, hu2] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            simp [hcol_prev_next, hcol_k]
      · push Not at hpk
        by_cases hpk1 : π (i + ((k + 1 : ℕ) : Fin n)) = π i
        · let u0 := i + ((0 : ℕ) : Fin n)
          let u1 := i + ((k : ℕ) : Fin n)
          let u2 := i + ((k + 1 : ℕ) : Fin n)
          refine ⟨{u0, u1, u2}, Or.inl (isInducedP3WithReach_iff.mpr ⟨u0, u1, u2, ?_, ?_, ?_, ?_,
            ?_, rfl⟩), ?_⟩
          · rw [adj_shift_iff i 0 k (by omega) (by omega)]; omega
          · rw [adj_shift_iff i k (k + 1) (by omega) (by omega)]; omega
          · exact shift_ne_shift i 0 (k + 1) (by omega) (by omega)
          · rw [adj_shift_iff i 0 (k + 1) (by omega) (by omega)]; omega
          · rw [cycleReach_shift i 0 k (by omega) (by omega),
              cycleReach_shift i k (k + 1) (by omega) (by omega)]
            omega
          · intro x hx y hy
            have hc0 : π u0 = π i := by simp [u0]
            have hc1 : π u1 = π i := hpk
            have hc2 : π u2 = π i := hpk1
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              simp only [hc0, hc1, hc2]
        · have hcol_k1 : π (i + ((k + 1 : ℕ) : Fin n)) = π (i - 1) :=
            fin2_eq_of_ne_of_ne hpk1 hprev
          by_cases hp2k1 : π (i + ((2 * k + 1 : ℕ) : Fin n)) ≠ π i
          · have hcol_2k1 : π (i + ((2 * k + 1 : ℕ) : Fin n)) = π (i - 1) :=
              fin2_eq_of_ne_of_ne hp2k1 hprev
            let u0 := (i - 1) + ((0 : ℕ) : Fin n)
            let u1 := (i - 1) + ((L + 1 : ℕ) : Fin n)
            let u2 := (i - 1) + ((k + 2 : ℕ) : Fin n)
            let u3 := (i - 1) + ((2 * k + 2 : ℕ) : Fin n)
            have hu0 : u0 = i - 1 := by simp [u0]
            have hu1 : u1 = i + (L : Fin n) := by
              dsimp only [u1]; rw [add_sub_one_eq i (L + 1) (by omega)]; simp
            have hu2 : u2 = i + ((k + 1 : ℕ) : Fin n) := by
              dsimp only [u2]; rw [add_sub_one_eq i (k + 2) (by omega)]; simp
            have hu3 : u3 = i + ((2 * k + 1 : ℕ) : Fin n) := by
              dsimp only [u3]; rw [add_sub_one_eq i (2 * k + 2) (by omega)]; simp
            refine ⟨{u0, u1, u2, u3}, Or.inr (isInducedC4_iff.mpr ⟨u0, u1, u2, u3,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩), ?_⟩
            · rw [adj_shift_iff (i - 1) 0 (L + 1) (by omega) (by omega)]; omega
            · rw [adj_shift_iff (i - 1) (L + 1) (k + 2) (by omega) (by omega)]; omega
            · rw [adj_shift_iff (i - 1) (k + 2) (2 * k + 2) (by omega) (by omega)]; omega
            · rw [SimpleGraph.adj_comm, adj_shift_iff (i - 1) 0 (2 * k + 2) (by omega) (by omega)]
              omega
            · exact shift_ne_shift (i - 1) 0 (k + 2) (by omega) (by omega)
            · rw [adj_shift_iff (i - 1) 0 (k + 2) (by omega) (by omega)]; omega
            · exact shift_ne_shift (i - 1) (L + 1) (2 * k + 2) (by omega) (by omega)
            · rw [adj_shift_iff (i - 1) (L + 1) (2 * k + 2) (by omega) (by omega)]; omega
            · intro x hx y hy
              have hc0 : π u0 = π (i - 1) := by rw [hu0]
              have hc1 : π u1 = π (i - 1) := by rw [hu1, ← hcol_prev_next]
              have hc2 : π u2 = π (i - 1) := by rw [hu2]; exact hcol_k1
              have hc3 : π u3 = π (i - 1) := by rw [hu3]; exact hcol_2k1
              rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
                simp only [hc0, hc1, hc2, hc3]
          · push Not at hp2k1
            by_cases hp2k : π (i + ((2 * k : ℕ) : Fin n)) = π i
            · let u0 := i + ((k : ℕ) : Fin n)
              let u1 := i + ((2 * k : ℕ) : Fin n)
              let u2 := i + ((2 * k + 1 : ℕ) : Fin n)
              refine ⟨{u0, u1, u2}, Or.inl (isInducedP3WithReach_iff.mpr ⟨u0, u1, u2,
                ?_, ?_, ?_, ?_, ?_, rfl⟩), ?_⟩
              · rw [adj_shift_iff i k (2 * k) (by omega) (by omega)]; omega
              · rw [adj_shift_iff i (2 * k) (2 * k + 1) (by omega) (by omega)]; omega
              · exact shift_ne_shift i k (2 * k + 1) (by omega) (by omega)
              · rw [adj_shift_iff i k (2 * k + 1) (by omega) (by omega)]; omega
              · rw [cycleReach_shift i k (2 * k) (by omega) (by omega),
                  cycleReach_shift i (2 * k) (2 * k + 1) (by omega) (by omega)]
                omega
              · intro x hx y hy
                have hc0 : π u0 = π i := hpk
                have hc1 : π u1 = π i := hp2k
                have hc2 : π u2 = π i := hp2k1
                rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
                  simp only [hc0, hc1, hc2]
            · by_cases hp2k2 : π (i + ((2 * k + 2 : ℕ) : Fin n)) = π i
              · let u0 := i + ((2 * k + 1 : ℕ) : Fin n)
                let u1 := i + ((2 * k + 2 : ℕ) : Fin n)
                let u2 := i + ((3 * k + 2 : ℕ) : Fin n)
                have hu2 : u2 = i := by
                  dsimp only [u2]; rw [← hn, Fin.natCast_self, add_zero]
                refine ⟨{u0, u1, u2}, Or.inl (isInducedP3WithReach_iff.mpr ⟨u0, u1, u2,
                  ?_, ?_, ?_, ?_, ?_, rfl⟩), ?_⟩
                · rw [adj_shift_iff i (2 * k + 1) (2 * k + 2) (by omega) (by omega)]; omega
                · rw [adj_shift_iff i (2 * k + 2) (3 * k + 2) (by omega) (by omega)]; omega
                · exact shift_ne_shift i (2 * k + 1) (3 * k + 2) (by omega) (by omega)
                · rw [adj_shift_iff i (2 * k + 1) (3 * k + 2) (by omega) (by omega)]; omega
                · rw [cycleReach_shift i (2 * k + 1) (2 * k + 2) (by omega) (by omega),
                    cycleReach_shift i (2 * k + 2) (3 * k + 2) (by omega) (by omega)]
                  omega
                · intro x hx y hy
                  have hc0 : π u0 = π i := hp2k1
                  have hc1 : π u1 = π i := hp2k2
                  have hc2 : π u2 = π i := by rw [hu2]
                  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
                    simp only [hc0, hc1, hc2]
              · have hcol_2k : π (i + ((2 * k : ℕ) : Fin n)) = π (i - 1) :=
                  fin2_eq_of_ne_of_ne hp2k hprev
                have hcol_2k2 : π (i + ((2 * k + 2 : ℕ) : Fin n)) = π (i - 1) :=
                  fin2_eq_of_ne_of_ne hp2k2 hprev
                let u0 := i + ((k + 1 : ℕ) : Fin n)
                let u1 := i + ((2 * k : ℕ) : Fin n)
                let u2 := i + ((2 * k + 2 : ℕ) : Fin n)
                refine ⟨{u0, u1, u2}, Or.inl (isInducedP3WithReach_iff.mpr ⟨u0, u1, u2,
                  ?_, ?_, ?_, ?_, ?_, rfl⟩), ?_⟩
                · rw [adj_shift_iff i (k + 1) (2 * k) (by omega) (by omega)]; omega
                · rw [adj_shift_iff i (2 * k) (2 * k + 2) (by omega) (by omega)]; omega
                · exact shift_ne_shift i (k + 1) (2 * k + 2) (by omega) (by omega)
                · rw [adj_shift_iff i (k + 1) (2 * k + 2) (by omega) (by omega)]; omega
                · rw [cycleReach_shift i (k + 1) (2 * k) (by omega) (by omega),
                    cycleReach_shift i (2 * k) (2 * k + 2) (by omega) (by omega)]
                  omega
                · intro x hx y hy
                  have hc0 : π u0 = π (i - 1) := hcol_k1
                  have hc1 : π u1 = π (i - 1) := hcol_2k
                  have hc2 : π u2 = π (i - 1) := hcol_2k2
                  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
                    simp only [hc0, hc1, hc2]

end Lemma11

section DiophantineBlocks

/-- Explicit `2`-colouring of `C_n^k` built from `a` monochromatic blocks of size `k` and `b`
monochromatic blocks of size `k + 1` alternating colours (`main.tex:870-874, 895-899`). -/
def cyclePowerBlockColoring (n k a : ℕ) (v : Fin n) : Fin 2 :=
  if v.val < a * k then ⟨(v.val / k) % 2, by omega⟩
  else ⟨(a + (v.val - a * k) / (k + 1)) % 2, by omega⟩

private lemma cyclePowerBlockColoring_val (n k a : ℕ) (v : Fin n) :
    (cyclePowerBlockColoring n k a v).val =
      if v.val < a * k then (v.val / k) % 2
      else (a + (v.val - a * k) / (k + 1)) % 2 := by
  dsimp only [cyclePowerBlockColoring]
  split_ifs <;> rfl

/-- When `n = a * k + b * (k + 1)` with `a + b ≥ 2` even, every monochromatic block of
`cyclePowerBlockColoring n k a` has size `k` or `k + 1`. -/
theorem allBlocksSizeKOrKAddOne_cyclePowerBlockColoring {n k a b : ℕ} [NeZero n] (hk : 1 ≤ k)
    (heq : n = a * k + b * (k + 1)) (heven : Even (a + b)) (hge2 : 2 ≤ a + b) :
    AllBlocksSizeKOrKAddOne k (cyclePowerBlockColoring n k a) := by
  have h2kn : 2 * k ≤ n := by
    have hmul : 2 * k ≤ (a + b) * k := Nat.mul_le_mul_right k hge2
    have hle : (a + b) * k ≤ n := by
      rw [heq, add_mul, mul_add, mul_one]; omega
    omega
  have h1n : 1 < n := by omega
  have hkn : k < n := by omega
  let blockOf : ℕ → ℕ := fun x ↦
    if x < a * k then x / k else a + (x - a * k) / (k + 1)
  have hcol_eq : ∀ v : Fin n, (cyclePowerBlockColoring n k a v).val = blockOf v.val % 2 := by
    intro v; rw [cyclePowerBlockColoring_val]; dsimp only [blockOf]; split_ifs <;> rfl
  have hblock_bounds : ∀ x : ℕ, x < n →
      let j := blockOf x
      j < a + b ∧
      (if j < a then j * k ≤ x ∧ x < (j + 1) * k
       else a * k + (j - a) * (k + 1) ≤ x ∧ x < a * k + (j - a + 1) * (k + 1)) := by
    intro x hx
    dsimp only [blockOf]
    by_cases h1 : x < a * k
    · simp only [h1, ↓reduceIte]
      have hj : x / k < a := (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
      simp only [hj, ↓reduceIte]
      have hdiv : x / k * k + x % k = x := by rw [mul_comm]; exact Nat.div_add_mod x k
      have hmod := Nat.mod_lt x (by omega : 0 < k)
      refine ⟨by omega, by omega, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [h1, ↓reduceIte]
      have hj2 : (x - a * k) / (k + 1) < b :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hnot : ¬(a + (x - a * k) / (k + 1) < a) := Nat.not_lt.mpr (Nat.le_add_right a _)
      simp only [hnot, ↓reduceIte]
      have hdiv : (x - a * k) / (k + 1) * (k + 1) + (x - a * k) % (k + 1) = x - a * k := by
        rw [mul_comm]; exact Nat.div_add_mod (x - a * k) (k + 1)
      have hmod := Nat.mod_lt (x - a * k) (by omega : 0 < k + 1)
      have hsub : a + (x - a * k) / (k + 1) - a = (x - a * k) / (k + 1) := by omega
      rw [hsub]
      refine ⟨by omega, by omega, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]; omega
  have hblock_of_range : ∀ j x : ℕ, j < a + b → x < n →
      (if j < a then j * k ≤ x ∧ x < (j + 1) * k
       else a * k + (j - a) * (k + 1) ≤ x ∧ x < a * k + (j - a + 1) * (k + 1)) →
      blockOf x = j := by
    intro j x hj hx hrange
    dsimp only [blockOf]
    split_ifs at hrange with hja
    · have hxak : x < a * k := by
        have : j + 1 ≤ a := by omega
        have := Nat.mul_le_mul_right k this
        omega
      simp only [hxak, ↓reduceIte]
      have h1 : j ≤ x / k := (Nat.le_div_iff_mul_le (by omega)).mpr hrange.1
      have h2 : x / k < j + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hrange.2
      omega
    · have hxak : ¬(x < a * k) := by omega
      simp only [hxak, ↓reduceIte]
      have h1 : j - a ≤ (x - a * k) / (k + 1) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have h2 : (x - a * k) / (k + 1) < j - a + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega
  have hlast_val : blockOf (n - 1) = a + b - 1 := by
    have hn_pos : 0 < n := NeZero.pos n
    refine hblock_of_range (a + b - 1) (n - 1) (by omega) (by omega) ?_
    split_ifs with h1
    · have hb0 : b = 0 := by omega
      subst hb0
      have ha1 : (a - 1) + 1 = a := by omega
      have hsub : a + 0 - 1 = a - 1 := by omega
      have hmul : (a - 1) * k + k = a * k := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      rw [hsub, ha1]
      constructor <;> omega
    · have hb1 : 1 ≤ b := by omega
      have hsub : a + b - 1 - a = b - 1 := by omega
      have hb1' : (b - 1) + 1 = b := by omega
      have hmul : (b - 1) * (k + 1) + (k + 1) = b * (k + 1) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hb1]
      rw [hsub, hb1']
      constructor <;> omega
  have hzero_val : blockOf 0 = 0 := by
    dsimp only [blockOf]
    split_ifs with h1
    · simp
    · have ha0 : a = 0 := by
        by_contra hne
        have : 1 * k ≤ a * k := Nat.mul_le_mul_right k (by omega)
        omega
      subst ha0; simp
  rw [allBlocksSizeKOrKAddOne_iff]
  intro i L hblk
  rcases hblk with ⟨hL_eq_n, hconst⟩ | ⟨hL1, hLn, hprev, hall, hnext⟩
  · exfalso
    have h0 : cyclePowerBlockColoring n k a ⟨0, NeZero.pos n⟩ =
        cyclePowerBlockColoring n k a ⟨n - 1, by have := NeZero.pos n; omega⟩ := by
      rw [hconst ⟨0, NeZero.pos n⟩, hconst ⟨n - 1, by have := NeZero.pos n; omega⟩]
    have hv := congrArg Fin.val h0
    rw [hcol_eq, hcol_eq] at hv
    dsimp only at hv
    rw [hzero_val, hlast_val] at hv
    obtain ⟨r, hr⟩ := heven
    omega
  · have hjb := hblock_bounds i.val i.isLt
    set j := blockOf i.val
    have hj_lt : j < a + b := hjb.1
    have hprev_val : (i - 1).val = if i.val = 0 then n - 1 else i.val - 1 := by
      split_ifs with hi0
      · have hi : i = 0 := Fin.ext hi0
        subst hi
        rw [zero_sub, Fin.val_neg]
        have h1ne : (1 : Fin n) ≠ 0 := by
          intro h
          have hval := congrArg Fin.val h
          rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt h1n] at hval
          omega
        simp only [h1ne, ↓reduceIte, Fin.val_one', Nat.mod_eq_of_lt h1n]
      · have h1lt : 1 ≤ i.val := by omega
        have h1 : (1 : Fin n) ≤ i := by
          rw [Fin.le_def, Fin.val_one', Nat.mod_eq_of_lt h1n]
          exact h1lt
        have hsub := Fin.coe_sub_iff_le.mpr h1
        rw [Fin.val_one', Nat.mod_eq_of_lt h1n] at hsub
        exact hsub
    have hhi_start : if j < a then i.val = j * k else i.val = a * k + (j - a) * (k + 1) := by
      split_ifs with hja
      · have hr := hjb.2; simp only [hja, ↓reduceIte] at hr
        by_contra hne
        have hpos : 0 < i.val := by omega
        have hpv : (i - 1).val = i.val - 1 := by
          rw [hprev_val]; simp only [show ¬(i.val = 0) by omega, ↓reduceIte]
        have hbp : blockOf (i - 1).val = j := by
          rw [hpv]
          refine hblock_of_range j (i.val - 1) hj_lt (by omega) ?_
          simp only [hja, ↓reduceIte]; omega
        apply hprev
        apply Fin.ext
        rw [hcol_eq, hcol_eq, hbp]
      · have hr := hjb.2; simp only [hja, ↓reduceIte] at hr
        by_contra hne
        have hpos : 0 < i.val := by omega
        have hpv : (i - 1).val = i.val - 1 := by
          rw [hprev_val]; simp only [show ¬(i.val = 0) by omega, ↓reduceIte]
        have hbp : blockOf (i - 1).val = j := by
          rw [hpv]
          refine hblock_of_range j (i.val - 1) hj_lt (by omega) ?_
          simp only [hja, ↓reduceIte]; omega
        apply hprev
        apply Fin.ext
        rw [hcol_eq, hcol_eq, hbp]
    have hsz_match : ∀ s : ℕ, (s = k ∨ s = k + 1) →
        i.val + s ≤ n →
        (∀ m : ℕ, m < s → blockOf (i.val + m) = j) →
        blockOf ((i + (s : Fin n)).val) % 2 ≠ j % 2 →
        L = s := by
      intro s hs hsn hsame hdiff
      have hle_L : s ≤ L := by
        by_contra hlt
        have hLs : L < s := by omega
        have h1 : (i + (L : Fin n)).val = i.val + L := by
          rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hLn,
            Nat.mod_eq_of_lt (by omega)]
        apply hnext
        apply Fin.ext
        rw [hcol_eq, hcol_eq, h1, hsame L hLs]
      have hge_L : L ≤ s := by
        by_contra hgt
        have hsL : s < L := by omega
        have hc := hall s hsL
        have hv := congrArg Fin.val hc
        rw [hcol_eq, hcol_eq] at hv
        exact hdiff hv
      omega
    by_cases hja : j < a
    · simp only [hja, ↓reduceIte] at hhi_start
      left
      have hsn : i.val + k ≤ n := by
        have h1 : j + 1 ≤ a := by omega
        have h2 := Nat.mul_le_mul_right k h1
        rw [Nat.add_mul, Nat.one_mul] at h2
        omega
      refine hsz_match k (Or.inl rfl) hsn (fun m hm ↦ ?_) ?_
      · refine hblock_of_range j (i.val + m) hj_lt (by omega) ?_
        simp only [hja, ↓reduceIte]
        have hmul : (j + 1) * k = j * k + k := by rw [Nat.add_mul, Nat.one_mul]
        constructor <;> omega
      · by_cases hwrap : i.val + k = n
        · have hv0 : (i + (k : Fin n)).val = 0 := by
            rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hkn, hwrap, Nat.mod_self]
          rw [hv0, hzero_val]
          have hj_last : j = a + b - 1 := by
            have hb0 : b = 0 := by
              by_contra hne
              have h1 : j + 1 ≤ a := by omega
              have h2 := Nat.mul_le_mul_right k h1
              rw [Nat.add_mul, Nat.one_mul] at h2
              have h3 : 1 * (k + 1) ≤ b * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
              rw [Nat.one_mul] at h3
              omega
            have h1 : (j + 1) * k = a * k := by
              rw [Nat.add_mul, Nat.one_mul, ← hhi_start, hwrap, heq, hb0, Nat.zero_mul, add_zero]
            have h2 : j + 1 = a := Nat.eq_of_mul_eq_mul_right (by omega) h1
            omega
          obtain ⟨r, hr⟩ := heven
          omega
        · have hv : (i + (k : Fin n)).val = i.val + k := by
            rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hkn,
              Nat.mod_eq_of_lt (by omega)]
          rw [hv]
          have hj1_lt : j + 1 < a + b := by
            by_contra hge
            have hjeq : j + 1 = a + b := by omega
            have hb0 : b = 0 := by omega
            have hmul : (j + 1) * k = j * k + k := by rw [Nat.add_mul, Nat.one_mul]
            have ha_eq : j + 1 = a := by omega
            have hwrap' : i.val + k = n := by
              rw [hhi_start, ← hmul, ha_eq, heq, hb0, Nat.zero_mul, add_zero]
            exact hwrap hwrap'
          have hbj1 : blockOf (i.val + k) = j + 1 := by
            refine hblock_of_range (j + 1) (i.val + k) hj1_lt (by omega) ?_
            split_ifs with hj1a
            · have hmul1 : (j + 1) * k = j * k + k := by rw [Nat.add_mul, Nat.one_mul]
              have hmul2 : (j + 1 + 1) * k = j * k + k + k := by
                rw [Nat.add_mul, Nat.one_mul, hmul1]
              constructor <;> omega
            · have hjeq : j + 1 = a := by omega
              have hsub : j + 1 - a = 0 := by omega
              have hmul : a * k = j * k + k := by rw [← hjeq, Nat.add_mul, Nat.one_mul]
              rw [hsub]
              simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
              constructor <;> omega
          rw [hbj1]; omega
    · simp only [hja, ↓reduceIte] at hhi_start
      right
      have hb1 : 1 ≤ b := by omega
      have hk1_lt : k + 1 < n := by
        have hmul : 1 * (k + 1) ≤ b * (k + 1) := Nat.mul_le_mul_right (k + 1) hb1
        rw [Nat.one_mul] at hmul
        by_cases ha0 : a = 0
        · have hb2 : 2 ≤ b := by omega
          have hmul2 : 2 * (k + 1) ≤ b * (k + 1) := Nat.mul_le_mul_right (k + 1) hb2
          omega
        · have hmul_a : 1 * k ≤ a * k := Nat.mul_le_mul_right k (by omega)
          rw [Nat.one_mul] at hmul_a
          omega
      have hsn : i.val + (k + 1) ≤ n := by
        have h1 : j - a + 1 ≤ b := by omega
        have h2 := Nat.mul_le_mul_right (k + 1) h1
        rw [Nat.add_mul, Nat.one_mul] at h2
        omega
      refine hsz_match (k + 1) (Or.inr rfl) hsn (fun m hm ↦ ?_) ?_
      · refine hblock_of_range j (i.val + m) hj_lt (by omega) ?_
        simp only [hja, ↓reduceIte]
        have hmul : (j - a + 1) * (k + 1) = (j - a) * (k + 1) + (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        constructor <;> omega
      · by_cases hwrap : i.val + (k + 1) = n
        · have hv0 : (i + ((k + 1 : ℕ) : Fin n)).val = 0 := by
            rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hk1_lt, hwrap, Nat.mod_self]
          rw [hv0, hzero_val]
          have hj_last : j = a + b - 1 := by
            have h1 : (j - a + 1) * (k + 1) = b * (k + 1) := by
              have hmul : (j - a + 1) * (k + 1) = (j - a) * (k + 1) + (k + 1) := by
                rw [Nat.add_mul, Nat.one_mul]
              omega
            have h2 : j - a + 1 = b := Nat.eq_of_mul_eq_mul_right (by omega) h1
            omega
          obtain ⟨r, hr⟩ := heven
          omega
        · have hv : (i + ((k + 1 : ℕ) : Fin n)).val = i.val + (k + 1) := by
            rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hk1_lt,
              Nat.mod_eq_of_lt (by omega)]
          rw [hv]
          have hj1_lt : j + 1 < a + b := by
            by_contra hge
            have hjeq : j - a + 1 = b := by omega
            have hmul : (j - a + 1) * (k + 1) = (j - a) * (k + 1) + (k + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
            have hwrap' : i.val + (k + 1) = n := by
              rw [hhi_start, add_assoc, ← hmul, hjeq, heq]
            exact hwrap hwrap'
          have hbj1 : blockOf (i.val + (k + 1)) = j + 1 := by
            refine hblock_of_range (j + 1) (i.val + (k + 1)) hj1_lt (by omega) ?_
            have hnot1 : ¬(j + 1 < a) := by omega
            simp only [hnot1, ↓reduceIte]
            have hsub : j + 1 - a = (j - a) + 1 := by omega
            rw [hsub]
            have hmul1 : (j - a + 1) * (k + 1) = (j - a) * (k + 1) + (k + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
            have hmul2 : (j - a + 1 + 1) * (k + 1) = (j - a) * (k + 1) + (k + 1) + (k + 1) := by
              rw [Nat.add_mul, Nat.one_mul, hmul1]
            constructor <;> omega
          rw [hbj1]; omega

/-- Existence of a `2`-colouring of `C_n^k` whose monochromatic blocks all have size `k` or
`k + 1` is equivalent to `∃ a b, n = a * k + b * (k + 1) ∧ Even (a + b) ∧ 2 ≤ a + b`. -/
theorem exists_allBlocksSizeKOrKAddOne_iff {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hn : 2 * k + 2 ≤ n) :
    (∃ π : Fin n → Fin 2, AllBlocksSizeKOrKAddOne k π) ↔
      ∃ a b : ℕ, n = a * k + b * (k + 1) ∧ Even (a + b) ∧ 2 ≤ a + b := by
  constructor
  · rintro ⟨π, hblocks⟩
    have hnc : ∃ x : Fin n, π (x - 1) ≠ π x := by
      by_contra hall
      push Not at hall
      have hconst : ∀ j : Fin n, π j = π 0 := by
        intro j
        suffices ∀ m : ℕ, π (m : Fin n) = π 0 by
          have := this j.val
          simpa [Fin.cast_val_eq_self] using this
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hstep := hall ((m + 1 : ℕ) : Fin n)
          have hsub : ((m + 1 : ℕ) : Fin n) - 1 = (m : Fin n) := by
            rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          rw [hsub] at hstep
          exact hstep.symm.trans ih
      have hsz := allBlocksSizeKOrKAddOne_iff.mp hblocks 0 n (Or.inl ⟨rfl, hconst⟩)
      omega
    obtain ⟨i0, hi0⟩ := hnc
    let ρ : Fin n → Fin 2 := fun v ↦ π (i0 + v)
    have hρ_blocks : AllBlocksSizeKOrKAddOne k ρ := by
      rw [allBlocksSizeKOrKAddOne_iff]
      intro i L hblk
      have hblk' : IsMonoBlock π (i0 + i) L := by
        rcases hblk with ⟨rfl, hconst⟩ | ⟨hL1, hLn, hprev, hall, hnext⟩
        · left
          refine ⟨rfl, fun j ↦ ?_⟩
          have := hconst (j - i0)
          simpa [ρ] using this
        · right
          refine ⟨hL1, hLn, ?_, fun m hm ↦ ?_, ?_⟩
          · have : i0 + i - 1 = i0 + (i - 1) := by rw [add_sub_assoc]
            rw [this]; exact hprev
          · have : i0 + i + (m : Fin n) = i0 + (i + (m : Fin n)) := by rw [add_assoc]
            rw [this]; exact hall m hm
          · have : i0 + i + (L : Fin n) = i0 + (i + (L : Fin n)) := by rw [add_assoc]
            rw [this]; exact hnext
      exact allBlocksSizeKOrKAddOne_iff.mp hblocks (i0 + i) L hblk'
    have hρ0 : ρ (0 - 1) ≠ ρ 0 := by
      dsimp only [ρ]
      have : i0 + (0 - 1) = i0 - 1 := by rw [zero_sub, ← sub_eq_add_neg]
      rw [this, add_zero]
      exact hi0
    have hwalk : ∀ r : ℕ, ∀ pos : ℕ, n - pos = r → pos ≤ n →
        (pos < n → ρ ((pos : Fin n) - 1) ≠ ρ (pos : Fin n)) →
        ∃ a b : ℕ,
          n - pos = a * k + b * (k + 1) ∧
          (pos = n → a = 0 ∧ b = 0) ∧
          (pos < n → ((a + b) % 2 = 0 ↔ ρ (pos : Fin n) = ρ 0)) := by
      intro r
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro pos hrem hpos_le hstart
        by_cases hdone : pos = n
        · refine ⟨0, 0, by omega, fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd h (by omega)⟩
        · have hpos_lt : pos < n := by omega
          have hst := hstart hpos_lt
          obtain ⟨L, hL1, hLn, hLblk⟩ := exists_monoBlock_of_start ρ (pos : Fin n) hst
          have hLsz := allBlocksSizeKOrKAddOne_iff.mp hρ_blocks (pos : Fin n) L hLblk
          have hposL_le : pos + L ≤ n := by
            by_contra hgt
            have hwrap : n - pos < L := by omega
            rcases hLblk with ⟨rfl, _⟩ | ⟨_, _, _, hall, _⟩
            · omega
            · have hcol := hall (n - pos) hwrap
              have hcol_prev := hall (n - pos - 1) (by omega)
              have h0eq : (pos : Fin n) + ((n - pos : ℕ) : Fin n) = 0 := by
                rw [← Nat.cast_add, Nat.add_sub_cancel' hpos_le, Fin.natCast_self]
              have h1eq : (pos : Fin n) + ((n - pos - 1 : ℕ) : Fin n) = 0 - 1 := by
                have : (pos : Fin n) + ((n - pos - 1 : ℕ) : Fin n) + 1 = 0 := by
                  rw [add_assoc, cast_sub_one_add_one (by omega), ← Nat.cast_add,
                    Nat.add_sub_cancel' hpos_le, Fin.natCast_self]
                exact eq_sub_of_add_eq this
              rw [h0eq] at hcol
              rw [h1eq] at hcol_prev
              exact hρ0 (hcol_prev.trans hcol.symm)
          have hnext_ne : ρ ((pos : Fin n) + (L : Fin n)) ≠ ρ (pos : Fin n) := by
            rcases hLblk with ⟨rfl, _⟩ | ⟨_, _, _, _, hne⟩
            · omega
            · exact hne
          have hnext_prev : pos + L < n →
              ρ (((pos + L : ℕ) : Fin n) - 1) ≠ ρ ((pos + L : ℕ) : Fin n) := by
            intro hlt
            rcases hLblk with ⟨rfl, _⟩ | ⟨_, _, _, hall, hne⟩
            · omega
            · have h1 : ((pos + L : ℕ) : Fin n) - 1 = (pos : Fin n) + ((L - 1 : ℕ) : Fin n) := by
                rw [Nat.cast_add, add_sub_assoc]
                congr 1
                symm; exact eq_sub_of_add_eq (cast_sub_one_add_one hL1)
              rw [h1, hall (L - 1) (by omega), Nat.cast_add]
              exact hne.symm
          obtain ⟨a', b', hrem', hdone', hpar'⟩ :=
            ih (n - (pos + L)) (by omega) (pos + L) rfl hposL_le hnext_prev
          have hlast_opp : pos + L = n → ρ (pos : Fin n) ≠ ρ 0 := by
            intro heq
            rcases hLblk with ⟨rfl, _⟩ | ⟨_, _, _, hall, _⟩
            · omega
            · have hcol := hall (L - 1) (by omega)
              have h1 : (pos : Fin n) + ((L - 1 : ℕ) : Fin n) = 0 - 1 := by
                have : (pos : Fin n) + ((L - 1 : ℕ) : Fin n) + 1 = 0 := by
                  rw [add_assoc, cast_sub_one_add_one hL1, ← Nat.cast_add, heq, Fin.natCast_self]
                exact eq_sub_of_add_eq this
              rw [h1] at hcol
              intro heq0
              exact hρ0 (hcol.trans heq0)
          rcases hLsz with hLk | hLk1
          · refine ⟨a' + 1, b', ?_, fun h ↦ absurd h hdone, fun _ ↦ ?_⟩
            · rw [Nat.add_mul, Nat.one_mul]; omega
            · by_cases hlast : pos + L = n
              · obtain ⟨ha0, hb0⟩ := hdone' hlast
                have hopp := hlast_opp hlast
                simp [ha0, hb0, hopp]
              · have hp := hpar' (by omega)
                have hne' : ρ ((pos + L : ℕ) : Fin n) ≠ ρ (pos : Fin n) := by
                  rw [Nat.cast_add]; exact hnext_ne
                have hiff_opp : ρ ((pos + L : ℕ) : Fin n) = ρ 0 ↔ ρ (pos : Fin n) ≠ ρ 0 := by
                  constructor
                  · intro h1 h2; exact hne' (h1.trans h2.symm)
                  · intro h2; exact fin2_eq_of_ne_of_ne hne' h2.symm
                rw [hiff_opp] at hp
                omega
          · refine ⟨a', b' + 1, ?_, fun h ↦ absurd h hdone, fun _ ↦ ?_⟩
            · rw [Nat.add_mul, Nat.one_mul]; omega
            · by_cases hlast : pos + L = n
              · obtain ⟨ha0, hb0⟩ := hdone' hlast
                have hopp := hlast_opp hlast
                simp [ha0, hb0, hopp]
              · have hp := hpar' (by omega)
                have hne' : ρ ((pos + L : ℕ) : Fin n) ≠ ρ (pos : Fin n) := by
                  rw [Nat.cast_add]; exact hnext_ne
                have hiff_opp : ρ ((pos + L : ℕ) : Fin n) = ρ 0 ↔ ρ (pos : Fin n) ≠ ρ 0 := by
                  constructor
                  · intro h1 h2; exact hne' (h1.trans h2.symm)
                  · intro h2; exact fin2_eq_of_ne_of_ne hne' h2.symm
                rw [hiff_opp] at hp
                omega
    obtain ⟨a, b, hsum, -, hpar⟩ :=
      hwalk n 0 (by omega) (Nat.zero_le n) (fun _ ↦ by simpa using hρ0)
    have hmod2 : (a + b) % 2 = 0 := (hpar (NeZero.pos n)).mpr (by simp)
    have heven : Even (a + b) := ⟨(a + b) / 2, by omega⟩
    have hge2 : 2 ≤ a + b := by
      by_contra hlt
      have h0 : a + b = 0 := by omega
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      rw [ha0, hb0] at hsum
      omega
    exact ⟨a, b, by simpa using hsum, heven, hge2⟩
  · rintro ⟨a, b, heq, heven, hge2⟩
    exact ⟨cyclePowerBlockColoring n k a,
      allBlocksSizeKOrKAddOne_cyclePowerBlockColoring hk heq heven hge2⟩

end DiophantineBlocks

end Papers.arxiv_1203_2543
