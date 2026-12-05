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

public import Papers.arxiv_1203_2543.CycleColoring

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Biclique-Chromatic Number, Algorithm 1, and Star-Chromatic Number of `C_n^k`

This module derives the headline cycle-power theorems of Sections 5 and 6 of Macêdo Filho, Dantas,
Machado, and de Figueiredo (`arXiv:1203.2543`, `main.tex`) from the
block-structure characterization in `CycleColoring`:

* **Theorem 12** (`thm:kappabpowerofcyclethirdinterval`, `main.tex:860-887`): for `1 ≤ k` and
  `3 * k + 2 ≤ n`, `κ_B(C_n^k) = 2` iff
  `∃ a b, n = a * k + b * (k + 1) ∧ Even (a + b) ∧ 2 ≤ a + b`, and `κ_B(C_n^k) = 3` otherwise.
* **Theorem 13 & Algorithm 1** (`thm:algoritmopowerofcycle`, `main.tex:902-986`): explicit
  arithmetic decision procedure `cyclePowerBicliqueChromaticAlg` computing `κ_B(C_n^k)` for
  `n ≥ 3 * k + 2`, together with the tightness witness `κ_B(C_{11}^3) = 3` (Figure 3).
* **Section 6 Corollary** (`main.tex:1032-1053`): every non-complete `C_n^k` with `n ≥ 2 * k ^ 2`
  has `κ_B(C_n^k) = 2`.
* **Section 6 Star-Chromatic Theorems** (`main.tex:1111-1118`): exact characterization of
  `κ_S(C_n^k)` across all ranges (agreeing with `κ_B(C_n^k)` for `n ≤ 2 * k + 1` or
  `n ≥ 3 * k + 2`, and equalling `2` iff `∃ a b, n = a * k + b * (k + 1) ∧ Even (a + b) ∧ 2 ≤ a + b`
  and `3` otherwise for all `n ≥ 2 * k + 2`), plus the Figure 7 separation witness
  `κ_B(C_{11}^4) = 2 < 3 = κ_S(C_{11}^4)`.
-/

public section

namespace Papers.arxiv_1203_2543

section MainCycleTheorems

/-- **Theorem 12 (`thm:kappabpowerofcyclethirdinterval`, `main.tex:860-887`)**: A power of a cycle
`C_n^k` with `1 ≤ k` and `3 * k + 2 ≤ n` has biclique-chromatic number `2` if and only if there
exist natural numbers `a` and `b` such that `n = a * k + b * (k + 1)` and `a + b ≥ 2` is even. -/
theorem bicliqueChromaticNumber_cyclePower_eq_two_iff (n k : ℕ) (hk : 1 ≤ k)
    (hn : 3 * k + 2 ≤ n) :
    bicliqueChromaticNumber (cyclePower n k) = 2 ↔
      ∃ a b : ℕ, n = a * k + b * (k + 1) ∧ Even (a + b) ∧ 2 ≤ a + b := by
  have : NeZero n := ⟨by omega⟩
  rw [← exists_allBlocksSizeKOrKAddOne_iff hk (by omega)]
  constructor
  · intro h2
    have hcol : BicliqueColorable (cyclePower n k) 2 := by
      rw [← bicliqueChromaticNumber_le_iff, h2]; exact le_rfl
    obtain ⟨π, hπ⟩ := bicliqueColorable_iff.mp hcol
    refine ⟨π, ?_⟩
    by_contra hnot
    by_cases heq : n = 3 * k + 2
    · obtain ⟨S, hP3orC4, hmono⟩ := exists_mono_P3_or_C4_of_eq_three_mul_add_two hk heq hnot
      have hbic : IsBiclique (cyclePower n k) S := by
        rcases hP3orC4 with hP3 | hC4
        · exact isBiclique_cyclePower_of_reach_k_add_one hn hP3
        · exact isBiclique_cyclePower_of_isInducedC4 hC4
      obtain ⟨u, hu, v, hv, hne⟩ := (isBicliqueColoring_iff.mp hπ) S hbic
      exact hne (hmono u hu v hv)
    · have hn3 : 3 * k + 3 ≤ n := by omega
      obtain ⟨S, hP3, hmono⟩ :=
        exists_mono_P3_reach_of_not_allBlocksSizeKOrKAddOne hk (Or.inl (by omega)) hnot
      have hbic : IsBiclique (cyclePower n k) S := by
        rcases hP3 with h1 | h2'
        · exact isBiclique_cyclePower_of_reach_k_add_one hn h1
        · exact isBiclique_cyclePower_of_reach_k_add_two hn3 h2'
      obtain ⟨u, hu, v, hv, hne⟩ := (isBicliqueColoring_iff.mp hπ) S hbic
      exact hne (hmono u hu v hv)
  · rintro ⟨π, hblocks⟩
    apply le_antisymm
    · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, bicliqueChromaticNumber_le_iff,
        bicliqueColorable_iff]
      exact ⟨π, isBicliqueColoring_cyclePower_of_no_mono_P3 (by omega)
        (no_mono_P3_of_allBlocksSizeKOrKAddOne hk (by omega) hblocks)⟩
    · obtain ⟨B, hB, _⟩ := exists_isInducedP3_biclique_cyclePower hk hn
      exact two_le_bicliqueChromaticNumber_of_exists_isBiclique ⟨B, hB⟩

/-- Complementary branch of Theorem 12 (`main.tex:642-646, 860-887`): when `1 ≤ k`,
`3 * k + 2 ≤ n`, and no `(a, b)` satisfies `n = a * k + b * (k + 1)` with `a + b ≥ 2` even,
`C_n^k` has biclique-chromatic number `3`. -/
theorem bicliqueChromaticNumber_cyclePower_eq_three_of_not (n k : ℕ) (hk : 1 ≤ k)
    (hn : 3 * k + 2 ≤ n)
    (hno : ¬∃ a b : ℕ, n = a * k + b * (k + 1) ∧ Even (a + b) ∧ 2 ≤ a + b) :
    bicliqueChromaticNumber (cyclePower n k) = 3 := by
  have hle3 : bicliqueChromaticNumber (cyclePower n k) ≤ 3 :=
    bicliqueChromaticNumber_cyclePower_le_three n k hk (by omega)
  have hge2 : 2 ≤ bicliqueChromaticNumber (cyclePower n k) := by
    obtain ⟨B, hB, _⟩ := exists_isInducedP3_biclique_cyclePower hk hn
    exact two_le_bicliqueChromaticNumber_of_exists_isBiclique ⟨B, hB⟩
  have hne2 : bicliqueChromaticNumber (cyclePower n k) ≠ 2 :=
    (bicliqueChromaticNumber_cyclePower_eq_two_iff n k hk hn).not.mpr hno
  have hgt2 : (2 : ℕ∞) < bicliqueChromaticNumber (cyclePower n k) :=
    lt_of_le_of_ne hge2 hne2.symm
  have hge3 : (3 : ℕ∞) ≤ bicliqueChromaticNumber (cyclePower n k) := by
    rw [show (3 : ℕ∞) = (2 : ℕ∞) + 1 from rfl]
    exact (ENat.add_one_le_iff (by decide)).mpr hgt2
  exact le_antisymm hle3 hge3

/-- **Algorithm 1 (`alg:numerobicliquecromaticopowerofcycle`, `main.tex:958-986`)**: computes
`κ_B(C_n^k)` for `n ≥ 3 * k + 2` in constant arithmetic operations. -/
def cyclePowerBicliqueChromaticAlg (n k : ℕ) : ℕ :=
  let c0 := n / k
  let b0 := n - c0 * k
  if c0 % 2 = 0 ∧ b0 ≤ c0 then 2
  else
    let c1 := n / k - 1
    let b1 := n - c1 * k
    if c1 % 2 = 0 ∧ b1 ≤ c1 then 2 else 3

/-- Unfolding lemma for `cyclePowerBicliqueChromaticAlg`. -/
theorem cyclePowerBicliqueChromaticAlg_eq_ite (n k : ℕ) :
    cyclePowerBicliqueChromaticAlg n k =
      let c0 := n / k
      let b0 := n - c0 * k
      if c0 % 2 = 0 ∧ b0 ≤ c0 then 2
      else
        let c1 := n / k - 1
        let b1 := n - c1 * k
        if c1 % 2 = 0 ∧ b1 ≤ c1 then 2 else 3 := by
  rfl

/-- Core arithmetic equivalence of **Theorem 13 (`thm:algoritmopowerofcycle`, `main.tex:917-940`)**:
for `1 ≤ k` and `2 * k + 2 ≤ n`, `∃ a b, n = a * k + b * (k + 1) ∧ Even (a + b) ∧ 2 ≤ a + b`
holds iff either `(c0, b0) = (n / k, n - c0 * k)` or `(c1, b1) = (n / k - 1, n - c1 * k)` has
even `c` and `b ≤ c`. -/
theorem exists_block_decomp_iff_alg_cond (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    (∃ a b : ℕ, n = a * k + b * (k + 1) ∧ Even (a + b) ∧ 2 ≤ a + b) ↔
      let c0 := n / k
      let b0 := n - c0 * k
      let c1 := n / k - 1
      let b1 := n - c1 * k
      (c0 % 2 = 0 ∧ b0 ≤ c0) ∨ (c1 % 2 = 0 ∧ b1 ≤ c1) := by
  dsimp only
  set c0 := n / k
  set b0 := n - c0 * k
  set c1 := n / k - 1
  set b1 := n - c1 * k
  have hc0_ge2 : 2 ≤ c0 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hdiv : c0 * k + n % k = n := by
    have := Nat.div_add_mod n k; dsimp only [c0]; nlinarith
  have hmod_lt : n % k < k := Nat.mod_lt n (by omega)
  have hb0_eq : b0 = n % k := by dsimp only [b0]; omega
  constructor
  · rintro ⟨a, b, heq, ⟨r, hr⟩, hge2⟩
    set c := a + b
    have hckb : n = c * k + b := by dsimp only [c]; nlinarith
    have hbc : b ≤ c := by omega
    have hceven : c % 2 = 0 := by omega
    let q := b / (2 * k)
    let b' := b % (2 * k)
    let c' := c + 2 * q
    have hb'_lt : b' < 2 * k := Nat.mod_lt b (by omega)
    have hb_div : 2 * k * q + b' = b := Nat.div_add_mod b (2 * k)
    have hsum' : n = c' * k + b' := by dsimp only [c']; nlinarith
    have hc'_even : c' % 2 = 0 := by omega
    have hb'_le : b' ≤ c' := by
      have : b' ≤ b := Nat.mod_le b (2 * k)
      omega
    by_cases hlt : b' < k
    · left
      have hc'_eq : c' = c0 := by
        have h1 : n / k = c' := by
          rw [hsum', mul_comm c' k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
        exact h1.symm
      have hb'_eq : b' = b0 := by dsimp only [b0]; rw [← hc'_eq]; omega
      exact ⟨hc'_eq ▸ hc'_even, hb'_eq ▸ hc'_eq ▸ hb'_le⟩
    · right
      have hc'_eq : c' = c1 := by
        have h1 : n = k * (c' + 1) + (b' - k) := by
          rw [Nat.mul_add, Nat.mul_one, mul_comm k c']; omega
        have h2 : n / k = c' + 1 := by
          rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : b' - k < k), add_zero]
        dsimp only [c1]; omega
      have hb'_eq : b' = b1 := by dsimp only [b1]; rw [← hc'_eq]; omega
      exact ⟨hc'_eq ▸ hc'_even, hb'_eq ▸ hc'_eq ▸ hb'_le⟩
  · rintro (⟨h0e, h0b⟩ | ⟨h1e, h1b⟩)
    · refine ⟨c0 - b0, b0, ?_, ⟨c0 / 2, by omega⟩, by omega⟩
      have h1 : (c0 - b0) * k + b0 * (k + 1) = c0 * k + b0 := by
        have : (c0 - b0) + b0 = c0 := by omega
        calc (c0 - b0) * k + b0 * (k + 1)
            = ((c0 - b0) + b0) * k + b0 := by ring
          _ = c0 * k + b0 := by rw [this]
      rw [h1]
      dsimp only [b0]; omega
    · have hc1_ge2 : 2 ≤ c1 := by
        by_contra hlt
        have hle1 : c1 ≤ 1 := by omega
        have h0 : c1 = 0 := by omega
        have hc0_eq1 : c0 = 1 := by dsimp only [c1] at h0; omega
        omega
      have hc1k : c1 * k ≤ n := by
        have : c1 ≤ c0 := by omega
        have := Nat.mul_le_mul_right k this
        omega
      refine ⟨c1 - b1, b1, ?_, ⟨c1 / 2, by omega⟩, by omega⟩
      have h1 : (c1 - b1) * k + b1 * (k + 1) = c1 * k + b1 := by
        have : (c1 - b1) + b1 = c1 := by omega
        calc (c1 - b1) * k + b1 * (k + 1)
            = ((c1 - b1) + b1) * k + b1 := by ring
          _ = c1 * k + b1 := by rw [this]
      rw [h1]
      dsimp only [b1]; omega

/-- **Theorem 13 (`thm:algoritmopowerofcycle`, `main.tex:902-941`)**: Algorithm 1
(`cyclePowerBicliqueChromaticAlg`) computes the exact biclique-chromatic number of `C_n^k`
for all `1 ≤ k` and `3 * k + 2 ≤ n`. -/
theorem cyclePowerBicliqueChromaticAlg_eq (n k : ℕ) (hk : 1 ≤ k) (hn : 3 * k + 2 ≤ n) :
    (cyclePowerBicliqueChromaticAlg n k : ℕ∞) = bicliqueChromaticNumber (cyclePower n k) := by
  dsimp only [cyclePowerBicliqueChromaticAlg]
  have hiff := exists_block_decomp_iff_alg_cond n k hk (by omega)
  dsimp only at hiff
  split_ifs with h1 h2
  · symm
    exact (bicliqueChromaticNumber_cyclePower_eq_two_iff n k hk hn).mpr (hiff.mpr (Or.inl h1))
  · symm
    exact (bicliqueChromaticNumber_cyclePower_eq_two_iff n k hk hn).mpr (hiff.mpr (Or.inr h2))
  · symm
    refine bicliqueChromaticNumber_cyclePower_eq_three_of_not n k hk hn fun hex ↦ ?_
    rcases hiff.mp hex with h | h
    · exact h1 h
    · exact h2 h

/-- Concrete tightness witness (Figure 3, `main.tex:651-654, 954`): `κ_B(C_{11}^3) = 3`. -/
theorem bicliqueChromaticNumber_cyclePower_11_3 :
    bicliqueChromaticNumber (cyclePower 11 3) = 3 := by
  rw [← cyclePowerBicliqueChromaticAlg_eq 11 3 (by omega) (by omega)]
  rfl

/-- **Section 6 Corollary (`main.tex:1032-1053`)**: Every non-complete power of a cycle `C_n^k`
(`1 ≤ k`, `2 * k + 2 ≤ n`) with `2 * k ^ 2 ≤ n` has biclique-chromatic number `2`. -/
theorem bicliqueChromaticNumber_cyclePower_eq_two_of_two_mul_sq_le (n k : ℕ) (hk : 1 ≤ k)
    (hnc : 2 * k + 2 ≤ n) (hsq : 2 * k ^ 2 ≤ n) :
    bicliqueChromaticNumber (cyclePower n k) = 2 := by
  by_cases hmid : n ≤ 3 * k + 1
  · exact bicliqueChromaticNumber_cyclePower_mid n k hk hnc hmid
  · have hn3 : 3 * k + 2 ≤ n := by omega
    rw [bicliqueChromaticNumber_cyclePower_eq_two_iff n k hk hn3]
    obtain ⟨⟨a', t⟩, ⟨heq, ⟨r, hr⟩, ha'2, ht⟩, -⟩ := even_division_algorithm n k hk (by omega)
    dsimp only at heq hr ha'2 ht
    have ha'_ge : 2 * k ≤ a' := by
      have h1 : 2 * k ^ 2 ≤ a' * k + (2 * k - 1) := by omega
      have h2 : (2 * k - 2) * k < a' * k := by
        have hk2 : k ^ 2 = k * k := sq k
        have : (2 * k - 2) * k + 2 * k = 2 * k * k := by
          have : (2 * k - 2) + 2 = 2 * k := by omega
          calc (2 * k - 2) * k + 2 * k = ((2 * k - 2) + 2) * k := by ring
            _ = 2 * k * k := by rw [this]
        nlinarith
      have h3 : 2 * k - 2 < a' := Nat.lt_of_mul_lt_mul_right h2
      omega
    refine ⟨a' - t, t, ?_, ⟨r, by omega⟩, by omega⟩
    have h1 : (a' - t) * k + t * (k + 1) = a' * k + t := by
      have : (a' - t) + t = a' := by omega
      calc (a' - t) * k + t * (k + 1)
          = ((a' - t) + t) * k + t := by ring
        _ = a' * k + t := by rw [this]
    rw [h1]
    exact heq

/-- **Section 6 Star-Chromatic Characterization (`main.tex:1111-1118`)**: For every non-complete
power of a cycle `C_n^k` (`1 ≤ k`, `2 * k + 2 ≤ n`), `κ_S(C_n^k) = 2` if and only if there exist
natural numbers `a` and `b` with `n = a * k + b * (k + 1)` and `a + b ≥ 2` even. -/
theorem starChromaticNumber_cyclePower_eq_two_iff (n k : ℕ) (hk : 1 ≤ k)
    (hn : 2 * k + 2 ≤ n) :
    starChromaticNumber (cyclePower n k) = 2 ↔
      ∃ a b : ℕ, n = a * k + b * (k + 1) ∧ Even (a + b) ∧ 2 ≤ a + b := by
  have : NeZero n := ⟨by omega⟩
  rw [← exists_allBlocksSizeKOrKAddOne_iff hk hn]
  constructor
  · intro h2
    by_cases hbound : n = 2 * k + 2
    · subst hbound
      rw [exists_allBlocksSizeKOrKAddOne_iff hk le_rfl]
      exact ⟨0, 2, by ring, ⟨1, rfl⟩, le_rfl⟩
    · have hn3 : 2 * k + 3 ≤ n := by omega
      have hcol : StarColorable (cyclePower n k) 2 := by
        rw [← starChromaticNumber_le_iff, h2]; exact le_rfl
      obtain ⟨π, hπ⟩ := starColorable_iff.mp hcol
      refine ⟨π, ?_⟩
      by_contra hnot
      obtain ⟨S, hP3, hmono⟩ :=
        exists_mono_P3_reach_of_not_allBlocksSizeKOrKAddOne hk (Or.inl hn3) hnot
      have hP3' : IsInducedP3 (cyclePower n k) S := by
        rcases hP3 with h1 | h2'
        · exact h1.isInducedP3
        · exact h2'.isInducedP3
      have hstar : IsMaximalStar (cyclePower n k) S :=
        (isMaximalStar_cyclePower_iff_isInducedP3 hn).mpr hP3'
      obtain ⟨u, hu, v, hv, hne⟩ := (isStarColoring_iff.mp hπ) S hstar
      exact hne (hmono u hu v hv)
  · rintro ⟨π, hblocks⟩
    apply le_antisymm
    · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, starChromaticNumber_le_iff, starColorable_iff]
      refine ⟨π, isStarColoring_iff.mpr fun S hS ↦ ?_⟩
      exact no_mono_P3_of_allBlocksSizeKOrKAddOne hk hn hblocks S
        ((isMaximalStar_cyclePower_iff_isInducedP3 hn).mp hS)
    · let v0 : Fin n := ⟨0, by omega⟩
      let vk : Fin n := ⟨k, by omega⟩
      let vk1 : Fin n := ⟨k + 1, by omega⟩
      have hp3 : IsInducedP3 (cyclePower n k) {v0, vk, vk1} := by
        rw [isInducedP3_iff]
        refine ⟨v0, vk, vk1, ?_, ?_, ?_, ?_, rfl⟩
        · rw [cyclePower_adj_of_lt (by dsimp [v0, vk]; omega)]; left; dsimp [v0, vk]; omega
        · rw [cyclePower_adj_of_lt (by dsimp [vk, vk1]; omega)]; left; dsimp [vk, vk1]; omega
        · intro h; have := congrArg Fin.val h; dsimp [v0, vk1] at this; omega
        · rw [cyclePower_adj_of_lt (by dsimp [v0, vk1]; omega)]; dsimp [v0, vk1]; omega
      exact two_le_starChromaticNumber_of_exists_isMaximalStar
        ⟨{v0, vk, vk1}, (isMaximalStar_cyclePower_iff_isInducedP3 hn).mpr hp3⟩

/-- Complementary branch of the Section 6 star-chromatic theorem (`main.tex:1114-1117`): for any
non-complete `C_n^k` (`1 ≤ k`, `2 * k + 2 ≤ n`), if no `(a, b)` satisfies
`n = a * k + b * (k + 1)` with `a + b ≥ 2` even, then `κ_S(C_n^k) = 3`. -/
theorem starChromaticNumber_cyclePower_eq_three_of_not (n k : ℕ) (hk : 1 ≤ k)
    (hn : 2 * k + 2 ≤ n)
    (hno : ¬∃ a b : ℕ, n = a * k + b * (k + 1) ∧ Even (a + b) ∧ 2 ≤ a + b) :
    starChromaticNumber (cyclePower n k) = 3 := by
  have hle3 := starChromaticNumber_cyclePower_le_three n k hk hn
  have hge2 : 2 ≤ starChromaticNumber (cyclePower n k) := by
    let v0 : Fin n := ⟨0, by omega⟩
    let vk : Fin n := ⟨k, by omega⟩
    let vk1 : Fin n := ⟨k + 1, by omega⟩
    have hp3 : IsInducedP3 (cyclePower n k) {v0, vk, vk1} := by
      rw [isInducedP3_iff]
      refine ⟨v0, vk, vk1, ?_, ?_, ?_, ?_, rfl⟩
      · rw [cyclePower_adj_of_lt (by dsimp [v0, vk]; omega)]; left; dsimp [v0, vk]; omega
      · rw [cyclePower_adj_of_lt (by dsimp [vk, vk1]; omega)]; left; dsimp [vk, vk1]; omega
      · intro h; have := congrArg Fin.val h; dsimp [v0, vk1] at this; omega
      · rw [cyclePower_adj_of_lt (by dsimp [v0, vk1]; omega)]; dsimp [v0, vk1]; omega
    exact two_le_starChromaticNumber_of_exists_isMaximalStar
      ⟨{v0, vk, vk1}, (isMaximalStar_cyclePower_iff_isInducedP3 hn).mpr hp3⟩
  have hne2 : starChromaticNumber (cyclePower n k) ≠ 2 :=
    (starChromaticNumber_cyclePower_eq_two_iff n k hk hn).not.mpr hno
  have hge3 : (3 : ℕ∞) ≤ starChromaticNumber (cyclePower n k) := by
    rw [show (3 : ℕ∞) = (2 : ℕ∞) + 1 from rfl]
    exact (ENat.add_one_le_iff (by decide)).mpr (lt_of_le_of_ne hge2 hne2.symm)
  exact le_antisymm hle3 hge3

/-- **Section 6 Theorem (Part 1, `main.tex:1111-1113`)**: When `n ≤ 2 * k + 1` or `n ≥ 3 * k + 2`
(with `1 ≤ k`), the star-chromatic number of `C_n^k` equals its biclique-chromatic number. -/
theorem starChromaticNumber_cyclePower_eq_bicliqueChromaticNumber (n k : ℕ) (hk : 1 ≤ k)
    (h : n ≤ 2 * k + 1 ∨ 3 * k + 2 ≤ n) :
    starChromaticNumber (cyclePower n k) = bicliqueChromaticNumber (cyclePower n k) := by
  rcases h with hle | hge
  · rw [cyclePower_eq_top_of_le n k hle, starChromaticNumber_top_fin,
      bicliqueChromaticNumber_top_fin]
  · by_cases hex : ∃ a b : ℕ, n = a * k + b * (k + 1) ∧ Even (a + b) ∧ 2 ≤ a + b
    · rw [(starChromaticNumber_cyclePower_eq_two_iff n k hk (by omega)).mpr hex,
        (bicliqueChromaticNumber_cyclePower_eq_two_iff n k hk hge).mpr hex]
    · rw [bicliqueChromaticNumber_cyclePower_eq_three_of_not n k hk hge hex,
        starChromaticNumber_cyclePower_eq_three_of_not n k hk (by omega) hex]

/-- Concrete separation witness (Figure 7, `main.tex:1083-1087`): `C_{11}^4` has
`κ_B(C_{11}^4) = 2` while `κ_S(C_{11}^4) = 3`. -/
theorem bicliqueChromaticNumber_cyclePower_11_4 :
    bicliqueChromaticNumber (cyclePower 11 4) = 2 :=
  bicliqueChromaticNumber_cyclePower_mid 11 4 (by omega) (by omega) (by omega)

/-- Concrete separation witness (Figure 7, `main.tex:1083-1087`): `κ_S(C_{11}^4) = 3`. -/
theorem starChromaticNumber_cyclePower_11_4 :
    starChromaticNumber (cyclePower 11 4) = 3 := by
  refine starChromaticNumber_cyclePower_eq_three_of_not 11 4 (by omega) (by omega) ?_
  rintro ⟨a, b, heq, ⟨r, hr⟩, hge2⟩
  omega

end MainCycleTheorems

end Papers.arxiv_1203_2543
