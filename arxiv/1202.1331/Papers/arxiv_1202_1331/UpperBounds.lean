module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1202_1331.Basic
public import Papers.arxiv_1202_1331.DirectRecurrences
public import Papers.arxiv_1202_1331.HelperRecurrences
public import Papers.arxiv_1202_1331.Triangular

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Upper Bounds and Asymptotics for Integer Subsets with High Volume and Low Perimeter

Lean 4 (`v4.36.0-rc2`, standard Lean axioms) formalization of the inductive upper bounds, iterated
triangular-deficit bounds, explicit upper bounds, asymptotics, and the Miller et al. comparison
from Section 6 (and Theorem 1 of Section 1) of Patrick Devlin, *"Integer Subsets with High Volume
and Low Perimeter"*, `arXiv:1202.1331` (`2012-02-06`, unversioned source metadata, Public Domain;
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`).

## Main declarations

* **One-step upper bounds**:
  `Papers.arxiv_1202_1331.minPer_le_triCeil_add_minComplPer_triDeficit`
  ($P(n) \le f(n) + Q(g(n))$),
  `Papers.arxiv_1202_1331.minComplPer_le_one_add_triCeil_add_minPer_triDeficit`
  ($Q(n) \le 1 + f(n) + P(g(n))$), and
  `Papers.arxiv_1202_1331.goodUpperBounds`.
* **Iterated upper bounds**:
  `Papers.arxiv_1202_1331.minPer_le_iterate` and
  `Papers.arxiv_1202_1331.minComplPer_le_iterate`.
* **Small-value witnesses and Devlin's analytic bounds**:
  `Papers.arxiv_1202_1331.minPer_le_seven_of_le_eight`,
  `Papers.arxiv_1202_1331.minComplPer_le_seven_of_le_eight`,
  `Papers.arxiv_1202_1331.myBounds`,
  `Papers.arxiv_1202_1331.minPer_isEquivalent_sqrt_two_mul`,
  `Papers.arxiv_1202_1331.minComplPer_isEquivalent_sqrt_two_mul`,
  `Papers.arxiv_1202_1331.tendsto_minPer_div_sqrt_two_mul`, and
  `Papers.arxiv_1202_1331.tendsto_minComplPer_div_sqrt_two_mul`.
* **Miller et al. (2011) bounds**:
  `Papers.arxiv_1202_1331.theirResult`,
  `Papers.arxiv_1202_1331.theirResult_one`, and
  `Papers.arxiv_1202_1331.theirBounds`.

## Source correspondence

Anchored strictly to compiled text before `\end{document}` in
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`
(`arXiv:1202.1331`):

* Section 1, Theorem `\ref{theirResult}` / Equation `\eqref{theirBounds}` (lines 74–79):
  `theirResult`, `theirResult_one`, `theirBounds`, `minPer_isEquivalent_sqrt_two_mul`.
* Section 6, Theorem `\ref{goodUpperBounds}` (lines 343–357): `goodUpperBounds`,
  `minPer_le_triCeil_add_minComplPer_triDeficit`,
  `minComplPer_le_one_add_triCeil_add_minPer_triDeficit`.
* Section 6, Iterated Corollary (lines 358–365): `minPer_le_iterate`,
  `minComplPer_le_iterate`.
* Section 6, Theorem `\ref{myBounds}` (lines 366–385): `myBounds`,
  `minPer_isEquivalent_sqrt_two_mul`, `minComplPer_isEquivalent_sqrt_two_mul`,
  `tendsto_minPer_div_sqrt_two_mul`, `tendsto_minComplPer_div_sqrt_two_mul`.

## Formalization Notes

* **Theorem `\ref{theirResult}` / `\eqref{theirBounds}` (`arXiv:1202.1331`, lines 74–79)**:
  the cited upper bound of Miller et al. (2011) states $\log_2 \log_2 n$ for all $n \ge 1$,
  which is undefined in $\mathbb{R}$ at $n = 1$ because $\log_2 1 = 0 \notin (0, \infty)$.
  Accordingly, `theirBounds` and `theirResult` state the upper bound for `2 ≤ n` (where
  $0 < \log_2 n$), while `lowerBoundForP` covers all `1 ≤ n` and `theirResult_one` records
  `minPer 1 = 1` together with `Real.logb 2 1 = 0`.
-/

namespace Papers.arxiv_1202_1331

public section

/-! ### 1. One-Step and Iterated Upper Bounds -/

private lemma cast_triDeficit_eq (n : ℕ) :
    ((triCeil n : ℤ) * ((triCeil n : ℤ) + 1) / 2 - n) = (triDeficit n : ℤ) := by
  have h2 : 2 * (triCeil n * (triCeil n + 1) / 2) = triCeil n * (triCeil n + 1) := by
    rcases Nat.even_or_odd (triCeil n) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; exact Nat.mul_div_cancel' ⟨k * (2 * k + 1), by ring⟩
    · rw [hk]; exact Nat.mul_div_cancel' ⟨(2 * k + 1) * (k + 1), by ring⟩
  have htri_nat : ((triCeil n * (triCeil n + 1) / 2 : ℕ) : ℤ) =
      (triCeil n : ℤ) * ((triCeil n : ℤ) + 1) / 2 := by
    have hz : (2 : ℤ) * ((triCeil n * (triCeil n + 1) / 2 : ℕ) : ℤ) =
        (triCeil n : ℤ) * ((triCeil n : ℤ) + 1) := by
      exact_mod_cast h2
    omega
  have hadd := add_triDeficit n
  omega

/-- One-step upper bound $P(n) \le f(n) + Q(g(n))$ for all `n : ℕ`. -/
theorem minPer_le_triCeil_add_minComplPer_triDeficit (n : ℕ) :
    minPer n ≤ triCeil n + minComplPer (triDeficit n) := by
  rcases n with _ | _ | n
  · simp
  · simp
  · have hn2 : 2 ≤ n + 2 := by omega
    have hrec := minPer_eq_iInf_goodRec hn2
    let m := triCeil (n + 2)
    have hm1 : 1 ≤ m := triCeil_pos (by omega)
    have hinf_le := hrec.le.trans (iInf₂_le m hm1)
    obtain ⟨B, hB_vol, hB_per⟩ := exists_vol_eq_per_compl_eq (triDeficit (n + 2))
    have hm_lt : triDeficit (n + 2) < m := triDeficit_lt_triCeil (by omega)
    have hB_le : ∀ z ∈ B, z ≤ m - 1 := fun z hz ↦ by
      have hz_le := mem_le_of_vol_eq hB_vol hz
      omega
    have hB_volInt : volEqInt B ((m * (m + 1) / 2 : ℤ) - (n + 2 : ℕ)) := by
      rw [cast_triDeficit_eq (n + 2), volEqInt_natCast]
      exact hB_vol
    by_cases hm1_B : m - 1 ∈ B
    · have hsigma : boundedMinComplPerMax ((m * (m + 1) / 2 : ℤ) - (n + 2 : ℕ)) ((m : ℤ) - 1) ≤
          (minComplPer (triDeficit (n + 2)) : ℕ∞) := by
        rw [boundedMinComplPerMax_def, ← hB_per]
        have hB_int : ∀ z ∈ B, (z : ℤ) ≤ (m : ℤ) - 1 := fun z hz ↦ by
          have := hB_le z hz
          omega
        have hm1_img : ((m : ℤ) - 1) ∈ ((↑) : ℕ → ℤ) '' B := by
          have hcast : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
          rw [hcast]
          exact Nat.cast_injective.mem_set_image.mpr hm1_B
        exact iInf_le_of_le B
          (iInf_le_of_le hB_int (iInf_le_of_le hm1_img (iInf_le_of_le hB_volInt le_rfl)))
      have htot : (minPer (n + 2) : ℕ∞) ≤ (minComplPer (triDeficit (n + 2)) : ℕ∞) :=
        hinf_le.trans ((min_le_right _ _).trans hsigma)
      have hnat : minPer (n + 2) ≤ minComplPer (triDeficit (n + 2)) := Nat.cast_le.mp htot
      exact hnat.trans (Nat.le_add_left _ _)
    · have hB_le2 : ∀ z ∈ B, (z : ℤ) ≤ (m : ℤ) - 2 := fun z hz ↦ by
        have h1 := hB_le z hz
        rcases eq_or_ne z (m - 1) with rfl | hne
        · exact absurd hz hm1_B
        · omega
      have hq : boundedMinComplPer ((m * (m + 1) / 2 : ℤ) - (n + 2 : ℕ)) ((m : ℤ) - 2) ≤
          (minComplPer (triDeficit (n + 2)) : ℕ∞) := by
        rw [boundedMinComplPer_def, ← hB_per]
        exact iInf_le_of_le B (iInf_le_of_le hB_le2 (iInf_le_of_le hB_volInt le_rfl))
      have htot : (minPer (n + 2) : ℕ∞) ≤ (m : ℕ∞) + (minComplPer (triDeficit (n + 2)) : ℕ∞) :=
        hinf_le.trans ((min_le_left _ _).trans (add_le_add_right hq (m : ℕ∞)))
      exact_mod_cast htot

/-- One-step upper bound $Q(n) \le 1 + f(n) + P(g(n))$ for all `n : ℕ`. -/
theorem minComplPer_le_one_add_triCeil_add_minPer_triDeficit (n : ℕ) :
    minComplPer n ≤ 1 + triCeil n + minPer (triDeficit n) := by
  rcases n with _ | _ | n
  · simp
  · simp
  · have hn2 : 2 ≤ n + 2 := by omega
    have hrec := minComplPer_eq_iInf_goodRec hn2
    let m := triCeil (n + 2)
    have hm1 : 1 ≤ m := triCeil_pos (by omega)
    have hinf_le : (minComplPer (n + 2) : ℕ∞) ≤
        1 + ((m : ℕ∞) + boundedMinPer ((m * (m + 1) / 2 : ℤ) - (n + 2 : ℕ)) ((m : ℤ) - 1)) := by
      rw [hrec]
      gcongr
      exact iInf₂_le m hm1
    have hg_le : (triDeficit (n + 2) : ℤ) ≤ (m : ℤ) - 1 := by
      have hm_lt : triDeficit (n + 2) < m := triDeficit_lt_triCeil (by omega)
      omega
    have hstab : boundedMinPer ((m * (m + 1) / 2 : ℤ) - (n + 2 : ℕ)) ((m : ℤ) - 1) =
        minPer (triDeficit (n + 2)) := by
      rw [cast_triDeficit_eq (n + 2)]
      exact boundedMinPer_eq_minPer_of_le hg_le
    rw [hstab] at hinf_le
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le] at hinf_le
    simpa only [m, add_assoc] using hinf_le

/-- Paired one-step upper bounds $P(n) \le f(n) + Q(g(n))$ and $Q(n) \le 1 + f(n) + P(g(n))$
for all `n : ℕ`. -/
theorem goodUpperBounds (n : ℕ) :
    minPer n ≤ triCeil n + minComplPer (triDeficit n) ∧
      minComplPer n ≤ 1 + triCeil n + minPer (triDeficit n) :=
  ⟨minPer_le_triCeil_add_minComplPer_triDeficit n,
    minComplPer_le_one_add_triCeil_add_minPer_triDeficit n⟩

private lemma twoStep_upper (n : ℕ) :
    minPer n ≤ 1 + triCeil n + triCeil (triDeficit n) + minPer (triDeficit^[2] n) ∧
      minComplPer n ≤
        1 + triCeil n + triCeil (triDeficit n) + minComplPer (triDeficit^[2] n) := by
  have h1 := goodUpperBounds n
  have h2 := goodUpperBounds (triDeficit n)
  rw [Function.iterate_succ_apply, Function.iterate_one]
  constructor <;> omega

private lemma iterate_upper_of_twoStep {F : ℕ → ℕ}
    (hstep : ∀ m, F m ≤ 1 + triCeil m + triCeil (triDeficit m) + F (triDeficit^[2] m))
    (n L : ℕ) :
    F n ≤ L + F (triDeficit^[2 * L] n) +
      ∑ i ∈ Finset.range (2 * L), triCeil (triDeficit^[i] n) := by
  induction L generalizing n with
  | zero => simp
  | succ L ih =>
    have htwo := hstep n
    have ih' := ih (triDeficit^[2] n)
    have hiter : triDeficit^[2 * L] (triDeficit^[2] n) = triDeficit^[2 * (L + 1)] n := by
      rw [← Function.iterate_add_apply, show 2 * L + 2 = 2 * (L + 1) by ring]
    have hsum : ∑ i ∈ Finset.range (2 * (L + 1)), triCeil (triDeficit^[i] n) =
        triCeil n + triCeil (triDeficit n) +
          ∑ i ∈ Finset.range (2 * L), triCeil (triDeficit^[i] (triDeficit^[2] n)) := by
      rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring,
        Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Function.iterate_zero, id_eq, Nat.zero_add, Function.iterate_one]
      have hshift : ∀ i : ℕ, triCeil (triDeficit^[i + 1 + 1] n) =
          triCeil (triDeficit^[i] (triDeficit^[2] n)) := fun i ↦ by
        rw [show i + 1 + 1 = i + 2 by ring, Function.iterate_add_apply]
      simp_rw [hshift]
      omega
    rw [hiter] at ih'
    rw [hsum]
    omega

/-- Iterated upper bound for `P(n)` after `2 * L` deficit steps. -/
theorem minPer_le_iterate (n L : ℕ) :
    minPer n ≤ L + minPer (triDeficit^[2 * L] n) +
      ∑ i ∈ Finset.range (2 * L), triCeil (triDeficit^[i] n) :=
  iterate_upper_of_twoStep (fun m ↦ (twoStep_upper m).1) n L

/-- Iterated upper bound for `Q(n)` after `2 * L` deficit steps. -/
theorem minComplPer_le_iterate (n L : ℕ) :
    minComplPer n ≤ L + minComplPer (triDeficit^[2 * L] n) +
      ∑ i ∈ Finset.range (2 * L), triCeil (triDeficit^[i] n) :=
  iterate_upper_of_twoStep (fun m ↦ (twoStep_upper m).2) n L

/-! ### 2. Small-Value Witnesses (`n ≤ 8`) and Finite Upper-Bound Envelope (`n ≤ 31`) -/

private lemma triCeil_triDeficit_of_sub {n k r : ℕ} (hk : r < k) (hn : n = k * (k + 1) / 2 - r) :
    triCeil n = k ∧ triDeficit n = r := by
  subst hn
  exact ⟨triCeil_triangular_sub hk, triDeficit_triangular_sub hk⟩

private lemma minPer_le_of_finset {n b : ℕ} (A : Finset ℕ) (hvol : ∑ z ∈ A, z = n)
    (hper : ∑ z ∈ finBoundary A, z ≤ b) : minPer n ≤ b := by
  have h1 : (minPer n : ℕ∞) ≤ (b : ℕ∞) := by
    calc
      (minPer n : ℕ∞) ≤ per (A : Set ℕ) := minPer_le_per (by rw [vol_coe_finset, hvol])
      _ = ((∑ z ∈ finBoundary A, z : ℕ) : ℕ∞) := per_coe_finset A
      _ ≤ (b : ℕ∞) := Nat.cast_le.mpr hper
  exact Nat.cast_le.mp h1

private lemma minComplPer_le_of_finset {n m b : ℕ} (A : Finset ℕ) (hvol : ∑ z ∈ A, z = n)
    (hm : ∀ z ∈ A, z ≤ m)
    (hper : ∑ z ∈ (Finset.range (m + 2)).filter
      (fun z ↦ z ∉ A ∧ (z = 0 ∨ z - 1 ∈ A ∨ z + 1 ∈ A)), z ≤ b) :
    minComplPer n ≤ b := by
  have h1 : (minComplPer n : ℕ∞) ≤ (b : ℕ∞) := by
    calc
      (minComplPer n : ℕ∞) ≤ per (A : Set ℕ)ᶜ :=
        minComplPer_le_per_compl (by rw [vol_coe_finset, hvol])
      _ ≤ (b : ℕ∞) := by
        rw [per_compl_coe_finset hm]
        exact Nat.cast_le.mpr hper
  exact Nat.cast_le.mp h1

private lemma minPer_small_bounds :
    minPer 0 ≤ 0 ∧ minPer 1 ≤ 1 ∧ minPer 2 ≤ 2 ∧ minPer 3 ≤ 2 ∧ minPer 4 ≤ 4 ∧
      minPer 5 ≤ 5 ∧ minPer 6 ≤ 3 ∧ minPer 7 ≤ 6 ∧ minPer 8 ≤ 7 := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact minPer_le_of_finset ({2} : Finset ℕ) (by decide) (by decide)
  · exact minPer_le_of_finset ({0, 1, 2} : Finset ℕ) (by decide) (by decide)
  · exact minPer_le_of_finset ({1, 3} : Finset ℕ) (by decide) (by decide)
  · exact minPer_le_of_finset ({2, 3} : Finset ℕ) (by decide) (by decide)
  · exact minPer_le_of_finset ({0, 1, 2, 3} : Finset ℕ) (by decide) (by decide)
  · exact minPer_le_of_finset ({0, 1, 2, 4} : Finset ℕ) (by decide) (by decide)
  · exact minPer_le_of_finset ({0, 1, 2, 5} : Finset ℕ) (by decide) (by decide)

private lemma minComplPer_small_bounds :
    minComplPer 0 ≤ 0 ∧ minComplPer 1 ≤ 2 ∧ minComplPer 2 ≤ 4 ∧ minComplPer 3 ≤ 3 ∧
      minComplPer 4 ≤ 6 ∧ minComplPer 5 ≤ 5 ∧ minComplPer 6 ≤ 4 ∧ minComplPer 7 ≤ 7 ∧
      minComplPer 8 ≤ 7 := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact minComplPer_le_of_finset (m := 2) ({2} : Finset ℕ) (by decide) (by decide) (by decide)
  · exact minComplPer_le_of_finset (m := 2) ({1, 2} : Finset ℕ) (by decide) (by decide) (by decide)
  · exact minComplPer_le_of_finset (m := 3) ({1, 3} : Finset ℕ) (by decide) (by decide) (by decide)
  · exact minComplPer_le_of_finset (m := 3) ({2, 3} : Finset ℕ) (by decide) (by decide) (by decide)
  · exact minComplPer_le_of_finset (m := 3) ({1, 2, 3} : Finset ℕ) (by decide) (by decide)
      (by decide)
  · exact minComplPer_le_of_finset (m := 4) ({3, 4} : Finset ℕ) (by decide) (by decide) (by decide)
  · exact minComplPer_le_of_finset (m := 4) ({1, 3, 4} : Finset ℕ) (by decide) (by decide)
      (by decide)

/-- Uniform small-argument bound `minPer r ≤ 7` for all `r ≤ 8`. -/
theorem minPer_le_seven_of_le_eight {r : ℕ} (hr : r ≤ 8) : minPer r ≤ 7 := by
  have h := minPer_small_bounds
  rcases eq_or_ne r 0 with rfl | _
  · omega
  · rcases eq_or_ne r 1 with rfl | _
    · omega
    · rcases eq_or_ne r 2 with rfl | _
      · omega
      · rcases eq_or_ne r 3 with rfl | _
        · omega
        · rcases eq_or_ne r 4 with rfl | _
          · omega
          · rcases eq_or_ne r 5 with rfl | _
            · omega
            · rcases eq_or_ne r 6 with rfl | _
              · omega
              · rcases eq_or_ne r 7 with rfl | _
                · omega
                · have hr8 : r = 8 := by omega
                  subst hr8; omega

/-- Uniform small-argument bound `minComplPer r ≤ 7` for all `r ≤ 8`. -/
theorem minComplPer_le_seven_of_le_eight {r : ℕ} (hr : r ≤ 8) : minComplPer r ≤ 7 := by
  have h := minComplPer_small_bounds
  rcases eq_or_ne r 0 with rfl | _
  · omega
  · rcases eq_or_ne r 1 with rfl | _
    · omega
    · rcases eq_or_ne r 2 with rfl | _
      · omega
      · rcases eq_or_ne r 3 with rfl | _
        · omega
        · rcases eq_or_ne r 4 with rfl | _
          · omega
          · rcases eq_or_ne r 5 with rfl | _
            · omega
            · rcases eq_or_ne r 6 with rfl | _
              · omega
              · rcases eq_or_ne r 7 with rfl | _
                · omega
                · have hr8 : r = 8 := by omega
                  subst hr8; omega

private lemma minPer_and_minComplPer_le_seven_of_le_ten {r : ℕ} (hr : r ≤ 10) :
    minPer r ≤ 7 ∧ minComplPer r ≤ 7 := by
  by_cases hr8 : r ≤ 8
  · exact ⟨minPer_le_seven_of_le_eight hr8, minComplPer_le_seven_of_le_eight hr8⟩
  · rcases eq_or_ne r 9 with rfl | hne
    · have hfg := triCeil_triDeficit_of_sub (n := 9) (k := 4) (r := 1) (by omega) (by norm_num)
      have hgb := goodUpperBounds 9
      rw [hfg.1, hfg.2] at hgb
      simp only [minPer_one, minComplPer_one] at hgb
      omega
    · have hr10 : r = 10 := by omega
      subst hr10
      have hfg := triCeil_triDeficit_of_sub (n := 10) (k := 4) (r := 0) (by omega) (by norm_num)
      have hgb := goodUpperBounds 10
      rw [hfg.1, hfg.2] at hgb
      simp only [minPer_zero, minComplPer_zero] at hgb
      omega

private lemma minPer_and_minComplPer_le_fifteen_of_le_31 {r : ℕ} (hr : r ≤ 31) :
    minPer r ≤ 15 ∧ minComplPer r ≤ 15 := by
  by_cases hr10 : r ≤ 10
  · have h := minPer_and_minComplPer_le_seven_of_le_ten hr10
    omega
  · by_cases hr28 : r ≤ 28
    · have htri : triCeil r ≤ 7 := triCeil_le_iff.mpr (by omega)
      have hg_lt : triDeficit r < triCeil r := triDeficit_lt_triCeil (by omega)
      have hsmall := minPer_and_minComplPer_le_seven_of_le_ten (by omega : triDeficit r ≤ 10)
      have hgb := goodUpperBounds r
      omega
    · have htri : triCeil r = 8 := by
        have h1 : triCeil r ≤ 8 := triCeil_le_iff.mpr (by omega)
        have h2 : 7 < triCeil r := lt_triCeil_iff.mpr (by omega)
        omega
      have hg_def := add_triDeficit r
      rw [htri] at hg_def
      have hp := minPer_small_bounds
      have hp_g : minPer (triDeficit r) ≤ 6 := by
        have h57 : triDeficit r = 5 ∨ triDeficit r = 6 ∨ triDeficit r = 7 := by omega
        rcases h57 with h | h | h <;> rw [h] <;> omega
      have hq_g : minComplPer (triDeficit r) ≤ 7 :=
        minComplPer_le_seven_of_le_eight (by omega)
      have hgb := goodUpperBounds r
      omega

/-! ### 3. Analytic Helper Estimates for Theorem `\ref{myBounds}` -/

private noncomputable def myBoundRhs (n : ℕ) : ℝ :=
  Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) +
    ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
      (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) + 7

private lemma sqrt_two_mul_eq_coeff (n : ℕ) :
    Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow (n : ℝ), Real.sqrt_mul (by norm_num)]

private lemma two_rpow_three_fourths_mul_eq (n : ℕ) :
    (2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) =
      2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hdiv : ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) =
      (n : ℝ) ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.div_rpow hn (by norm_num) ((1 : ℝ) / 4)
  have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
    rw [← Real.rpow_add (by norm_num), show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have h2ne : (2 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
  rw [hdiv]
  field_simp [h2ne]
  calc
    (2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4)
      = ((2 : ℝ) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4)) * (n : ℝ) ^ ((1 : ℝ) / 4) := by ring
    _ = 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [h2pow]
    _ = (n : ℝ) ^ ((1 : ℝ) / 4) * 2 := by ring

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma triCeil_triDeficit_iter_bound {i n : ℕ} (hi : 1 ≤ i) (hn : 2 ≤ n) :
    (triCeil (triDeficit^[i] n) : ℝ) < 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1 / 2 := by
  have hup := triCeil_lt_sqrt_add_half (triDeficit^[i] n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsqrt : Real.sqrt (2 * (triDeficit^[i] n : ℝ)) ≤ 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) := by
    rcases eq_or_lt_of_le hi with rfl | hi2
    · rw [Function.iterate_one]
      have hdg : (triDeficit n : ℝ) < Real.sqrt (2 * (n : ℝ)) := triDeficit_lt_sqrt (by omega)
      have hle : 2 * (triDeficit n : ℝ) ≤ 4 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 2) := by
        have hsqrt2 : Real.sqrt (2 * (n : ℝ)) = 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 2) := by
          rw [show (2 : ℝ) * (n : ℝ) = 4 * ((n : ℝ) / 2) by ring,
            Real.sqrt_mul (by norm_num), sqrt_four_eq_two, Real.sqrt_eq_rpow]
        linarith
      calc
        Real.sqrt (2 * (triDeficit n : ℝ))
          ≤ Real.sqrt (4 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 2)) := Real.sqrt_le_sqrt hle
        _ = 2 * Real.sqrt (((n : ℝ) / 2) ^ ((1 : ℝ) / 2)) := by
          rw [Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
        _ = 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          norm_num
    · have hiter := triDeficit_iterate_le i n
      have hexp : (1 : ℝ) / 2 ^ i ≤ (1 : ℝ) / 4 := by
        have hpow : (4 : ℕ) ≤ 2 ^ i := (by norm_num : 4 = 2 ^ 2) ▸
          Nat.pow_le_pow_right (by norm_num) hi2
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hpow)
      have hpow_le := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp
      have h2le : 2 * (triDeficit^[i] n : ℝ) ≤ 4 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) := by
        linarith
      calc
        Real.sqrt (2 * (triDeficit^[i] n : ℝ))
          ≤ Real.sqrt (4 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) := Real.sqrt_le_sqrt h2le
        _ = 2 * Real.sqrt (((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) := by
          rw [Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
        _ ≤ 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) := by
          have hy : (1 : ℝ) ≤ ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) :=
            Real.one_le_rpow hn_ge1 (by norm_num)
          have hs : Real.sqrt (((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) ≤ ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) := by
            calc
              Real.sqrt (((n : ℝ) / 2) ^ ((1 : ℝ) / 4))
                = (((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
              _ ≤ (((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
              _ = ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) := Real.rpow_one _
          linarith
  linarith

private lemma logb_two_ge_of_pow {y : ℝ} {k : ℕ} (hy : (2 : ℝ) ^ k ≤ y) :
    (k : ℝ) ≤ Real.logb 2 y := by
  have hk : (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [hk]
  exact (Real.logb_le_logb (by norm_num) hpos2 (hpos2.trans_le hy)).mpr hy

private lemma triDeficit_iter_lt_of_x_le {n k : ℕ} {c : ℝ} {B : ℕ} (hn : 4 ≤ n)
    (hx : Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1 < c + (k : ℝ))
    (hc : (2 : ℝ) ^ ((2 : ℝ) ^ (c + 1)) ≤ (B : ℝ) / 2) :
    triDeficit^[k] n < B := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) / 2) := by
    simpa using logb_two_ge_of_pow (k := 1) (by linarith)
  have hx1 : Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) < c + (k : ℝ) + 1 := by linarith
  have hlog2 : Real.logb 2 ((n : ℝ) / 2) < (2 : ℝ) ^ (c + (k : ℝ) + 1) := by
    have hlog_eq : Real.logb 2 ((n : ℝ) / 2) =
        (2 : ℝ) ^ Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    rw [hlog_eq]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hx1
  have hn_lt : (n : ℝ) / 2 < (2 : ℝ) ^ ((2 : ℝ) ^ (c + (k : ℝ) + 1)) := by
    have hn_eq : (n : ℝ) / 2 = (2 : ℝ) ^ Real.logb 2 ((n : ℝ) / 2) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    rw [hn_eq]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog2
  have hpow_lt := Real.rpow_lt_rpow (by positivity) hn_lt (by positivity : (0 : ℝ) < 1 / 2 ^ k)
  have hpow_eq : ((2 : ℝ) ^ ((2 : ℝ) ^ (c + (k : ℝ) + 1))) ^ ((1 : ℝ) / 2 ^ k) =
      (2 : ℝ) ^ ((2 : ℝ) ^ (c + 1)) := by
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    rw [show c + (k : ℝ) + 1 = (c + 1) + (k : ℝ) by ring, Real.rpow_add (by norm_num),
      Real.rpow_natCast]
    field_simp
  have h1 := triDeficit_iterate_le k n
  rw [hpow_eq] at hpow_lt
  have hB : (triDeficit^[k] n : ℝ) < (B : ℝ) := by linarith
  exact_mod_cast hB

/-! ### 4. Proof of Theorem `\ref{myBounds}` Across All Regimes -/

private lemma logb_two_gt_of_pow_lt {q : ℝ} {x : ℝ} (_hq : 0 < q)
    (hpow : (2 : ℝ) ^ q < x) : q < Real.logb 2 x := by
  have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity : 0 < (2 : ℝ) ^ q) hpow
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this

private lemma myBounds_n3_to_n7 {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7) :
    (minPer n : ℝ) ≤ myBoundRhs n ∧ (minComplPer n : ℝ) ≤ myBoundRhs n := by
  have hm := minPer_small_bounds
  have hmc := minComplPer_small_bounds
  rcases eq_or_ne n 3 with rfl | _
  · have hp3 : (minPer 3 : ℝ) ≤ 3 := by exact_mod_cast hm.2.2.2.1.trans (by omega)
    have hq3 : (minComplPer 3 : ℝ) ≤ 3 := by exact_mod_cast hmc.2.2.2.1
    have h7_12 : (7 : ℝ) / 12 < Real.logb 2 ((3 : ℝ) / 2) := by
      refine logb_two_gt_of_pow_lt (by norm_num) ?_
      have h12 : ((2 : ℝ) ^ ((7 : ℝ) / 12)) ^ (12 : ℕ) < (3 / 2 : ℝ) ^ (12 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h12
    have hx : -(9 : ℝ) / 5 < Real.logb 2 (Real.logb 2 ((3 : ℝ) / 2)) - 1 := by
      have hneg : -(4 : ℝ) / 5 < Real.logb 2 (7 / 12) := by
        have hlt : (2 : ℝ) ^ (-(4 : ℝ) / 5) < 7 / 12 := by
          have h5 : ((2 : ℝ) ^ (-(4 : ℝ) / 5)) ^ (5 : ℕ) < (7 / 12 : ℝ) ^ (5 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show -(4 : ℝ) / 5 * (5 : ℕ) = (-4 : ℤ) by norm_num, Real.rpow_intCast]
            norm_num
          exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h5
        have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
      have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h7_12
      linarith
    have hsqrt : (2.4 : ℝ) < Real.sqrt (2 * ((3 : ℕ) : ℝ)) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    rw [sqrt_two_mul_eq_coeff] at hsqrt
    have hrpow : (2 : ℝ) ^ ((3 : ℝ) / 4) * ((3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) < 2.25 := by
      have h4 : ((2 : ℝ) ^ ((3 : ℝ) / 4) * ((3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) <
          (2.25 : ℝ) ^ (4 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h4
    have hprod := mul_lt_mul_of_pos_left hx
      (by positivity : 0 < (2 : ℝ) ^ ((3 : ℝ) / 4) * ((3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) + 1)
    have hrhs : (3 : ℝ) ≤ myBoundRhs 3 := by rw [myBoundRhs]; nlinarith
    exact ⟨hp3.trans hrhs, hq3.trans hrhs⟩
  · rcases eq_or_ne n 4 with rfl | _
    · have hp4 : (minPer 4 : ℝ) ≤ 6 := by exact_mod_cast hm.2.2.2.2.1.trans (by omega)
      have hq4 : (minComplPer 4 : ℝ) ≤ 6 := by exact_mod_cast hmc.2.2.2.2.1
      have hx : Real.logb 2 (Real.logb 2 (((4 : ℕ) : ℝ) / 2)) - 1 = -1 := by
        norm_num [Real.logb_self_eq_one, Real.logb_one]
      have hsqrt : (2.8 : ℝ) < Real.sqrt (2 * ((4 : ℕ) : ℝ)) :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      rw [sqrt_two_mul_eq_coeff] at hsqrt
      have hrpow : (2 : ℝ) ^ ((3 : ℝ) / 4) * ((4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) < 2.4 := by
        have h4 : ((2 : ℝ) ^ ((3 : ℝ) / 4) * ((4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) <
            (2.4 : ℝ) ^ (4 : ℕ) := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          norm_num
        exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h4
      have hrhs : (6 : ℝ) ≤ myBoundRhs 4 := by
        rw [myBoundRhs, hx]
        linarith
      exact ⟨hp4.trans hrhs, hq4.trans hrhs⟩
    · by_cases hn6 : n ≤ 6
      · have h56 : n = 5 ∨ n = 6 := by omega
        have hp : (minPer n : ℝ) ≤ 5 := by
          rcases h56 with rfl | rfl <;> exact_mod_cast (by omega : minPer _ ≤ 5)
        have hq : (minComplPer n : ℝ) ≤ 5 := by
          rcases h56 with rfl | rfl <;> exact_mod_cast (by omega : minComplPer _ ≤ 5)
        have hlog : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) / 2) := by
          have hn2 : (2 : ℝ) ^ (1 : ℕ) ≤ (n : ℝ) / 2 := by
            have : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
            linarith
          simpa using logb_two_ge_of_pow (k := 1) hn2
        have hx : -(1 : ℝ) ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1 := by
          have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hlog
          linarith
        have hsqrt : (3.1 : ℝ) < Real.sqrt (2 * (n : ℝ)) := by
          refine (Real.lt_sqrt (by norm_num)).mpr ?_
          have : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
          linarith
        rw [sqrt_two_mul_eq_coeff] at hsqrt
        have hrpow : (2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) < 2.7 := by
          have h4 : ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) <
              (2.7 : ℝ) ^ (4 : ℕ) := by
            rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)]
            norm_num
            have : (n : ℝ) ≤ 6 := by exact_mod_cast hn6
            linarith
          exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h4
        have hprod := mul_le_mul_of_nonneg_left hx
          (by positivity : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1)
        have hrhs : (5 : ℝ) ≤ myBoundRhs n := by rw [myBoundRhs]; linarith
        exact ⟨hp.trans hrhs, hq.trans hrhs⟩
      · have hn_eq7 : n = 7 := by omega
        subst hn_eq7
        have hp7 : (minPer 7 : ℝ) ≤ 7 := by exact_mod_cast hm.2.2.2.2.2.2.2.1.trans (by omega)
        have hq7 : (minComplPer 7 : ℝ) ≤ 7 := by exact_mod_cast hmc.2.2.2.2.2.2.2.1
        have h32 : (1 : ℝ) / 2 < Real.logb 2 (3 / 2) := by
          refine logb_two_gt_of_pow_lt (by norm_num) ?_
          have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) < (3 / 2 : ℝ) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp hsq
        have h72 : (3 : ℝ) / 2 < Real.logb 2 (((7 : ℕ) : ℝ) / 2) := by
          refine logb_two_gt_of_pow_lt (by norm_num) ?_
          have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) < (((7 : ℕ) : ℝ) / 2) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp hsq
        have hx : -(1 : ℝ) / 2 < Real.logb 2 (Real.logb 2 (((7 : ℕ) : ℝ) / 2)) - 1 := by
          have hlog2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h72
          linarith
        have hsqrt : (3.7 : ℝ) < Real.sqrt (2 * ((7 : ℕ) : ℝ)) :=
          (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        rw [sqrt_two_mul_eq_coeff] at hsqrt
        have hrpow : (2 : ℝ) ^ ((3 : ℝ) / 4) * ((7 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) < 2.8 := by
          have h4 : ((2 : ℝ) ^ ((3 : ℝ) / 4) * ((7 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) <
              (2.8 : ℝ) ^ (4 : ℕ) := by
            rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
            norm_num
          exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h4
        have hprod := mul_lt_mul_of_pos_left hx
          (by positivity : 0 < (2 : ℝ) ^ ((3 : ℝ) / 4) * ((7 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) + 1)
        have hrhs : (7 : ℝ) ≤ myBoundRhs 7 := by rw [myBoundRhs]; linarith
        exact ⟨hp7.trans hrhs, hq7.trans hrhs⟩

private lemma log_factor_nonneg_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    0 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1 := by
  have hn4 : (2 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) / 2 := by
    have : (8 : ℝ) ≤ n := by exact_mod_cast hn
    norm_num; linarith
  have hlog1 : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) / 2) := by
    simpa using logb_two_ge_of_pow (k := 2) hn4
  have hlog2 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) := by
    simpa using logb_two_ge_of_pow (k := 1) (by linarith)
  linarith

private lemma pq_sq_of_tri {n k r pmax qmax : ℕ} (hk : r < k) (hn : n = k * (k + 1) / 2 - r)
    (hq : minComplPer r ≤ qmax) (hp : minPer r ≤ pmax)
    (hb1 : (k + qmax - 7) ^ 2 ≤ 2 * n) (hb2 : (1 + k + pmax - 7) ^ 2 ≤ 2 * n) :
    (minPer n - 7) ^ 2 ≤ 2 * n ∧ (minComplPer n - 7) ^ 2 ≤ 2 * n := by
  have hfg := triCeil_triDeficit_of_sub hk hn
  have hgb := goodUpperBounds n
  rw [hfg.1, hfg.2] at hgb
  exact ⟨(Nat.pow_le_pow_left (by omega) 2).trans hb1,
    (Nat.pow_le_pow_left (by omega) 2).trans hb2⟩

private lemma myBounds_8_to_15 {n : ℕ} (hn8 : 8 ≤ n) (hn15 : n ≤ 15) :
    (minPer n : ℝ) ≤ myBoundRhs n ∧ (minComplPer n : ℝ) ≤ myBoundRhs n := by
  have hx := log_factor_nonneg_of_eight_le hn8
  have hrhs_ge : Real.sqrt (2 * (n : ℝ)) + 7 ≤ myBoundRhs n := by
    rw [myBoundRhs, sqrt_two_mul_eq_coeff]
    have hprod := mul_nonneg
      (by positivity : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) hx
    linarith
  have hpq_sq : (minPer n - 7) ^ 2 ≤ 2 * n ∧ (minComplPer n - 7) ^ 2 ≤ 2 * n := by
    have hm := minPer_small_bounds
    have hmc := minComplPer_small_bounds
    rcases eq_or_ne n 8 with rfl | _
    · have h1 : minPer 8 - 7 = 0 := by omega
      have h2 : minComplPer 8 - 7 = 0 := by omega
      rw [h1, h2]; norm_num
    · rcases eq_or_ne n 9 with rfl | _
      · exact pq_sq_of_tri (k := 4) (r := 1) (pmax := 1) (qmax := 2) (by omega) (by norm_num)
          (by simp) (by simp) (by norm_num) (by norm_num)
      · rcases eq_or_ne n 10 with rfl | _
        · exact pq_sq_of_tri (k := 4) (r := 0) (pmax := 0) (qmax := 0) (by omega) (by norm_num)
            (by simp) (by simp) (by norm_num) (by norm_num)
        · rcases eq_or_ne n 11 with rfl | _
          · exact pq_sq_of_tri (k := 5) (r := 4) (pmax := 4) (qmax := 6) (by omega) (by norm_num)
              hmc.2.2.2.2.1 hm.2.2.2.2.1 (by norm_num) (by norm_num)
          · rcases eq_or_ne n 12 with rfl | _
            · exact pq_sq_of_tri (k := 5) (r := 3) (pmax := 2) (qmax := 3) (by omega) (by norm_num)
                hmc.2.2.2.1 hm.2.2.2.1 (by norm_num) (by norm_num)
            · rcases eq_or_ne n 13 with rfl | _
              · exact pq_sq_of_tri (k := 5) (r := 2) (pmax := 2) (qmax := 4) (by omega)
                  (by norm_num) hmc.2.2.1 hm.2.2.1 (by norm_num) (by norm_num)
              · rcases eq_or_ne n 14 with rfl | _
                · exact pq_sq_of_tri (k := 5) (r := 1) (pmax := 1) (qmax := 2) (by omega)
                    (by norm_num) (by simp) (by simp) (by norm_num) (by norm_num)
                · have h15 : n = 15 := by omega
                  subst h15
                  exact pq_sq_of_tri (k := 5) (r := 0) (pmax := 0) (qmax := 0) (by omega)
                    (by norm_num) (by simp) (by simp) (by norm_num) (by norm_num)
  have hfrom_sq : ∀ m : ℕ, (m - 7) ^ 2 ≤ 2 * n → (m : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) + 7 := by
    intro m hm
    by_cases hm7 : m ≤ 7
    · have : (m : ℝ) ≤ 7 := by exact_mod_cast hm7
      linarith [Real.sqrt_nonneg (2 * (n : ℝ))]
    · have hreal : ((m - 7 : ℕ) : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by exact_mod_cast hm
      have hsqrt := Real.le_sqrt_of_sq_le hreal
      have hm_eq : (m : ℝ) = ((m - 7 : ℕ) : ℝ) + 7 := by
        exact_mod_cast (Nat.sub_add_cancel (by omega : 7 ≤ m)).symm
      linarith
  exact ⟨(hfrom_sq _ hpq_sq.1).trans hrhs_ge, (hfrom_sq _ hpq_sq.2).trans hrhs_ge⟩

private lemma myBounds_16_to_63 {n : ℕ} (hn16 : 16 ≤ n) (hn63 : n ≤ 63) :
    (minPer n : ℝ) ≤ myBoundRhs n ∧ (minComplPer n : ℝ) ≤ myBoundRhs n := by
  have htri11 : triCeil n ≤ 11 := triCeil_le_iff.mpr (by omega)
  have hg10 : triDeficit n ≤ 10 := by
    have := triDeficit_lt_triCeil (by omega : 1 ≤ n)
    omega
  have hg_bounds := minPer_and_minComplPer_le_seven_of_le_ten hg10
  have hgb := goodUpperBounds n
  have hup_f : (minPer n : ℝ) ≤ (triCeil n : ℝ) + 7 ∧
      (minComplPer n : ℝ) ≤ (triCeil n : ℝ) + 8 := by
    constructor <;> exact_mod_cast (by omega : _ ≤ _)
  have htri_lt := triCeil_lt_sqrt_add_half n
  have hx_gt : (1 : ℝ) / 2 < Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1 := by
    have hn8 : (2 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) / 2 := by
      have : (16 : ℝ) ≤ n := by exact_mod_cast hn16
      norm_num; linarith
    have hlog1 : (3 : ℝ) ≤ Real.logb 2 ((n : ℝ) / 2) := by
      simpa using logb_two_ge_of_pow (k := 3) hn8
    have hlog3 : (3 : ℝ) / 2 < Real.logb 2 3 := by
      refine logb_two_gt_of_pow_lt (by norm_num) ?_
      have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp hsq
    have hlog2 : Real.logb 2 3 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) :=
      (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr hlog1
    linarith
  have hrpow : (3 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h4 : (3 : ℝ) ^ (4 : ℕ) <
        ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 4)) 4,
        ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)]
      norm_num
      have : (16 : ℝ) ≤ n := by exact_mod_cast hn16
      linarith
    exact (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).mp h4
  have hprod : (2 : ℝ) < ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
      (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) := by
    nlinarith
  have hrhs_ge : (triCeil n : ℝ) + 8 ≤ myBoundRhs n := by
    rw [myBoundRhs, ← sqrt_two_mul_eq_coeff]
    linarith
  exact ⟨(by linarith : (minPer n : ℝ) ≤ (triCeil n : ℝ) + 8).trans hrhs_ge,
    hup_f.2.trans hrhs_ge⟩

private lemma myBounds_64_to_1081 {n : ℕ} (hn64 : 64 ≤ n) (hn1081 : n ≤ 1081) :
    (minPer n : ℝ) ≤ myBoundRhs n ∧ (minComplPer n : ℝ) ≤ myBoundRhs n := by
  have hf : triCeil n ≤ 46 := triCeil_le_iff.mpr (by omega)
  have hg1 : triDeficit n ≤ 45 := by
    have := triDeficit_lt_triCeil (by omega : 1 ≤ n)
    omega
  have hfg1 : triCeil (triDeficit n) ≤ 9 := triCeil_le_iff.mpr (by omega)
  have hg2_le : triDeficit^[2] n ≤ 8 := by
    rw [Function.iterate_succ_apply, Function.iterate_one]
    by_cases h0 : triDeficit n = 0
    · simp [h0]
    · have := triDeficit_lt_triCeil (by omega : 1 ≤ triDeficit n)
      omega
  have hsmall_p := minPer_le_seven_of_le_eight hg2_le
  have hsmall_q := minComplPer_le_seven_of_le_eight hg2_le
  have h2step := twoStep_upper n
  have htri0 := triCeil_lt_sqrt_add_half n
  have htri1 := triCeil_triDeficit_iter_bound (i := 1) (n := n) le_rfl (by omega)
  rw [Function.iterate_one] at htri1
  have hlin_p : (minPer n : ℝ) <
      Real.sqrt (2 * (n : ℝ)) + 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 9 := by
    have hnat : (minPer n : ℝ) ≤ 1 + (triCeil n : ℝ) + (triCeil (triDeficit n) : ℝ) + 7 := by
      exact_mod_cast (by omega : minPer n ≤ 1 + triCeil n + triCeil (triDeficit n) + 7)
    linarith
  have hlin_q : (minComplPer n : ℝ) <
      Real.sqrt (2 * (n : ℝ)) + 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 9 := by
    have hnat : (minComplPer n : ℝ) ≤
        1 + (triCeil n : ℝ) + (triCeil (triDeficit n) : ℝ) + 7 := by
      exact_mod_cast (by omega : minComplPer n ≤ 1 + triCeil n + triCeil (triDeficit n) + 7)
    linarith
  have hx_ge : (5 : ℝ) / 4 < Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1 := by
    have hn32 : (2 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) / 2 := by
      have : (64 : ℝ) ≤ n := by exact_mod_cast hn64
      norm_num; linarith
    have hlog1 : (5 : ℝ) ≤ Real.logb 2 ((n : ℝ) / 2) := by
      simpa using logb_two_ge_of_pow (k := 5) hn32
    have hlog5 : (9 : ℝ) / 4 < Real.logb 2 5 := by
      refine logb_two_gt_of_pow_lt (by norm_num) ?_
      have h4 : ((2 : ℝ) ^ ((9 : ℝ) / 4)) ^ (4 : ℕ) < (5 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h4
    have hlog2 : Real.logb 2 5 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) :=
      (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr hlog1
    linarith
  have hrpow_ge : (4.7 : ℝ) < 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) := by
    have h4 : (4.7 : ℝ) ^ (4 : ℕ) < (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by positivity)]
      norm_num
      have : (64 : ℝ) ≤ n := by exact_mod_cast hn64
      linarith
    exact (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).mp h4
  have hmargin : 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 9 ≤
      (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1) *
        (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) + 7 := by
    nlinarith
  have hrhs_ge : Real.sqrt (2 * (n : ℝ)) + 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 9 ≤
      myBoundRhs n := by
    rw [myBoundRhs, sqrt_two_mul_eq_coeff, two_rpow_three_fourths_mul_eq]
    linarith
  exact ⟨hlin_p.le.trans hrhs_ge, hlin_q.le.trans hrhs_ge⟩

private lemma myBounds_1082_to_131071 {n : ℕ} (hn1082 : 1082 ≤ n) (hn_hi : n ≤ 131071) :
    (minPer n : ℝ) ≤ myBoundRhs n ∧ (minComplPer n : ℝ) ≤ myBoundRhs n := by
  have hf : triCeil n ≤ 512 := triCeil_le_iff.mpr (by omega)
  have hg1 : triDeficit n ≤ 511 := by
    have := triDeficit_lt_triCeil (by omega : 1 ≤ n)
    omega
  have hfg1 : triCeil (triDeficit n) ≤ 32 := triCeil_le_iff.mpr (by omega)
  have hg2_le : triDeficit^[2] n ≤ 31 := by
    rw [Function.iterate_succ_apply, Function.iterate_one]
    by_cases h0 : triDeficit n = 0
    · simp [h0]
    · have := triDeficit_lt_triCeil (by omega : 1 ≤ triDeficit n)
      omega
  have hsmall := minPer_and_minComplPer_le_fifteen_of_le_31 hg2_le
  have h2step := twoStep_upper n
  have htri0 := triCeil_lt_sqrt_add_half n
  have htri1 := triCeil_triDeficit_iter_bound (i := 1) (n := n) le_rfl (by omega)
  rw [Function.iterate_one] at htri1
  have hlin_p : (minPer n : ℝ) <
      Real.sqrt (2 * (n : ℝ)) + 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 17 := by
    have hnat : (minPer n : ℝ) ≤ 1 + (triCeil n : ℝ) + (triCeil (triDeficit n) : ℝ) + 15 := by
      exact_mod_cast (by omega : minPer n ≤ 1 + triCeil n + triCeil (triDeficit n) + 15)
    linarith
  have hlin_q : (minComplPer n : ℝ) <
      Real.sqrt (2 * (n : ℝ)) + 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 17 := by
    have hnat : (minComplPer n : ℝ) ≤
        1 + (triCeil n : ℝ) + (triCeil (triDeficit n) : ℝ) + 15 := by
      exact_mod_cast (by omega : minComplPer n ≤ 1 + triCeil n + triCeil (triDeficit n) + 15)
    linarith
  have hx_gt : (13 : ℝ) / 6 < Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1 := by
    have hn512 : (2 : ℝ) ^ (9 : ℕ) < (n : ℝ) / 2 := by
      have : (1082 : ℝ) ≤ n := by exact_mod_cast hn1082
      norm_num; linarith
    have hlog1 : (9 : ℝ) < Real.logb 2 ((n : ℝ) / 2) := by
      have h9 : (9 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (9 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
      rw [h9]
      exact Real.logb_lt_logb (by norm_num) (by positivity) hn512
    have hlog9 : (19 : ℝ) / 6 < Real.logb 2 9 := by
      refine logb_two_gt_of_pow_lt (by norm_num) ?_
      have h6 : ((2 : ℝ) ^ ((19 : ℝ) / 6)) ^ (6 : ℕ) < (9 : ℝ) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h6
    have hlog2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hlog1
    linarith
  have hrpow_ge : (6.8 : ℝ) < 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) := by
    have h4 : (6.8 : ℝ) ^ (4 : ℕ) < (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by positivity)]
      norm_num
      have : (1082 : ℝ) ≤ n := by exact_mod_cast hn1082
      linarith
    exact (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).mp h4
  have hmargin : 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 17 ≤
      (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1) *
        (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) + 7 := by
    nlinarith
  have hrhs_ge : Real.sqrt (2 * (n : ℝ)) + 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 17 ≤
      myBoundRhs n := by
    rw [myBoundRhs, sqrt_two_mul_eq_coeff, two_rpow_three_fourths_mul_eq]
    linarith
  exact ⟨hlin_p.le.trans hrhs_ge, hlin_q.le.trans hrhs_ge⟩

private lemma sum_range_split_last {M : ℕ} (hM : 2 ≤ M) (a : ℕ → ℝ) :
    ∑ i ∈ Finset.range M, a i =
      a 0 + ∑ i ∈ Finset.range (M - 2), a (i + 1) + a (M - 1) := by
  have hm_eq : M = (M - 1) + 1 := by omega
  have hm1_eq : M - 1 = (M - 2) + 1 := by omega
  conv_lhs => rw [hm_eq, Finset.sum_range_succ, hm1_eq, Finset.sum_range_succ']
  rw [← hm1_eq]
  ring_nf

private lemma myBounds_large_even {n L : ℕ} (hn : 131072 ≤ n) (hL2 : 2 ≤ L)
    (h2L_le_x : ((2 * L : ℕ) : ℝ) ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1)
    (hx_lt : Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1 < ((2 * L : ℕ) : ℝ) + 1)
    (hr_ge : (16 : ℝ) ≤ ((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) :
    (minPer n : ℝ) ≤ myBoundRhs n ∧ (minComplPer n : ℝ) ≤ myBoundRhs n := by
  let x := Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1
  have hg_last : triDeficit^[2 * L] n < 32 := by
    refine triDeficit_iter_lt_of_x_le (c := 1) (B := 32) (by omega) ?_ (by norm_num)
    exact hx_lt.trans_le (by linarith)
  have hg_prev : triDeficit^[2 * L - 1] n < 512 := by
    refine triDeficit_iter_lt_of_x_le (c := 2) (B := 512) (by omega) ?_ (by norm_num)
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * L), Nat.cast_one]
    exact hx_lt.trans_le (by linarith)
  have hf_prev : triCeil (triDeficit^[2 * L - 1] n) ≤ 32 := triCeil_le_iff.mpr (by omega)
  have hsmall := minPer_and_minComplPer_le_fifteen_of_le_31 (by omega : triDeficit^[2 * L] n ≤ 31)
  have hsum_split := sum_range_split_last (M := 2 * L) (by omega)
    (fun i ↦ (triCeil (triDeficit^[i] n) : ℝ))
  have hmid_le : ∑ i ∈ Finset.range (2 * L - 2), (triCeil (triDeficit^[i + 1] n) : ℝ) ≤
      ((2 * L - 2 : ℕ) : ℝ) * (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1 / 2) := by
    calc
      ∑ i ∈ Finset.range (2 * L - 2), (triCeil (triDeficit^[i + 1] n) : ℝ)
        ≤ ∑ _i ∈ Finset.range (2 * L - 2), (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1 / 2) :=
          Finset.sum_le_sum fun i _ ↦
            (triCeil_triDeficit_iter_bound (by omega) (by omega)).le
      _ = ((2 * L - 2 : ℕ) : ℝ) * (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1 / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htri0 := triCeil_lt_sqrt_add_half n
  have hcore : (L : ℝ) + 15 + ∑ i ∈ Finset.range (2 * L), (triCeil (triDeficit^[i] n) : ℝ) ≤
      Real.sqrt (2 * (n : ℝ)) + (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1) * x + 7 := by
    rw [hsum_split]
    simp only [Function.iterate_zero, id_eq]
    have hcast_mid : ((2 * L - 2 : ℕ) : ℝ) = 2 * (L : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hf_prev_r : (triCeil (triDeficit^[2 * L - 1] n) : ℝ) ≤ 32 := by exact_mod_cast hf_prev
    have h2Lx : 2 * (L : ℝ) ≤ x := by simpa using h2L_le_x
    have hr_nn : 0 ≤ ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) := by positivity
    rw [hcast_mid] at hmid_le
    have hineq1 : (L : ℝ) + 15 + (Real.sqrt (2 * (n : ℝ)) + 1 / 2) +
        (2 * (L : ℝ) - 2) * (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1 / 2) + 32 ≤
        Real.sqrt (2 * (n : ℝ)) + 2 * (L : ℝ) + 46.5 +
          (2 * (L : ℝ) - 2) * (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) := by
      ring_nf; linarith
    have hineq2 : 2 * (L : ℝ) + 46.5 + (2 * (L : ℝ) - 2) * (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) ≤
        x + 7 + (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) * x := by
      have hstep : 4 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) ≥ 64 := by linarith
      nlinarith
    linarith
  have hup_p := minPer_le_iterate n L
  have hup_q := minComplPer_le_iterate n L
  have hp_real : (minPer n : ℝ) ≤ (L : ℝ) + 15 +
      ∑ i ∈ Finset.range (2 * L), (triCeil (triDeficit^[i] n) : ℝ) := by
    exact_mod_cast
      (by omega : minPer n ≤ L + 15 + ∑ i ∈ Finset.range (2 * L), triCeil (triDeficit^[i] n))
  have hq_real : (minComplPer n : ℝ) ≤ (L : ℝ) + 15 +
      ∑ i ∈ Finset.range (2 * L), (triCeil (triDeficit^[i] n) : ℝ) := by
    exact_mod_cast
      (by omega : minComplPer n ≤ L + 15 + ∑ i ∈ Finset.range (2 * L), triCeil (triDeficit^[i] n))
  have hrhs_eq : myBoundRhs n = Real.sqrt (2 * (n : ℝ)) +
      (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1) * x + 7 := by
    rw [myBoundRhs, sqrt_two_mul_eq_coeff, two_rpow_three_fourths_mul_eq]
  rw [hrhs_eq]
  exact ⟨hp_real.trans hcore, hq_real.trans hcore⟩

private lemma myBounds_large_odd {n L : ℕ} (hn : 131072 ≤ n) (hL1 : 1 ≤ L)
    (h2L1_le_x : ((2 * L + 1 : ℕ) : ℝ) ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1)
    (hx_lt : Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1 < ((2 * L + 1 : ℕ) : ℝ) + 1)
    (hr_ge : (16 : ℝ) ≤ ((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) :
    (minPer n : ℝ) ≤ myBoundRhs n ∧ (minComplPer n : ℝ) ≤ myBoundRhs n := by
  let x := Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1
  have hg_last : triDeficit^[2 * (L + 1)] n < 8 := by
    refine triDeficit_iter_lt_of_x_le (c := 0) (B := 8) (by omega) ?_ (by norm_num)
    exact hx_lt.trans_le (by push_cast; linarith)
  have hg_prev1 : triDeficit^[2 * L + 1] n < 32 := by
    refine triDeficit_iter_lt_of_x_le (c := 1) (B := 32) (by omega) ?_ (by norm_num)
    exact hx_lt.trans_le (by push_cast; linarith)
  have hg_prev0 : triDeficit^[2 * L] n < 512 := by
    refine triDeficit_iter_lt_of_x_le (c := 2) (B := 512) (by omega) ?_ (by norm_num)
    exact hx_lt.trans_le (by push_cast; linarith)
  have hf_prev1 : triCeil (triDeficit^[2 * L + 1] n) ≤ 8 := triCeil_le_iff.mpr (by omega)
  have hf_prev0 : triCeil (triDeficit^[2 * L] n) ≤ 32 := triCeil_le_iff.mpr (by omega)
  have hsmall_p := minPer_le_seven_of_le_eight (by omega : triDeficit^[2 * (L + 1)] n ≤ 8)
  have hsmall_q := minComplPer_le_seven_of_le_eight (by omega : triDeficit^[2 * (L + 1)] n ≤ 8)
  have hsum_split : ∑ i ∈ Finset.range (2 * (L + 1)), (triCeil (triDeficit^[i] n) : ℝ) =
      (triCeil n : ℝ) +
        ∑ i ∈ Finset.range (2 * L - 1), (triCeil (triDeficit^[i + 1] n) : ℝ) +
        (triCeil (triDeficit^[2 * L] n) : ℝ) +
        (triCeil (triDeficit^[2 * L + 1] n) : ℝ) := by
    rw [show 2 * (L + 1) = (2 * L + 1) + 1 by ring, Finset.sum_range_succ,
      sum_range_split_last (M := 2 * L + 1) (by omega)]
    simp only [Function.iterate_zero, id_eq, show 2 * L + 1 - 2 = 2 * L - 1 by omega,
      show 2 * L + 1 - 1 = 2 * L by omega]
  have hmid_le : ∑ i ∈ Finset.range (2 * L - 1), (triCeil (triDeficit^[i + 1] n) : ℝ) ≤
      ((2 * L - 1 : ℕ) : ℝ) * (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1 / 2) := by
    calc
      ∑ i ∈ Finset.range (2 * L - 1), (triCeil (triDeficit^[i + 1] n) : ℝ)
        ≤ ∑ _i ∈ Finset.range (2 * L - 1), (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1 / 2) :=
          Finset.sum_le_sum fun i _ ↦
            (triCeil_triDeficit_iter_bound (by omega) (by omega)).le
      _ = ((2 * L - 1 : ℕ) : ℝ) * (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1 / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htri0 := triCeil_lt_sqrt_add_half n
  have hcore : ((L + 1 : ℕ) : ℝ) + 7 +
        ∑ i ∈ Finset.range (2 * (L + 1)), (triCeil (triDeficit^[i] n) : ℝ) ≤
      Real.sqrt (2 * (n : ℝ)) + (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1) * x + 7 := by
    rw [hsum_split]
    have hcast_mid : ((2 * L - 1 : ℕ) : ℝ) = 2 * (L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hf0_r : (triCeil (triDeficit^[2 * L] n) : ℝ) ≤ 32 := by exact_mod_cast hf_prev0
    have hf1_r : (triCeil (triDeficit^[2 * L + 1] n) : ℝ) ≤ 8 := by exact_mod_cast hf_prev1
    have h2L1x : 2 * (L : ℝ) + 1 ≤ x := by simpa using h2L1_le_x
    have hr_nn : 0 ≤ ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) := by positivity
    rw [hcast_mid] at hmid_le
    have hineq1 : (L : ℝ) + 1 + 7 + (Real.sqrt (2 * (n : ℝ)) + 1 / 2) +
        (2 * (L : ℝ) - 1) * (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1 / 2) + 32 + 8 ≤
        Real.sqrt (2 * (n : ℝ)) + (2 * (L : ℝ) + 1) + 47 +
          (2 * (L : ℝ) - 1) * (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) := by
      ring_nf; linarith
    have hineq2 : (2 * (L : ℝ) + 1) + 47 +
        (2 * (L : ℝ) - 1) * (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) ≤
        x + 7 + (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4)) * x := by
      have hstep : 4 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) ≥ 64 := by linarith
      nlinarith
    push_cast
    linarith
  have hup_p := minPer_le_iterate n (L + 1)
  have hup_q := minComplPer_le_iterate n (L + 1)
  have hp_real : (minPer n : ℝ) ≤ ((L + 1 : ℕ) : ℝ) + 7 +
      ∑ i ∈ Finset.range (2 * (L + 1)), (triCeil (triDeficit^[i] n) : ℝ) := by
    exact_mod_cast (by
      omega :
        minPer n ≤ (L + 1) + 7 + ∑ i ∈ Finset.range (2 * (L + 1)), triCeil (triDeficit^[i] n))
  have hq_real : (minComplPer n : ℝ) ≤ ((L + 1 : ℕ) : ℝ) + 7 +
      ∑ i ∈ Finset.range (2 * (L + 1)), (triCeil (triDeficit^[i] n) : ℝ) := by
    exact_mod_cast (by
      omega :
        minComplPer n ≤ (L + 1) + 7 + ∑ i ∈ Finset.range (2 * (L + 1)), triCeil (triDeficit^[i] n))
  have hrhs_eq : myBoundRhs n = Real.sqrt (2 * (n : ℝ)) +
      (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) + 1) * x + 7 := by
    rw [myBoundRhs, sqrt_two_mul_eq_coeff, two_rpow_three_fourths_mul_eq]
  rw [hrhs_eq]
  exact ⟨hp_real.trans hcore, hq_real.trans hcore⟩

private lemma myBounds_large {n : ℕ} (hn : 131072 ≤ n) :
    (minPer n : ℝ) ≤ myBoundRhs n ∧ (minComplPer n : ℝ) ≤ myBoundRhs n := by
  let x := Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1
  have hx_ge3 : 3 ≤ x := by
    have hn_ge : (2 : ℝ) ^ (16 : ℕ) ≤ (n : ℝ) / 2 := by
      have : (131072 : ℝ) ≤ n := by exact_mod_cast hn
      norm_num; linarith
    have hlog1 : (16 : ℝ) ≤ Real.logb 2 ((n : ℝ) / 2) := by
      simpa using logb_two_ge_of_pow (k := 16) hn_ge
    have hlog2 : (4 : ℝ) ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) := by
      simpa using logb_two_ge_of_pow (k := 4) (by norm_num; linarith)
    change 3 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1
    linarith
  have hr_ge : (16 : ℝ) ≤ ((n : ℝ) / 2) ^ ((1 : ℝ) / 4) := by
    have hn_ge : (16 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) / 2 := by
      have : (131072 : ℝ) ≤ n := by exact_mod_cast hn
      norm_num; linarith
    have h4 := Real.rpow_le_rpow (by positivity) hn_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hpow : ((16 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [hpow] at h4
  let k : ℕ := ⌊x⌋.toNat
  have hk_cast : (k : ℝ) = (⌊x⌋ : ℝ) := by
    have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr (by linarith)
    exact_mod_cast Int.toNat_of_nonneg h0
  have hk_le : (k : ℝ) ≤ x := hk_cast ▸ Int.floor_le x
  have hx_lt_k1 : x < (k : ℝ) + 1 := hk_cast ▸ Int.lt_floor_add_one x
  have hk_ge3 : 3 ≤ k := by
    have hle : (3 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx_ge3)
    omega
  rcases Nat.even_or_odd k with ⟨L, hL⟩ | ⟨L, hL⟩
  · have hL2 : 2 ≤ L := by omega
    have h2L : (k : ℝ) = ((2 * L : ℕ) : ℝ) := by exact_mod_cast (by omega : k = 2 * L)
    exact myBounds_large_even hn hL2 (h2L ▸ hk_le) (h2L ▸ hx_lt_k1) hr_ge
  · have hL1 : 1 ≤ L := by omega
    have h2L1 : (k : ℝ) = ((2 * L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k = 2 * L + 1)
    exact myBounds_large_odd hn hL1 (h2L1 ▸ hk_le) (h2L1 ▸ hx_lt_k1) hr_ge

private lemma myBounds_upper {n : ℕ} (hn : 2 < n) :
    (minPer n : ℝ) ≤ myBoundRhs n ∧ (minComplPer n : ℝ) ≤ myBoundRhs n := by
  by_cases h7 : n ≤ 7
  · exact myBounds_n3_to_n7 hn h7
  · by_cases h15 : n ≤ 15
    · exact myBounds_8_to_15 (by omega) h15
    · by_cases h63 : n ≤ 63
      · exact myBounds_16_to_63 (by omega) h63
      · by_cases h1081 : n ≤ 1081
        · exact myBounds_64_to_1081 (by omega) h1081
        · by_cases h131k : n ≤ 131071
          · exact myBounds_1082_to_131071 (by omega) h131k
          · exact myBounds_large (by omega)

/-! ### 5. Asymptotic Equivalence and Theorem `\ref{theirResult}` -/

private lemma tendsto_error_div_sqrt_two_mul_zero :
    Filter.Tendsto
      (fun n : ℕ ↦
        (((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
            (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) + 7) /
          (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)))
      Filter.atTop (nhds 0) := by
  have hlog_littleO : (fun x : ℝ ↦ Real.log x) =o[Filter.atTop] fun x ↦ x ^ ((1 : ℝ) / 4) := by
    have h1 : (fun x : ℝ ↦ Real.log x) =O[Filter.atTop] fun x ↦ ((1 : ℝ) / 4) * Real.log x :=
      Asymptotics.isBigO_self_const_mul (by norm_num) _ _
    have h2 : (fun x : ℝ ↦ ((1 : ℝ) / 4) * Real.log x) =ᶠ[Filter.atTop]
        fun x ↦ Real.log (x ^ ((1 : ℝ) / 4)) := by
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      rw [Real.log_rpow hx]
    have h3 : (fun x : ℝ ↦ Real.log (x ^ ((1 : ℝ) / 4))) =o[Filter.atTop]
        fun x ↦ x ^ ((1 : ℝ) / 4) :=
      Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_rpow_atTop (by norm_num))
    exact h1.trans_eventuallyEq h2 |>.trans_isLittleO h3
  have hlog_tend : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 4))
      Filter.atTop (nhds 0) :=
    hlog_littleO.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      |(((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
          (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) + 7) /
        (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2))| ≤
        6 * (Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 4)) := by
    filter_upwards [Filter.eventually_ge_atTop 81] with n hn
    have hnR : (81 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
      have hexp : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
      have hhalf : (1 : ℝ) / 2 = Real.log (Real.sqrt (Real.exp 1)) := by
        rw [Real.log_sqrt (Real.exp_pos 1).le, Real.log_exp]
      have hsq : Real.sqrt (Real.exp 1) < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      linarith [Real.log_lt_log (by positivity) hsq]
    have hlog_n_ge : (3 : ℝ) ≤ Real.log (n : ℝ) := by
      have hexp : Real.exp 3 ≤ (n : ℝ) := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        have h1pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
        have h9 : Real.exp 1 * Real.exp 1 < 9 := by nlinarith
        have h27 : Real.exp 1 * Real.exp 1 * Real.exp 1 < 27 := by nlinarith
        linarith
      rw [← Real.log_exp 3]
      exact Real.log_le_log (Real.exp_pos 3) hexp
    have hlogb1_le : Real.logb 2 ((n : ℝ) / 2) ≤ (n : ℝ) := by
      have hsub : Real.logb 2 ((n : ℝ) / 2) = Real.log ((n : ℝ) / 2) / Real.log 2 := rfl
      have hle : Real.log ((n : ℝ) / 2) ≤ (n : ℝ) / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      rw [hsub, div_le_iff₀ hlog2_pos]
      nlinarith
    have hlogb1_pos : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) / 2) := by
      simpa using logb_two_ge_of_pow (k := 2) (by norm_num; linarith)
    have hlogb2_nonneg : 0 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1 :=
      log_factor_nonneg_of_eight_le (by omega)
    have hlogb2_le : Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1 ≤ 2 * Real.log (n : ℝ) := by
      have h1 : Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) ≤ Real.logb 2 (n : ℝ) :=
        (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr hlogb1_le
      have hdiv : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]
        nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ n)]
      change Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1 ≤ 2 * Real.log (n : ℝ)
      have h2 : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
      linarith
    have hn14_ge3 : (3 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have h4 : (3 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by norm_num; linarith
      have hr := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hpow : ((3 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rwa [hpow] at hr
    have hnum_nn : 0 ≤ ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
        (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) + 7 := by
      have hmul := mul_nonneg (by
        positivity : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) hlogb2_nonneg
      linarith
    have hden_pos : 0 < Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    rw [abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
    have hsqrt2_ge : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h234_lt : (2 : ℝ) ^ ((3 : ℝ) / 4) < 2 := by
      have h4 : ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) < (2 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h4
    have hnum_le : ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
        (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) + 7 ≤
        6 * ((n : ℝ) ^ ((1 : ℝ) / 4) * Real.log (n : ℝ)) := by
      have hc1 : (2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1 ≤
          2.5 * (n : ℝ) ^ ((1 : ℝ) / 4) := by nlinarith
      have hc2 : ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
          (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) ≤
          5 * ((n : ℝ) ^ ((1 : ℝ) / 4) * Real.log (n : ℝ)) := by
        calc
          ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
              (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1)
            ≤ (2.5 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (2 * Real.log (n : ℝ)) :=
              mul_le_mul hc1 hlogb2_le hlogb2_nonneg (by positivity)
          _ = 5 * ((n : ℝ) ^ ((1 : ℝ) / 4) * Real.log (n : ℝ)) := by ring
      have hc3 : (7 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * Real.log (n : ℝ) := by nlinarith
      linarith
    have hsqrt_eq : (n : ℝ) ^ ((1 : ℝ) / 2) =
        (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc
      (((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
          (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) + 7) /
        (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2))
        ≤ (6 * ((n : ℝ) ^ ((1 : ℝ) / 4) * Real.log (n : ℝ))) /
            (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ (6 * ((n : ℝ) ^ ((1 : ℝ) / 4) * Real.log (n : ℝ))) /
            (1 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4))) := by
          rw [← hsqrt_eq]
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul_of_nonneg_right hsqrt2_ge.le (by positivity)
      _ = 6 * (Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 4)) := by
          have hn14_ne : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
          field_simp [hn14_ne]
  refine squeeze_zero_norm' ?_ (by simpa using hlog_tend.const_mul 6)
  filter_upwards [hbound] with n hn
  simpa only [Real.norm_eq_abs, one_div] using hn

private lemma tendsto_half_div_sqrt_two_mul_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ (1 / 2 : ℝ) / (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)))
      Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop <| Filter.Tendsto.const_mul_atTop (by positivity)
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)

private lemma tendsto_myBoundRhs_div :
    Filter.Tendsto (fun n : ℕ ↦ myBoundRhs n / (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)))
      Filter.atTop (nhds 1) := by
  have hadd := tendsto_const_nhds (x := (1 : ℝ)).add tendsto_error_div_sqrt_two_mul_zero
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hden : Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  rw [myBoundRhs]
  field_simp [hden]
  ring

/-- Convergence $P(n) / (\sqrt{2} n^{1/2}) \to 1$ as $n \to \infty$. -/
theorem tendsto_minPer_div_sqrt_two_mul :
    Filter.Tendsto (fun n : ℕ ↦ (minPer n : ℝ) / (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)))
      Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto
      (fun n : ℕ ↦
        (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) - 1 / 2) /
          (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)))
      Filter.atTop (nhds 1) := by
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_half_div_sqrt_two_mul_zero
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hden : Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
    field_simp [hden]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_myBoundRhs_div ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (lowerBoundForP_le hn) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    exact div_le_div_of_nonneg_right (myBounds_upper hn).1 (by positivity)

/-- Convergence $Q(n) / (\sqrt{2} n^{1/2}) \to 1$ as $n \to \infty$. -/
theorem tendsto_minComplPer_div_sqrt_two_mul :
    Filter.Tendsto (fun n : ℕ ↦ (minComplPer n : ℝ) / (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)))
      Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto
      (fun n : ℕ ↦
        (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) + 1 / 2) /
          (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)))
      Filter.atTop (nhds 1) := by
    have hadd := tendsto_const_nhds (x := (1 : ℝ)).add tendsto_half_div_sqrt_two_mul_zero
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hden : Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
    field_simp [hden]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_myBoundRhs_div ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (lowerBoundForQ_le hn) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    exact div_le_div_of_nonneg_right (myBounds_upper hn).2 (by positivity)

/-- Asymptotic equivalence $P(n) \sim \sqrt{2} n^{1/2}$ as $n \to \infty$. -/
theorem minPer_isEquivalent_sqrt_two_mul :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (minPer n : ℝ))
      (fun n : ℕ ↦ Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr tendsto_minPer_div_sqrt_two_mul
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  positivity

/-- Asymptotic equivalence $Q(n) \sim \sqrt{2} n^{1/2}$ as $n \to \infty$. -/
theorem minComplPer_isEquivalent_sqrt_two_mul :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (minComplPer n : ℝ))
      (fun n : ℕ ↦ Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr tendsto_minComplPer_div_sqrt_two_mul
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  positivity

/-- Asymptotic equivalences `P(n) ~ √2 n^{1/2}` and `Q(n) ~ √2 n^{1/2}` as `n → ∞`, together with
two-sided explicit bounds for all `n > 2`:
`√2 n^{1/2} - 1/2 < P(n) ≤ √2 n^{1/2} + (2^{3/4} n^{1/4} + 1)[log₂ log₂(n/2) - 1] + 7` and
`√2 n^{1/2} + 1/2 < Q(n) ≤ √2 n^{1/2} + (2^{3/4} n^{1/4} + 1)[log₂ log₂(n/2) - 1] + 7`. -/
theorem myBounds :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (minPer n : ℝ))
        (fun n : ℕ ↦ Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (minComplPer n : ℝ))
        (fun n : ℕ ↦ Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) ∧
      ∀ n : ℕ, 2 < n →
        (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) - 1 / 2 < (minPer n : ℝ) ∧
          (minPer n : ℝ) ≤
            Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) +
              ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
                (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) + 7) ∧
        (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) + 1 / 2 < (minComplPer n : ℝ) ∧
          (minComplPer n : ℝ) ≤
            Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) +
              ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
                (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) + 7) := by
  refine ⟨minPer_isEquivalent_sqrt_two_mul, minComplPer_isEquivalent_sqrt_two_mul, fun n hn ↦ ?_⟩
  have hup := myBounds_upper hn
  exact ⟨⟨lowerBoundForP (by omega), hup.1⟩, ⟨lowerBoundForQ (by omega), hup.2⟩⟩

/-- Two-sided iterated-logarithm bounds for `minPer n` valid for all `n ≥ 2` (where
`0 < log₂ n` places `log₂ n` in the real domain `(0, ∞)` of the outer `log₂`):
`√2 n^{1/2} - 1/2 < P(n) < √2 n^{1/2} + (2 n^{1/4} + 8) log₂ (log₂ n) + 58`. -/
theorem theirBounds {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) - 1 / 2 < (minPer n : ℝ) ∧
      (minPer n : ℝ) <
        Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) +
          (2 * (n : ℝ) ^ ((1 : ℝ) / 4) + 8) * Real.logb 2 (Real.logb 2 (n : ℝ)) + 58 := by
  refine ⟨lowerBoundForP (by omega), ?_⟩
  rcases lt_or_eq_of_le hn with h2lt | rfl
  · have hn3 : 2 < n := by omega
    have hmy := (myBounds_upper hn3).1
    rw [myBoundRhs] at hmy
    have h234_lt2 : (2 : ℝ) ^ ((3 : ℝ) / 4) < 2 := by
      have h4 : ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) < (2 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h4
    have hc_le : (2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1 ≤
        2 * (n : ℝ) ^ ((1 : ℝ) / 4) + 8 := by
      have : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      nlinarith
    have hlog1 : Real.logb 2 ((n : ℝ) / 2) < Real.logb 2 (n : ℝ) := by
      have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      exact Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
    have hpos_half : 0 < Real.logb 2 ((n : ℝ) / 2) := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      rw [← Real.logb_one (b := 2)]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) (by linarith)
    have hlogb_half_lt : Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1 <
        Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos_half hlog1
      linarith
    have hlog2_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      have h1 : (1 : ℝ) < Real.logb 2 (n : ℝ) := by
        have h21 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn3
        have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h21
        rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this
      rw [← Real.logb_one (b := 2)]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) h1
    have hprod_le : ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
          (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) <
        (2 * (n : ℝ) ^ ((1 : ℝ) / 4) + 8) * Real.logb 2 (Real.logb 2 (n : ℝ)) + 51 := by
      have hstep1 : ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
          (Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) - 1) <
          ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
            Real.logb 2 (Real.logb 2 (n : ℝ)) :=
        mul_lt_mul_of_pos_left hlogb_half_lt (by positivity)
      have hstep2 : ((2 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) + 1) *
          Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
          (2 * (n : ℝ) ^ ((1 : ℝ) / 4) + 8) * Real.logb 2 (Real.logb 2 (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hc_le hlog2_pos.le
      linarith
    linarith
  · have hm2 : (minPer 2 : ℝ) ≤ 2 := by exact_mod_cast minPer_le_self 2
    have hlog2 : Real.logb 2 (Real.logb 2 ((2 : ℕ) : ℝ)) = 0 := by
      norm_num [Real.logb_self_eq_one, Real.logb_one]
    rw [hlog2]
    have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hr2_pos : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    nlinarith

/-- Base case `n = 1` supplementing `theirResult`: `P(1) = 1`, the lower bound holds, and
`log₂ 1 = 0 ∉ (0, ∞)` lies outside the real domain of the outer base-`2` logarithm. -/
theorem theirResult_one :
    minPer 1 = 1 ∧
      Real.sqrt 2 * ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) - 1 / 2 < (minPer 1 : ℝ) ∧
      Real.logb 2 ((1 : ℕ) : ℝ) = 0 ∧ ¬ 0 < Real.logb 2 ((1 : ℕ) : ℝ) := by
  refine ⟨minPer_one, lowerBoundForP le_rfl, ?_, ?_⟩ <;> simp

/-- Asymptotic equivalence `P(n) ~ √2 n^{1/2}`, strict lower bound for all `n ≥ 1`, and two-sided
iterated-logarithm bounds
`√2 n^{1/2} - 1/2 < P(n) < √2 n^{1/2} + (2 n^{1/4} + 8) log₂ (log₂ n) + 58` for all `n ≥ 2`. -/
theorem theirResult :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (minPer n : ℝ))
        (fun n : ℕ ↦ Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) ∧
      (∀ n : ℕ, 1 ≤ n →
        Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) - 1 / 2 < (minPer n : ℝ)) ∧
      ∀ n : ℕ, 2 ≤ n →
        Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) - 1 / 2 < (minPer n : ℝ) ∧
          (minPer n : ℝ) <
            Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) +
              (2 * (n : ℝ) ^ ((1 : ℝ) / 4) + 8) *
                Real.logb 2 (Real.logb 2 (n : ℝ)) + 58 :=
  ⟨minPer_isEquivalent_sqrt_two_mul, fun _ hn ↦ lowerBoundForP hn, fun _ hn ↦ theirBounds hn⟩

end

end Papers.arxiv_1202_1331
