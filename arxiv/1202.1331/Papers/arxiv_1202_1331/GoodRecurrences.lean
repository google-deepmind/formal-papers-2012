module

public import Papers.arxiv_1202_1331.Basic
public import Papers.arxiv_1202_1331.DirectRecurrences
public import Papers.arxiv_1202_1331.HelperRecurrences
public import Papers.arxiv_1202_1331.Triangular
public import Papers.arxiv_1202_1331.UpperBounds

/-!
# Good Lower Bounds and Threshold Simplification for `P(n)` and `Q(n)`

Lean 4 (`v4.36.0-rc2`, standard Lean axioms) formalization of Section 7 of Patrick Devlin,
*"Integer Subsets with High Volume and Low Perimeter"*, `arXiv:1202.1331` (`2012-02-06`,
unversioned source metadata, Public Domain;
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`,
lines 438–505).

## Main declarations

* **Section 7 good lower bounds (`Theorem \ref{goodLowerBounds}`)**:
  `Papers.arxiv_1202_1331.minPer_goodLowerBound`,
  `Papers.arxiv_1202_1331.minComplPer_goodLowerBound`, and
  `Papers.arxiv_1202_1331.goodLowerBounds`.
* **Effective `sqrt (4 * r)` envelope (`Proposition \ref{eventuallyHappens}` prerequisites)**:
  `Papers.arxiv_1202_1331.minPer_le_59_of_le_866`,
  `Papers.arxiv_1202_1331.minComplPer_le_59_of_le_866`,
  `Papers.arxiv_1202_1331.minPer_le_two_mul_sqrt_of_867_le`, and
  `Papers.arxiv_1202_1331.minComplPer_le_two_mul_sqrt_of_867_le`.
* **Threshold simplification (`Proposition \ref{eventuallyHappens}`) and large-`n` exact
  recurrence**:
  `Papers.arxiv_1202_1331.eventuallyHappens`,
  `Papers.arxiv_1202_1331.eventuallyHappens_2500000`, and
  `Papers.arxiv_1202_1331.bestResult_ge_2500000`.

## Source correspondence

Anchored strictly to compiled text before `\end{document}` in
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`
(`arXiv:1202.1331`):

* Section 7, Theorem `\ref{goodLowerBounds}` (lines 439–454):
  `minPer_goodLowerBound`, `minComplPer_goodLowerBound`, `goodLowerBounds`.
* Section 7, Proposition `\ref{eventuallyHappens}` (lines 477–505):
  `eventuallyHappens`, `eventuallyHappens_2500000`.
* Section 7, Theorem `\ref{bestResult}` large-`n` case (lines 507–522):
  `bestResult_ge_2500000`.

## Formalization Notes

None for the statements formalized in this module.
-/

namespace Papers.arxiv_1202_1331

public section

/-! ### 1. Section 7 Good Lower Bounds (`Theorem \ref{goodLowerBounds}`) -/

private lemma triangular_natCast' (m : ℕ) :
    ((m * (m + 1) / 2 : ℕ) : ℤ) = (m * (m + 1) / 2 : ℤ) := by
  have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Nat.mul_div_cancel' ⟨k * (k + k + 1), by ring⟩
    · exact Nat.mul_div_cancel' ⟨(2 * k + 1) * (k + 1), by ring⟩
  have hz : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    exact_mod_cast h2
  omega

private lemma cast_triDeficit_eq' (n : ℕ) :
    ((triCeil n : ℤ) * ((triCeil n : ℤ) + 1) / 2 - n) = (triDeficit n : ℤ) := by
  rw [← triangular_natCast' (triCeil n)]
  have hadd := add_triDeficit n
  omega

private lemma tri_lt_sub_of_lt_triCeil {n m : ℕ} (hm : m < triCeil n) :
    m * (m + 1) / 2 < n :=
  lt_triCeil_iff.mp hm

private lemma boundedMinComplPer_eq_top_of_neg' {n k : ℤ} (hn : n < 0) :
    boundedMinComplPer n k = ⊤ := by
  rw [boundedMinComplPer_def, eq_top_iff]
  exact le_iInf₂ fun _ _ ↦ le_iInf fun hvol ↦ absurd hvol (not_volEqInt_of_neg hn)

private lemma enat_goodRec_minPer_of_lt_triCeil {n m : ℕ} (hm : m < triCeil n) :
    min ((m : ℕ∞) + boundedMinComplPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 2))
      (boundedMinComplPerMax ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1)) = ⊤ := by
  have hneg : (m * (m + 1) / 2 : ℤ) - n < 0 := by
    rw [← triangular_natCast' m]
    have hlt := tri_lt_sub_of_lt_triCeil hm
    omega
  rw [boundedMinComplPer_eq_top_of_neg' hneg, boundedMinComplPerMax_eq_top_of_neg hneg,
    add_top, min_self]

private lemma enat_goodRec_minComplPer_of_lt_triCeil {n m : ℕ} (hm : m < triCeil n) :
    (m : ℕ∞) + boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) = ⊤ := by
  have hneg : (m * (m + 1) / 2 : ℤ) - n < 0 := by
    rw [← triangular_natCast' m]
    have hlt := tri_lt_sub_of_lt_triCeil hm
    omega
  rw [boundedMinPer_eq_top_of_neg hneg, add_top]

/-- Quantitative lower bound `f(n) + min {Q(g(n)), √(2(g(n) + f(n) + 1)) + 3/2, f(n) - 2} ≤ P(n)`
valid for all `n ≥ 2`. -/
theorem minPer_goodLowerBound {n : ℕ} (hn : 2 ≤ n) :
    (triCeil n : ℝ) +
      min (minComplPer (triDeficit n) : ℝ)
        (min (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 3 / 2)
          ((triCeil n : ℝ) - 2)) ≤ (minPer n : ℝ) := by
  have hrec := minPer_eq_iInf_goodRec hn
  let M := {m : ℕ // 1 ≤ m}
  have hM : Nonempty M := ⟨⟨1, le_rfl⟩⟩
  obtain ⟨⟨m, hm1⟩, hm_eq⟩ := ENat.exists_eq_iInf (fun m : M ↦
    min ((m.1 : ℕ∞) + boundedMinComplPer ((m.1 * (m.1 + 1) / 2 : ℤ) - n) ((m.1 : ℤ) - 2))
      (boundedMinComplPerMax ((m.1 * (m.1 + 1) / 2 : ℤ) - n) ((m.1 : ℤ) - 1)))
  have hmin_eq :
      (minPer n : ℕ∞) =
        min ((m : ℕ∞) + boundedMinComplPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 2))
          (boundedMinComplPerMax ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1)) := by
    rw [hrec]
    refine le_antisymm (iInf₂_le m hm1) ?_
    refine le_iInf₂ fun k hk ↦ ?_
    exact hm_eq ▸ iInf_le (fun x : M ↦
      min ((x.1 : ℕ∞) + boundedMinComplPer ((x.1 * (x.1 + 1) / 2 : ℤ) - n) ((x.1 : ℤ) - 2))
        (boundedMinComplPerMax ((x.1 * (x.1 + 1) / 2 : ℤ) - n) ((x.1 : ℤ) - 1))) ⟨k, hk⟩
  have hm_ge : triCeil n ≤ m := by
    by_contra hm_lt
    push Not at hm_lt
    rw [enat_goodRec_minPer_of_lt_triCeil hm_lt] at hmin_eq
    exact absurd hmin_eq (ENat.natCast_ne_top (minPer n))
  have hn1 : 1 ≤ n := by omega
  rcases eq_or_lt_of_le hm_ge with rfl | hm_gt
  · have hsig :
        ((2 * triCeil n - 2 : ℕ) : ℕ∞) ≤
          boundedMinComplPerMax ((triCeil n * (triCeil n + 1) / 2 : ℤ) - n)
            ((triCeil n : ℤ) - 1) :=
      piBound hn1 le_rfl
    have hq :
        ((triCeil n + minComplPer (triDeficit n) : ℕ) : ℕ∞) ≤
          (triCeil n : ℕ∞) +
            boundedMinComplPer ((triCeil n * (triCeil n + 1) / 2 : ℤ) - n)
              ((triCeil n : ℤ) - 2) := by
      rw [Nat.cast_add, cast_triDeficit_eq' n]
      exact add_le_add_right (minComplPer_le_boundedMinComplPer (triDeficit n) _) _
    have hbound :
        min ((triCeil n + minComplPer (triDeficit n) : ℕ) : ℕ∞)
          ((2 * triCeil n - 2 : ℕ) : ℕ∞) ≤ (minPer n : ℕ∞) := by
      rw [hmin_eq]
      exact min_le_min hq hsig
    rcases le_total
        ((triCeil n + minComplPer (triDeficit n) : ℕ) : ℕ∞)
        ((2 * triCeil n - 2 : ℕ) : ℕ∞) with hle | hle
    · rw [min_eq_left hle, Nat.cast_le] at hbound
      have hreal : (triCeil n : ℝ) + (minComplPer (triDeficit n) : ℝ) ≤ (minPer n : ℝ) := by
        exact_mod_cast hbound
      calc
        (triCeil n : ℝ) +
            min (minComplPer (triDeficit n) : ℝ)
              (min (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 3 / 2)
                ((triCeil n : ℝ) - 2))
          ≤ (triCeil n : ℝ) + (minComplPer (triDeficit n) : ℝ) := by
            gcongr; exact min_le_left _ _
        _ ≤ (minPer n : ℝ) := hreal
    · rw [min_eq_right hle, Nat.cast_le] at hbound
      have hf1 : 1 ≤ triCeil n := triCeil_pos hn1
      have hreal0 : ((2 * triCeil n - 2 : ℕ) : ℝ) ≤ (minPer n : ℝ) := by
        exact_mod_cast hbound
      rw [Nat.cast_sub (by omega)] at hreal0
      push_cast at hreal0
      calc
        (triCeil n : ℝ) +
            min (minComplPer (triDeficit n) : ℝ)
              (min (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 3 / 2)
                ((triCeil n : ℝ) - 2))
          ≤ (triCeil n : ℝ) + ((triCeil n : ℝ) - 2) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ ≤ (minPer n : ℝ) := by linarith
  · rcases min_eq_iff.mp hmin_eq.symm with hleft | hright
    · have hne :
          boundedMinComplPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 2) ≠ ⊤ := by
        intro htop
        rw [htop, add_top] at hleft
        exact absurd hleft.1.symm (ENat.natCast_ne_top (minPer n))
      obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.mp hne
      have hv_real := helperBound_q hn1 hm_gt hv.symm
      have hnat : minPer n = m + v := by
        rw [← hv, ← Nat.cast_add] at hleft
        exact Nat.cast_injective hleft.1.symm
      have hmv_real : (minPer n : ℝ) = (m + v : ℝ) := by exact_mod_cast hnat
      rw [hmv_real]
      calc
        (triCeil n : ℝ) +
            min (minComplPer (triDeficit n) : ℝ)
              (min (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 3 / 2)
                ((triCeil n : ℝ) - 2))
          ≤ (triCeil n : ℝ) +
              (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 3 / 2) := by
            gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
        _ ≤ (m + v : ℝ) := by linarith
    · have hne :
          boundedMinComplPerMax ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) ≠ ⊤ := by
        intro htop
        rw [htop] at hright
        exact absurd hright.1.symm (ENat.natCast_ne_top (minPer n))
      obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.mp hne
      have hv_real := piBound_real hn1 hm_gt.le hv.symm
      have hnat : minPer n = v := by
        rw [← hv] at hright
        exact Nat.cast_injective hright.1.symm
      rw [hnat]
      calc
        (triCeil n : ℝ) +
            min (minComplPer (triDeficit n) : ℝ)
              (min (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 3 / 2)
                ((triCeil n : ℝ) - 2))
          ≤ (triCeil n : ℝ) + ((triCeil n : ℝ) - 2) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ ≤ (v : ℝ) := by linarith

/-- Quantitative lower bound `1 + f(n) + min {P(g(n)), √(2(g(n) + f(n) + 1)) + 1/2} ≤ Q(n)`
valid for all `n ≥ 2`. -/
theorem minComplPer_goodLowerBound {n : ℕ} (hn : 2 ≤ n) :
    1 + (triCeil n : ℝ) +
      min (minPer (triDeficit n) : ℝ)
        (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 1 / 2) ≤
      (minComplPer n : ℝ) := by
  have hrec := minComplPer_eq_iInf_goodRec hn
  let M := {m : ℕ // 1 ≤ m}
  have hM : Nonempty M := ⟨⟨1, le_rfl⟩⟩
  obtain ⟨⟨m, hm1⟩, hm_eq⟩ := ENat.exists_eq_iInf (fun m : M ↦
    ((m.1 : ℕ∞) + boundedMinPer ((m.1 * (m.1 + 1) / 2 : ℤ) - n) ((m.1 : ℤ) - 1)))
  have hmin_eq :
      (minComplPer n : ℕ∞) =
        1 + ((m : ℕ∞) + boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1)) := by
    rw [hrec]
    congr 1
    refine le_antisymm (iInf₂_le m hm1) ?_
    refine le_iInf₂ fun k hk ↦ ?_
    exact hm_eq ▸ iInf_le (fun x : M ↦
      ((x.1 : ℕ∞) + boundedMinPer ((x.1 * (x.1 + 1) / 2 : ℤ) - n) ((x.1 : ℤ) - 1))) ⟨k, hk⟩
  have hm_ge : triCeil n ≤ m := by
    by_contra hm_lt
    push Not at hm_lt
    rw [enat_goodRec_minComplPer_of_lt_triCeil hm_lt, add_top] at hmin_eq
    exact absurd hmin_eq (ENat.natCast_ne_top (minComplPer n))
  have hn1 : 1 ≤ n := by omega
  rcases eq_or_lt_of_le hm_ge with rfl | hm_gt
  · have hbound :
        ((1 + triCeil n + minPer (triDeficit n) : ℕ) : ℕ∞) ≤ (minComplPer n : ℕ∞) := by
      rw [hmin_eq, cast_triDeficit_eq' n]
      push_cast
      rw [add_assoc]
      gcongr
      exact minPer_le_boundedMinPer (triDeficit n) _
    rw [Nat.cast_le] at hbound
    have hreal : 1 + (triCeil n : ℝ) + (minPer (triDeficit n) : ℝ) ≤ (minComplPer n : ℝ) := by
      exact_mod_cast hbound
    calc
      1 + (triCeil n : ℝ) +
          min (minPer (triDeficit n) : ℝ)
            (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 1 / 2)
        ≤ 1 + (triCeil n : ℝ) + (minPer (triDeficit n) : ℝ) := by
          gcongr; exact min_le_left _ _
      _ ≤ (minComplPer n : ℝ) := hreal
  · have hne : boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) ≠ ⊤ := by
      intro htop
      rw [htop, add_top, add_top] at hmin_eq
      exact absurd hmin_eq (ENat.natCast_ne_top (minComplPer n))
    obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.mp hne
    have hv_real := helperBound_p hn1 hm_gt hv.symm
    have hnat : minComplPer n = 1 + (m + v) := by
      rw [← hv, ← Nat.cast_add, ← Nat.cast_one, ← Nat.cast_add] at hmin_eq
      exact Nat.cast_injective hmin_eq
    have hmv_real : (minComplPer n : ℝ) = 1 + (m + v : ℝ) := by exact_mod_cast hnat
    rw [hmv_real]
    calc
      1 + (triCeil n : ℝ) +
          min (minPer (triDeficit n) : ℝ)
            (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 1 / 2)
        ≤ 1 + (triCeil n : ℝ) +
            (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 1 / 2) := by
          gcongr; exact min_le_right _ _
      _ ≤ 1 + (m + v : ℝ) := by linarith

/-- Joint quantitative lower bounds on `P(n)` and `Q(n)` for all `n ≥ 2`:
`f(n) + min {Q(g(n)), √(2(g(n) + f(n) + 1)) + 3/2, f(n) - 2} ≤ P(n)` and
`1 + f(n) + min {P(g(n)), √(2(g(n) + f(n) + 1)) + 1/2} ≤ Q(n)`. -/
theorem goodLowerBounds {n : ℕ} (hn : 2 ≤ n) :
    (triCeil n : ℝ) +
        min (minComplPer (triDeficit n) : ℝ)
          (min (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 3 / 2)
            ((triCeil n : ℝ) - 2)) ≤ (minPer n : ℝ) ∧
      1 + (triCeil n : ℝ) +
        min (minPer (triDeficit n) : ℝ)
          (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 1 / 2) ≤
        (minComplPer n : ℝ) :=
  ⟨minPer_goodLowerBound hn, minComplPer_goodLowerBound hn⟩

/-! ### 2. Analytic `sqrt (4 * r)` Envelope and Explicit `N = 2,500,000` Refinement -/

private lemma minPer_and_minComplPer_le_five_of_le_five {r : ℕ} (hr : r ≤ 5) :
    minPer r ≤ 5 ∧ minComplPer r ≤ 6 := by
  have hb : ∀ (A : Finset ℕ) (m : ℕ), ∑ z ∈ A, z = r → (∀ z ∈ A, z ≤ m) →
      ∑ z ∈ finBoundary A, z ≤ 5 →
      ∑ z ∈ (Finset.range (m + 2)).filter
        (fun z ↦ z ∉ A ∧ (z = 0 ∨ z - 1 ∈ A ∨ z + 1 ∈ A)), z ≤ 6 →
      minPer r ≤ 5 ∧ minComplPer r ≤ 6 := by
    intro A m hvol hm hp hq
    constructor
    · exact Nat.cast_le.mp ((minPer_le_per (by rw [vol_coe_finset, hvol])).trans
        (by rw [per_coe_finset]; exact Nat.cast_le.mpr hp))
    · exact Nat.cast_le.mp ((minComplPer_le_per_compl (by rw [vol_coe_finset, hvol])).trans
        (by rw [per_compl_coe_finset hm]; exact Nat.cast_le.mpr hq))
  rcases eq_or_ne r 0 with rfl | _
  · simp
  · rcases eq_or_ne r 1 with rfl | _
    · simp
    · rcases eq_or_ne r 2 with rfl | _
      · exact hb {2} 2 (by decide) (by decide) (by decide) (by decide)
      · rcases eq_or_ne r 3 with rfl | _
        · exact hb {1, 2} 2 (by decide) (by decide) (by decide) (by decide)
        · rcases eq_or_ne r 4 with rfl | _
          · exact hb {1, 3} 3 (by decide) (by decide) (by decide) (by decide)
          · have hr5 : r = 5 := by omega
            subst hr5
            exact hb {2, 3} 3 (by decide) (by decide) (by decide) (by decide)

private lemma minPer_and_minComplPer_le_seven_of_le_ten' {r : ℕ} (hr : r ≤ 10) :
    minPer r ≤ 7 ∧ minComplPer r ≤ 7 := by
  by_cases hr8 : r ≤ 8
  · exact ⟨minPer_le_seven_of_le_eight hr8, minComplPer_le_seven_of_le_eight hr8⟩
  · have hgb := goodUpperBounds r
    rcases eq_or_ne r 9 with rfl | _
    · have hf : triCeil 9 = 4 := triCeil_triangular_sub (k := 4) (r := 1) (by omega)
      have hg : triDeficit 9 = 1 := triDeficit_triangular_sub (k := 4) (r := 1) (by omega)
      rw [hf, hg, minPer_one, minComplPer_one] at hgb
      omega
    · have hr10 : r = 10 := by omega
      subst hr10
      have hf : triCeil 10 = 4 := triCeil_triangular_sub (k := 4) (r := 0) (by omega)
      have hg : triDeficit 10 = 0 := triDeficit_triangular_sub (k := 4) (r := 0) (by omega)
      rw [hf, hg, minPer_zero, minComplPer_zero] at hgb
      omega

private lemma minPer_and_minComplPer_le_twelve_of_le_17 {r : ℕ} (hr : r ≤ 17) :
    minPer r ≤ 12 ∧ minComplPer r ≤ 12 := by
  by_cases hr10 : r ≤ 10
  · have h := minPer_and_minComplPer_le_seven_of_le_ten' hr10
    omega
  · have hf : triCeil r ≤ 6 := triCeil_le_iff.mpr (by omega)
    have hg : triDeficit r ≤ 5 := by
      have := triDeficit_lt_triCeil (by omega : 1 ≤ r)
      omega
    have hsmall := minPer_and_minComplPer_le_five_of_le_five hg
    have hgb := goodUpperBounds r
    omega

private lemma twoStep_upper_pq (n : ℕ) :
    minPer n ≤ 1 + triCeil n + triCeil (triDeficit n) + minPer (triDeficit (triDeficit n)) ∧
      minComplPer n ≤
        1 + triCeil n + triCeil (triDeficit n) + minComplPer (triDeficit (triDeficit n)) := by
  have h1 := goodUpperBounds n
  have h2 := goodUpperBounds (triDeficit n)
  omega

/-- Uniform constant bound `P(r) ≤ 59` for all `r ≤ 866`. -/
theorem minPer_le_59_of_le_866 {r : ℕ} (hr : r ≤ 866) : minPer r ≤ 59 := by
  by_cases hr8 : r ≤ 8
  · exact (minPer_le_seven_of_le_eight hr8).trans (by omega)
  · have hf : triCeil r ≤ 42 := triCeil_le_iff.mpr (by omega)
    have hg : triDeficit r ≤ 41 := by
      have := triDeficit_lt_triCeil (by omega : 1 ≤ r)
      omega
    have hfg : triCeil (triDeficit r) ≤ 9 := triCeil_le_iff.mpr (by omega)
    have hgg : triDeficit (triDeficit r) ≤ 8 := by
      by_cases hg0 : triDeficit r = 0
      · simp [hg0]
      · have := triDeficit_lt_triCeil (by omega : 1 ≤ triDeficit r)
        omega
    have hsmall := minPer_le_seven_of_le_eight hgg
    have h2 := (twoStep_upper_pq r).1
    omega

/-- Uniform constant bound `Q(r) ≤ 59` for all `r ≤ 866`. -/
theorem minComplPer_le_59_of_le_866 {r : ℕ} (hr : r ≤ 866) : minComplPer r ≤ 59 := by
  by_cases hr8 : r ≤ 8
  · exact (minComplPer_le_seven_of_le_eight hr8).trans (by omega)
  · have hf : triCeil r ≤ 42 := triCeil_le_iff.mpr (by omega)
    have hg : triDeficit r ≤ 41 := by
      have := triDeficit_lt_triCeil (by omega : 1 ≤ r)
      omega
    have hfg : triCeil (triDeficit r) ≤ 9 := triCeil_le_iff.mpr (by omega)
    have hgg : triDeficit (triDeficit r) ≤ 8 := by
      by_cases hg0 : triDeficit r = 0
      · simp [hg0]
      · have := triDeficit_lt_triCeil (by omega : 1 ≤ triDeficit r)
        omega
    have hsmall := minComplPer_le_seven_of_le_eight hgg
    have h2 := (twoStep_upper_pq r).2
    omega

private lemma pq_sq_le_four_mul_867_to_1035 {r : ℕ} (hr1 : 867 ≤ r) (hr2 : r ≤ 1035) :
    minPer r ^ 2 ≤ 4 * r ∧ minComplPer r ^ 2 ≤ 4 * r := by
  have h2 := twoStep_upper_pq r
  by_cases h903 : r ≤ 903
  · have hf : triCeil r = 42 := by
      have hle : triCeil r ≤ 42 := triCeil_le_iff.mpr (by omega)
      have hlt : 41 < triCeil r := lt_triCeil_iff.mpr (by omega)
      omega
    have hdef : r + triDeficit r = 42 * (42 + 1) / 2 := by
      have h := add_triDeficit r
      rwa [hf] at h
    have hg : triDeficit r ≤ 36 := by omega
    have hfg : triCeil (triDeficit r) ≤ 8 := triCeil_le_iff.mpr (by omega)
    have hgg : triDeficit (triDeficit r) ≤ 7 := by
      by_cases hg0 : triDeficit r = 0
      · simp [hg0]
      · have := triDeficit_lt_triCeil (by omega : 1 ≤ triDeficit r)
        omega
    have hp := minPer_le_seven_of_le_eight (by omega : triDeficit (triDeficit r) ≤ 8)
    have hq := minComplPer_le_seven_of_le_eight (by omega : triDeficit (triDeficit r) ≤ 8)
    have h58p : minPer r ≤ 58 := by omega
    have h58q : minComplPer r ≤ 58 := by omega
    constructor <;> nlinarith
  · by_cases h946 : r ≤ 946
    · have hf : triCeil r ≤ 43 := triCeil_le_iff.mpr (by omega)
      have hg : triDeficit r ≤ 42 := by
        have := triDeficit_lt_triCeil (by omega : 1 ≤ r)
        omega
      have hfg : triCeil (triDeficit r) ≤ 9 := triCeil_le_iff.mpr (by omega)
      have hgg : triDeficit (triDeficit r) ≤ 8 := by
        by_cases hg0 : triDeficit r = 0
        · simp [hg0]
        · have := triDeficit_lt_triCeil (by omega : 1 ≤ triDeficit r)
          omega
      have hp := minPer_le_seven_of_le_eight hgg
      have hq := minComplPer_le_seven_of_le_eight hgg
      have h60p : minPer r ≤ 60 := by omega
      have h60q : minComplPer r ≤ 60 := by omega
      constructor <;> nlinarith
    · by_cases h990 : r ≤ 990
      · have hf : triCeil r ≤ 44 := triCeil_le_iff.mpr (by omega)
        have hg : triDeficit r ≤ 43 := by
          have := triDeficit_lt_triCeil (by omega : 1 ≤ r)
          omega
        have hfg : triCeil (triDeficit r) ≤ 9 := triCeil_le_iff.mpr (by omega)
        have hgg : triDeficit (triDeficit r) ≤ 8 := by
          by_cases hg0 : triDeficit r = 0
          · simp [hg0]
          · have := triDeficit_lt_triCeil (by omega : 1 ≤ triDeficit r)
            omega
        have hp := minPer_le_seven_of_le_eight hgg
        have hq := minComplPer_le_seven_of_le_eight hgg
        have h61p : minPer r ≤ 61 := by omega
        have h61q : minComplPer r ≤ 61 := by omega
        constructor <;> nlinarith
      · have hf : triCeil r ≤ 45 := triCeil_le_iff.mpr (by omega)
        have hg : triDeficit r ≤ 44 := by
          have := triDeficit_lt_triCeil (by omega : 1 ≤ r)
          omega
        have hfg : triCeil (triDeficit r) ≤ 9 := triCeil_le_iff.mpr (by omega)
        have hgg : triDeficit (triDeficit r) ≤ 8 := by
          by_cases hg0 : triDeficit r = 0
          · simp [hg0]
          · have := triDeficit_lt_triCeil (by omega : 1 ≤ triDeficit r)
            omega
        have hp := minPer_le_seven_of_le_eight hgg
        have hq := minComplPer_le_seven_of_le_eight hgg
        have h62p : minPer r ≤ 62 := by omega
        have h62q : minComplPer r ≤ 62 := by omega
        constructor <;> nlinarith

private lemma sqrt_two_lt_approx : Real.sqrt 2 < 1.4143 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma two_rpow_three_fourths_lt_approx : (2 : ℝ) ^ ((3 : ℝ) / 4) < 1.682 := by
  have h4 : ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) < (1.682 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h4

private lemma two_rpow_five_fourths_lt_approx : (2 : ℝ) ^ ((5 : ℝ) / 4) < 2.379 := by
  have h4 : ((2 : ℝ) ^ ((5 : ℝ) / 4)) ^ (4 : ℕ) < (2.379 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h4

private lemma triCeil_triDeficit_rpow_bound (r : ℕ) :
    (triCeil (triDeficit r) : ℝ) <
      (2 : ℝ) ^ ((3 : ℝ) / 4) * (r : ℝ) ^ ((1 : ℝ) / 4) + 1 / 2 := by
  have hfg := triCeil_lt_sqrt_add_half (triDeficit r)
  have hdg := triDeficit_le_sqrt r
  have hsq : Real.sqrt (2 * (triDeficit r : ℝ)) ≤
      (2 : ℝ) ^ ((3 : ℝ) / 4) * (r : ℝ) ^ ((1 : ℝ) / 4) := by
    calc
      Real.sqrt (2 * (triDeficit r : ℝ))
        ≤ Real.sqrt (2 * Real.sqrt (2 * (r : ℝ))) := Real.sqrt_le_sqrt (by linarith)
      _ = (2 : ℝ) ^ ((3 : ℝ) / 4) * (r : ℝ) ^ ((1 : ℝ) / 4) := by
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_eq_rpow 2, Real.sqrt_eq_rpow ((2 : ℝ) ^ ((1 : ℝ) / 2) * _),
          Real.mul_rpow (by positivity) (by positivity),
          Real.sqrt_eq_rpow (r : ℝ), ← Real.rpow_mul hr0, ← Real.rpow_mul (by positivity),
          ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
  linarith

private lemma rpow_quarter_gt_of_pow4_lt {r : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : c ^ (4 : ℕ) < (r : ℝ)) :
    c < (r : ℝ) ^ ((1 : ℝ) / 4) := by
  have hr := Real.rpow_lt_rpow (by positivity) h (by norm_num : (0 : ℝ) < 1 / 4)
  have hpow : (c ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
    norm_num
  rwa [hpow] at hr

private lemma pq_le_two_sqrt_1036_to_14706 {r : ℕ} (hr1 : 1036 ≤ r) (hr2 : r ≤ 14706) :
    (minPer r : ℝ) ≤ 2 * Real.sqrt (r : ℝ) ∧
      (minComplPer r : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
  have h2 := twoStep_upper_pq r
  have htri0 := triCeil_lt_sqrt_add_half r
  have htri1 := triCeil_triDeficit_rpow_bound r
  have hsqrt_eq : Real.sqrt (2 * (r : ℝ)) = Real.sqrt 2 * Real.sqrt (r : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  let t : ℝ := (r : ℝ) ^ ((1 : ℝ) / 4)
  have ht_sq : t ^ 2 = Real.sqrt (r : ℝ) := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg r), Real.sqrt_eq_rpow]
    norm_num
  have ht_nn : 0 ≤ t := by positivity
  have hs2 := sqrt_two_lt_approx
  have h234 := two_rpow_three_fourths_lt_approx
  by_cases h1830 : r ≤ 1830
  · have hf : triCeil r ≤ 60 := triCeil_le_iff.mpr (by omega)
    have hg : triDeficit r ≤ 59 := by
      have := triDeficit_lt_triCeil (by omega : 1 ≤ r)
      omega
    have hfg : triCeil (triDeficit r) ≤ 11 := triCeil_le_iff.mpr (by omega)
    have hgg : triDeficit (triDeficit r) ≤ 10 := by
      by_cases hg0 : triDeficit r = 0
      · simp [hg0]
      · have := triDeficit_lt_triCeil (by omega : 1 ≤ triDeficit r)
        omega
    have hsmall := minPer_and_minComplPer_le_seven_of_le_ten' hgg
    have ht_gt : (5.67 : ℝ) < t := rpow_quarter_gt_of_pow4_lt (by norm_num) (by
      have : (1036 : ℝ) ≤ r := by exact_mod_cast hr1
      linarith)
    have hp_r : (minPer r : ℝ) ≤ 1 + (triCeil r : ℝ) + (triCeil (triDeficit r) : ℝ) + 7 := by
      exact_mod_cast (by omega : minPer r ≤ 1 + triCeil r + triCeil (triDeficit r) + 7)
    have hq_r : (minComplPer r : ℝ) ≤
        1 + (triCeil r : ℝ) + (triCeil (triDeficit r) : ℝ) + 7 := by
      exact_mod_cast (by omega : minComplPer r ≤ 1 + triCeil r + triCeil (triDeficit r) + 7)
    have hpoly : Real.sqrt 2 * t ^ 2 + (2 : ℝ) ^ ((3 : ℝ) / 4) * t + 9 ≤ 2 * t ^ 2 := by
      have hsq_pos : 0 ≤ (t - 5.67) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg t]
    rw [hsqrt_eq, ← ht_sq] at htri0
    constructor <;> linarith
  · have hf : triCeil r ≤ 171 := triCeil_le_iff.mpr (by omega)
    have hg : triDeficit r ≤ 170 := by
      have := triDeficit_lt_triCeil (by omega : 1 ≤ r)
      omega
    have hfg : triCeil (triDeficit r) ≤ 18 := triCeil_le_iff.mpr (by omega)
    have hgg : triDeficit (triDeficit r) ≤ 17 := by
      by_cases hg0 : triDeficit r = 0
      · simp [hg0]
      · have := triDeficit_lt_triCeil (by omega : 1 ≤ triDeficit r)
        omega
    have hsmall := minPer_and_minComplPer_le_twelve_of_le_17 hgg
    have ht_gt : (6.54 : ℝ) < t := rpow_quarter_gt_of_pow4_lt (by norm_num) (by
      have : (1831 : ℝ) ≤ r := by exact_mod_cast (by omega : 1831 ≤ r)
      linarith)
    have hp_r : (minPer r : ℝ) ≤ 1 + (triCeil r : ℝ) + (triCeil (triDeficit r) : ℝ) + 12 := by
      exact_mod_cast (by omega : minPer r ≤ 1 + triCeil r + triCeil (triDeficit r) + 12)
    have hq_r : (minComplPer r : ℝ) ≤
        1 + (triCeil r : ℝ) + (triCeil (triDeficit r) : ℝ) + 12 := by
      exact_mod_cast (by omega : minComplPer r ≤ 1 + triCeil r + triCeil (triDeficit r) + 12)
    have hpoly : Real.sqrt 2 * t ^ 2 + (2 : ℝ) ^ ((3 : ℝ) / 4) * t + 14 ≤ 2 * t ^ 2 := by
      have hsq_pos : 0 ≤ (t - 6.54) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg t]
    rw [hsqrt_eq, ← ht_sq] at htri0
    constructor <;> linarith

private lemma sq_le_four_mul_of_le_two_sqrt {m r : ℕ} (h : (m : ℝ) ≤ 2 * Real.sqrt (r : ℝ)) :
    m ^ 2 ≤ 4 * r := by
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m) h 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)] at hsq
  have hreal : ((m ^ 2 : ℕ) : ℝ) ≤ ((4 * r : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_le.mp hreal

private lemma le_two_sqrt_of_sq_le_four_mul {m r : ℕ} (h : m ^ 2 ≤ 4 * r) :
    (m : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
  have hsq : (m : ℝ) ^ 2 ≤ 4 * (r : ℝ) := by exact_mod_cast h
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (Nat.cast_nonneg m), Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hs
  exact hs

private lemma pq_sq_le_four_mul_of_867_le (r : ℕ) :
    867 ≤ r → minPer r ^ 2 ≤ 4 * r ∧ minComplPer r ^ 2 ≤ 4 * r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    by_cases h14706 : r ≤ 14706
    · by_cases h1035 : r ≤ 1035
      · exact pq_sq_le_four_mul_867_to_1035 hr h1035
      · have h := pq_le_two_sqrt_1036_to_14706 (by omega) h14706
        exact ⟨sq_le_four_mul_of_le_two_sqrt h.1, sq_le_four_mul_of_le_two_sqrt h.2⟩
    · have hgb := goodUpperBounds r
      have htri0 := triCeil_lt_sqrt_add_half r
      have hsqrt_eq : Real.sqrt (2 * (r : ℝ)) = Real.sqrt 2 * Real.sqrt (r : ℝ) :=
        Real.sqrt_mul (by norm_num) _
      let t : ℝ := (r : ℝ) ^ ((1 : ℝ) / 4)
      have ht_sq : t ^ 2 = Real.sqrt (r : ℝ) := by
        dsimp only [t]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg r), Real.sqrt_eq_rpow]
        norm_num
      have ht_gt : (10.4 : ℝ) < t := rpow_quarter_gt_of_pow4_lt (by norm_num) (by
        have : (14707 : ℝ) ≤ r := by exact_mod_cast (by omega : 14707 ≤ r)
        linarith)
      have hs2 := sqrt_two_lt_approx
      have h254 := two_rpow_five_fourths_lt_approx
      have hbound : (1 : ℝ) + (triCeil r : ℝ) +
          max (minPer (triDeficit r) : ℝ) (minComplPer (triDeficit r) : ℝ) ≤
          2 * Real.sqrt (r : ℝ) := by
        by_cases hg866 : triDeficit r ≤ 866
        · have hp59 := minPer_le_59_of_le_866 hg866
          have hq59 := minComplPer_le_59_of_le_866 hg866
          have hmax59 :
              max (minPer (triDeficit r) : ℝ) (minComplPer (triDeficit r) : ℝ) ≤ 59 :=
            max_le (by exact_mod_cast hp59) (by exact_mod_cast hq59)
          have ht_ge10 : 108 < t ^ 2 := by nlinarith
          have hpoly : Real.sqrt 2 * t ^ 2 + 60.5 ≤ 2 * t ^ 2 := by nlinarith
          rw [hsqrt_eq, ← ht_sq] at htri0
          linarith
        · have hg_lt : triDeficit r < r := triDeficit_lt_self (by omega)
          have hih := ih (triDeficit r) hg_lt (by omega)
          have hg_r : (triDeficit r : ℝ) ≤ Real.sqrt (2 * (r : ℝ)) := triDeficit_le_sqrt r
          have h2g : 2 * Real.sqrt (triDeficit r : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 4) * t := by
            have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            calc
              2 * Real.sqrt (triDeficit r : ℝ)
                ≤ 2 * Real.sqrt (Real.sqrt (2 * (r : ℝ))) := by
                  gcongr
              _ = (2 : ℝ) ^ ((5 : ℝ) / 4) * t := by
                dsimp only [t]
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow 2,
                  Real.sqrt_eq_rpow ((2 : ℝ) ^ ((1 : ℝ) / 2) * _),
                  Real.mul_rpow (by positivity) (by positivity),
                  Real.sqrt_eq_rpow (r : ℝ), ← Real.rpow_mul hr0,
                  ← Real.rpow_mul (by positivity), ← mul_assoc]
                conv_lhs =>
                  lhs; lhs
                  rw [← Real.rpow_one (2 : ℝ)]
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                norm_num
          have hpg : (minPer (triDeficit r) : ℝ) ≤ 2 * Real.sqrt (triDeficit r : ℝ) :=
            le_two_sqrt_of_sq_le_four_mul hih.1
          have hqg : (minComplPer (triDeficit r) : ℝ) ≤ 2 * Real.sqrt (triDeficit r : ℝ) :=
            le_two_sqrt_of_sq_le_four_mul hih.2
          have hmax :
              max (minPer (triDeficit r) : ℝ) (minComplPer (triDeficit r) : ℝ) ≤
                (2 : ℝ) ^ ((5 : ℝ) / 4) * t :=
            (max_le hpg hqg).trans h2g
          have hsq_pos : 0 ≤ (t - 10.4) ^ 2 := sq_nonneg _
          have hpoly : Real.sqrt 2 * t ^ 2 + (2 : ℝ) ^ ((5 : ℝ) / 4) * t + 1.5 ≤ 2 * t ^ 2 := by
            nlinarith [sq_nonneg t]
          rw [hsqrt_eq, ← ht_sq] at htri0
          linarith
      have hp_r : (minPer r : ℝ) ≤
          1 + (triCeil r : ℝ) +
            max (minPer (triDeficit r) : ℝ) (minComplPer (triDeficit r) : ℝ) := by
        have hp1 : (minPer r : ℝ) ≤ (triCeil r : ℝ) + (minComplPer (triDeficit r) : ℝ) := by
          exact_mod_cast hgb.1
        linarith [le_max_right (minPer (triDeficit r) : ℝ) (minComplPer (triDeficit r) : ℝ)]
      have hq_r : (minComplPer r : ℝ) ≤
          1 + (triCeil r : ℝ) +
            max (minPer (triDeficit r) : ℝ) (minComplPer (triDeficit r) : ℝ) := by
        have hq1 : (minComplPer r : ℝ) ≤ 1 + (triCeil r : ℝ) + (minPer (triDeficit r) : ℝ) := by
          exact_mod_cast hgb.2
        linarith [le_max_left (minPer (triDeficit r) : ℝ) (minComplPer (triDeficit r) : ℝ)]
      exact ⟨sq_le_four_mul_of_le_two_sqrt (hp_r.trans hbound),
        sq_le_four_mul_of_le_two_sqrt (hq_r.trans hbound)⟩

/-- For all `r ≥ 867`, `P(r) ≤ √(4 * r) = 2 * √r`. -/
theorem minPer_le_two_mul_sqrt_of_867_le {r : ℕ} (hr : 867 ≤ r) :
    (minPer r : ℝ) ≤ Real.sqrt (4 * (r : ℝ)) := by
  have hsq : ((minPer r : ℝ) ^ 2) ≤ 4 * (r : ℝ) := by
    exact_mod_cast (pq_sq_le_four_mul_of_867_le r hr).1
  exact Real.le_sqrt_of_sq_le hsq

/-- For all `r ≥ 867`, `Q(r) ≤ √(4 * r) = 2 * √r`. -/
theorem minComplPer_le_two_mul_sqrt_of_867_le {r : ℕ} (hr : 867 ≤ r) :
    (minComplPer r : ℝ) ≤ Real.sqrt (4 * (r : ℝ)) := by
  have hsq : ((minComplPer r : ℝ) ^ 2) ≤ 4 * (r : ℝ) := by
    exact_mod_cast (pq_sq_le_four_mul_of_867_le r hr).2
  exact Real.le_sqrt_of_sq_le hsq

/-! ### 3. Threshold Simplification (`Proposition \ref{eventuallyHappens}`) -/

/-- For all `n ≥ 2500000`, `P(g(n))` and `Q(g(n))` attain the minima
`min {P(g(n)), √(2(g(n) + f(n) + 1)) + 1/2}` and
`min {Q(g(n)), √(2(g(n) + f(n) + 1)) + 3/2, f(n) - 2}`. -/
theorem eventuallyHappens_2500000 {n : ℕ} (hn : 2500000 ≤ n) :
    (minPer (triDeficit n) : ℝ) =
        min (minPer (triDeficit n) : ℝ)
          (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 1 / 2) ∧
      (minComplPer (triDeficit n) : ℝ) =
        min (minComplPer (triDeficit n) : ℝ)
          (min (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 3 / 2)
            ((triCeil n : ℝ) - 2)) := by
  have hf_ge : 2236 ≤ triCeil n := by
    have : 2235 < triCeil n := lt_triCeil_iff.mpr (by omega)
    omega
  have hg_lt : triDeficit n < triCeil n := triDeficit_lt_triCeil (by omega)
  have hp_le : (minPer (triDeficit n) : ℝ) ≤
      Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 1 / 2 := by
    by_cases hg : triDeficit n ≤ 866
    · have hp59 : (minPer (triDeficit n) : ℝ) ≤ 59 := by
        exact_mod_cast minPer_le_59_of_le_866 hg
      have hsq66 : (66 : ℝ) ≤ Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) := by
        refine Real.le_sqrt_of_sq_le ?_
        have htri_r : (2236 : ℝ) ≤ (triCeil n : ℝ) := by exact_mod_cast hf_ge
        have hdg_nn : (0 : ℝ) ≤ (triDeficit n : ℝ) := Nat.cast_nonneg _
        push_cast
        linarith
      linarith
    · have hg867 : 867 ≤ triDeficit n := by omega
      have hp_sq := minPer_le_two_mul_sqrt_of_867_le hg867
      have h4_le : 4 * (triDeficit n : ℝ) ≤ 2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ) := by
        have hlt_r : (triDeficit n : ℝ) + 1 ≤ (triCeil n : ℝ) := by exact_mod_cast hg_lt
        push_cast
        linarith
      have hsqrt_mono := Real.sqrt_le_sqrt h4_le
      linarith
  have hq_le1 : (minComplPer (triDeficit n) : ℝ) ≤
      Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 3 / 2 := by
    by_cases hg : triDeficit n ≤ 866
    · have hq59 : (minComplPer (triDeficit n) : ℝ) ≤ 59 := by
        exact_mod_cast minComplPer_le_59_of_le_866 hg
      have hsq66 : (66 : ℝ) ≤ Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) := by
        refine Real.le_sqrt_of_sq_le ?_
        have htri_r : (2236 : ℝ) ≤ (triCeil n : ℝ) := by exact_mod_cast hf_ge
        have hdg_nn : (0 : ℝ) ≤ (triDeficit n : ℝ) := Nat.cast_nonneg _
        push_cast
        linarith
      linarith
    · have hg867 : 867 ≤ triDeficit n := by omega
      have hq_sq := minComplPer_le_two_mul_sqrt_of_867_le hg867
      have h4_le : 4 * (triDeficit n : ℝ) ≤ 2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ) := by
        have hlt_r : (triDeficit n : ℝ) + 1 ≤ (triCeil n : ℝ) := by exact_mod_cast hg_lt
        push_cast
        linarith
      have hsqrt_mono := Real.sqrt_le_sqrt h4_le
      linarith
  have hq_le2 : (minComplPer (triDeficit n) : ℝ) ≤ (triCeil n : ℝ) - 2 := by
    by_cases hg : triDeficit n ≤ 866
    · have hq59 : (minComplPer (triDeficit n) : ℝ) ≤ 59 := by
        exact_mod_cast minComplPer_le_59_of_le_866 hg
      have htri_r : (2236 : ℝ) ≤ (triCeil n : ℝ) := by exact_mod_cast hf_ge
      linarith
    · have hg867 : 867 ≤ triDeficit n := by omega
      have hq_sq := (pq_sq_le_four_mul_of_867_le (triDeficit n) hg867).2
      have hsq_real : (minComplPer (triDeficit n) : ℝ) ^ 2 ≤ ((triCeil n : ℝ) - 2) ^ 2 := by
        have h1 : (minComplPer (triDeficit n) : ℝ) ^ 2 ≤ 4 * (triDeficit n : ℝ) := by
          exact_mod_cast hq_sq
        have h2 : (triDeficit n : ℝ) + 1 ≤ (triCeil n : ℝ) := by exact_mod_cast hg_lt
        have h3 : (2236 : ℝ) ≤ (triCeil n : ℝ) := by exact_mod_cast hf_ge
        nlinarith
      exact (le_of_sq_le_sq hsq_real (by
        have : (2236 : ℝ) ≤ (triCeil n : ℝ) := by exact_mod_cast hf_ge
        linarith))
  exact ⟨(min_eq_left hp_le).symm, (min_eq_left (le_min hq_le1 hq_le2)).symm⟩

/-- There exists an integer threshold `N : ℤ` (realized by `2500000`) such that for all
`n : ℕ` with `N ≤ n`, `P(g(n)) = min {P(g(n)), √(2(g(n) + f(n) + 1)) + 1/2}` and
`Q(g(n)) = min {Q(g(n)), √(2(g(n) + f(n) + 1)) + 3/2, f(n) - 2}`. -/
theorem eventuallyHappens :
    ∃ N : ℤ, ∀ n : ℕ, N ≤ (n : ℤ) →
      (minPer (triDeficit n) : ℝ) =
          min (minPer (triDeficit n) : ℝ)
            (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 1 / 2) ∧
        (minComplPer (triDeficit n) : ℝ) =
          min (minComplPer (triDeficit n) : ℝ)
            (min (Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 3 / 2)
              ((triCeil n : ℝ) - 2)) :=
  ⟨2500000, fun n hn ↦ eventuallyHappens_2500000 (by omega)⟩

/-- Exact mutual recurrences `P(n) = f(n) + Q(g(n))` and `Q(n) = 1 + f(n) + P(g(n))` for all
`n ≥ 2,500,000`. -/
theorem bestResult_ge_2500000 {n : ℕ} (hn : 2500000 ≤ n) :
    minPer n = triCeil n + minComplPer (triDeficit n) ∧
      minComplPer n = 1 + triCeil n + minPer (triDeficit n) := by
  have hlow := goodLowerBounds (by omega : 2 ≤ n)
  have hev := eventuallyHappens_2500000 hn
  have hup := goodUpperBounds n
  rw [← hev.1] at hlow
  rw [← hev.2] at hlow
  have hp_real : (triCeil n : ℝ) + (minComplPer (triDeficit n) : ℝ) ≤ (minPer n : ℝ) := hlow.1
  have hq_real : 1 + (triCeil n : ℝ) + (minPer (triDeficit n) : ℝ) ≤ (minComplPer n : ℝ) := hlow.2
  have hp_nat : triCeil n + minComplPer (triDeficit n) ≤ minPer n := by
    exact_mod_cast hp_real
  have hq_nat : 1 + triCeil n + minPer (triDeficit n) ≤ minComplPer n := by
    exact_mod_cast hq_real
  exact ⟨le_antisymm hup.1 hp_nat, le_antisymm hup.2 hq_nat⟩

end

end Papers.arxiv_1202_1331
