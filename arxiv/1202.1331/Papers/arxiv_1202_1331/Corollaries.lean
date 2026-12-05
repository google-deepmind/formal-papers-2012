module

public import Papers.arxiv_1202_1331.Basic
public import Papers.arxiv_1202_1331.BestResult
public import Papers.arxiv_1202_1331.Exceptions
public import Papers.arxiv_1202_1331.Triangular

/-!
# Structural Corollaries, Quasi-Explicit Orbit Formulas, and Bounded Difference

Lean 4 (`v4.36.0-rc2`, standard Lean axioms) formalization of Corollaries 1–3, Proposition
`\ref{almostExplicit}`, and Corollary `\ref{QPDiff}` of Section 7 from Patrick Devlin,
*"Integer Subsets with High Volume and Low Perimeter"*, `arXiv:1202.1331` (`2012-02-06`,
unversioned source metadata, Public Domain;
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`,
lines 524–648).

## Main declarations

* **Triangular array row reversal (`Corollary 1`)**:
  `Papers.arxiv_1202_1331.corollary_triangular_array_rec`,
  `Papers.arxiv_1202_1331.corollary_triangular_array_row`,
  `Papers.arxiv_1202_1331.triangular_array_zero_neg_one`, and
  `Papers.arxiv_1202_1331.triangular_array_rows_zero_to_five`.
* **Triangular array vertical shift (`Corollary 2`)**:
  `Papers.arxiv_1202_1331.triDeficit_add_one_lt_triCeil_iff` and
  `Papers.arxiv_1202_1331.corollary_sub_triCeil`.
* **Two-step recurrence (`Corollary 3`)**:
  `Papers.arxiv_1202_1331.corollary_two_step` and
  `Papers.arxiv_1202_1331.corollary_two_step_gt_149894`.
* **Quasi-explicit orbit representation (`Proposition \ref{almostExplicit}`)**:
  `Papers.arxiv_1202_1331.almostExplicit`.
* **Bounded difference (`Corollary \ref{QPDiff}`)**:
  `Papers.arxiv_1202_1331.tableRows_qp_diff`,
  `Papers.arxiv_1202_1331.qp_diff_eq_orbitSteps`,
  `Papers.arxiv_1202_1331.qp_diff_mem_exceptionSet`, and
  `Papers.arxiv_1202_1331.qpDiff`.

## Source correspondence

Anchored strictly to compiled text before `\end{document}` in
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`
(`arXiv:1202.1331`, lines 524–648):

* Triangular displays and Corollary 1 (lines 539–599): `corollary_triangular_array_rec`,
  `corollary_triangular_array_row`, `triangular_array_zero_neg_one`,
  `triangular_array_rows_zero_to_five`.
* Corollary 2 (lines 601–611): `triDeficit_add_one_lt_triCeil_iff`, `corollary_sub_triCeil`.
* Corollary 3 (lines 613–622): `corollary_two_step`, `corollary_two_step_gt_149894`.
* Proposition `\ref{almostExplicit}` (lines 625–634): `almostExplicit`.
* Corollary `\ref{QPDiff}` (lines 636–648): `tableRows_qp_diff`, `qp_diff_eq_orbitSteps`,
  `qp_diff_mem_exceptionSet`, `qpDiff`.

## Formalization Notes

None for the statements formalized in this module.
-/

namespace Papers.arxiv_1202_1331

public section

/-! ### 1. Triangular Array Row Reversal (Corollary 1) -/

/-- Row-reversal recurrence in `ℤ` for all `n ∉ exceptionSet`: subtracting the drift `f(n)` from
`P(n)` recovers `Q(g(n))`, and subtracting `f(n) + 1` from `Q(n)` recovers `P(g(n))`. -/
theorem corollary_triangular_array_rec {n : ℕ} (hn : n ∉ exceptionSet) :
    (minPer n : ℤ) - (triCeil n : ℤ) = (minComplPer (triDeficit n) : ℤ) ∧
      (minComplPer n : ℤ) - (triCeil n : ℤ) - 1 = (minPer (triDeficit n) : ℤ) := by
  obtain ⟨hp, hq⟩ := bestResult hn
  constructor <;> omega

/-- Row-indexed triangular array identity: reading row `k` right-to-left (`n = k*(k+1)/2 - t`
for `0 ≤ t < k`) agrees with `Q(t)` and `P(t)` whenever `n ∉ exceptionSet`. -/
theorem corollary_triangular_array_row {k t : ℕ} (ht : t < k)
    (hn : k * (k + 1) / 2 - t ∉ exceptionSet) :
    (minPer (k * (k + 1) / 2 - t) : ℤ) - (triCeil (k * (k + 1) / 2 - t) : ℤ) =
        (minComplPer t : ℤ) ∧
      (minComplPer (k * (k + 1) / 2 - t) : ℤ) - (triCeil (k * (k + 1) / 2 - t) : ℤ) - 1 =
        (minPer t : ℤ) := by
  have h := corollary_triangular_array_rec hn
  rwa [triDeficit_triangular_sub ht] at h

/-- Row `0` (`n = 0 ∈ exceptionSet`) gives `P(0) - f(0) = 0` and `Q(0) - f(0) - 1 = -1` in `ℤ`. -/
theorem triangular_array_zero_neg_one :
    (minPer 0 : ℤ) - (triCeil 0 : ℤ) = 0 ∧
      (minComplPer 0 : ℤ) - (triCeil 0 : ℤ) - 1 = -1 := by
  simp

private lemma triangular_array_rows_check :
    (List.range 16).map (fun n ↦ (predP n : ℤ) - (fastTriCeil n : ℤ)) =
        [0, 0, 0, 0, 1, 2, 0, 2, 3, 2, 0, 3, 3, 4, 2, 0] ∧
      (List.range 16).map (fun n ↦ (predQ n : ℤ) - (fastTriCeil n : ℤ) - 1) =
        [-1, 0, 1, 0, 2, 1, 0, 2, 2, 1, 0, 4, 2, 2, 1, 0] := by
  decide +kernel

/-- Exact verification of rows `0` through `5` (`0 ≤ n ≤ 15`) of the triangular tables for
`P(n) - f(n)` and `Q(n) - f(n) - 1`. -/
theorem triangular_array_rows_zero_to_five :
    (List.range 16).map (fun n ↦ (minPer n : ℤ) - (triCeil n : ℤ)) =
        [0, 0, 0, 0, 1, 2, 0, 2, 3, 2, 0, 3, 3, 4, 2, 0] ∧
      (List.range 16).map (fun n ↦ (minComplPer n : ℤ) - (triCeil n : ℤ) - 1) =
        [-1, 0, 1, 0, 2, 1, 0, 2, 2, 1, 0, 4, 2, 2, 1, 0] := by
  have hpq : ∀ n : ℕ, (minPer n : ℤ) - (triCeil n : ℤ) =
      (predP n : ℤ) - (fastTriCeil n : ℤ) := fun n ↦ by
    rw [(pq_eq_predPQ n).1, fastTriCeil_eq]
  have hqp : ∀ n : ℕ, (minComplPer n : ℤ) - (triCeil n : ℤ) - 1 =
      (predQ n : ℤ) - (fastTriCeil n : ℤ) - 1 := fun n ↦ by
    rw [(pq_eq_predPQ n).2, fastTriCeil_eq]
  simp_rw [hpq, hqp]
  exact triangular_array_rows_check

/-! ### 2. Vertical Array Shift (Corollary 2) -/

/-- Equivalence between `g(n) + 1 < f(n)` in `ℕ` and `(g(n) : ℤ) < (f(n) : ℤ) - 1` in `ℤ`,
ensuring both hold away from the leftmost column (and neither holds at `n = 0`). -/
theorem triDeficit_add_one_lt_triCeil_iff (n : ℕ) :
    triDeficit n + 1 < triCeil n ↔ (triDeficit n : ℤ) < (triCeil n : ℤ) - 1 := by
  omega

/-- Away from the leftmost column of the triangular array (`g(n) + 1 < f(n)`), if neither `n` nor
`n - f(n)` is in `exceptionSet`, then `P(n) = 1 + P(n - f(n))` and `Q(n) = 1 + Q(n - f(n))`. -/
theorem corollary_sub_triCeil {n : ℕ} (hcol : triDeficit n + 1 < triCeil n)
    (hn : n ∉ exceptionSet) (hsub : n - triCeil n ∉ exceptionSet) :
    minPer n = 1 + minPer (n - triCeil n) ∧
      minComplPer n = 1 + minComplPer (n - triCeil n) := by
  obtain ⟨hp_n, hq_n⟩ := bestResult hn
  obtain ⟨hp_s, hq_s⟩ := bestResult hsub
  have hf_sub := triCeil_sub_triCeil hcol
  have hg_sub := triDeficit_sub_triCeil hcol
  have hf2 : 2 ≤ triCeil n := by omega
  rw [hf_sub, hg_sub] at hp_s hq_s
  omega

/-! ### 3. Two-Step Recurrence (Corollary 3) -/

/-- Two-step recurrence when neither `n` nor `g(n)` is an exception:
`P(n) = 1 + f(n) + f(g(n)) + P(g^[2](n))` and `Q(n) = 1 + f(n) + f(g(n)) + Q(g^[2](n))`. -/
theorem corollary_two_step {n : ℕ} (hn : n ∉ exceptionSet) (hg : triDeficit n ∉ exceptionSet) :
    minPer n = 1 + triCeil n + triCeil (triDeficit n) + minPer (triDeficit^[2] n) ∧
      minComplPer n =
        1 + triCeil n + triCeil (triDeficit n) + minComplPer (triDeficit^[2] n) := by
  obtain ⟨hp1, hq1⟩ := bestResult hn
  obtain ⟨hp2, hq2⟩ := bestResult hg
  rw [Function.iterate_succ_apply, Function.iterate_one]
  omega

/-- Two-step recurrence specialized to `149894 < triDeficit n`. -/
theorem corollary_two_step_gt_149894 {n : ℕ} (hg : 149894 < triDeficit n) :
    minPer n = 1 + triCeil n + triCeil (triDeficit n) + minPer (triDeficit^[2] n) ∧
      minComplPer n =
        1 + triCeil n + triCeil (triDeficit n) + minComplPer (triDeficit^[2] n) := by
  have hg_not : triDeficit n ∉ exceptionSet :=
    fun h ↦ absurd (le_of_mem_exceptionSet h) (by omega)
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hg
  have hn_not : n ∉ exceptionSet := by
    have hlt := triDeficit_lt_self hn_pos
    exact fun h ↦ absurd (le_of_mem_exceptionSet h) (by omega)
  exact corollary_two_step hn_not hg_not

/-! ### 4. Quasi-Explicit Orbit Formulas (`Proposition \ref{almostExplicit}`) -/

private lemma sum_Icc_one_eq_sum_range (m : ℕ) (h : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 m, h (i - 1) = ∑ i ∈ Finset.range m, h i := by
  induction m with
  | zero => simp
  | succ k ih =>
    change ∑ i ∈ Finset.Ico 1 (k + 1 + 1), h (i - 1) = _
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), Finset.sum_range_succ]
    change ∑ i ∈ Finset.Icc 1 k, h (i - 1) + h (k + 1 - 1) = _
    rw [ih, Nat.add_sub_cancel]

private lemma almostExplicit_range (k n : ℕ) (hk : orbitSteps n 149894 = k) :
    let s := ∑ i ∈ Finset.range k, triCeil (triDeficit^[i] n)
    (Even k →
      minPer n = minPer (triDeficit^[k] n) + s + k / 2 ∧
        minComplPer n = minComplPer (triDeficit^[k] n) + s + k / 2) ∧
    (Odd k →
      minPer n = minComplPer (triDeficit^[k] n) + s + (k - 1) / 2 ∧
        minComplPer n = minPer (triDeficit^[k] n) + s + (k + 1) / 2) := by
  induction k generalizing n with
  | zero =>
    dsimp only
    constructor
    · intro _
      simp
    · intro hodd
      exact absurd hodd (by decide)
  | succ k ih =>
    have hgt : 149894 < n := by
      by_contra hle
      have h0 : orbitSteps n 149894 = 0 := orbitSteps_eq_zero_iff.mpr (by omega)
      omega
    have hk_g : orbitSteps (triDeficit n) 149894 = k := by
      have hsucc := orbitSteps_eq_succ hgt
      omega
    have ih_g := ih (triDeficit n) hk_g
    obtain ⟨hp_n, hq_n⟩ := bestResult_gt_149894 hgt
    dsimp only at ih_g ⊢
    have hsum :
        ∑ i ∈ Finset.range (k + 1), triCeil (triDeficit^[i] n) =
          triCeil n + ∑ i ∈ Finset.range k, triCeil (triDeficit^[i] (triDeficit n)) := by
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_zero, Function.iterate_succ_apply, id_eq, Nat.add_comm]
    have hiter_p : minPer (triDeficit^[k + 1] n) = minPer (triDeficit^[k] (triDeficit n)) := by
      rw [Function.iterate_succ_apply]
    have hiter_q :
        minComplPer (triDeficit^[k + 1] n) = minComplPer (triDeficit^[k] (triDeficit n)) := by
      rw [Function.iterate_succ_apply]
    constructor
    · intro hev
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hk_odd
      · obtain ⟨r, hr⟩ := hev
        omega
      · obtain ⟨ihp, ihq⟩ := ih_g.2 hk_odd
        obtain ⟨m, rfl⟩ := hk_odd
        have hdiv1 : (2 * m + 1 - 1) / 2 = m := by omega
        have hdiv2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        rw [hsum, hiter_p, hiter_q]
        omega
    · intro hodd
      rcases Nat.even_or_odd k with hk_ev | ⟨m, rfl⟩
      · obtain ⟨ihp, ihq⟩ := ih_g.1 hk_ev
        obtain ⟨m, rfl⟩ := hk_ev
        have hdiv_k : (m + m) / 2 = m := by omega
        have hdiv1 : (m + m + 1 - 1) / 2 = m := by omega
        have hdiv2 : (m + m + 1 + 1) / 2 = m + 1 := by omega
        rw [hsum, hiter_p, hiter_q]
        omega
      · obtain ⟨r, hr⟩ := hodd
        omega

/-- Quasi-explicit orbit formulas for `minPer n` and `minComplPer n` in terms of
`φ = orbitSteps n 149894`, reduced to the bounded tail `triDeficit^[φ] n ≤ 149894`. -/
theorem almostExplicit (n : ℕ) :
    let φ := orbitSteps n 149894
    let s := ∑ i ∈ Finset.Icc 1 φ, triCeil (triDeficit^[i - 1] n)
    (Even φ →
      minPer n = minPer (triDeficit^[φ] n) + s + φ / 2 ∧
        minComplPer n = minComplPer (triDeficit^[φ] n) + s + φ / 2) ∧
    (Odd φ →
      minPer n = minComplPer (triDeficit^[φ] n) + s + (φ - 1) / 2 ∧
        minComplPer n = minPer (triDeficit^[φ] n) + s + (φ + 1) / 2) := by
  dsimp only
  rw [sum_Icc_one_eq_sum_range (orbitSteps n 149894) (fun i ↦ triCeil (triDeficit^[i] n))]
  exact almostExplicit_range (orbitSteps n 149894) n rfl

/-! ### 5. Bounded Difference `Q(n) - P(n)` (`Corollary \ref{QPDiff}`) -/

private lemma tableRows_qp_diff_check :
    tableRows.all (fun row ↦ row.2.1 ≤ row.2.2 && row.2.2 ≤ row.2.1 + 2) = true := by
  decide +kernel

/-- On all `177` tabulated entries in `tableRows`, `0 ≤ Q(k) - P(k) ≤ 2`. -/
theorem tableRows_qp_diff :
    ∀ row ∈ tableRows,
      0 ≤ (row.2.2 : ℤ) - (row.2.1 : ℤ) ∧ (row.2.2 : ℤ) - (row.2.1 : ℤ) ≤ 2 := by
  intro row hrow
  have h := List.all_eq_true.mp tableRows_qp_diff_check row hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- On every `k ∈ exceptionSet`, `0 ≤ Q(k) - P(k) ≤ 2`. -/
theorem qp_diff_mem_exceptionSet {k : ℕ} (hk : k ∈ exceptionSet) :
    0 ≤ (minComplPer k : ℤ) - (minPer k : ℤ) ∧ (minComplPer k : ℤ) - (minPer k : ℤ) ≤ 2 := by
  rw [exceptionSet_def, List.mem_toFinset, List.mem_map] at hk
  obtain ⟨row, hrow, rfl⟩ := hk
  obtain ⟨hp, hq⟩ := table_exceptions_exact row hrow
  have hdiff := tableRows_qp_diff row hrow
  omega

/-- Orbit parity identity expressing `Q(n) - P(n)` via `Q(g^[φ](n)) - P(g^[φ](n))`, where
`φ = orbitSteps n 149894`. -/
theorem qp_diff_eq_orbitSteps (n : ℕ) :
    let φ := orbitSteps n 149894
    (Even φ →
      (minComplPer n : ℤ) - (minPer n : ℤ) =
        (minComplPer (triDeficit^[φ] n) : ℤ) - (minPer (triDeficit^[φ] n) : ℤ)) ∧
    (Odd φ →
      (minComplPer n : ℤ) - (minPer n : ℤ) =
        (minPer (triDeficit^[φ] n) : ℤ) - (minComplPer (triDeficit^[φ] n) : ℤ) + 1) := by
  have h := almostExplicit n
  dsimp only at h ⊢
  constructor
  · intro hev
    obtain ⟨hp, hq⟩ := h.1 hev
    omega
  · intro hodd
    obtain ⟨hp, hq⟩ := h.2 hodd
    obtain ⟨m, hm⟩ := hodd
    have h1 : (orbitSteps n 149894 - 1) / 2 = m := by omega
    have h2 : (orbitSteps n 149894 + 1) / 2 = m + 1 := by omega
    rw [h1] at hp
    rw [h2] at hq
    omega

/-- Global boundedness of the difference `Q(n) - P(n)`: for all `n : ℕ`,
`-1 ≤ (minComplPer n : ℤ) - (minPer n : ℤ) ≤ 2`. -/
theorem qpDiff (n : ℕ) :
    -1 ≤ (minComplPer n : ℤ) - (minPer n : ℤ) ∧ (minComplPer n : ℤ) - (minPer n : ℤ) ≤ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hexc : n ∈ exceptionSet
    · have h := qp_diff_mem_exceptionSet hexc
      omega
    · have hn0 : n ≠ 0 := fun h0 ↦ hexc (h0 ▸ zero_mem_exceptionSet)
      have hgt := ih (triDeficit n) (triDeficit_lt_self (Nat.pos_of_ne_zero hn0))
      obtain ⟨hp, hq⟩ := bestResult hexc
      omega

end

end Papers.arxiv_1202_1331
