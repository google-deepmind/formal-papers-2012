module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Kitavtsev, "Coarsening rates for the
   dynamics of slipping droplets", arXiv:1207.1057, https://arxiv.org/abs/1207.1057, DOI:
   https://doi.org/10.1017/S0956792513000314. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1207_1057.Models
public import Papers.arxiv_1207_1057.ContinuumLaw
public import Papers.arxiv_1207_1057.ExamplesBasic
public import Papers.arxiv_1207_1057.ExamplesNonMonotone

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes: Counterexamples and Repaired Statements

This module formalizes compiling counterexamples on genuine carriers (satisfying all standing and
local assumptions of Georgy Kitavtsev, *Coarsening rates for the dynamics of slipping droplets*,
`arXiv:1207.1057`), together with repaired statements, for the seven verified statement
discrepancies in the source paper, under standard Lean axioms.

## Main declarations

- `printedDisjoiningPressure`, `erratum1_printedDisjoiningPressure_ne_deriv_scaledPotential`,
  `erratum1_printedDisjoiningPressure_max_ne_maxPressure`, `erratum1_repaired_disjoiningPressure`:
  missing $\varepsilon$ factor in the second term of $\Pi_\varepsilon(h)$ and repaired derivative
  and critical-pressure identities.
- `erratum2_contactLineIntegral_bounds`, `erratum2_contactLineIntegral_ne_printed`: separation and
  non-equality between the exact contact-line integral $(3 + \sqrt{3})/35$ and the printed value
  $1 / (35(3 + \sqrt{3}))$.
- `erratum3_zero_denom_at_first_family`, `erratum3_witness_two_families`,
  `repairedFirstFamilyTime`, `erratum3_iterAbsorb_total_eq`: zero denominator in the $m = 1$
  (0-based `0`) family absorption formula, two-family counterexample witness, and repaired total
  collision time for all $N - 1$ physical collisions.
- `erratum4_printed_powerLawDensity_integral`, `erratum4_printed_powerLaw_time_neg`,
  `erratum4_not_isEquivalent_powerLaw_gt_one`, `erratum4_not_isEquivalent_exp`: missing
  normalization factor $\alpha$ in the power-law density, sign reversal in $T(n)$ giving negative
  coarsening times for $\alpha > 1$, and missing asymptotic prefactors $\exp(-1/(\alpha-1))$ and
  $\exp(-1)$.
- `erratum5_nonMonotoneExp_ratio_tendsto_atTop`, `erratum5_not_isEquivalent_nonMonotoneExp`:
  divergence of the ratio against $(1 + 9 t^2 / B^2) \exp(-Bt)$ and failure of asymptotic
  equivalence in Section 4(d).
- `erratum6_nonMonotoneMixture_gt_one_rate_ne`, `erratum6_nonMonotoneMixture_gt_one_log_coeff`:
  distinct exponential decay rates and distinct $\ln d$ coefficients between the Section 4(e)
  mixture and the pure power-law distribution for $\alpha > 1$.
- `printedAppendixBTime`, `erratum7_printedAppendixBTime_diverges`,
  `erratum7_repaired_appendixB_witness`: divergence of the un-normalized $N$-factor formula in
  Appendix B and failure of the fixed-$m$ logarithm formula relative to `coarseningTimeCRL` on a
  3-family step distribution.

## Source correspondence

- Note 1 (Section 1, eq. (1.3)): `printedDisjoiningPressure`,
  `erratum1_printedDisjoiningPressure_ne_deriv_scaledPotential`,
  `erratum1_printedDisjoiningPressure_max_ne_maxPressure`, `erratum1_repaired_disjoiningPressure`.
- Note 2 (Section 2, eq. (2.16) and Appendix A):
  `erratum2_contactLineIntegral_bounds`, `erratum2_contactLineIntegral_ne_printed`.
- Note 3 (Section 3, eq. (3.9)–(3.10)): `erratum3_zero_denom_at_first_family`,
  `erratum3_witness_two_families`, `repairedFirstFamilyTime`, `erratum3_iterAbsorb_total_eq`.
- Note 4 (Section 4(a)–(b), eq. (4.1), unlabelled $T(n)$, eq. (4.5), eq. (4.6)):
  `erratum4_printed_powerLawDensity_integral`, `erratum4_printed_powerLaw_time_neg`,
  `erratum4_not_isEquivalent_powerLaw_gt_one`, `erratum4_not_isEquivalent_exp`.
- Note 5 (Section 4(d), $n(t)$ asymptotics): `erratum5_nonMonotoneExp_ratio_tendsto_atTop`,
  `erratum5_not_isEquivalent_nonMonotoneExp`.
- Note 6 (Section 4(e), $\alpha > 1$): `erratum6_nonMonotoneMixture_gt_one_rate_ne`,
  `erratum6_nonMonotoneMixture_gt_one_log_coeff`.
- Note 7 (Appendix B, eq. (B.1)): `printedAppendixBTime`,
  `erratum7_printedAppendixBTime_diverges`, `erratum7_repaired_appendixB_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace Papers.arxiv_1207_1057

/-! ## Erratum 1: Missing `ε` factor in the disjoining pressure -/

/-- Printed disjoining pressure formula `ε ^ 2 / h ^ 3 - ε ^ 2 / h ^ 4`, missing a factor of `ε`
in the repulsive term relative to `disjoiningPressure ε h = deriv (scaledPotential ε) h`. -/
def printedDisjoiningPressure (ε h : ℝ) : ℝ :=
  ε ^ 2 / h ^ 3 - ε ^ 2 / h ^ 4

/-- Unfolding lemma for `printedDisjoiningPressure`. -/
theorem printedDisjoiningPressure_def (ε h : ℝ) :
    printedDisjoiningPressure ε h = ε ^ 2 / h ^ 3 - ε ^ 2 / h ^ 4 := rfl

/-- At `ε = 1 / 10` and `h = 1 / 10` (the global minimum of `scaledPotential (1 / 10)`), the
printed disjoining pressure equals `-90` whereas `deriv (scaledPotential (1 / 10)) (1 / 10) = 0`. -/
theorem erratum1_printedDisjoiningPressure_ne_deriv_scaledPotential :
    IsMinOn (scaledPotential (1 / 10)) (Set.Ioi 0) (1 / 10) ∧
      printedDisjoiningPressure (1 / 10) (1 / 10) = -90 ∧
      deriv (scaledPotential (1 / 10)) (1 / 10) = 0 ∧
      printedDisjoiningPressure (1 / 10) (1 / 10) ≠ deriv (scaledPotential (1 / 10)) (1 / 10) := by
  have hmin : IsMinOn (scaledPotential (1 / 10)) (Set.Ioi 0) (1 / 10) :=
    isMinOn_scaledPotential (by norm_num)
  have hval : printedDisjoiningPressure (1 / 10) (1 / 10) = -90 := by
    rw [printedDisjoiningPressure_def]
    norm_num
  have hderiv : deriv (scaledPotential (1 / 10)) (1 / 10) = 0 := by
    rw [deriv_scaledPotential (by norm_num) (by norm_num),
      disjoiningPressure_eq_zero_at_eps (by norm_num)]
  refine ⟨hmin, hval, hderiv, ?_⟩
  rw [hval, hderiv]
  norm_num

/-- At `ε = 1 / 10`, `printedDisjoiningPressure (1 / 10)` attains its global maximum on `(0, ∞)` at
`4 / 3` (independent of `ε`), and its maximum value differs from `maxPressure (1 / 10)`. -/
theorem erratum1_printedDisjoiningPressure_max_ne_maxPressure :
    IsMaxOn (printedDisjoiningPressure (1 / 10)) (Set.Ioi 0) (4 / 3) ∧
      printedDisjoiningPressure (1 / 10) (4 / 3) ≠ maxPressure (1 / 10) := by
  refine ⟨?_, ?_⟩
  · intro h hh
    change printedDisjoiningPressure (1 / 10) h ≤ printedDisjoiningPressure (1 / 10) (4 / 3)
    have hmax : 1 / h ^ 3 - 1 / h ^ 4 ≤ 1 / (4 / 3 : ℝ) ^ 3 - 1 / (4 / 3 : ℝ) ^ 4 :=
      isMaxOn_deriv_intermolecularPotential hh
    have hmul : (1 / 10 : ℝ) ^ 2 * (1 / h ^ 3 - 1 / h ^ 4) ≤
        (1 / 10 : ℝ) ^ 2 * (1 / (4 / 3 : ℝ) ^ 3 - 1 / (4 / 3 : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hmax (by positivity)
    have hsub : ∀ x : ℝ, (1 / 10 : ℝ) ^ 2 / x ^ 3 - (1 / 10 : ℝ) ^ 2 / x ^ 4 =
        (1 / 10 : ℝ) ^ 2 * (1 / x ^ 3 - 1 / x ^ 4) := fun x ↦ by ring
    rw [printedDisjoiningPressure_def, printedDisjoiningPressure_def, hsub h, hsub (4 / 3)]
    exact hmul
  · rw [printedDisjoiningPressure_def, maxPressure_def]
    norm_num

/-- Repaired statement for the rescaled potential derivative and critical pressure threshold when
`0 < ε`. -/
theorem erratum1_repaired_disjoiningPressure {ε : ℝ} (hε : 0 < ε) :
    (∀ h ≠ 0, deriv (scaledPotential ε) h = disjoiningPressure ε h) ∧
      deriv (scaledPotential ε) ε = 0 ∧
      IsMaxOn (disjoiningPressure ε) (Set.Ioi 0) (4 / 3 * ε) ∧
      disjoiningPressure ε (4 / 3 * ε) = maxPressure ε :=
  ⟨fun _ hh ↦ deriv_scaledPotential hε.ne' hh,
   by rw [deriv_scaledPotential hε.ne' hε.ne', disjoiningPressure_eq_zero_at_eps hε.ne'],
   isMaxOn_disjoiningPressure hε,
   disjoiningPressure_at_critical hε.ne'⟩

/-! ## Erratum 2: Inverted exact value of the contact-line integral `I` -/

/-- Strict numerical separation between the exact contact-line integral `contactLineIntegral` and
the printed reciprocal value `1 / (35 * (3 + Real.sqrt 3))`. -/
theorem erratum2_contactLineIntegral_bounds :
    1 / 10 < contactLineIntegral ∧ 1 / (35 * (3 + Real.sqrt 3)) < 1 / 100 := by
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [contactLineIntegral_eq]
  refine ⟨by linarith, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The exact contact-line integral differs from the printed expression
`1 / (35 * (3 + Real.sqrt 3))`. -/
theorem erratum2_contactLineIntegral_ne_printed :
    contactLineIntegral ≠ 1 / (35 * (3 + Real.sqrt 3)) := by
  have ⟨h1, h2⟩ := erratum2_contactLineIntegral_bounds
  linarith

/-! ## Erratum 3: Zero denominator at the first family and repaired total collision time -/

/-- For any `k ≥ 1` and any family counts `cnt : Fin k → ℕ`, the denominator appearing at index
`r = cnt ⟨0, hk⟩` in the first family (`m = 0`) vanishes identically. -/
theorem erratum3_zero_denom_at_first_family {k : ℕ} (hk : 0 < k) (cnt : Fin k → ℕ) :
    let m : Fin k := ⟨0, hk⟩
    (∑ p : Fin k, (cnt p : ℝ)) - (∑ p ∈ Finset.Ioi m, (cnt p : ℝ)) - (cnt m : ℝ) = 0 := by
  intro m
  have hIic : Finset.Iic m = {m} := by
    ext p
    simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, m]
    omega
  have hpart : (∑ p ∈ Finset.Iic m, (cnt p : ℝ)) + ∑ p ∈ Finset.Ioi m, (cnt p : ℝ) =
      ∑ p : Fin k, (cnt p : ℝ) := by
    have h1 : Finset.Iic m = Finset.univ.filter (· ≤ m) := by ext; simp
    have h2 : Finset.Ioi m = Finset.univ.filter (fun p ↦ ¬ p ≤ m) := by ext; simp
    rw [h1, h2]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ m) (fun p ↦ (cnt p : ℝ))
  rw [hIic, Finset.sum_singleton] at hpart
  linarith

/-- Concrete 2-family counterexample (`d = ![5, 2]`, `cnt = ![2, 1]`, `B = 1`) exhibiting all `2`
physical collisions leading to `[12]` at time `15`, and showing that a third step hits the
degenerate length-1 list where `redistributeDists [12] = []` and `collisionTime 1 1 12 = 0`. -/
theorem erratum3_witness_two_families :
    let d : Fin 2 → ℝ := ![5, 2]
    let cnt : Fin 2 → ℕ := ![2, 1]
    StrictAnti d ∧ (∀ p, 0 < d p) ∧ (∀ p, 1 ≤ cnt p) ∧
      (familyInitList d cnt).length = 3 ∧
      iterAbsorb 1 2 (0, familyInitList d cnt) = (15, [12]) ∧
      redistributeDists [12] = [] ∧
      collisionTime 1 1 12 = 0 ∧
      stepAbsorb 1 (15, [12]) = (15, []) := by
  intro d cnt
  have hanti : StrictAnti d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
    norm_num
  have hdpos : ∀ p : Fin 2, 0 < d p := fun p ↦ by fin_cases p <;> norm_num [d]
  have hcnt : ∀ p : Fin 2, 1 ≤ cnt p := fun p ↦ by fin_cases p <;> decide
  have hinit : familyInitList d cnt = [5, 5, 2] := by
    rw [familyInitList_def]
    simp [d, cnt, List.finRange_succ]
  have hlen : (familyInitList d cnt).length = 3 := by
    rw [hinit]
    norm_num
  have hstep1 : stepAbsorb 1 (0, [5, 5, 2]) = (3, [6, 6]) := by
    rw [stepAbsorb_def, collisionTime_def, redistributeDists_def]
    norm_num
  have hstep2 : stepAbsorb 1 (3, [6, 6]) = (15, [12]) := by
    rw [stepAbsorb_def, collisionTime_def, redistributeDists_def]
    norm_num
  have hiter : iterAbsorb 1 2 (0, familyInitList d cnt) = (15, [12]) := by
    rw [hinit, iterAbsorb_succ, hstep1, iterAbsorb_succ, hstep2, iterAbsorb_zero]
  have hred : redistributeDists [12] = [] := by
    rw [redistributeDists_def]
    simp
  have hcol : collisionTime 1 1 12 = 0 := by
    rw [collisionTime_def]
    norm_num
  have hstep3 : stepAbsorb 1 (15, [12]) = (15, []) := by
    rw [stepAbsorb_def]
    change (15 + collisionTime 1 1 ([12] : List ℝ).getLast!, redistributeDists [12]) = (15, [])
    rw [show ([12] : List ℝ).getLast! = 12 by simp, hcol, hred, add_zero]
  exact ⟨hanti, hdpos, hcnt, hlen, hiter, hred, hcol, hstep3⟩

/-- Repaired total coarsening time for all `N - 1` physical collisions across `k ≥ 1` families,
stopping at `cnt ⟨0, hk⟩ - 1` in the first family so the `r = cnt 0` zero denominator never
occurs. -/
def repairedFirstFamilyTime (B : ℝ) {k : ℕ} (hk : 0 < k) (dVals : Fin k → ℝ)
    (cnt : Fin k → ℕ) : ℝ :=
  (∑ p ∈ Finset.Ioi ⟨0, hk⟩, familyAbsorbTime B dVals cnt p) +
    (tildeDist dVals cnt ⟨0, hk⟩ / B) * (cnt ⟨0, hk⟩ : ℝ) *
      ∑ r ∈ Finset.Icc 1 (cnt ⟨0, hk⟩ - 1), 1 / ((cnt ⟨0, hk⟩ : ℝ) - (r : ℝ))

/-- Unfolding lemma for `repairedFirstFamilyTime`. -/
theorem repairedFirstFamilyTime_def (B : ℝ) {k : ℕ} (hk : 0 < k) (dVals : Fin k → ℝ)
    (cnt : Fin k → ℕ) :
    repairedFirstFamilyTime B hk dVals cnt =
      (∑ p ∈ Finset.Ioi ⟨0, hk⟩, familyAbsorbTime B dVals cnt p) +
        (tildeDist dVals cnt ⟨0, hk⟩ / B) * (cnt ⟨0, hk⟩ : ℝ) *
          ∑ r ∈ Finset.Icc 1 (cnt ⟨0, hk⟩ - 1), 1 / ((cnt ⟨0, hk⟩ : ℝ) - (r : ℝ)) := rfl

private lemma getLast!_append_singleton (l : List ℝ) (a : ℝ) :
    (l ++ [a]).getLast! = a := by
  induction l with
  | nil => rfl
  | cons _ xs ih =>
    cases xs with
    | nil => rfl
    | cons _ _ => simpa using ih

private lemma iterAbsorb_replicate {B : ℝ} (hB : B ≠ 0) (l : ℕ) :
    ∀ (t₀ a : ℝ),
      iterAbsorb B l (t₀, List.replicate (l + 1) a) =
        (t₀ + (a / B) * ((l + 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.Icc 1 l, 1 / (((l + 1 : ℕ) : ℝ) - (r : ℝ)),
         [a * ((l + 1 : ℕ) : ℝ)]) := by
  induction l with
  | zero =>
    intro t₀ a
    simp
  | succ l ih =>
    intro t₀ a
    have hl1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
    let a' : ℝ := a + a / ((l + 1 : ℕ) : ℝ)
    have hstep : stepAbsorb B (t₀, List.replicate (l + 2) a) =
        (t₀ + a * ((l + 2 : ℕ) : ℝ) / (((l + 1 : ℕ) : ℝ) * B), List.replicate (l + 1) a') := by
      have hlen : ((l + 1 + 1 : ℕ) : ℝ) - 1 = ((l + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [stepAbsorb_def, List.replicate_succ']
      simp only [collisionTime_def, redistributeDists_def, List.dropLast_concat,
        getLast!_append_singleton, List.length_append, List.length_replicate, List.length_singleton,
        List.map_replicate]
      rw [hlen]
    rw [iterAbsorb_succ, hstep, ih]
    have ha'_mul : a' * ((l + 1 : ℕ) : ℝ) = a * ((l + 2 : ℕ) : ℝ) := by
      dsimp only [a']
      push_cast
      field_simp [hl1]
      ring
    refine Prod.ext ?_ (by rw [ha'_mul])
    have ha'_div : (a' / B) * ((l + 1 : ℕ) : ℝ) = (a / B) * ((l + 2 : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, ha'_mul, mul_div_assoc]
      ring
    have hsum_shift :
        ∑ r ∈ Finset.Icc 1 l, 1 / (((l + 1 : ℕ) : ℝ) - (r : ℝ)) =
          ∑ r ∈ Finset.Ico 2 (l + 2), 1 / (((l + 2 : ℕ) : ℝ) - (r : ℝ)) := by
      rw [show Finset.Icc 1 l = Finset.Ico 1 (l + 1) from rfl,
        ← Finset.sum_Ico_add' (fun r : ℕ ↦ 1 / (((l + 2 : ℕ) : ℝ) - (r : ℝ))) 1 (l + 1) 1]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      push_cast
      ring_nf
    have hIcc_split :
        ∑ r ∈ Finset.Icc 1 (l + 1), 1 / (((l + 2 : ℕ) : ℝ) - (r : ℝ)) =
          1 / (((l + 2 : ℕ) : ℝ) - 1) +
            ∑ r ∈ Finset.Ico 2 (l + 2), 1 / (((l + 2 : ℕ) : ℝ) - (r : ℝ)) := by
      rw [show Finset.Icc 1 (l + 1) = Finset.Ico 1 (l + 2) from rfl,
        Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp
    have ht1 : a * ((l + 2 : ℕ) : ℝ) / (((l + 1 : ℕ) : ℝ) * B) =
        (a / B) * ((l + 2 : ℕ) : ℝ) * (1 / (((l + 2 : ℕ) : ℝ) - 1)) := by
      have hsub : ((l + 2 : ℕ) : ℝ) - 1 = ((l + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hsub]
      field_simp [hB, hl1]
    rw [add_assoc, ha'_div, hsum_shift, hIcc_split, ht1]
    ring

private lemma iterAbsorb_replicate_pos {B : ℝ} (hB : B ≠ 0) {n : ℕ} (hn : 1 ≤ n) (t₀ a : ℝ) :
    iterAbsorb B (n - 1) (t₀, List.replicate n a) =
      (t₀ + (a / B) * (n : ℝ) *
          ∑ r ∈ Finset.Icc 1 (n - 1), 1 / ((n : ℝ) - (r : ℝ)),
       [a * (n : ℝ)]) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using iterAbsorb_replicate hB l t₀ a

/-- Repaired exact evolution over all `(∑ p, cnt p) - 1` physical collisions starting from
`familyInitList dVals cnt`: the elapsed time equals `repairedFirstFamilyTime B hk dVals cnt` and
the single surviving inter-droplet distance equals `∑ p : Fin k, dVals p * (cnt p : ℝ)`. -/
theorem erratum3_iterAbsorb_total_eq {k : ℕ} (hk : 0 < k) {B : ℝ} (hB : B ≠ 0)
    (dVals : Fin k → ℝ) (cnt : Fin k → ℕ) (hcnt : ∀ p, 1 ≤ cnt p) :
    iterAbsorb B ((∑ p : Fin k, cnt p) - 1) (0, familyInitList dVals cnt) =
      (repairedFirstFamilyTime B hk dVals cnt,
       [∑ p : Fin k, dVals p * (cnt p : ℝ)]) := by
  let m₀ : Fin k := ⟨0, hk⟩
  have hcnt0 : 1 ≤ cnt m₀ := hcnt m₀
  rcases Nat.eq_or_lt_of_le hk with hk1 | hk2
  · subst hk1
    have hfin1 : List.finRange 1 = [0] := rfl
    have hinit : familyInitList dVals cnt = List.replicate (cnt m₀) (dVals m₀) := by
      rw [familyInitList_def, hfin1]
      simp [m₀, Fin.eq_zero]
    have htot : (∑ p : Fin 1, cnt p) - 1 = cnt m₀ - 1 := by
      simp [m₀, Fin.eq_zero]
    have hIoi : (Finset.Ioi (⟨0, hk⟩ : Fin 1)) = ∅ := by
      ext p
      simp [Fin.eq_zero p]
    have htilde : tildeDist dVals cnt ⟨0, hk⟩ = dVals m₀ := by
      rw [tildeDist_def, hIoi, Finset.sum_empty, zero_div, add_zero]
    have hsum_d : (∑ p : Fin 1, dVals p * (cnt p : ℝ)) = dVals m₀ * (cnt m₀ : ℝ) := by
      simp [m₀, Fin.eq_zero]
    rw [htot, hinit, iterAbsorb_replicate_pos hB hcnt0, repairedFirstFamilyTime_def]
    simp only [zero_add, hIoi, Finset.sum_empty, htilde, hsum_d]
    rfl
  · let m₁ : Fin k := ⟨1, hk2⟩
    have hm₁_ge : 1 ≤ (m₁ : ℕ) := le_rfl
    have hIic0 : Finset.Iic m₀ = {m₀} := by
      ext p
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, m₀]
      omega
    have hIoi0 : Finset.Ioi m₀ = Finset.Ici m₁ := by
      ext p
      simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_def, m₀, m₁]
      omega
    have hIio1 : Finset.Iio m₁ = {m₀} := by
      ext p
      simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, m₀, m₁]
      omega
    have hpart_nat : (∑ p : Fin k, cnt p) = cnt m₀ + ∑ p ∈ Finset.Ici m₁, cnt p := by
      have h1 : Finset.Iic m₀ = Finset.univ.filter (· ≤ m₀) := by ext; simp
      have h2 : Finset.Ioi m₀ = Finset.univ.filter (fun p ↦ ¬ p ≤ m₀) := by ext; simp
      have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ m₀) cnt
      rw [← h1, ← h2, hIic0, Finset.sum_singleton, hIoi0] at hsum
      exact hsum.symm
    have hsteps : (∑ p : Fin k, cnt p) - 1 =
        (∑ p ∈ Finset.Ici m₁, cnt p) + (cnt m₀ - 1) := by
      rw [hpart_nat]
      omega
    have hflt : (List.finRange k).filter (· < m₁) = [m₀] := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [List.finRange_succ, List.filter_cons]
      have hm0_lt : (0 : Fin (k' + 1)) < m₁ := by
        rw [Fin.lt_def]
        exact zero_lt_one
      have h0_eq : (0 : Fin (k' + 1)) = m₀ := rfl
      have hnil : ((List.finRange k').map Fin.succ).filter (· < m₁) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x hx ↦ ?_
        rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
        simp [Fin.lt_def, m₁]
      rw [decide_eq_true hm0_lt, h0_eq, hnil]
      rfl
    have htilde : dVals m₀ + (∑ s ∈ Finset.Ici m₁, dVals s * (cnt s : ℝ)) /
        (∑ s ∈ Finset.Iio m₁, (cnt s : ℝ)) = tildeDist dVals cnt m₀ := by
      rw [tildeDist_def, remainingAfter_def, hIic0, hIio1, hIoi0, Nat.cast_sum]
    rw [hsteps, iterAbsorb_add, iterAbsorb_families_eq B dVals cnt hcnt hm₁_ge,
      discreteCoarseningTime_eq_sum_familyAbsorbTime B dVals cnt hcnt m₁, hflt]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [htilde, iterAbsorb_replicate_pos hB hcnt0, repairedFirstFamilyTime_def, hIoi0]
    have hrem_cast : (remainingAfter cnt m₀ : ℝ) = (cnt m₀ : ℝ) := by
      rw [remainingAfter_def, hIic0, Finset.sum_singleton]
    have htilde_mul : tildeDist dVals cnt m₀ * (cnt m₀ : ℝ) =
        ∑ p : Fin k, dVals p * (cnt p : ℝ) := by
      have hcnt0R : (cnt m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [tildeDist_def, hrem_cast, add_mul, div_mul_cancel₀ _ hcnt0R]
      have h1 : Finset.Iic m₀ = Finset.univ.filter (· ≤ m₀) := by ext; simp
      have h2 : Finset.Ioi m₀ = Finset.univ.filter (fun p ↦ ¬ p ≤ m₀) := by ext; simp
      have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ m₀)
        (fun p ↦ dVals p * (cnt p : ℝ))
      rw [← h1, ← h2, hIic0, Finset.sum_singleton] at hsum
      exact hsum
    rw [htilde_mul]

/-! ## Erratum 4: Power-law and exponential density, sign reversal, and prefactors -/

/-- The unnormalized printed power-law integrand `(1 : ℝ) ^ (2 : ℝ) / x ^ (1 + (2 : ℝ))` at
`α = 2, A = 1` integrates over `(1, ∞)` to `1 / 2` rather than `1`, contrasting with
`integral_Ioi_A_powerLawDensity`. -/
theorem erratum4_printed_powerLawDensity_integral :
    ∫ x in Set.Ioi (1 : ℝ), (1 : ℝ) ^ (2 : ℝ) / x ^ (1 + (2 : ℝ)) = 1 / 2 ∧
      (∫ x in Set.Ioi (1 : ℝ), (1 : ℝ) ^ (2 : ℝ) / x ^ (1 + (2 : ℝ))) ≠ 1 ∧
      ∫ x in Set.Ioi (1 : ℝ), powerLawDensity 2 1 x = 1 := by
  have hint_eq : ∫ x in Set.Ioi (1 : ℝ), (1 : ℝ) ^ (2 : ℝ) / x ^ (1 + (2 : ℝ)) =
      (1 / 2 : ℝ) * ∫ x in Set.Ioi (1 : ℝ), powerLawDensity 2 1 x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [powerLawDensity_def, ite_eq_left hx.le]
    ring
  have hrep : ∫ x in Set.Ioi (1 : ℝ), powerLawDensity 2 1 x = 1 :=
    integral_Ioi_A_powerLawDensity (by norm_num) (by norm_num)
  have hval : ∫ x in Set.Ioi (1 : ℝ), (1 : ℝ) ^ (2 : ℝ) / x ^ (1 + (2 : ℝ)) = 1 / 2 := by
    rw [hint_eq, hrep, mul_one]
  exact ⟨hval, by rw [hval]; norm_num, hrep⟩

/-- At `α = 2, A = 1, B = 1, n = 1 / 2` (corresponding to `d = Real.sqrt 2 > 1`), the printed
formula for `T(n)` is strictly negative whereas `coarseningTimeCRL 1 (powerLawSurvival 2 1)
(Real.sqrt 2)` is strictly positive. -/
theorem erratum4_printed_powerLaw_time_neg :
    (2 * 1 / (1 * (2 - 1 : ℝ))) *
        ((1 / (1 - 2 : ℝ)) * ((1 / 2 : ℝ) ^ ((2 - 1 : ℝ) / 2) - 1) + Real.log (1 / 2)) < 0 ∧
      0 < coarseningTimeCRL 1 (powerLawSurvival 2 1) (Real.sqrt 2) := by
  have hpow : (1 / 2 : ℝ) ^ ((2 - 1 : ℝ) / 2) = Real.sqrt 2 / 2 := by
    rw [show ((2 - 1 : ℝ) / 2) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsq2]
    rw [Real.sq_sqrt (by norm_num)]
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by simp
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlog2 : (1 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hprinted :
      (2 * 1 / (1 * (2 - 1 : ℝ))) *
          ((1 / (1 - 2 : ℝ)) * ((1 / 2 : ℝ) ^ ((2 - 1 : ℝ) / 2) - 1) + Real.log (1 / 2)) =
        2 - Real.sqrt 2 - 2 * Real.log 2 := by
    rw [hpow, hlog_half]
    ring
  have hneg : 2 - Real.sqrt 2 - 2 * Real.log 2 < 0 := by linarith
  have harg : (1 : ℝ) * (1 / 2 : ℝ) ^ (-1 / (2 : ℝ)) = Real.sqrt 2 := by
    rw [one_mul, neg_div, Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num),
      inv_inv, ← one_div, ← Real.sqrt_eq_rpow]
  have htrue : coarseningTimeCRL 1 (powerLawSurvival 2 1) (Real.sqrt 2) =
      Real.sqrt 2 - 2 + 2 * Real.log 2 := by
    have h := coarseningTimeCRL_powerLawSurvival_as_n (α := 2) (A := 1) (B := 1) (n := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [harg, hpow, hlog_half] at h
    linarith
  exact ⟨by rw [hprinted]; exact hneg, by rw [htrue]; linarith⟩

private lemma not_tendsto_nhds_of_atTop {r : ℝ → ℝ} {L : ℝ}
    (hr_top : Tendsto r atTop atTop) (hr_nhds : Tendsto r atTop (𝓝 L)) : False := by
  obtain ⟨t, ht1, ht2⟩ :=
    ((hr_top.eventually_ge_atTop (L + 1)).and
      (hr_nhds.eventually (eventually_lt_nhds (by linarith : L < L + 1)))).exists
  linarith

private lemma not_isEquivalent_of_isEquivalent_const_mul {f g : ℝ → ℝ} {c : ℝ}
    (hf : f ~[atTop] fun t ↦ c * g t) (hc1 : c ≠ 1) (hg : ∀ t, g t ≠ 0) :
    ¬ (f ~[atTop] g) := by
  intro hfg
  have hequiv := hfg.symm.trans hf
  have htend : Tendsto (fun t ↦ (c * g t) / g t) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall hg)).mp hequiv.symm
  have hconst : Tendsto (fun _ : ℝ ↦ c) atTop (𝓝 1) :=
    htend.congr fun t ↦ mul_div_cancel_right₀ c (hg t)
  exact hc1 (tendsto_const_nhds_iff.mp hconst)

/-- For `α = 2, A = 1, B = 1`, the true coarsening rate `coarseningRate 1 (powerLawSurvival 2 1) 1`
is not asymptotically equivalent to `exp (-t * 1 * (2 - 1) / (2 * 1))` because the ratio converges
to `exp (-1) ≠ 1`. -/
theorem erratum4_not_isEquivalent_powerLaw_gt_one :
    ¬ (coarseningRate 1 (powerLawSurvival 2 1) 1 ~[atTop]
      fun t ↦ Real.exp (-t * 1 * (2 - 1) / (2 * 1))) := by
  have hrep := isEquivalent_coarseningRate_powerLaw_gt_one
    (α := 2) (A := 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
  have hnorm : Real.exp (-1 / (2 - 1 : ℝ)) = Real.exp (-1) := by norm_num
  rw [hnorm] at hrep
  have hexp_ne : Real.exp (-1) ≠ 1 :=
    ((Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)).trans_eq Real.exp_zero).ne
  exact not_isEquivalent_of_isEquivalent_const_mul hrep hexp_ne (fun _ ↦ Real.exp_ne_zero _)

/-- For `B = 1`, the exponential-distribution coarsening rate `coarseningRate 1 expSurvival 0` is
not asymptotically equivalent to `exp (-1 * t)` because the ratio converges to `exp (-1) ≠ 1`. -/
theorem erratum4_not_isEquivalent_exp :
    ¬ (coarseningRate 1 expSurvival 0 ~[atTop] fun t ↦ Real.exp (-1 * t)) := by
  have hrep := isEquivalent_coarseningRate_exp (B := 1) (by norm_num)
  have hexp_ne : Real.exp (-1) ≠ 1 :=
    ((Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)).trans_eq Real.exp_zero).ne
  exact not_isEquivalent_of_isEquivalent_const_mul hrep hexp_ne (fun _ ↦ Real.exp_ne_zero _)

/-! ## Erratum 5: Asymptotic rate for the non-monotone exponential distribution -/

private lemma tendsto_exp_mul_div_one_add_sq_atTop {c : ℝ} (hc : 0 < c) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun t : ℝ ↦ Real.exp (c * t) / (1 + a * t ^ 2)) atTop atTop := by
  have hmul_top : Tendsto (fun t : ℝ ↦ c * t) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(c * t))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hmul_top |>.congr
      fun t ↦ by simp
  have h2 : Tendsto (fun t : ℝ ↦ (a / c ^ 2) * ((c * t) ^ 2 * Real.exp (-(c * t))))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hmul_top)
  have hsum : Tendsto (fun t : ℝ ↦ (1 + a * t ^ 2) * Real.exp (-(c * t))) atTop (𝓝 0) := by
    have hadd := h0.add h2
    rw [add_zero] at hadd
    refine hadd.congr fun t ↦ ?_
    field_simp [hc.ne']
  have hgt0 : Tendsto (fun t : ℝ ↦ (1 + a * t ^ 2) * Real.exp (-(c * t))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsum, Eventually.of_forall fun t ↦
      mul_pos (by positivity) (Real.exp_pos _)⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp hgt0
  refine hinv.congr fun t ↦ ?_
  dsimp only [Function.comp_def]
  rw [mul_inv, ← Real.exp_neg, neg_neg, mul_comm, ← div_eq_mul_inv]

/-- For every `B > 0`, the ratio of `coarseningRate B nonMonotoneExpSurvival 0 t` to the printed
expression `(1 + 9 / B ^ 2 * t ^ 2) * Real.exp (-B * t)` diverges to `+∞`. -/
theorem erratum5_nonMonotoneExp_ratio_tendsto_atTop {B : ℝ} (hB : 0 < B) :
    Tendsto
      (fun t ↦ coarseningRate B nonMonotoneExpSurvival 0 t /
        ((1 + 9 / B ^ 2 * t ^ 2) * Real.exp (-B * t)))
      atTop atTop := by
  let f : ℝ → ℝ := fun t ↦ Real.exp ((nonMonotoneExpConst - 7) / 3) * Real.exp (-B * t / 3)
  let g : ℝ → ℝ := fun t ↦ (1 + 9 / B ^ 2 * t ^ 2) * Real.exp (-B * t)
  have hf_pos : ∀ t, f t ≠ 0 := fun t ↦
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hrat1 : Tendsto (fun t ↦ coarseningRate B nonMonotoneExpSurvival 0 t / f t) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall hf_pos)).mp
      (isEquivalent_coarseningRate_nonMonotoneExp hB)
  have hrat2 : Tendsto (fun t ↦ f t / g t) atTop atTop := by
    have hdiv : Tendsto (fun t ↦ Real.exp (2 * B / 3 * t) / (1 + 9 / B ^ 2 * t ^ 2))
        atTop atTop :=
      tendsto_exp_mul_div_one_add_sq_atTop (by positivity : 0 < 2 * B / 3) (9 / B ^ 2)
        (by positivity)
    have hmul := hdiv.const_mul_atTop (Real.exp_pos ((nonMonotoneExpConst - 7) / 3))
    refine hmul.congr fun t ↦ ?_
    dsimp only [f, g]
    have hexp : Real.exp (2 * B / 3 * t) = Real.exp (-B * t / 3) / Real.exp (-B * t) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [hexp]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hprod : Tendsto (fun t ↦ (coarseningRate B nonMonotoneExpSurvival 0 t / f t) * (f t / g t))
      atTop atTop :=
    hrat1.pos_mul_atTop zero_lt_one hrat2
  exact hprod.congr fun t ↦ div_mul_div_cancel₀ (hf_pos t)

/-- For every `B > 0`, `coarseningRate B nonMonotoneExpSurvival 0` is not asymptotically
equivalent to `(1 + 9 / B ^ 2 * t ^ 2) * Real.exp (-B * t)`. -/
theorem erratum5_not_isEquivalent_nonMonotoneExp {B : ℝ} (hB : 0 < B) :
    ¬ (coarseningRate B nonMonotoneExpSurvival 0 ~[atTop]
      fun t ↦ (1 + 9 / B ^ 2 * t ^ 2) * Real.exp (-B * t)) := by
  intro hequiv
  have hg_pos : ∀ t : ℝ, (1 + 9 / B ^ 2 * t ^ 2) * Real.exp (-B * t) ≠ 0 := fun t ↦
    (mul_pos (by positivity) (Real.exp_pos _)).ne'
  have hlim1 : Tendsto
      (fun t ↦ coarseningRate B nonMonotoneExpSurvival 0 t /
        ((1 + 9 / B ^ 2 * t ^ 2) * Real.exp (-B * t)))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall hg_pos)).mp hequiv
  exact not_tendsto_nhds_of_atTop (erratum5_nonMonotoneExp_ratio_tendsto_atTop hB) hlim1

/-! ## Erratum 6: Non-monotone mixture vs. pure power-law for `α > 1` -/

/-- For `α = 2, A = 1, B = 1`, the mixture coarsening rate decays strictly slower than the pure
power-law coarsening rate (`exp (-3 t / 7)` vs. `exp (-t / 2)`), so `coarseningRate 1
(nonMonotoneMixtureSurvival 2) 0` is not asymptotically equivalent to any constant multiple of
`coarseningRate 1 (powerLawSurvival 2 1) 1`. Note that the power-law exponential decay rate
`B * (α - 1) / α` is independent of `A > 0` (including the tail-matched scale `A = 3 ^ (-1/2)`),
whereas `T(d)` scales logarithmically with distinct coefficients `14 / 3` vs. `4` (`A = 1`) or
`4 * 3 ^ (-1/2)` (tail-matched). -/
theorem erratum6_nonMonotoneMixture_gt_one_rate_ne :
    ∀ c : ℝ,
      ¬ (coarseningRate 1 (nonMonotoneMixtureSurvival 2) 0 ~[atTop]
        fun t ↦ c * coarseningRate 1 (powerLawSurvival 2 1) 1 t) := by
  let mixRate := coarseningRate 1 (nonMonotoneMixtureSurvival 2) 0
  let powRate := coarseningRate 1 (powerLawSurvival 2 1) 1
  let M : ℝ := nonMonotoneMixtureMean 2
  let E : ℝ := nonMonotoneMixtureEntropy 2
  have hM : M = 7 / 3 := by
    dsimp only [M]
    rw [nonMonotoneMixtureMean_def]
    norm_num
  let fMix : ℝ → ℝ := fun t ↦ Real.exp (E / M) * Real.exp (-1 * t / M)
  let fPow : ℝ → ℝ := fun t ↦ Real.exp (-1 / (2 - 1)) * Real.exp (-t * 1 * (2 - 1) / (2 * 1))
  have hfMix_pos : ∀ t, fMix t ≠ 0 := fun t ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hfPow_pos : ∀ t, fPow t ≠ 0 := fun t ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hpowRate_pos : ∀ t, 0 < powRate t := fun t ↦
    coarseningRate_pos zero_le_one (fun x _ ↦ powerLawSurvival_pos (by norm_num) x) t
  have hmixRate_pos : ∀ t, 0 < mixRate t := fun t ↦
    coarseningRate_pos le_rfl (fun x _ ↦ nonMonotoneMixtureSurvival_pos (by norm_num) x) t
  have hmix_equiv : mixRate ~[atTop] fMix :=
    isEquivalent_coarseningRate_nonMonotoneMixture_gt_one (by norm_num) (by norm_num)
  have hpow_equiv : powRate ~[atTop] fPow :=
    isEquivalent_coarseningRate_powerLaw_gt_one (by norm_num) (by norm_num) (by norm_num)
  have h1 : Tendsto (fun t ↦ mixRate t / fMix t) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall hfMix_pos)).mp hmix_equiv
  have h2 : Tendsto (fun t ↦ fPow t / powRate t) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall (fun t ↦ (hpowRate_pos t).ne'))).mp hpow_equiv.symm
  have h3 : Tendsto (fun t ↦ fMix t / fPow t) atTop atTop := by
    have hlin : Tendsto (fun t : ℝ ↦ t / 14) atTop atTop :=
      ((tendsto_id : Tendsto (fun t : ℝ ↦ t) atTop atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 14)).congr fun t ↦ by simp [div_eq_mul_inv, mul_comm]
    have hexp_top : Tendsto (fun t : ℝ ↦ Real.exp (t / 14)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hlin
    have hconst_pos : 0 < Real.exp (E / M) / Real.exp (-1 / (2 - 1 : ℝ)) :=
      div_pos (Real.exp_pos _) (Real.exp_pos _)
    have hmul := hexp_top.const_mul_atTop hconst_pos
    refine hmul.congr fun t ↦ ?_
    dsimp only [fMix, fPow]
    rw [hM]
    have hexp : Real.exp (-1 * t / (7 / 3)) / Real.exp (-t * 1 * (2 - 1) / (2 * 1)) =
        Real.exp (t / 14) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [← hexp]
    ring
  have hratio_top : Tendsto (fun t ↦ mixRate t / powRate t) atTop atTop := by
    have h12 : Tendsto (fun t ↦ (mixRate t / fMix t) * (fPow t / powRate t)) atTop (𝓝 1) := by
      simpa only [mul_one] using h1.mul h2
    refine (h12.pos_mul_atTop zero_lt_one h3).congr fun t ↦ ?_
    have h12' : fMix t ≠ 0 := hfMix_pos t
    have h34 : powRate t ≠ 0 := (hpowRate_pos t).ne'
    have h56 : fPow t ≠ 0 := hfPow_pos t
    field_simp [h12', h34, h56]
  intro c hc
  by_cases hc0 : c = 0
  · subst hc0
    have hc' : mixRate ~[atTop] fun _ : ℝ ↦ (0 : ℝ) := by
      simpa only [zero_mul] using hc
    have hzero : ∀ᶠ t in atTop, ‖mixRate t - 0‖ ≤ 1 * ‖(0 : ℝ)‖ :=
      hc'.isLittleO.bound (by norm_num : (0 : ℝ) < 1)
    obtain ⟨t, ht⟩ := hzero.exists
    simp only [sub_zero, norm_zero, mul_zero, norm_le_zero_iff] at ht
    exact (hmixRate_pos t).ne' ht
  · have hmul_ne : ∀ t, c * powRate t ≠ 0 := fun t ↦ mul_ne_zero hc0 (hpowRate_pos t).ne'
    have hlim1 : Tendsto (fun t ↦ mixRate t / (c * powRate t)) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall hmul_ne)).mp hc
    have hlimc : Tendsto (fun t ↦ mixRate t / powRate t) atTop (𝓝 c) := by
      have hmul := hlim1.const_mul c
      rw [mul_one] at hmul
      refine hmul.congr fun t ↦ ?_
      field_simp [hc0, (hpowRate_pos t).ne']
    exact not_tendsto_nhds_of_atTop hratio_top hlimc

/-- At `α = 2, A = 1, B = 1`, the logarithmic growth coefficients of `coarseningTimeCRL` for the
mixture (`14 / 3`) and the pure power-law (`4`) differ, even though both grow proportionally to
`Real.log d`. -/
theorem erratum6_nonMonotoneMixture_gt_one_log_coeff :
    2 * nonMonotoneMixtureMean 2 / 1 = 14 / 3 ∧
      (2 : ℝ) ^ 2 * 1 / (1 * (2 - 1 : ℝ)) = 4 ∧
      2 * nonMonotoneMixtureMean 2 / 1 ≠ (2 : ℝ) ^ 2 * 1 / (1 * (2 - 1 : ℝ)) ∧
      coarseningTimeCRL 1 (nonMonotoneMixtureSurvival 2) ~[atTop]
        (fun d ↦ (14 / 3 : ℝ) * Real.log d) ∧
      coarseningTimeCRL 1 (powerLawSurvival 2 1) ~[atTop] (fun d ↦ (4 : ℝ) * Real.log d) := by
  have hM : 2 * nonMonotoneMixtureMean 2 / 1 = 14 / 3 := by
    rw [nonMonotoneMixtureMean_def]
    norm_num
  have hP : (2 : ℝ) ^ 2 * 1 / (1 * (2 - 1 : ℝ)) = 4 := by norm_num
  have hmix : coarseningTimeCRL 1 (nonMonotoneMixtureSurvival 2) ~[atTop]
      fun d ↦ (14 / 3 : ℝ) * Real.log d := by
    simpa [hM] using
      isEquivalent_coarseningTimeCRL_nonMonotoneMixture_gt_one (α := 2) (B := 1)
        (by norm_num) (by norm_num)
  have hpow : coarseningTimeCRL 1 (powerLawSurvival 2 1) ~[atTop]
      fun d ↦ (4 : ℝ) * Real.log d := by
    have hlog : Tendsto (fun d : ℝ ↦ (2 * (d⁻¹ - 1) + 4 * Real.log d) / (4 * Real.log d))
        atTop (𝓝 1) := by
      have hinv : Tendsto (fun d : ℝ ↦ 2 * (d⁻¹ - 1) / (4 * Real.log d)) atTop (𝓝 0) := by
        have hnum : Tendsto (fun d : ℝ ↦ 2 * (d⁻¹ - 1)) atTop (𝓝 (-2)) := by
          simpa using ((tendsto_inv_atTop_zero.sub_const (1 : ℝ)).const_mul (2 : ℝ))
        exact hnum.div_atTop (Real.tendsto_log_atTop.const_mul_atTop (by norm_num))
      have h1 := hinv.add_const (1 : ℝ)
      rw [zero_add] at h1
      refine h1.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun d hd ↦ ?_)
      have hld : Real.log d ≠ 0 := (Real.log_pos hd).ne'
      field_simp [hld]
    refine Asymptotics.isEquivalent_of_tendsto_one
      (hlog.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun d hd ↦ ?_))
    have hex := coarseningTimeCRL_powerLawSurvival_ne_one (α := 2) (A := 1) (B := 1) (d := d)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd
    have hpow_neg1 : (d / 1) ^ (1 - (2 : ℝ)) = d⁻¹ := by
      rw [div_one, show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    dsimp only [Pi.div_apply]
    rw [hex, hpow_neg1, div_one]
    congr 1
    ring
  exact ⟨hM, hP, by rw [hM, hP]; norm_num, hmix, hpow⟩

/-! ## Erratum 7: Appendix B un-normalized `N` factor and fixed-`m` logarithm -/

/-- Printed Appendix B coarsening time formula retaining an un-divided `N` factor and evaluating
every summand with the fixed outer family `m` inside the logarithm. -/
def printedAppendixBTime (B : ℝ) (N : ℕ) {k : ℕ} (dVals pVals : Fin k → ℝ) (m : Fin k) : ℝ :=
  ∑ p ∈ Finset.Ici m,
    (1 / B) * ((N : ℝ) * dVals p + ∑ q ∈ Finset.Ici p, (dVals q - dVals p) * pVals q) *
      Real.log ((1 - ∑ q ∈ Finset.Ioi m, pVals q) / (1 - ∑ q ∈ Finset.Ici m, pVals q))

/-- Unfolding lemma for `printedAppendixBTime`. -/
theorem printedAppendixBTime_def (B : ℝ) (N : ℕ) {k : ℕ} (dVals pVals : Fin k → ℝ) (m : Fin k) :
    printedAppendixBTime B N dVals pVals m =
      ∑ p ∈ Finset.Ici m,
        (1 / B) * ((N : ℝ) * dVals p + ∑ q ∈ Finset.Ici p, (dVals q - dVals p) * pVals q) *
          Real.log ((1 - ∑ q ∈ Finset.Ioi m, pVals q) / (1 - ∑ q ∈ Finset.Ici m, pVals q)) :=
  rfl

/-- On `k = 3`, `dVals = ![10, 5, 2]`, `pVals = ![1 / 2, 1 / 4, 1 / 4]`, `m = 1`, `B = 1`, the
printed Appendix B expression diverges to `+∞` as `N → ∞`, and even after dropping the spurious
`N` factor the resulting fixed-`m` logarithm formula differs strictly from
`coarseningTimeCRL 1 (stepSurvival dVals pVals) (dVals 1)`. -/
theorem erratum7_printedAppendixBTime_diverges :
    let dVals : Fin 3 → ℝ := ![10, 5, 2]
    let pVals : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let fixedMLogTime : ℝ :=
      ∑ p ∈ Finset.Ici (1 : Fin 3),
        (1 / (1 : ℝ)) * (dVals p + ∑ q ∈ Finset.Ici p, (dVals q - dVals p) * pVals q) *
          Real.log ((1 - ∑ q ∈ Finset.Ioi (1 : Fin 3), pVals q) /
            (1 - ∑ q ∈ Finset.Ici (1 : Fin 3), pVals q))
    Tendsto (fun N : ℕ ↦ printedAppendixBTime 1 N dVals pVals 1) atTop atTop ∧
      fixedMLogTime ≠ coarseningTimeCRL 1 (stepSurvival dVals pVals) (dVals 1) := by
  intro dVals pVals fixedMLogTime
  have hne12 : (1 : Fin 3) ≠ 2 := by decide
  have hne01 : (0 : Fin 3) ≠ 1 := by decide
  have hIci1 : (Finset.Ici (1 : Fin 3)) = {1, 2} := by decide
  have hIci2 : (Finset.Ici (2 : Fin 3)) = {2} := by decide
  have hIoi1 : (Finset.Ioi (1 : Fin 3)) = {2} := by decide
  have hIic1 : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
  have hIic2 : (Finset.Iic (2 : Fin 3)) = Finset.univ := by decide
  have hIio1 : (Finset.Iio (1 : Fin 3)) = {0} := by decide
  have hIio2 : (Finset.Iio (2 : Fin 3)) = {0, 1} := by decide
  have hprinted_eq : ∀ N : ℕ,
      printedAppendixBTime 1 N dVals pVals 1 = (7 * (N : ℝ) - 3 / 4) * Real.log (3 / 2) := by
    intro N
    rw [printedAppendixBTime_def, hIci1, Finset.sum_pair hne12, hIci1, hIci2, hIoi1]
    simp only [Finset.sum_singleton, Finset.sum_pair hne12, Matrix.cons_val_one,
      Matrix.cons_val, dVals, pVals]
    ring_nf
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have htend : Tendsto (fun N : ℕ ↦ printedAppendixBTime 1 N dVals pVals 1) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ ↦ 7 * (N : ℝ) - 3 / 4) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 7)).atTop_add
        (tendsto_const_nhds (x := (-3 / 4 : ℝ))) |>.congr fun N ↦ by ring
    exact (h1.atTop_mul_const hlog32_pos).congr fun N ↦ (hprinted_eq N).symm
  have hfixed_eq : fixedMLogTime = (25 / 4) * Real.log (3 / 2) := by
    dsimp only [fixedMLogTime]
    rw [hIci1, Finset.sum_pair hne12, hIci1, hIci2, hIoi1]
    simp only [Finset.sum_singleton, Finset.sum_pair hne12, Matrix.cons_val_one,
      Matrix.cons_val, dVals, pVals]
    ring_nf
  have hd_anti : StrictAnti dVals := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [dVals] <;> norm_num
  have hd_pos : ∀ p, 0 < dVals p := fun p ↦ by fin_cases p <;> norm_num [dVals]
  have hp_pos : ∀ p, 0 < pVals p := fun p ↦ by fin_cases p <;> norm_num [pVals]
  have hp_sum : ∑ p, pVals p = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [pVals]
  have hcrl_eq : coarseningTimeCRL 1 (stepSurvival dVals pVals) (dVals 1) =
      (17 / 4) * Real.log (3 / 2) + 2 * Real.log (4 / 3) := by
    rw [coarseningTimeCRL_stepSurvival 1 hd_anti hd_pos hp_pos hp_sum
        (by decide : 1 ≤ ((1 : Fin 3) : ℕ)),
      hIci1, Finset.sum_pair hne12, hIci1, hIci2, hIic1, hIic2, hIio1, hIio2]
    simp only [Finset.sum_singleton, Finset.sum_pair hne12, Finset.sum_pair hne01,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dVals, pVals]
    norm_num
  have hlog_lt : Real.log (4 / 3) < Real.log (3 / 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨htend, ?_⟩
  rw [hfixed_eq, hcrl_eq]
  linarith

/-- Repaired Appendix B discrete-to-continuum witness on `dVals = ![10, 5, 2]`,
`pVals = ![1 / 2, 1 / 4, 1 / 4]`, `m = 1`, `B = 1` using `cntSeq N = ![2 * (N + 1), N + 1, N + 1]`:
`discreteCoarseningTime 1 dVals (cntSeq N) 1 / (4 * (N + 1))` converges to the exact continuum
limit `(17 / 4) * Real.log (3 / 2) + 2 * Real.log (4 / 3)`. -/
theorem erratum7_repaired_appendixB_witness :
    let dVals : Fin 3 → ℝ := ![10, 5, 2]
    let cntSeq : ℕ → Fin 3 → ℕ := fun N ↦ ![2 * (N + 1), N + 1, N + 1]
    Tendsto
      (fun N ↦ discreteCoarseningTime 1 dVals (cntSeq N) 1 / (∑ q : Fin 3, (cntSeq N q : ℝ)))
      atTop
      (𝓝 ((17 / 4) * Real.log (3 / 2) + 2 * Real.log (4 / 3))) := by
  intro dVals cntSeq
  let pVals : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  have hd_anti : StrictAnti dVals := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [dVals] <;> norm_num
  have hd_pos : ∀ p, 0 < dVals p := fun p ↦ by fin_cases p <;> norm_num [dVals]
  have hp_pos : ∀ p, 0 < pVals p := fun p ↦ by fin_cases p <;> norm_num [pVals]
  have hcnt : ∀ N p, 1 ≤ cntSeq N p := fun N p ↦ by fin_cases p <;> simp [cntSeq]; omega
  have htot_eq : ∀ N : ℕ, ∑ q : Fin 3, (cntSeq N q : ℝ) = 4 * ((N : ℝ) + 1) := by
    intro N
    rw [Fin.sum_univ_three]
    simp [cntSeq]
    ring
  have hlim : ∀ p, Tendsto (fun N ↦ (cntSeq N p : ℝ) / (∑ q : Fin 3, (cntSeq N q : ℝ)))
      atTop (𝓝 (pVals p)) := by
    intro p
    have hconst : (fun N ↦ (cntSeq N p : ℝ) / (∑ q : Fin 3, (cntSeq N q : ℝ))) =
        fun _ ↦ pVals p := by
      ext N
      rw [htot_eq]
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      fin_cases p <;> simp [cntSeq, pVals] <;> field_simp [hN1]; norm_num
    rw [hconst]
    exact tendsto_const_nhds
  have htot : Tendsto (fun N ↦ ∑ q : Fin 3, (cntSeq N q : ℝ)) atTop atTop := by
    simp_rw [htot_eq]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
      (by norm_num : (0 : ℝ) < 4)
  have ht := tendsto_discreteCoarseningTime_div_atTop 1 hd_anti hd_pos hp_pos
    (by decide : 1 ≤ ((1 : Fin 3) : ℕ)) cntSeq hcnt hlim htot
  have hp_sum : ∑ p, pVals p = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [pVals]
  have hne12 : (1 : Fin 3) ≠ 2 := by decide
  have hne01 : (0 : Fin 3) ≠ 1 := by decide
  have hIci1 : (Finset.Ici (1 : Fin 3)) = {1, 2} := by decide
  have hIci2 : (Finset.Ici (2 : Fin 3)) = {2} := by decide
  have hIic1 : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
  have hIic2 : (Finset.Iic (2 : Fin 3)) = Finset.univ := by decide
  have hIio1 : (Finset.Iio (1 : Fin 3)) = {0} := by decide
  have hIio2 : (Finset.Iio (2 : Fin 3)) = {0, 1} := by decide
  have hcrl_eq : coarseningTimeCRL 1 (stepSurvival dVals pVals) (dVals 1) =
      (17 / 4) * Real.log (3 / 2) + 2 * Real.log (4 / 3) := by
    rw [coarseningTimeCRL_stepSurvival 1 hd_anti hd_pos hp_pos hp_sum
        (by decide : 1 ≤ ((1 : Fin 3) : ℕ)),
      hIci1, Finset.sum_pair hne12, hIci1, hIci2, hIic1, hIic2, hIio1, hIio2]
    simp only [Finset.sum_singleton, Finset.sum_pair hne12, Finset.sum_pair hne01,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dVals, pVals]
    norm_num
  rwa [hcrl_eq] at ht

end Papers.arxiv_1207_1057

end
