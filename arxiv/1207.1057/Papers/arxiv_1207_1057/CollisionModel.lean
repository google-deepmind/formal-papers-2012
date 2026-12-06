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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exactly Solvable Collision/Absorption Model and Discrete Coarsening Law

This module formalizes Section 3 (the migration ODE subsystem, explicit distance evolution,
recursive collision/absorption model, and discrete coarsening law) of Georgy Kitavtsev's paper
*Coarsening rates for the dynamics of slipping droplets* (`arXiv:1207.1057`), in Lean with standard
axioms. The continuum coarsening law and Appendix B discrete-to-continuum limit live in
`Papers.arxiv_1207_1057.ContinuumLaw`.

## Main declarations

- `IsMigrationODESolution`, `linearMigrationProfile`, `exists_unique_isMigrationODESolution`:
  existence and uniqueness of the linear migration profile solving the tridiagonal migration
  subsystem in the infinite-slip regime.
- `dropletDists`, `dropletDists_linearMigrationProfile`, `collisionTime`, `redistributeDists`,
  `dropletDists_at_collisionTime`: explicit inter-droplet distance evolution, collision time,
  post-collision uniform distance redistribution, and order preservation.
- `stepAbsorb`, `iterAbsorb`, `singleAbsorbTime`, `singleAbsorbTime_recurrence`,
  `familyInitList`, `remainingAfter`, `tildeDist`, `familyAbsorbTime`, `discreteCoarseningTime`,
  `iterAbsorb_time_eq_discreteCoarseningTime`: recursive collision simulation for `k` ordered
  families and exact equivalence with the discrete coarsening law, plus a numerical witness.

## Source correspondence

- Section 3, eq. (3.1)–(3.3): `IsMigrationODESolution`, `linearMigrationProfile`,
  `exists_unique_isMigrationODESolution`.
- Section 3, eq. (3.4)–(3.5): `dropletDists`, `dropletDists_linearMigrationProfile`,
  `collisionTime`, `redistributeDists`, `dropletDists_at_collisionTime`.
- Section 3, eq. (3.7)–(3.10): `singleAbsorbTime_recurrence`, `familyAbsorbTime`,
  `discreteCoarseningTime`, `iterAbsorb_time_eq_discreteCoarseningTime`.

## Formalization Notes

- Section 3, eq. (3.1) writes $i = 2, \dots, N - 1$ before giving $X_i(t)$ for
  $i = 1, \dots, N - 1$; `IsMigrationODESolution` includes all interior indices `1 ≤ i` with
  `i + 1 ≤ N`.
- Section 3, eq. (3.9)–(3.10) sum $r$ from $1$ to $i_m$ (with typo $i_p$ in eq. (3.9)) and
  allow $m = 1$, where the $r = i_1$ denominator vanishes;
  `iterAbsorb_time_eq_discreteCoarseningTime` restricts to `1 ≤ (m : ℕ)` ($m \ge 2$ in 1-based
  indexing), and `Papers.arxiv_1207_1057.Errata` provides the repaired first-family total time.
- In `dropletDists_linearMigrationProfile_lt_of_lt`, the rightmost boundary interval $i = N - 1$
  evolves as $d_{N-1}(t) = d_{N-1}(0) + B \frac{N-1}{N} t$ rather than
  $d_j(t) = d_j(0) - \frac{B}{N} t$, and `redistributeDists` drops entry `N - 1` upon boundary
  collision while preserving order on surviving entries; hence `hlast : ¬ (i : ℕ) + 1 = N` is an
  explicit condition on the larger surviving index `i`.
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_1207_1057

/-! ## Section 1: Migration ODE subsystem -/

/-- A trajectory `X : ℝ → Fin (N + 1) → ℝ` solves the migration ODE subsystem on `[0, T]` with
parameters `ν`, `I` and constant droplet pressures `P` if `X` is differentiable on `[0, T]` with
zero boundary velocities and tridiagonal second differences `(P_{i+1} - P_{i-1}) / (ν * I)` for
every interior index `1 ≤ i ≤ N - 1`. -/
def IsMigrationODESolution (N : ℕ) (ν I : ℝ) (P : Fin (N + 1) → ℝ)
    (X : ℝ → Fin (N + 1) → ℝ) (T : ℝ) : Prop :=
  ∃ V : ℝ → Fin (N + 1) → ℝ,
    (∀ t ∈ Icc 0 T, ∀ i : Fin (N + 1), HasDerivAt (fun s ↦ X s i) (V t i) t) ∧
    (∀ t ∈ Icc 0 T, V t 0 = 0 ∧ V t (Fin.last N) = 0) ∧
    (∀ t ∈ Icc 0 T, ∀ (i : ℕ) (hi1 : 1 ≤ i) (hiN : i + 1 ≤ N),
      V t ⟨i + 1, Nat.lt_succ_of_le hiN⟩ - 2 * V t ⟨i, by omega⟩ + V t ⟨i - 1, by omega⟩ =
        (P ⟨i + 1, Nat.lt_succ_of_le hiN⟩ - P ⟨i - 1, by omega⟩) / (ν * I))

theorem isMigrationODESolution_def (N : ℕ) (ν I : ℝ) (P : Fin (N + 1) → ℝ)
    (X : ℝ → Fin (N + 1) → ℝ) (T : ℝ) :
    IsMigrationODESolution N ν I P X T ↔
      ∃ V : ℝ → Fin (N + 1) → ℝ,
        (∀ t ∈ Icc 0 T, ∀ i : Fin (N + 1), HasDerivAt (fun s ↦ X s i) (V t i) t) ∧
        (∀ t ∈ Icc 0 T, V t 0 = 0 ∧ V t (Fin.last N) = 0) ∧
        (∀ t ∈ Icc 0 T, ∀ (i : ℕ) (hi1 : 1 ≤ i) (hiN : i + 1 ≤ N),
          V t ⟨i + 1, Nat.lt_succ_of_le hiN⟩ - 2 * V t ⟨i, by omega⟩ +
              V t ⟨i - 1, by omega⟩ =
            (P ⟨i + 1, Nat.lt_succ_of_le hiN⟩ - P ⟨i - 1, by omega⟩) / (ν * I)) :=
  Iff.rfl

/-- The explicit linear droplet-position trajectory with initial positions `X₀` and velocity
parameter `B`, keeping the final droplet `i = N` fixed. -/
def linearMigrationProfile (N : ℕ) (B : ℝ) (X₀ : Fin (N + 1) → ℝ)
    (t : ℝ) (i : Fin (N + 1)) : ℝ :=
  if (i : ℕ) < N then X₀ i + (B * (i : ℝ) / N) * t else X₀ i

theorem linearMigrationProfile_def (N : ℕ) (B : ℝ) (X₀ : Fin (N + 1) → ℝ)
    (t : ℝ) (i : Fin (N + 1)) :
    linearMigrationProfile N B X₀ t i =
      if (i : ℕ) < N then X₀ i + (B * (i : ℝ) / N) * t else X₀ i := rfl

/-- Velocity profile corresponding to `linearMigrationProfile`. -/
def linearMigrationVelocity (N : ℕ) (B : ℝ) (i : Fin (N + 1)) : ℝ :=
  if (i : ℕ) < N then B * (i : ℝ) / N else 0

theorem linearMigrationVelocity_def (N : ℕ) (B : ℝ) (i : Fin (N + 1)) :
    linearMigrationVelocity N B i = if (i : ℕ) < N then B * (i : ℝ) / N else 0 := rfl

private theorem hasDerivAt_linearMigrationProfile (N : ℕ) (B : ℝ) (X₀ : Fin (N + 1) → ℝ)
    (t : ℝ) (i : Fin (N + 1)) :
    HasDerivAt (fun s ↦ linearMigrationProfile N B X₀ s i)
      (linearMigrationVelocity N B i) t := by
  unfold linearMigrationProfile linearMigrationVelocity
  split_ifs
  · simpa using ((hasDerivAt_id t).const_mul (B * (i : ℝ) / N)).const_add (X₀ i)
  · exact hasDerivAt_const t (X₀ i)

private theorem tridiagonal_linearMigrationVelocity (N : ℕ) (B : ℝ)
    {i : ℕ} (hi1 : 1 ≤ i) (hiN : i + 1 ≤ N) :
    linearMigrationVelocity N B ⟨i + 1, Nat.lt_succ_of_le hiN⟩ -
        2 * linearMigrationVelocity N B ⟨i, by omega⟩ +
        linearMigrationVelocity N B ⟨i - 1, by omega⟩ =
      if i + 1 = N then -B else 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hi_lt : i < N := by omega
  have him_lt : i - 1 < N := by omega
  unfold linearMigrationVelocity
  simp only [hi_lt, him_lt, ↓reduceIte]
  split_ifs with hlt heq heq
  · omega
  · rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hi1, Nat.cast_one]; ring
  · have hN_eq : (N : ℝ) = (i : ℝ) + 1 := by exact_mod_cast heq.symm
    rw [Nat.cast_sub hi1, Nat.cast_one]; field_simp; rw [hN_eq]; ring
  · omega

private theorem linear_velocity_unique {N : ℕ} {B : ℝ} {v : Fin (N + 1) → ℝ}
    (hv0 : v 0 = 0) (hvN : v (Fin.last N) = 0)
    (htri : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hiN : i + 1 ≤ N),
      v ⟨i + 1, Nat.lt_succ_of_le hiN⟩ - 2 * v ⟨i, by omega⟩ + v ⟨i - 1, by omega⟩ =
        if i + 1 = N then -B else 0) :
    ∀ i : Fin (N + 1), v i = linearMigrationVelocity N B i := by
  by_cases hN0 : N = 0
  · subst hN0; intro i; fin_cases i; simpa [linearMigrationVelocity] using hv0
  by_cases hN1 : N = 1
  · subst hN1; intro i; fin_cases i
    · simpa [linearMigrationVelocity] using hv0
    · simpa [linearMigrationVelocity, Fin.last] using hvN
  have hN2 : 2 ≤ N := by omega
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlin : ∀ (k : ℕ) (_hk : k ≤ N - 1),
      v ⟨k, by omega⟩ = (k : ℝ) * v ⟨1, by omega⟩ := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · simpa using hv0
      · simp
      · have hk1 : k + 1 ≤ N - 1 := by omega
        have hk0 : k ≤ N - 1 := by omega
        have hkN : (k + 1) + 1 ≤ N := by omega
        have hne : (k + 1) + 1 ≠ N := by omega
        have hrec := htri (k + 1) (by omega) hkN
        simp only [hne, ↓reduceIte] at hrec
        have ih1 := ih (k + 1) (by omega) hk1
        have ih0 := ih k (by omega) hk0
        have hidx2 : (⟨k + 1 + 1, Nat.lt_succ_of_le hkN⟩ : Fin (N + 1)) = ⟨k + 2, by omega⟩ := rfl
        have hidx0 : (⟨k + 1 - 1, by omega⟩ : Fin (N + 1)) = ⟨k, by omega⟩ := Fin.ext rfl
        rw [hidx2, hidx0] at hrec
        have hstep : v ⟨k + 2, by omega⟩ =
            2 * v ⟨k + 1, by omega⟩ - v ⟨k, by omega⟩ := by linarith
        rw [hstep, ih1, ih0]; push_cast; ring
  have hlast := htri (N - 1) (by omega) (by omega)
  have heqN : N - 1 + 1 = N := by omega
  simp only [heqN, ↓reduceIte] at hlast
  have hN_eq : (⟨N, by omega⟩ : Fin (N + 1)) = Fin.last N := rfl
  have h1 := hlin (N - 1) le_rfl
  have h2 := hlin (N - 2) (by omega)
  have hidx : (⟨N - 1 - 1, by omega⟩ : Fin (N + 1)) = ⟨N - 2, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [hN_eq, hvN, h1, hidx, h2] at hlast
  rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sub hN2, Nat.cast_two] at hlast
  have hv1 : v ⟨1, by omega⟩ = B / N := (eq_div_iff hNpos).mpr (by linarith)
  intro i
  unfold linearMigrationVelocity
  split_ifs with hi
  · have hki := hlin i.1 (by omega)
    have hi_eq : (⟨i.1, by omega⟩ : Fin (N + 1)) = i := Fin.ext rfl
    rw [hi_eq] at hki
    rw [hki, hv1]; ring
  · have hiN : i = Fin.last N := Fin.ext (by simp; omega)
    rw [hiN, hvN]

private theorem pressure_diff_eq (N : ℕ) (ν I p pBar B : ℝ) (P : Fin (N + 1) → ℝ)
    (hP : ∀ i : Fin (N + 1), ((i : ℕ) < N → P i = p) ∧ ((i : ℕ) = N → P i = pBar))
    (hνI : ν * I ≠ 0) (hB : B = (p - pBar) / (ν * I))
    {i : ℕ} (hi1 : 1 ≤ i) (hiN : i + 1 ≤ N) :
    (P ⟨i + 1, Nat.lt_succ_of_le hiN⟩ - P ⟨i - 1, by omega⟩) / (ν * I) =
      if i + 1 = N then -B else 0 := by
  have him : P ⟨i - 1, by omega⟩ = p := (hP _).1 (by simp; omega)
  rw [him]
  split_ifs with h
  · have hip : P ⟨i + 1, Nat.lt_succ_of_le hiN⟩ = pBar := (hP _).2 (by simpa using h)
    rw [hip, div_eq_iff hνI, hB, neg_mul, div_mul_cancel₀ _ hνI]; ring
  · have hip : P ⟨i + 1, Nat.lt_succ_of_le hiN⟩ = p := (hP _).1 (by simp; omega)
    rw [hip, sub_self, zero_div]

/-- The explicit linear profile `linearMigrationProfile` solves the migration ODE subsystem
whenever pressures satisfy `P i = p` for `i < N` and `P N = pBar`. -/
theorem isMigrationODESolution_linear (N : ℕ) (ν I p pBar B : ℝ) (P : Fin (N + 1) → ℝ)
    (X₀ : Fin (N + 1) → ℝ) (T : ℝ)
    (hP : ∀ i : Fin (N + 1), ((i : ℕ) < N → P i = p) ∧ ((i : ℕ) = N → P i = pBar))
    (hνI : ν * I ≠ 0) (hB : B = (p - pBar) / (ν * I)) :
    IsMigrationODESolution N ν I P (linearMigrationProfile N B X₀) T := by
  refine ⟨fun _ ↦ linearMigrationVelocity N B, ?_, ?_, ?_⟩
  · intro t _ i; exact hasDerivAt_linearMigrationProfile N B X₀ t i
  · intro t _
    exact ⟨by simp only [linearMigrationVelocity]; split_ifs <;> simp,
      by simp [linearMigrationVelocity]⟩
  · intro t _ i hi1 hiN
    rw [tridiagonal_linearMigrationVelocity N B hi1 hiN,
      pressure_diff_eq N ν I p pBar B P hP hνI hB hi1 hiN]

/-- Uniqueness of solutions to the migration ODE subsystem on `[0, T]` with initial positions `X₀`
and two-value pressures `P i = p` (`i < N`), `P N = pBar`. -/
theorem eq_linear_of_isMigrationODESolution (N : ℕ) (ν I p pBar B : ℝ) (P : Fin (N + 1) → ℝ)
    (X : ℝ → Fin (N + 1) → ℝ) (X₀ : Fin (N + 1) → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hX0 : X 0 = X₀)
    (hP : ∀ i : Fin (N + 1), ((i : ℕ) < N → P i = p) ∧ ((i : ℕ) = N → P i = pBar))
    (hνI : ν * I ≠ 0) (hB : B = (p - pBar) / (ν * I))
    (hsol : IsMigrationODESolution N ν I P X T) :
    ∀ t ∈ Icc 0 T, ∀ i : Fin (N + 1), X t i = linearMigrationProfile N B X₀ t i := by
  rcases hsol with ⟨V, hderiv, hbc, htri⟩
  have hV : ∀ t ∈ Icc 0 T, ∀ i : Fin (N + 1), V t i = linearMigrationVelocity N B i := by
    intro t ht
    refine linear_velocity_unique (hbc t ht).1 (hbc t ht).2 ?_
    intro i hi1 hiN
    rw [htri t ht i hi1 hiN, pressure_diff_eq N ν I p pBar B P hP hνI hB hi1 hiN]
  intro t ht i
  have hdiff : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun u ↦ X u i - linearMigrationProfile N B X₀ u i) 0 (Icc 0 T) s := by
    intro s hs
    have hd := (hderiv s hs i).sub (hasDerivAt_linearMigrationProfile N B X₀ s i)
    rw [hV s hs i, sub_self] at hd
    exact hd.hasDerivWithinAt
  have hnorm := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hdiff
    (fun _ _ ↦ by norm_num) (⟨le_rfl, hT⟩ : (0 : ℝ) ∈ Icc 0 T) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  have h0 : X 0 i - linearMigrationProfile N B X₀ 0 i = 0 := by
    simp [hX0, linearMigrationProfile]
  linarith

/-- Existence and uniqueness on `[0, T]` for the migration ODE subsystem: `linearMigrationProfile`
is a solution on `[0, T]`, and any solution satisfying `X 0 = X₀` agrees with it everywhere on
`[0, T]`. -/
theorem exists_unique_isMigrationODESolution (N : ℕ) (ν I p pBar B : ℝ) (P : Fin (N + 1) → ℝ)
    (X₀ : Fin (N + 1) → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hP : ∀ i : Fin (N + 1), ((i : ℕ) < N → P i = p) ∧ ((i : ℕ) = N → P i = pBar))
    (hνI : ν * I ≠ 0) (hB : B = (p - pBar) / (ν * I)) :
    IsMigrationODESolution N ν I P (linearMigrationProfile N B X₀) T ∧
      ∀ X : ℝ → Fin (N + 1) → ℝ, X 0 = X₀ → IsMigrationODESolution N ν I P X T →
        ∀ t ∈ Icc 0 T, ∀ i : Fin (N + 1), X t i = linearMigrationProfile N B X₀ t i :=
  ⟨isMigrationODESolution_linear N ν I p pBar B P X₀ T hP hνI hB,
    fun X hX0 hsol ↦ eq_linear_of_isMigrationODESolution N ν I p pBar B P X X₀ T hT hX0 hP hνI
      hB hsol⟩

/-! ## Section 2: Distance evolution, collision time, redistribution, and order preservation -/

/-- Inter-droplet distances in 0-based `Fin N` indexing: `X_{i+1} - X_i` for `i + 1 < N` and
`X_N - X_{N-1} - R_N - R_{N-1}` for the last gap `i + 1 = N`. -/
def dropletDists (N : ℕ) (R X : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  if (i : ℕ) + 1 < N then X i.succ - X i.castSucc
  else X (Fin.last N) - X i.castSucc - R (Fin.last N) - R i.castSucc

theorem dropletDists_def (N : ℕ) (R X : Fin (N + 1) → ℝ) (i : Fin N) :
    dropletDists N R X i =
      if (i : ℕ) + 1 < N then X i.succ - X i.castSucc
      else X (Fin.last N) - X i.castSucc - R (Fin.last N) - R i.castSucc := rfl

@[simp, grind =]
theorem dropletDists_lt {N : ℕ} (R X : Fin (N + 1) → ℝ) {i : Fin N} (hi : (i : ℕ) + 1 < N) :
    dropletDists N R X i = X i.succ - X i.castSucc := by
  simp only [dropletDists, hi, ↓reduceIte]

@[simp, grind =]
theorem dropletDists_last {N : ℕ} (R X : Fin (N + 1) → ℝ) {i : Fin N} (hi : (i : ℕ) + 1 = N) :
    dropletDists N R X i = X (Fin.last N) - X i.castSucc - R (Fin.last N) - R i.castSucc := by
  have hnot : ¬ (i : ℕ) + 1 < N := by omega
  simp only [dropletDists, hnot, ↓reduceIte]

/-- Explicit linear evolution of inter-droplet distances under `linearMigrationProfile`. -/
theorem dropletDists_linearMigrationProfile (N : ℕ) (B : ℝ) (R X₀ : Fin (N + 1) → ℝ)
    (t : ℝ) (i : Fin N) :
    dropletDists N R (linearMigrationProfile N B X₀ t) i =
      if (i : ℕ) + 1 < N then dropletDists N R X₀ i + (B / N) * t
      else dropletDists N R X₀ i - (B * ((N : ℝ) - 1) / N) * t := by
  have hi_ltN : (i : ℕ) < N := i.isLt
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hi : (i : ℕ) + 1 < N
  · rw [dropletDists_lt _ _ hi, dropletDists_lt _ _ hi]
    simp only [hi, ↓reduceIte, linearMigrationProfile, Fin.val_succ, Fin.val_castSucc]
    split_ifs
    push_cast; field_simp; ring
  · have hi_eq : (i : ℕ) + 1 = N := by omega
    rw [dropletDists_last _ _ hi_eq, dropletDists_last _ _ hi_eq]
    simp only [hi, ↓reduceIte, linearMigrationProfile, Fin.val_last, Fin.val_castSucc]
    split_ifs <;> try omega
    have hi_cast : ((i : ℕ) : ℝ) = (N : ℝ) - 1 := by
      have : (i : ℕ) = N - 1 := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hi_cast]; ring

/-- Collision time `T_c = d_N * N / ((N - 1) * B)` until the last interior droplet collides with
the fixed last droplet. -/
def collisionTime (B : ℝ) (N : ℕ) (dN : ℝ) : ℝ :=
  dN * N / (((N : ℝ) - 1) * B)

theorem collisionTime_def (B : ℝ) (N : ℕ) (dN : ℝ) :
    collisionTime B N dN = dN * N / (((N : ℝ) - 1) * B) := rfl

/-- Post-collision distance redistribution: drops the collided last distance `d_{n-1}` and adds
`d_{n-1} / (n - 1)` uniformly to each of the `n - 1` surviving distances. -/
def redistributeDists (d : List ℝ) : List ℝ :=
  d.dropLast.map (· + d.getLast! / ((d.length : ℝ) - 1))

theorem redistributeDists_def (d : List ℝ) :
    redistributeDists d = d.dropLast.map (· + d.getLast! / ((d.length : ℝ) - 1)) := rfl

@[simp, grind =]
theorem redistributeDists_length (d : List ℝ) :
    (redistributeDists d).length = d.length - 1 := by
  simp [redistributeDists]

theorem redistributeDists_getElem {d : List ℝ} {i : ℕ} (hi : i < (redistributeDists d).length) :
    (redistributeDists d)[i] =
      d[i]'(by simp at hi; omega) + d.getLast! / ((d.length : ℝ) - 1) := by
  simp only [redistributeDists, List.getElem_map, List.getElem_dropLast]

/-- At the collision time `T_c`, the last distance vanishes while every earlier distance increases
by `d_N(0) / (N - 1)`. -/
theorem dropletDists_at_collisionTime {N : ℕ} (hN : 2 ≤ N) {B : ℝ} (hB : B ≠ 0)
    (R X₀ : Fin (N + 1) → ℝ) (i : Fin N) :
    let dN := dropletDists N R X₀ ⟨N - 1, by omega⟩
    dropletDists N R (linearMigrationProfile N B X₀ (collisionTime B N dN)) i =
      if (i : ℕ) + 1 < N then dropletDists N R X₀ i + dN / ((N : ℝ) - 1) else 0 := by
  dsimp only
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [dropletDists_linearMigrationProfile]
  simp only [collisionTime]
  split_ifs with hi
  · field_simp [hN0, hNm1, hB]
  · have hi_lt := i.isLt
    have hi_last : i = ⟨N - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hi_last]; field_simp [hN0, hNm1, hB]; ring

theorem dropletDists_at_collisionTime_last {N : ℕ} (hN : 2 ≤ N) {B : ℝ} (hB : B ≠ 0)
    (R X₀ : Fin (N + 1) → ℝ) :
    let dN := dropletDists N R X₀ ⟨N - 1, by omega⟩
    dropletDists N R (linearMigrationProfile N B X₀ (collisionTime B N dN)) ⟨N - 1, by omega⟩ =
      0 := by
  dsimp only; rw [dropletDists_at_collisionTime hN hB R X₀ ⟨N - 1, by omega⟩]
  have hnot : ¬ (N - 1 + 1 < N) := by omega
  simp [hnot]

private theorem getLast!_concat (l : List ℝ) (a : ℝ) : (l ++ [a]).getLast! = a := by
  induction l with
  | nil => rfl
  | cons _ xs ih => cases xs with | nil => rfl | cons _ _ => simpa using ih

theorem redistributeDists_ofFn_dropletDists {N : ℕ} (hN : 2 ≤ N) {B : ℝ} (hB : B ≠ 0)
    (R X₀ : Fin (N + 1) → ℝ) (i : Fin (N - 1)) :
    let d0 := List.ofFn (dropletDists N R X₀)
    have hi : i.1 < (redistributeDists d0).length := by
      rw [redistributeDists_length, List.length_ofFn]; exact i.isLt
    (redistributeDists d0)[i.1]'hi =
      dropletDists N R
        (linearMigrationProfile N B X₀
          (collisionTime B N (dropletDists N R X₀ ⟨N - 1, by omega⟩)))
        ⟨i.1, by omega⟩ := by
  intro d0 hi
  have hlast : d0.getLast! = dropletDists N R X₀ ⟨N - 1, by omega⟩ := by
    have hsplit : d0 = d0.dropLast ++ [d0[N - 1]'(by simp [d0]; omega)] := by
      have hne : d0 ≠ [] := fun h ↦ by have := congrArg List.length h; simp [d0] at this; omega
      have := List.dropLast_concat_getLast hne
      rw [List.getLast_eq_getElem] at this
      simpa [d0] using this.symm
    rw [hsplit, getLast!_concat]; simp [d0]
  rw [redistributeDists_getElem hi, hlast]
  simp only [d0, List.length_ofFn, List.getElem_ofFn]
  rw [dropletDists_at_collisionTime hN hB R X₀ ⟨i.1, by omega⟩]
  simp [show i.1 + 1 < N by omega]

/-- Post-collision redistribution preserves strict inequalities among surviving entries. -/
theorem redistributeDists_lt_iff (d : List ℝ) {i j : ℕ}
    (hi : i < (redistributeDists d).length) (hj : j < (redistributeDists d).length) :
    (redistributeDists d)[i] < (redistributeDists d)[j] ↔
      d[i]'(by simp at hi; omega) < d[j]'(by simp at hj; omega) := by
  rw [redistributeDists_getElem hi, redistributeDists_getElem hj]; exact add_lt_add_iff_right _

/-- Post-collision redistribution preserves non-strict inequalities among surviving entries. -/
theorem redistributeDists_le_iff (d : List ℝ) {i j : ℕ}
    (hi : i < (redistributeDists d).length) (hj : j < (redistributeDists d).length) :
    (redistributeDists d)[i] ≤ (redistributeDists d)[j] ↔
      d[i]'(by simp at hi; omega) ≤ d[j]'(by simp at hj; omega) := by
  rw [redistributeDists_getElem hi, redistributeDists_getElem hj]; exact add_le_add_iff_right _

/-- Post-collision redistribution preserves equality among surviving entries. -/
theorem redistributeDists_eq_iff (d : List ℝ) {i j : ℕ}
    (hi : i < (redistributeDists d).length) (hj : j < (redistributeDists d).length) :
    (redistributeDists d)[i] = (redistributeDists d)[j] ↔
      d[i]'(by simp at hi; omega) = d[j]'(by simp at hj; omega) := by
  rw [redistributeDists_getElem hi, redistributeDists_getElem hj]; exact add_left_inj _

/-- If `d` is non-increasing along list indices, then `redistributeDists d` remains non-increasing
along list indices. -/
theorem redistributeDists_antitone {d : List ℝ}
    (hanti : ∀ ⦃i j : ℕ⦄ (hi : i < d.length) (hj : j < d.length), i ≤ j → d[j] ≤ d[i]) :
    ∀ ⦃i j : ℕ⦄ (hi : i < (redistributeDists d).length) (hj : j < (redistributeDists d).length),
      i ≤ j → (redistributeDists d)[j] ≤ (redistributeDists d)[i] := fun i j hi hj hij ↦ by
  rw [redistributeDists_le_iff d hj hi]
  exact hanti (by simp at hi; omega) (by simp at hj; omega) hij

/-- Under non-negative `B` and non-negative time `t`, strict ordering of initial distances is
preserved by the linear migration evolution for non-final surviving entries (`i + 1 < N`, where
`redistributeDists` drops the right-boundary entry `N - 1` upon collision). -/
theorem dropletDists_linearMigrationProfile_lt_of_lt {N : ℕ} (hN : 1 ≤ N) {B : ℝ} (hB : 0 ≤ B)
    (R X₀ : Fin (N + 1) → ℝ) {t : ℝ} (ht : 0 ≤ t) {i j : Fin N}
    (hij : dropletDists N R X₀ j < dropletDists N R X₀ i) (hlast : ¬ (i : ℕ) + 1 = N) :
    dropletDists N R (linearMigrationProfile N B X₀ t) j <
      dropletDists N R (linearMigrationProfile N B X₀ t) i := by
  have hi_lt : (i : ℕ) + 1 < N := by omega
  rw [dropletDists_linearMigrationProfile, dropletDists_linearMigrationProfile]
  simp only [hi_lt, ↓reduceIte]
  have hnonneg1 : 0 ≤ (B / N) * t := mul_nonneg (div_nonneg hB (Nat.cast_nonneg N)) ht
  have hnonneg2 : 0 ≤ (B * ((N : ℝ) - 1) / N) * t := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact mul_nonneg (div_nonneg (mul_nonneg hB (sub_nonneg.mpr h1)) (Nat.cast_nonneg N)) ht
  split_ifs <;> linarith

/-! ## Section 3: Discrete recursion and the discrete coarsening law -/

/-- One discrete collision step updating `(elapsed time, distance list)` using `collisionTime` and
`redistributeDists`. -/
def stepAbsorb (B : ℝ) (state : ℝ × List ℝ) : ℝ × List ℝ :=
  (state.1 + collisionTime B state.2.length state.2.getLast!, redistributeDists state.2)

theorem stepAbsorb_def (B : ℝ) (state : ℝ × List ℝ) :
    stepAbsorb B state =
      (state.1 + collisionTime B state.2.length state.2.getLast!, redistributeDists state.2) :=
  rfl

/-- Iterate `stepAbsorb B` for `r` collisions starting from `state`. -/
def iterAbsorb (B : ℝ) : ℕ → ℝ × List ℝ → ℝ × List ℝ
  | 0, state => state
  | r + 1, state => iterAbsorb B r (stepAbsorb B state)

@[simp, grind =]
theorem iterAbsorb_zero (B : ℝ) (state : ℝ × List ℝ) : iterAbsorb B 0 state = state := rfl

@[simp, grind =]
theorem iterAbsorb_succ (B : ℝ) (r : ℕ) (state : ℝ × List ℝ) :
    iterAbsorb B (r + 1) state = iterAbsorb B r (stepAbsorb B state) := rfl

theorem iterAbsorb_add (B : ℝ) (r₁ r₂ : ℕ) (state : ℝ × List ℝ) :
    iterAbsorb B (r₁ + r₂) state = iterAbsorb B r₂ (iterAbsorb B r₁ state) := by
  induction r₁ generalizing state with
  | zero => simp
  | succ r₁ ih => rw [Nat.succ_add, iterAbsorb_succ, iterAbsorb_succ, ih (stepAbsorb B state)]

/-- Time `t(n) = (n + l) * dTilde / (n * B)` required for the `l`-th absorption in a family when
`n` distances remain after the collision. -/
def singleAbsorbTime (B dTilde : ℝ) (n l : ℕ) : ℝ :=
  ((n + l : ℕ) : ℝ) * dTilde / ((n : ℝ) * B)

theorem singleAbsorbTime_def (B dTilde : ℝ) (n l : ℕ) :
    singleAbsorbTime B dTilde n l = ((n + l : ℕ) : ℝ) * dTilde / ((n : ℝ) * B) := rfl

private theorem sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (f r - f (r + 1)) = f a - f b := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.le_of_lt_succ hlt), ih (Nat.le_of_lt_succ hlt)]; ring

/-- Recursive identity for `singleAbsorbTime`: `t(n)` equals `(n + 1) / (n * B)` times
`dTilde + ∑ r ∈ Ico 1 l, t(n + r) * B / (n + r + 1)`, where `t(n + r)` corresponds to absorbing
step `l - r` (`(n + r) + (l - r) = n + l`). -/
theorem singleAbsorbTime_recurrence {B : ℝ} (hB : B ≠ 0) (dTilde : ℝ) {n l : ℕ}
    (hn : 1 ≤ n) (hl : 1 ≤ l) :
    singleAbsorbTime B dTilde n l =
      ((n + 1 : ℝ) / ((n : ℝ) * B)) *
        (dTilde + ∑ r ∈ Finset.Ico 1 l,
          singleAbsorbTime B dTilde (n + r) (l - r) * B / (n + r + 1 : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnl : (n : ℝ) + l ≠ 0 := by positivity
  have hsum_eq :
      ∑ r ∈ Finset.Ico 1 l, singleAbsorbTime B dTilde (n + r) (l - r) * B / (n + r + 1 : ℝ) =
        ((n + l : ℝ) * dTilde) *
          ∑ r ∈ Finset.Ico 1 l,
            ((1 : ℝ) / ((n : ℝ) + (r : ℝ)) - 1 / ((n : ℝ) + ((r + 1 : ℕ) : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have hadd : n + r + (l - r) = n + l := by omega
    have hnr0 : (n : ℝ) + r ≠ 0 := by positivity
    have hnr1 : (n : ℝ) + ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [singleAbsorbTime, hadd, Nat.cast_add, Nat.cast_one]
    field_simp [hB, hnr0, hnr1]; ring
  rw [hsum_eq, sum_Ico_sub_succ (fun r ↦ (1 : ℝ) / ((n : ℝ) + (r : ℝ))) hl]
  simp only [Nat.cast_one, singleAbsorbTime, Nat.cast_add]
  field_simp [hB, hn0, hnp1, hnl]; ring

/-- Initial distance list formed by repeating `dVals p` exactly `cnt p` times for `p = 0, ...,
k - 1`. -/
def familyInitList {k : ℕ} (dVals : Fin k → ℝ) (cnt : Fin k → ℕ) : List ℝ :=
  ((List.finRange k).map fun p ↦ List.replicate (cnt p) (dVals p)).flatten

theorem familyInitList_def {k : ℕ} (dVals : Fin k → ℝ) (cnt : Fin k → ℕ) :
    familyInitList dVals cnt =
      ((List.finRange k).map fun p ↦ List.replicate (cnt p) (dVals p)).flatten := rfl

/-- Number of remaining distances right before absorbing family `m` (i.e. after absorbing all
families `p > m`): `∑ p ≤ m, cnt p`. -/
def remainingAfter {k : ℕ} (cnt : Fin k → ℕ) (m : Fin k) : ℕ :=
  ∑ p ∈ Finset.Iic m, cnt p

theorem remainingAfter_def {k : ℕ} (cnt : Fin k → ℕ) (m : Fin k) :
    remainingAfter cnt m = ∑ p ∈ Finset.Iic m, cnt p := rfl

private theorem sum_Iic_add_Ioi {k : ℕ} {M : Type*} [AddCommMonoid M]
    (m : Fin k) (f : Fin k → M) :
    (∑ p ∈ Finset.Iic m, f p) + ∑ p ∈ Finset.Ioi m, f p = ∑ p : Fin k, f p := by
  have h1 : Finset.Iic m = Finset.univ.filter (· ≤ m) := by ext; simp
  have h2 : Finset.Ioi m = Finset.univ.filter (fun p ↦ ¬ p ≤ m) := by ext; simp
  rw [h1, h2]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ m) f

private theorem insert_Ioi_eq_Ici {k : ℕ} (p : Fin k) :
    insert p (Finset.Ioi p) = Finset.Ici p := by
  ext q; simp [le_iff_eq_or_lt]

private theorem insert_Iio_eq_Iic {k : ℕ} (p : Fin k) :
    insert p (Finset.Iio p) = Finset.Iic p := by
  ext q; simp [le_iff_eq_or_lt]

theorem remainingAfter_eq_sub {k : ℕ} (cnt : Fin k → ℕ) (m : Fin k) :
    remainingAfter cnt m = (∑ p : Fin k, cnt p) - ∑ p ∈ Finset.Ioi m, cnt p := by
  have hpart := sum_Iic_add_Ioi m cnt
  rw [remainingAfter]; omega

/-- Effective distance `dTilde_m` in family `m` right when all families `p > m` have been
absorbed. -/
def tildeDist {k : ℕ} (dVals : Fin k → ℝ) (cnt : Fin k → ℕ) (m : Fin k) : ℝ :=
  dVals m + (∑ p ∈ Finset.Ioi m, dVals p * (cnt p : ℝ)) / (remainingAfter cnt m : ℝ)

theorem tildeDist_def {k : ℕ} (dVals : Fin k → ℝ) (cnt : Fin k → ℕ) (m : Fin k) :
    tildeDist dVals cnt m =
      dVals m + (∑ p ∈ Finset.Ioi m, dVals p * (cnt p : ℝ)) / (remainingAfter cnt m : ℝ) := rfl

theorem tildeDist_eq_sub {k : ℕ} (dVals : Fin k → ℝ) (cnt : Fin k → ℕ) (m : Fin k) :
    tildeDist dVals cnt m =
      dVals m + (∑ p ∈ Finset.Ioi m, dVals p * (cnt p : ℝ)) /
        ((∑ p : Fin k, (cnt p : ℝ)) - ∑ p ∈ Finset.Ioi m, (cnt p : ℝ)) := by
  have hsub : (remainingAfter cnt m : ℝ) =
      (∑ p : Fin k, (cnt p : ℝ)) - ∑ p ∈ Finset.Ioi m, (cnt p : ℝ) := by
    rw [remainingAfter_eq_sub, Nat.cast_sub (Finset.sum_le_sum_of_subset (Finset.subset_univ _)),
      Nat.cast_sum, Nat.cast_sum]
  rw [tildeDist, hsub]

/-- Total time `T_m` needed to absorb all `cnt m` distances of family `m`. -/
def familyAbsorbTime {k : ℕ} (B : ℝ) (dVals : Fin k → ℝ) (cnt : Fin k → ℕ) (m : Fin k) : ℝ :=
  (tildeDist dVals cnt m / B) * (remainingAfter cnt m : ℝ) *
    ∑ r ∈ Finset.Icc 1 (cnt m), 1 / ((remainingAfter cnt m : ℝ) - (r : ℝ))

theorem familyAbsorbTime_def {k : ℕ} (B : ℝ) (dVals : Fin k → ℝ) (cnt : Fin k → ℕ) (m : Fin k) :
    familyAbsorbTime B dVals cnt m =
      (tildeDist dVals cnt m / B) * (remainingAfter cnt m : ℝ) *
        ∑ r ∈ Finset.Icc 1 (cnt m), 1 / ((remainingAfter cnt m : ℝ) - (r : ℝ)) := rfl

/-- Closed-form discrete coarsening time `T(d_m)` needed to absorb all families `p ≥ m`. -/
def discreteCoarseningTime {k : ℕ} (B : ℝ) (dVals : Fin k → ℝ) (cnt : Fin k → ℕ)
    (m : Fin k) : ℝ :=
  ∑ p ∈ Finset.Ici m,
    (1 / B) *
      ((∑ q : Fin k, (cnt q : ℝ)) * dVals p +
        ∑ q ∈ Finset.Ici p, (dVals q - dVals p) * (cnt q : ℝ)) *
      ∑ r ∈ Finset.Icc 1 (cnt p), 1 / ((∑ q ∈ Finset.Iic p, (cnt q : ℝ)) - (r : ℝ))

theorem discreteCoarseningTime_def {k : ℕ} (B : ℝ) (dVals : Fin k → ℝ) (cnt : Fin k → ℕ)
    (m : Fin k) :
    discreteCoarseningTime B dVals cnt m =
      ∑ p ∈ Finset.Ici m,
        (1 / B) *
          ((∑ q : Fin k, (cnt q : ℝ)) * dVals p +
            ∑ q ∈ Finset.Ici p, (dVals q - dVals p) * (cnt q : ℝ)) *
          ∑ r ∈ Finset.Icc 1 (cnt p), 1 / ((∑ q ∈ Finset.Iic p, (cnt q : ℝ)) - (r : ℝ)) := rfl

/-- Equivalence between `discreteCoarseningTime` and the sum of `familyAbsorbTime` over `p ≥ m`. -/
theorem discreteCoarseningTime_eq_sum_familyAbsorbTime {k : ℕ} (B : ℝ) (dVals : Fin k → ℝ)
    (cnt : Fin k → ℕ) (hcnt : ∀ p, 1 ≤ cnt p) (m : Fin k) :
    discreteCoarseningTime B dVals cnt m = ∑ p ∈ Finset.Ici m, familyAbsorbTime B dVals cnt p := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hrem_pos : (remainingAfter cnt p : ℝ) ≠ 0 := by
    have hp : 1 ≤ remainingAfter cnt p :=
      (hcnt p).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
    exact Nat.cast_ne_zero.mpr (by omega)
  have hrem_cast : ∑ q ∈ Finset.Iic p, (cnt q : ℝ) = (remainingAfter cnt p : ℝ) := by
    rw [remainingAfter, Nat.cast_sum]
  have hnum :
      (∑ q : Fin k, (cnt q : ℝ)) * dVals p +
          ∑ q ∈ Finset.Ici p, (dVals q - dVals p) * (cnt q : ℝ) =
        (remainingAfter cnt p : ℝ) * dVals p + ∑ q ∈ Finset.Ioi p, dVals q * (cnt q : ℝ) := by
    have hsplit : (∑ q : Fin k, (cnt q : ℝ)) =
        (remainingAfter cnt p : ℝ) + ∑ q ∈ Finset.Ioi p, (cnt q : ℝ) := by
      rw [← hrem_cast, sum_Iic_add_Ioi]
    have hIci : ∑ q ∈ Finset.Ici p, (dVals q - dVals p) * (cnt q : ℝ) =
        ∑ q ∈ Finset.Ioi p, (dVals q - dVals p) * (cnt q : ℝ) := by
      rw [← insert_Ioi_eq_Ici p, Finset.sum_insert Finset.notMem_Ioi_self]; simp
    rw [hsplit, hIci, add_mul, add_assoc, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [familyAbsorbTime, tildeDist, hnum, ← hrem_cast]
  congr 1; rw [hrem_cast]; field_simp [hrem_pos]

private theorem iterAbsorb_replicate_tail (B : ℝ) (l : ℕ) :
    ∀ (t₀ a : ℝ) (u : List ℝ), u ≠ [] →
      iterAbsorb B l (t₀, u ++ List.replicate l a) =
        (t₀ + (a / B) * ((u.length + l : ℕ) : ℝ) *
            ∑ r ∈ Finset.Icc 1 l, 1 / (((u.length + l : ℕ) : ℝ) - (r : ℝ)),
         u.map (· + a * (l : ℝ) / (u.length : ℝ))) := by
  induction l with
  | zero => intro t₀ a u _; simp [iterAbsorb]
  | succ l ih =>
    intro t₀ a u hu
    have hu_len : 1 ≤ u.length := List.length_pos_of_ne_nil hu
    have huR : (u.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hulR : (u.length : ℝ) + l ≠ 0 := by positivity
    have hrep : u ++ List.replicate (l + 1) a = (u ++ List.replicate l a) ++ [a] := by
      rw [List.replicate_succ', List.append_assoc]
    have hstep : stepAbsorb B (t₀, u ++ List.replicate (l + 1) a) =
        (t₀ + a * ((u.length + (l + 1) : ℕ) : ℝ) / (((u.length + l : ℕ) : ℝ) * B),
         u.map (· + a / ((u.length + l : ℕ) : ℝ)) ++
           List.replicate l (a + a / ((u.length + l : ℕ) : ℝ))) := by
      rw [stepAbsorb, hrep]
      simp only [collisionTime, redistributeDists, List.dropLast_concat, getLast!_concat,
        List.length_append, List.length_replicate, List.length_singleton]
      refine Prod.ext ?_ (by simp [List.map_append, List.map_replicate])
      have hlen : ((u.length + l + 1 : ℕ) : ℝ) - 1 = ((u.length + l : ℕ) : ℝ) := by push_cast; ring
      rw [hlen]; ring_nf
    rw [iterAbsorb, hstep, ih _ _ _ (by simpa using hu)]
    simp only [List.length_map, List.map_map]
    refine Prod.ext ?_ (List.map_congr_left fun x _ ↦ by
      dsimp only [Function.comp_apply]; push_cast; field_simp [huR, hulR]; ring)
    have hsum_shift : ∑ r ∈ Finset.Icc 1 l, 1 / (((u.length + l : ℕ) : ℝ) - (r : ℝ)) =
        ∑ r ∈ Finset.Ico 2 (l + 2), 1 / (((u.length + (l + 1) : ℕ) : ℝ) - (r : ℝ)) := by
      rw [show Finset.Icc 1 l = Finset.Ico 1 (l + 1) from rfl, ← Finset.sum_Ico_add'
        (fun (r : ℕ) ↦ 1 / (((u.length + (l + 1) : ℕ) : ℝ) - (r : ℝ))) 1 (l + 1) 1]
      exact Finset.sum_congr rfl fun r _ ↦ by push_cast; ring_nf
    have hIcc_split : ∑ r ∈ Finset.Icc 1 (l + 1), 1 / (((u.length + (l + 1) : ℕ) : ℝ) - (r : ℝ)) =
        1 / (((u.length + (l + 1) : ℕ) : ℝ) - 1) +
          ∑ r ∈ Finset.Ico 2 (l + 2), 1 / (((u.length + (l + 1) : ℕ) : ℝ) - (r : ℝ)) := by
      rw [show Finset.Icc 1 (l + 1) = Finset.Ico 1 (l + 2) from rfl,
        Finset.sum_eq_sum_Ico_succ_bot (by omega)]; simp
    rw [hsum_shift, hIcc_split]
    have ha' : (a + a / ((u.length + l : ℕ) : ℝ)) / B * ((u.length + l : ℕ) : ℝ) =
        (a / B) * ((u.length + (l + 1) : ℕ) : ℝ) := by
      have h1 : (a + a / ((u.length + l : ℕ) : ℝ)) * ((u.length + l : ℕ) : ℝ) =
          a * ((u.length + (l + 1) : ℕ) : ℝ) := by push_cast; field_simp [hulR]; ring
      rw [div_mul_eq_mul_div, h1, div_mul_eq_mul_div, mul_comm a]
    have ht1 : a * ((u.length + (l + 1) : ℕ) : ℝ) / (((u.length + l : ℕ) : ℝ) * B) =
        (a / B) * ((u.length + (l + 1) : ℕ) : ℝ) *
          (1 / (((u.length + (l + 1) : ℕ) : ℝ) - 1)) := by
      rw [show ((u.length + (l + 1) : ℕ) : ℝ) - 1 = ((u.length + l : ℕ) : ℝ) by push_cast; ring]
      ring
    rw [add_assoc, ha', ht1]; ring

private theorem filter_finRange_lt (k s : ℕ) :
    (List.finRange k).filter (fun p : Fin k ↦ (p : ℕ) < s) = (List.finRange k).take s := by
  conv_lhs => rw [← List.take_append_drop s (List.finRange k)]
  rw [List.filter_append]
  have ht : ((List.finRange k).take s).filter (fun p : Fin k ↦ (p : ℕ) < s) =
      (List.finRange k).take s := List.filter_eq_self.mpr fun x hx ↦ by
    rcases List.mem_take_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    simp only [List.length_finRange] at hi
    simp only [List.getElem_finRange, Fin.val_cast, decide_eq_true_eq]; omega
  have hd : ((List.finRange k).drop s).filter (fun p : Fin k ↦ (p : ℕ) < s) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx ↦ by
      rcases List.mem_drop_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      simp only [List.getElem_finRange, Fin.val_cast, decide_eq_true_eq]; omega
  rw [ht, hd, List.append_nil]

private def prefixFamilyList {k : ℕ} (dVals : Fin k → ℝ) (cnt : Fin k → ℕ) (s : ℕ) : List ℝ :=
  (((List.finRange k).filter fun p : Fin k ↦ (p : ℕ) < s).map
    fun q ↦ List.replicate (cnt q) (dVals q)).flatten

private theorem prefixFamilyList_succ {k : ℕ} (dVals : Fin k → ℝ) (cnt : Fin k → ℕ)
    {s : ℕ} (hs : s < k) :
    prefixFamilyList dVals cnt (s + 1) =
      prefixFamilyList dVals cnt s ++ List.replicate (cnt ⟨s, hs⟩) (dVals ⟨s, hs⟩) := by
  unfold prefixFamilyList
  rw [filter_finRange_lt, filter_finRange_lt]
  have htake : (List.finRange k).take (s + 1) = (List.finRange k).take s ++ [⟨s, hs⟩] := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
    simp only [List.length_take, List.length_finRange] at hi1
    by_cases his : i < s
    · have hik : i < k := by omega
      rw [List.getElem_append_left (by simp [his, hik])]
      simp
    · have his_eq : i = s := by omega
      subst his_eq; simp [List.getElem_append_right]
  rw [htake, List.map_append, List.flatten_append]; simp

private theorem prefixFamilyList_k {k : ℕ} (dVals : Fin k → ℝ) (cnt : Fin k → ℕ) :
    prefixFamilyList dVals cnt k = familyInitList dVals cnt := by
  unfold prefixFamilyList familyInitList
  rw [filter_finRange_lt, List.take_of_length_le (by simp)]

private theorem prefixFamilyList_length {k : ℕ} (dVals : Fin k → ℝ) (cnt : Fin k → ℕ)
    {s : ℕ} (hs : s ≤ k) :
    (prefixFamilyList dVals cnt s).length =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ (p : ℕ) < s), cnt p := by
  induction s with
  | zero => simp [prefixFamilyList]
  | succ s ih =>
    rw [prefixFamilyList_succ dVals cnt (by omega), List.length_append,
      List.length_replicate, ih (by omega)]
    have hsplit : (Finset.univ.filter fun p : Fin k ↦ (p : ℕ) < s + 1) =
        insert ⟨s, by omega⟩ (Finset.univ.filter fun p : Fin k ↦ (p : ℕ) < s) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm]

private theorem iterAbsorb_down_from_k {k : ℕ} (B : ℝ) (dVals : Fin k → ℝ) (cnt : Fin k → ℕ)
    (hcnt : ∀ p, 1 ≤ cnt p) :
    ∀ j : ℕ, 1 ≤ k - j →
      iterAbsorb B (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ k - j ≤ (p : ℕ)), cnt p)
          (0, familyInitList dVals cnt) =
        (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ k - j ≤ (p : ℕ)),
          familyAbsorbTime B dVals cnt p,
         (prefixFamilyList dVals cnt (k - j)).map (· +
           (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ k - j ≤ (p : ℕ)),
              dVals p * (cnt p : ℝ)) /
            (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ (p : ℕ) < k - j), (cnt p : ℝ)))) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    have hflt_ge : (Finset.univ.filter fun p : Fin k ↦ k ≤ (p : ℕ)) = ∅ := by
      ext p; simp [not_le.mpr p.isLt]
    rw [hflt_ge]; simp [prefixFamilyList_k]
  | succ j ih =>
    intro hs_pos
    have hjk : j < k := by omega
    let s := k - (j + 1)
    have hs_eq : k - j = s + 1 := by omega
    have ih_res := ih (by omega)
    rw [hs_eq] at ih_res
    change iterAbsorb B (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ s ≤ (p : ℕ)), cnt p)
        (0, familyInitList dVals cnt) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ s ≤ (p : ℕ)), familyAbsorbTime B dVals cnt p,
       (prefixFamilyList dVals cnt s).map (· +
         (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ s ≤ (p : ℕ)), dVals p * (cnt p : ℝ)) /
          (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ (p : ℕ) < s), (cnt p : ℝ))))
    let p₀ : Fin k := ⟨s, by omega⟩
    have hge_split : (Finset.univ.filter fun p : Fin k ↦ s ≤ (p : ℕ)) =
        insert p₀ (Finset.univ.filter fun p : Fin k ↦ s + 1 ≤ (p : ℕ)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, p₀]; omega
    have hp₀_notin : p₀ ∉ (Finset.univ.filter fun p : Fin k ↦ s + 1 ≤ (p : ℕ)) := by simp [p₀]
    rw [hge_split, Finset.sum_insert hp₀_notin, Finset.sum_insert hp₀_notin,
      add_comm (cnt p₀), iterAbsorb_add, ih_res]
    let Δ₁ := (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ s + 1 ≤ (p : ℕ)),
        dVals p * (cnt p : ℝ)) /
      (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ (p : ℕ) < s + 1), (cnt p : ℝ))
    have hpref_split : (prefixFamilyList dVals cnt (s + 1)).map (· + Δ₁) =
        (prefixFamilyList dVals cnt s).map (· + Δ₁) ++
          List.replicate (cnt p₀) (dVals p₀ + Δ₁) := by
      rw [prefixFamilyList_succ dVals cnt (by omega), List.map_append, List.map_replicate]
    have hu_ne : (prefixFamilyList dVals cnt s).map (· + Δ₁) ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_map, prefixFamilyList_length dVals cnt (by omega), List.length_nil] at hlen
      have hs_pos' : 0 < s := by dsimp only [s]; omega
      have h0mem : (⟨0, by omega⟩ : Fin k) ∈
          (Finset.univ.filter fun p : Fin k ↦ (p : ℕ) < s) := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hs_pos'⟩
      have hge1 : 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ (p : ℕ) < s), cnt p :=
        (hcnt ⟨0, by omega⟩).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0mem)
      omega
    rw [hpref_split, iterAbsorb_replicate_tail]
    · have hIoi : (Finset.univ.filter fun p : Fin k ↦ s + 1 ≤ (p : ℕ)) = Finset.Ioi p₀ := by
        ext p; simp [Fin.lt_def, p₀]
      have hIic : (Finset.univ.filter fun p : Fin k ↦ (p : ℕ) < s + 1) = Finset.Iic p₀ := by
        ext p; rw [Finset.mem_filter, Finset.mem_Iic, Fin.le_def]; simp [p₀]
      have hIio : (Finset.univ.filter fun p : Fin k ↦ (p : ℕ) < s) = Finset.Iio p₀ := by
        ext p; rw [Finset.mem_filter, Finset.mem_Iio, Fin.lt_def]; simp [p₀]
      have hΔ₁_eq : dVals p₀ + Δ₁ = tildeDist dVals cnt p₀ := by
        dsimp only [Δ₁]; rw [hIoi, hIic, tildeDist, remainingAfter, Nat.cast_sum]
      have hu_len : ((prefixFamilyList dVals cnt s).map (· + Δ₁)).length =
          ∑ p ∈ Finset.Iio p₀, cnt p := by
        rw [List.length_map, prefixFamilyList_length dVals cnt (by omega), hIio]
      have hrem_eq : ∑ p ∈ Finset.Iio p₀, cnt p + cnt p₀ = remainingAfter cnt p₀ := by
        rw [remainingAfter, ← insert_Iio_eq_Iic p₀, Finset.sum_insert Finset.notMem_Iio_self]; ring
      have htime :
          ((dVals p₀ + Δ₁) / B) *
              (((prefixFamilyList dVals cnt s).map (· + Δ₁)).length + cnt p₀ : ℕ) *
            ∑ r ∈ Finset.Icc 1 (cnt p₀),
              1 / ((((prefixFamilyList dVals cnt s).map (· + Δ₁)).length + cnt p₀ : ℕ) -
                (r : ℝ)) =
            familyAbsorbTime B dVals cnt p₀ := by
        rw [hΔ₁_eq, hu_len, hrem_eq, familyAbsorbTime]
      refine Prod.ext (by rw [htime]; ring) ?_
      rw [List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      dsimp only [Function.comp_apply]
      have hM0_pos : (∑ p ∈ Finset.Iio p₀, (cnt p : ℝ)) ≠ 0 := by
        have hs_pos' : 0 < s := by dsimp only [s]; omega
        have h1 : 0 < ∑ p ∈ Finset.Iio p₀, cnt p := lt_of_lt_of_le (hcnt ⟨0, by omega⟩)
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (by rw [Finset.mem_Iio, Fin.lt_def]; simp only [p₀]; exact hs_pos'))
        rw [← Nat.cast_sum]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt h1)
      have hM1_pos : (∑ p ∈ Finset.Iic p₀, (cnt p : ℝ)) ≠ 0 := by
        have h1 : 0 < ∑ p ∈ Finset.Iic p₀, cnt p := lt_of_lt_of_le (hcnt p₀)
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
        rw [← Nat.cast_sum]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt h1)
      have hM_rel : ∑ p ∈ Finset.Iic p₀, (cnt p : ℝ) =
          (∑ p ∈ Finset.Iio p₀, (cnt p : ℝ)) + (cnt p₀ : ℝ) := by
        rw [← insert_Iio_eq_Iic p₀, Finset.sum_insert Finset.notMem_Iio_self]; ring
      have hS_rel : ∑ p ∈ Finset.Ici p₀, dVals p * (cnt p : ℝ) =
          dVals p₀ * (cnt p₀ : ℝ) + ∑ p ∈ Finset.Ioi p₀, dVals p * (cnt p : ℝ) := by
        rw [← insert_Ioi_eq_Ici p₀, Finset.sum_insert Finset.notMem_Ioi_self]
      have hu_lenR : (((prefixFamilyList dVals cnt s).map (· + Δ₁)).length : ℝ) =
          ∑ p ∈ Finset.Iio p₀, (cnt p : ℝ) := by rw [hu_len, Nat.cast_sum]
      have hΔ_eq : Δ₁ + (dVals p₀ + Δ₁) * (cnt p₀ : ℝ) /
          ((prefixFamilyList dVals cnt s).map (· + Δ₁)).length =
          (dVals p₀ * (cnt p₀ : ℝ) +
              ∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ s + 1 ≤ (p : ℕ)),
                dVals p * (cnt p : ℝ)) /
            (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ (p : ℕ) < s), (cnt p : ℝ)) := by
        rw [hIio, hu_lenR]; dsimp only [Δ₁]; rw [hIoi, hIic, ← hS_rel, hM_rel, hS_rel]
        field_simp [hM0_pos, hM1_pos]; ring
      rw [Finset.sum_insert hp₀_notin]; linarith [hΔ_eq]
    · exact hu_ne

/-- Main equivalence theorem (time and surviving distances): for `1 ≤ m.1`, running `iterAbsorb`
for `∑ p ≥ m, cnt p` collisions matches `discreteCoarseningTime B dVals cnt m` and leaves every
surviving entry of family `q < m` equal to
`dVals q + (∑ s ≥ m, dVals s * cnt s) / (∑ s < m, cnt s)`. -/
theorem iterAbsorb_families_eq {k : ℕ} (B : ℝ) (dVals : Fin k → ℝ) (cnt : Fin k → ℕ)
    (hcnt : ∀ p, 1 ≤ cnt p) {m : Fin k} (hm : 1 ≤ (m : ℕ)) :
    iterAbsorb B (∑ p ∈ Finset.Ici m, cnt p) (0, familyInitList dVals cnt) =
      (discreteCoarseningTime B dVals cnt m,
       ((List.finRange k).filter (· < m) |>.map fun q ↦
         List.replicate (cnt q)
           (dVals q + (∑ s ∈ Finset.Ici m, dVals s * (cnt s : ℝ)) /
             (∑ s ∈ Finset.Iio m, (cnt s : ℝ)))).flatten) := by
  have hres := iterAbsorb_down_from_k B dVals cnt hcnt (k - m.1) (by omega)
  have hs_eq : k - (k - m.1) = m.1 := by omega
  have hIci : (Finset.univ.filter fun p : Fin k ↦ k - (k - m.1) ≤ (p : ℕ)) = Finset.Ici m := by
    ext p; rw [Finset.mem_filter, Finset.mem_Ici, Fin.le_def]; simp [hs_eq]
  have hIio : (Finset.univ.filter fun p : Fin k ↦ (p : ℕ) < k - (k - m.1)) = Finset.Iio m := by
    ext p; rw [Finset.mem_filter, Finset.mem_Iio, Fin.lt_def]; simp [hs_eq]
  rw [hIci, hIio, hs_eq] at hres
  rw [hres, discreteCoarseningTime_eq_sum_familyAbsorbTime B dVals cnt hcnt m, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  unfold prefixFamilyList
  have hflt : ((List.finRange k).filter fun p : Fin k ↦ (p : ℕ) < m.1) =
      (List.finRange k).filter (· < m) :=
    List.filter_congr fun p _ ↦ decide_eq_decide.mpr Fin.lt_def.symm
  rw [hflt, List.map_flatten, List.map_map]
  congr 1; refine List.map_congr_left fun q _ ↦ ?_
  simp [List.map_replicate]

/-- Main equivalence theorem (coarsening time): for `1 ≤ m.1`, the cumulative time from
`iterAbsorb` after absorbing all families `p ≥ m` equals `discreteCoarseningTime B dVals cnt m`. -/
theorem iterAbsorb_time_eq_discreteCoarseningTime {k : ℕ} (B : ℝ) (dVals : Fin k → ℝ)
    (cnt : Fin k → ℕ) (hcnt : ∀ p, 1 ≤ cnt p) {m : Fin k} (hm : 1 ≤ (m : ℕ)) :
    (iterAbsorb B (∑ p ∈ Finset.Ici m, cnt p) (0, familyInitList dVals cnt)).1 =
      discreteCoarseningTime B dVals cnt m := by
  rw [iterAbsorb_families_eq B dVals cnt hcnt hm]

/-- If `dVals` is non-increasing, then `familyInitList dVals cnt` is non-increasing along list
indices, and therefore stays non-increasing across every step of `redistributeDists`. -/
theorem familyInitList_antitone {k : ℕ} {dVals : Fin k → ℝ} (hd : Antitone dVals)
    (cnt : Fin k → ℕ) :
    ∀ ⦃i j : ℕ⦄ (hi : i < (familyInitList dVals cnt).length)
      (hj : j < (familyInitList dVals cnt).length),
      i ≤ j → (familyInitList dVals cnt)[j] ≤ (familyInitList dVals cnt)[i] := by
  have haux : ∀ (l : List (Fin k)), l.Pairwise (· ≤ ·) →
      ∀ ⦃i j : ℕ⦄ (hi : i < ((l.map fun p ↦ List.replicate (cnt p) (dVals p)).flatten).length)
        (hj : j < ((l.map fun p ↦ List.replicate (cnt p) (dVals p)).flatten).length),
        i ≤ j →
        ((l.map fun p ↦ List.replicate (cnt p) (dVals p)).flatten)[j] ≤
          ((l.map fun p ↦ List.replicate (cnt p) (dVals p)).flatten)[i] := by
    intro l hl
    induction l with
    | nil =>
      intro i j hi
      simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.not_lt_zero] at hi
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hl
      have hhead : ∀ x ∈ (t.map fun p ↦ List.replicate (cnt p) (dVals p)).flatten,
          x ≤ dVals a := by
        intro x hx; rw [List.mem_flatten] at hx; rcases hx with ⟨ys, hys, hxy⟩
        rw [List.mem_map] at hys; rcases hys with ⟨b, hb, rfl⟩
        rw [List.mem_replicate] at hxy; rcases hxy with ⟨_, rfl⟩; exact hd (ha b hb)
      intro i j hi hj hij
      simp only [List.map_cons, List.flatten_cons] at hi hj ⊢
      by_cases hi1 : i < (List.replicate (cnt a) (dVals a)).length
      · rw [List.getElem_append_left hi1]
        by_cases hj1 : j < (List.replicate (cnt a) (dVals a)).length
        · rw [List.getElem_append_left hj1]; simp only [List.getElem_replicate, le_refl]
        · rw [List.getElem_append_right (Nat.le_of_not_lt hj1)]
          simp only [List.getElem_replicate]; exact hhead _ (List.getElem_mem _)
      · have hj1 : ¬ j < (List.replicate (cnt a) (dVals a)).length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi1),
          List.getElem_append_right (Nat.le_of_not_lt hj1)]
        have hi' : i < cnt a +
            ((t.map fun p ↦ List.replicate (cnt p) (dVals p)).flatten).length := by
          simpa only [List.map_cons, List.flatten_cons, List.length_append, List.length_replicate]
            using hi
        have hj' : j < cnt a +
            ((t.map fun p ↦ List.replicate (cnt p) (dVals p)).flatten).length := by
          simpa only [List.map_cons, List.flatten_cons, List.length_append, List.length_replicate]
            using hj
        have hia : cnt a ≤ i := by simpa only [List.length_replicate] using Nat.le_of_not_lt hi1
        have hja : cnt a ≤ j := by simpa only [List.length_replicate] using Nat.le_of_not_lt hj1
        simp only [List.length_replicate]
        exact ih ht (by omega) (by omega) (by omega)
  have hpw : (List.finRange k).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij; simp only [List.getElem_finRange, Fin.le_def]; exact hij.le
  exact haux (List.finRange k) hpw

/-- Concrete numerical witness for `k = 3`, `d = ![10, 5, 2]`, `cnt = ![2, 3, 4]`, `B = 1`,
`m = 1`: both `iterAbsorb` and `discreteCoarseningTime` yield `1651 / 35`. -/
theorem iterAbsorb_witness_eq_discreteCoarseningTime :
    let d : Fin 3 → ℝ := ![10, 5, 2]
    let cnt : Fin 3 → ℕ := ![2, 3, 4]
    (iterAbsorb 1 (∑ p ∈ Finset.Ici (1 : Fin 3), cnt p) (0, familyInitList d cnt)).1 =
      discreteCoarseningTime 1 d cnt 1 ∧
    discreteCoarseningTime 1 d cnt 1 = 1651 / 35 := by
  dsimp only
  have hcnt : ∀ p : Fin 3, 1 ≤ (![2, 3, 4] : Fin 3 → ℕ) p := fun p ↦ by fin_cases p <;> decide
  refine ⟨iterAbsorb_time_eq_discreteCoarseningTime 1 ![10, 5, 2] ![2, 3, 4] hcnt
    (by decide : 1 ≤ ((1 : Fin 3) : ℕ)), ?_⟩
  simp only [discreteCoarseningTime]
  have hIci1 : (Finset.Ici (1 : Fin 3)) = {1, 2} := by decide
  have hIci2 : (Finset.Ici (2 : Fin 3)) = {2} := by decide
  have hIic1 : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
  have hIic2 : (Finset.Iic (2 : Fin 3)) = {0, 1, 2} := by decide
  rw [hIci1, Finset.sum_pair (by decide), hIci1, hIci2, hIic1, hIic2]
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h1 : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  have h2 : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  rw [h1, h2]; norm_num [Finset.sum_insert, Finset.sum_singleton]

end Papers.arxiv_1207_1057

end
