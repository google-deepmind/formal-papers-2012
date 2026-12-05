module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Triangular Index, Deficit, and Orbit Steps

Lean 4 (`v4.36.0-rc2`, standard Lean axioms) formalization of the triangular ceiling index
`Papers.arxiv_1202_1331.triCeil` ($f$), the triangular deficit
`Papers.arxiv_1202_1331.triDeficit` ($g$), and the orbit-step function
`Papers.arxiv_1202_1331.orbitSteps` ($\phi(n; N)$) used to analyze optimal integer-subset
isoperimetry in Patrick Devlin's *"Integer Subsets with High Volume and Low Perimeter"*
(`arXiv:1202.1331`, Public Domain).

## Main declarations

* `Papers.arxiv_1202_1331.triCeil`: smallest $k \in \mathbb{N}$ with $n \le k(k+1)/2$,
  with `triCeil_def`, `triCeil_zero`, `triCeil_one`, `triCeil_le_iff`, `lt_triCeil_iff`,
  `triCeil_eq_iff`, `le_triangular_triCeil`, `triangular_pred_lt`, `triCeil_pos`,
  `triCeil_monotone`, `triCeil_le_self`, `triCeil_add_triangular`, `triCeil_triangular`, and
  `triCeil_triangular_add`.
* `Papers.arxiv_1202_1331.triDeficit`: deficit $g(n) = f(n)(f(n)+1)/2 - n$, with
  `triDeficit_def`, `triDeficit_zero`, `triDeficit_one`, `add_triDeficit`, `triDeficit_lt_triCeil`,
  `triDeficit_lt_self`, `triCeil_sub_triCeil`, `triDeficit_sub_triCeil`, `triCeil_triangular_sub`,
  and `triDeficit_triangular_sub`.
* `Papers.arxiv_1202_1331.existsUnique_triCeil_triDeficit`: unique representation
  $n = k(k+1)/2 - r$ with $0 \le r < k$ for $n \ge 1$.
* `Papers.arxiv_1202_1331.triCeil_eq_ceil_quad`,
  `Papers.arxiv_1202_1331.sqrt_two_mul_ne_add_half`,
  `Papers.arxiv_1202_1331.ceil_quad_eq_ceil_sqrt_sub_half`,
  `Papers.arxiv_1202_1331.ceil_sqrt_sub_half_eq_round`,
  `Papers.arxiv_1202_1331.round_sqrt_eq_floor_add_half`,
  `Papers.arxiv_1202_1331.triCeil_eq_round_sqrt`: quadratic ceiling, shifted ceiling,
  nearest-integer, and floor representations of $f(n)$, together with real bounds
  `triCeil_lt_sqrt_add_half`, `sqrt_sub_half_lt_triCeil`, `sqrt_sub_half_le_triCeil`,
  `triDeficit_lt_sqrt`, and `triDeficit_le_sqrt`.
* `Papers.arxiv_1202_1331.triDeficit_iterate_le`: iterated deficit bound
  $g^L(n) \le 2(n/2)^{1/2^L}$.
* `Papers.arxiv_1202_1331.exists_iterate_triDeficit_le` and
  `Papers.arxiv_1202_1331.orbitSteps`: smallest $i$ with $g^i(n) \le N$, with
  `orbitSteps_def`, `iterate_triDeficit_orbitSteps_le`, `lt_of_lt_orbitSteps`, `orbitSteps_le`,
  `orbitSteps_eq_zero_iff`, and `orbitSteps_eq_succ`.

## Source correspondence

Formalizes the definitions and Section 6 preliminaries of
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`
(`arXiv:1202.1331`):
* Section 1 & Section 2 (`lines 99, 125-130, 515`): `triCeil`, `triDeficit`, `orbitSteps`,
  `round_sqrt_eq_floor_add_half`.
* Section 6 unlabelled lemma (`lines 292-301`): `existsUnique_triCeil_triDeficit`,
  `triCeil_eq_ceil_quad`.
* Proposition `\ref{fReps}` (`lines 312-325`): `sqrt_two_mul_ne_add_half`,
  `ceil_quad_eq_ceil_sqrt_sub_half`, `ceil_sqrt_sub_half_eq_round`, `triCeil_eq_round_sqrt`.
* Proposition `\ref{gBound}` (`lines 326-338`): `triDeficit_iterate_le`.
* Section 6 (`lines 601-610, 626`): `triCeil_sub_triCeil`, `triDeficit_sub_triCeil`,
  `exists_iterate_triDeficit_le`, `orbitSteps`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1202_1331

/-! ### Triangular Ceiling Index -/

section TriCeil

/-- The triangular ceiling index `f(n)`, defined as the smallest nonnegative integer `k` such that
`n ≤ k * (k + 1) / 2`. -/
def triCeil (n : ℕ) : ℕ :=
  let s := Nat.sqrt (2 * n)
  if 2 * n ≤ s * (s + 1) then s else s + 1

/-- Definitional equality unfolding `triCeil`. -/
theorem triCeil_def (n : ℕ) :
    triCeil n = let s := Nat.sqrt (2 * n); if 2 * n ≤ s * (s + 1) then s else s + 1 :=
  rfl

/-- Evaluation of `triCeil` at `0`. -/
@[simp]
theorem triCeil_zero : triCeil 0 = 0 := by
  simp [triCeil]

/-- Evaluation of `triCeil` at `1`. -/
@[simp]
theorem triCeil_one : triCeil 1 = 1 := by
  simp [triCeil]

private lemma two_mul_le_mul_succ_iff {n k : ℕ} : 2 * n ≤ k * (k + 1) ↔ n ≤ k * (k + 1) / 2 := by
  rw [Nat.mul_comm 2 n, Nat.le_div_iff_mul_le Nat.zero_lt_two]

private lemma triangular_even (k : ℕ) : 2 ∣ k * (k + 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

private lemma triangular_pred_add {k : ℕ} (hk : 1 ≤ k) :
    (k - 1) * k / 2 + k = k * (k + 1) / 2 := by
  have h1 := Nat.mul_div_cancel' (triangular_even (k - 1))
  have h2 := Nat.mul_div_cancel' (triangular_even k)
  rw [Nat.sub_add_cancel hk] at h1
  have h3 : (k - 1) * k + 2 * k = k * (k + 1) := by
    cases k with
    | zero => omega
    | succ m => simp; ring
  omega

private lemma triangular_succ (k : ℕ) :
    k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
  have h1 := Nat.mul_div_cancel' (triangular_even k)
  have h2 := Nat.mul_div_cancel' (triangular_even (k + 1))
  have h3 : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by ring
  omega

/-- Galois characterization of `triCeil`: `triCeil n ≤ k` iff `n ≤ k * (k + 1) / 2`. -/
theorem triCeil_le_iff {n k : ℕ} : triCeil n ≤ k ↔ n ≤ k * (k + 1) / 2 := by
  rw [← two_mul_le_mul_succ_iff, triCeil_def]
  dsimp only
  set s := Nat.sqrt (2 * n)
  have hs1 : s * s ≤ 2 * n := Nat.sqrt_le (2 * n)
  have hs2 : 2 * n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (2 * n)
  by_cases h : 2 * n ≤ s * (s + 1)
  · simp only [h, ↓reduceIte]
    constructor
    · intro hsk
      exact h.trans (Nat.mul_le_mul hsk (Nat.add_le_add_right hsk 1))
    · intro hnk
      by_contra hks
      push Not at hks
      have hlt : k * (k + 1) < s * s := by nlinarith
      omega
  · simp only [h, ↓reduceIte]
    constructor
    · intro hsk
      have h2 : 2 * n ≤ (s + 1) * (s + 2) := by nlinarith
      exact h2.trans (Nat.mul_le_mul hsk (Nat.add_le_add_right hsk 1))
    · intro hnk
      by_contra hks
      push Not at hks
      have h1 : k ≤ s := Nat.lt_succ_iff.mp hks
      have h2 : k * (k + 1) ≤ s * (s + 1) := Nat.mul_le_mul h1 (Nat.add_le_add_right h1 1)
      omega

/-- Strict Galois characterization of `triCeil`: `k < triCeil n` iff `k * (k + 1) / 2 < n`. -/
theorem lt_triCeil_iff {n k : ℕ} : k < triCeil n ↔ k * (k + 1) / 2 < n := by
  rw [← not_le, ← not_le, triCeil_le_iff]

/-- Exact characterization of `triCeil n = k` for `1 ≤ k`. -/
theorem triCeil_eq_iff {n k : ℕ} (hk : 1 ≤ k) :
    triCeil n = k ↔ (k - 1) * k / 2 < n ∧ n ≤ k * (k + 1) / 2 := by
  have hlt : k ≤ triCeil n ↔ k - 1 < triCeil n := by omega
  rw [Nat.eq_iff_le_and_ge, hlt, triCeil_le_iff, lt_triCeil_iff, Nat.sub_add_cancel hk, and_comm]

/-- Every `n` is bounded above by the triangular number at `triCeil n`. -/
theorem le_triangular_triCeil (n : ℕ) : n ≤ triCeil n * (triCeil n + 1) / 2 :=
  triCeil_le_iff.mp le_rfl

/-- For `1 ≤ n`, `triCeil n` is strictly positive. -/
theorem triCeil_pos {n : ℕ} (hn : 1 ≤ n) : 0 < triCeil n := by
  rw [lt_triCeil_iff]
  simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hn

/-- Positivity equivalence for `triCeil`. -/
@[simp]
theorem triCeil_pos_iff {n : ℕ} : 0 < triCeil n ↔ 0 < n := by
  rw [lt_triCeil_iff]

/-- Characterization of when `triCeil n = 0`. -/
@[simp]
theorem triCeil_eq_zero_iff {n : ℕ} : triCeil n = 0 ↔ n = 0 := by
  rw [← Nat.le_zero, triCeil_le_iff]
  simp

/-- For `1 ≤ n`, the triangular number strictly before `triCeil n` is strictly less than `n`. -/
theorem triangular_pred_lt {n : ℕ} (hn : 1 ≤ n) : (triCeil n - 1) * triCeil n / 2 < n := by
  have hpos : 0 < triCeil n := triCeil_pos hn
  have hlt := lt_triCeil_iff.mp (Nat.sub_lt hpos Nat.one_pos)
  rwa [Nat.sub_add_cancel hpos] at hlt

/-- `triCeil` is monotone on `ℕ`. -/
theorem triCeil_monotone : Monotone triCeil :=
  fun _ n hmn ↦ triCeil_le_iff.mpr (hmn.trans (le_triangular_triCeil n))

/-- `triCeil n ≤ n` for all `n : ℕ`. -/
theorem triCeil_le_self (n : ℕ) : triCeil n ≤ n := by
  rw [triCeil_le_iff, ← two_mul_le_mul_succ_iff]
  cases n with
  | zero => simp
  | succ m => nlinarith

/-- Adding an offset `1 ≤ r ≤ k + 1` to the `k`-th triangular number yields `triCeil` equal to
`k + 1`. -/
theorem triCeil_add_triangular {k r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ k + 1) :
    triCeil (r + k * (k + 1) / 2) = k + 1 := by
  have hle : triCeil (r + k * (k + 1) / 2) ≤ k + 1 := by
    rw [triCeil_le_iff, ← triangular_succ k]
    omega
  have hlt : k < triCeil (r + k * (k + 1) / 2) := by
    rw [lt_triCeil_iff]
    omega
  omega

/-- Adding an offset `1 ≤ r ≤ k + 1` on the right of the `k`-th triangular number yields `triCeil`
equal to `k + 1`. -/
theorem triCeil_triangular_add {k r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ k + 1) :
    triCeil (k * (k + 1) / 2 + r) = k + 1 := by
  rw [Nat.add_comm, triCeil_add_triangular hr₁ hr₂]

/-- `triCeil` evaluated on the `k`-th triangular number equals `k`. -/
theorem triCeil_triangular (k : ℕ) : triCeil (k * (k + 1) / 2) = k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [← triangular_succ m, Nat.add_comm]
    exact triCeil_add_triangular (by omega) le_rfl

end TriCeil

/-! ### Triangular Deficit -/

section TriDeficit

/-- The triangular deficit `g(n) = f(n) * (f(n) + 1) / 2 - n`. -/
def triDeficit (n : ℕ) : ℕ :=
  triCeil n * (triCeil n + 1) / 2 - n

/-- Definitional equality unfolding `triDeficit`. -/
theorem triDeficit_def (n : ℕ) :
    triDeficit n = triCeil n * (triCeil n + 1) / 2 - n :=
  rfl

/-- Evaluation of `triDeficit` at `0`. -/
@[simp]
theorem triDeficit_zero : triDeficit 0 = 0 := by
  simp [triDeficit]

/-- Evaluation of `triDeficit` at `1`. -/
@[simp]
theorem triDeficit_one : triDeficit 1 = 0 := by
  simp [triDeficit]

/-- Fundamental identity `n + triDeficit n = triCeil n * (triCeil n + 1) / 2`. -/
theorem add_triDeficit (n : ℕ) : n + triDeficit n = triCeil n * (triCeil n + 1) / 2 :=
  Nat.add_sub_cancel' (le_triangular_triCeil n)

/-- For `1 ≤ n`, the deficit `triDeficit n` is strictly less than `triCeil n`. -/
theorem triDeficit_lt_triCeil {n : ℕ} (hn : 1 ≤ n) : triDeficit n < triCeil n := by
  have hpred := triangular_pred_lt hn
  have hadd := triangular_pred_add (triCeil_pos hn)
  have hdef := add_triDeficit n
  omega

/-- For `1 ≤ n`, `triDeficit n` strictly decreases below `n`. -/
theorem triDeficit_lt_self {n : ℕ} (hn : 1 ≤ n) : triDeficit n < n :=
  lt_of_lt_of_le (triDeficit_lt_triCeil hn) (triCeil_le_self n)

/-- For `r < k`, subtracting `r` from the `k`-th triangular number recovers `triCeil = k`. -/
theorem triCeil_triangular_sub {k r : ℕ} (hr : r < k) :
    triCeil (k * (k + 1) / 2 - r) = k := by
  have hk : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have hle : triCeil (k * (k + 1) / 2 - r) ≤ k := triCeil_le_iff.mpr (Nat.sub_le _ _)
  have hadd := triangular_pred_add hk
  have hlt : k - 1 < triCeil (k * (k + 1) / 2 - r) := by
    rw [lt_triCeil_iff, Nat.sub_add_cancel hk]
    omega
  omega

/-- For `r < k`, subtracting `r` from the `k`-th triangular number recovers `triDeficit = r`. -/
theorem triDeficit_triangular_sub {k r : ℕ} (hr : r < k) :
    triDeficit (k * (k + 1) / 2 - r) = r := by
  have hk : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have htri : k ≤ k * (k + 1) / 2 := by
    rw [← two_mul_le_mul_succ_iff]
    nlinarith
  rw [triDeficit_def, triCeil_triangular_sub hr]
  omega

private lemma sub_triCeil_eq {n : ℕ} (h : triDeficit n + 1 < triCeil n) :
    n - triCeil n = (triCeil n - 1) * triCeil n / 2 - triDeficit n := by
  have hk : 1 ≤ triCeil n := by omega
  have hadd := triangular_pred_add hk
  have hdef := add_triDeficit n
  omega

/-- Away from the leftmost column `g(n) = f(n) - 1`, shifting `n` up by one row (`n - f(n)`)
decrements `triCeil` by `1`. -/
theorem triCeil_sub_triCeil {n : ℕ} (h : triDeficit n + 1 < triCeil n) :
    triCeil (n - triCeil n) = triCeil n - 1 := by
  have hk : 2 ≤ triCeil n := by omega
  rw [sub_triCeil_eq h]
  have hsub := triCeil_triangular_sub (k := triCeil n - 1) (r := triDeficit n) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at hsub

/-- Away from the leftmost column `g(n) = f(n) - 1`, shifting `n` up by one row (`n - f(n)`)
preserves `triDeficit`. -/
theorem triDeficit_sub_triCeil {n : ℕ} (h : triDeficit n + 1 < triCeil n) :
    triDeficit (n - triCeil n) = triDeficit n := by
  have hk : 2 ≤ triCeil n := by omega
  rw [sub_triCeil_eq h]
  have hsub := triDeficit_triangular_sub (k := triCeil n - 1) (r := triDeficit n) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at hsub

end TriDeficit

/-! ### Uniqueness, Analytic Formulas, and Real Bounds -/

section Analytic

/-- For every positive integer `n`, `(triCeil n, triDeficit n)` is the unique pair `(k, r)` with
`n = k * (k + 1) / 2 - r` and `r < k`. -/
theorem existsUnique_triCeil_triDeficit {n : ℕ} (hn : 1 ≤ n) :
    ∃! p : ℕ × ℕ, n = p.1 * (p.1 + 1) / 2 - p.2 ∧ p.2 < p.1 := by
  refine ⟨(triCeil n, triDeficit n), ⟨?_, triDeficit_lt_triCeil hn⟩, ?_⟩
  · dsimp only
    have hdef := add_triDeficit n
    omega
  · rintro ⟨k, r⟩ ⟨hn_eq, hr⟩
    have h1 : triCeil n = k := by rw [hn_eq, triCeil_triangular_sub hr]
    have h2 : triDeficit n = r := by rw [hn_eq, triDeficit_triangular_sub hr]
    exact Prod.ext h1.symm h2.symm

/-- Quadratic ceiling representation `triCeil n = ⌈(-1 + √(1 + 8n)) / 2⌉` for all `n : ℕ`. -/
theorem triCeil_eq_ceil_quad (n : ℕ) :
    (triCeil n : ℤ) = ⌈(-1 + Real.sqrt (1 + 8 * (n : ℝ))) / 2⌉ := by
  symm
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  constructor
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hkpos : 1 ≤ triCeil n := triCeil_pos hn
      have hpred : (triCeil n - 1) * triCeil n < 2 * n := by
        have hlt := triangular_pred_lt hn
        have hev := Nat.mul_div_cancel' (triangular_even (triCeil n - 1))
        rw [Nat.sub_add_cancel hkpos] at hev
        omega
      have hnonneg : (0 : ℝ) ≤ 2 * (triCeil n : ℝ) - 1 := by
        have hk1 : (1 : ℝ) ≤ triCeil n := by exact_mod_cast hkpos
        linarith
      have hsq : (2 * (triCeil n : ℝ) - 1) ^ 2 < 1 + 8 * (n : ℝ) := by
        have hcast : ((triCeil n - 1 : ℕ) : ℝ) * (triCeil n : ℝ) < 2 * (n : ℝ) := by
          exact_mod_cast hpred
        rw [Nat.cast_sub hkpos, Nat.cast_one] at hcast
        linarith
      have hsqrt : 2 * (triCeil n : ℝ) - 1 < Real.sqrt (1 + 8 * (n : ℝ)) :=
        (Real.lt_sqrt hnonneg).mpr hsq
      linarith
  · have htri : 2 * n ≤ triCeil n * (triCeil n + 1) :=
      two_mul_le_mul_succ_iff.mpr (le_triangular_triCeil n)
    have hcast : 2 * (n : ℝ) ≤ (triCeil n : ℝ) * ((triCeil n : ℝ) + 1) := by
      exact_mod_cast htri
    have hsq : 1 + 8 * (n : ℝ) ≤ (2 * (triCeil n : ℝ) + 1) ^ 2 := by linarith
    have hsqrt : Real.sqrt (1 + 8 * (n : ℝ)) ≤ 2 * (triCeil n : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    linarith

/-- For every `n : ℕ`, `√(2n)` is never a half-integer `p + 1/2` (`p : ℤ`). -/
theorem sqrt_two_mul_ne_add_half (n : ℕ) (p : ℤ) :
    Real.sqrt (2 * (n : ℝ)) ≠ (p : ℝ) + 1 / 2 := by
  intro h
  have hsq : Real.sqrt (2 * (n : ℝ)) ^ 2 = ((p : ℝ) + 1 / 2) ^ 2 := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by positivity)] at hsq
  have h8 : ((8 * (n : ℤ) : ℤ) : ℝ) = (((2 * p + 1) ^ 2 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h8z : 8 * (n : ℤ) = (2 * p + 1) ^ 2 := Int.cast_injective h8
  have hodd : (2 * p + 1) ^ 2 = 4 * (p * p + p) + 1 := by ring
  omega

/-- Equality of the quadratic ceiling and the shifted square-root ceiling
`⌈√(2n) - 1/2⌉` for all `n : ℕ`. -/
theorem ceil_quad_eq_ceil_sqrt_sub_half (n : ℕ) :
    ⌈(-1 + Real.sqrt (1 + 8 * (n : ℝ))) / 2⌉ = ⌈Real.sqrt (2 * (n : ℝ)) - 1 / 2⌉ := by
  have hle_sqrt : 2 * Real.sqrt (2 * (n : ℝ)) ≤ Real.sqrt (1 + 8 * (n : ℝ)) := by
    have h8 : Real.sqrt (8 * (n : ℝ)) = 2 * Real.sqrt (2 * (n : ℝ)) := by
      rw [show (8 : ℝ) * (n : ℝ) = 2 ^ 2 * (2 * (n : ℝ)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [← h8]
    exact Real.sqrt_le_sqrt (by linarith)
  have hmono : ⌈Real.sqrt (2 * (n : ℝ)) - 1 / 2⌉ ≤ ⌈(-1 + Real.sqrt (1 + 8 * (n : ℝ))) / 2⌉ :=
    Int.ceil_mono (by linarith)
  by_contra hne
  have hlt : ⌈Real.sqrt (2 * (n : ℝ)) - 1 / 2⌉ < ⌈(-1 + Real.sqrt (1 + 8 * (n : ℝ))) / 2⌉ :=
    lt_of_le_of_ne hmono (Ne.symm hne)
  set p : ℤ := ⌈Real.sqrt (2 * (n : ℝ)) - 1 / 2⌉
  have hp_le : Real.sqrt (2 * (n : ℝ)) - 1 / 2 ≤ (p : ℝ) := Int.le_ceil _
  have hp_lt : (p : ℝ) < (-1 + Real.sqrt (1 + 8 * (n : ℝ))) / 2 := Int.lt_ceil.mp hlt
  have hp_nonneg : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by
    have hsqrt_nn : 0 ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_nonneg _
    linarith
  have hlow : 8 * (n : ℝ) ≤ (2 * (p : ℝ) + 1) ^ 2 := by
    have hmul : 2 * Real.sqrt (2 * (n : ℝ)) ≤ 2 * (p : ℝ) + 1 := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hhigh : (2 * (p : ℝ) + 1) ^ 2 < 1 + 8 * (n : ℝ) := by
    have hmul : 2 * (p : ℝ) + 1 < Real.sqrt (1 + 8 * (n : ℝ)) := by linarith
    exact (Real.lt_sqrt hp_nonneg).mp hmul
  have hlowz : 8 * (n : ℤ) ≤ (2 * p + 1) ^ 2 := by
    exact_mod_cast hlow
  have hhighz : (2 * p + 1) ^ 2 < 1 + 8 * (n : ℤ) := by
    exact_mod_cast hhigh
  have hodd : (2 * p + 1) ^ 2 = 4 * (p * p + p) + 1 := by ring
  omega

/-- Equality `⌈√(2n) - 1/2⌉ = round (√(2n))` for all `n : ℕ`. -/
theorem ceil_sqrt_sub_half_eq_round (n : ℕ) :
    ⌈Real.sqrt (2 * (n : ℝ)) - 1 / 2⌉ = round (Real.sqrt (2 * (n : ℝ))) := by
  rw [Int.ceil_eq_iff]
  set z : ℤ := round (Real.sqrt (2 * (n : ℝ)))
  have hz : Real.sqrt (2 * (n : ℝ)) ∈ Set.Ico ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2) :=
    round_eq_iff.mp rfl
  have hne : Real.sqrt (2 * (n : ℝ)) ≠ ((z - 1 : ℤ) : ℝ) + 1 / 2 :=
    sqrt_two_mul_ne_add_half n (z - 1)
  have hne' : (z : ℝ) - 1 / 2 ≠ Real.sqrt (2 * (n : ℝ)) := by
    intro heq
    apply hne
    push_cast
    linarith
  have hstrict : (z : ℝ) - 1 / 2 < Real.sqrt (2 * (n : ℝ)) :=
    lt_of_le_of_ne hz.1 hne'
  constructor <;> linarith [hz.2]

/-- Nearest-integer identity `round (√(2n)) = ⌊√(2n) + 1/2⌋` for all `n : ℕ`. -/
theorem round_sqrt_eq_floor_add_half (n : ℕ) :
    round (Real.sqrt (2 * (n : ℝ))) = ⌊Real.sqrt (2 * (n : ℝ)) + 1 / 2⌋ :=
  round_eq _

/-- `triCeil n` equals `round (√(2n))` for all `n : ℕ`. -/
theorem triCeil_eq_round_sqrt (n : ℕ) :
    (triCeil n : ℤ) = round (Real.sqrt (2 * (n : ℝ))) := by
  rw [triCeil_eq_ceil_quad, ceil_quad_eq_ceil_sqrt_sub_half, ceil_sqrt_sub_half_eq_round]

/-- Strict upper bound `triCeil n < √(2n) + 1/2` for all `n : ℕ`. -/
theorem triCeil_lt_sqrt_add_half (n : ℕ) :
    (triCeil n : ℝ) < Real.sqrt (2 * (n : ℝ)) + 1 / 2 := by
  have hround : ((triCeil n : ℤ) : ℝ) = (round (Real.sqrt (2 * (n : ℝ))) : ℝ) := by
    exact_mod_cast triCeil_eq_round_sqrt n
  have hle : (triCeil n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) + 1 / 2 := by
    rw [← Int.cast_natCast (triCeil n), hround]
    exact round_le_add_half (Real.sqrt (2 * (n : ℝ)))
  have hne : Real.sqrt (2 * (n : ℝ)) ≠ (((triCeil n : ℤ) - 1 : ℤ) : ℝ) + 1 / 2 :=
    sqrt_two_mul_ne_add_half n ((triCeil n : ℤ) - 1)
  have hne' : (triCeil n : ℝ) ≠ Real.sqrt (2 * (n : ℝ)) + 1 / 2 := by
    intro heq
    apply hne
    push_cast
    linarith
  exact lt_of_le_of_ne hle hne'

/-- Strict lower bound `√(2n) - 1/2 < triCeil n` for `1 ≤ n`. -/
theorem sqrt_sub_half_lt_triCeil {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * (n : ℝ)) - 1 / 2 < (triCeil n : ℝ) := by
  have hkpos : (0 : ℝ) < triCeil n := Nat.cast_pos.mpr (triCeil_pos hn)
  have hpos : 0 < (triCeil n : ℝ) + 1 / 2 := add_pos hkpos (by norm_num)
  have htri : 2 * (n : ℝ) ≤ (triCeil n : ℝ) * ((triCeil n : ℝ) + 1) := by
    exact_mod_cast two_mul_le_mul_succ_iff.mpr (le_triangular_triCeil n)
  have hsq : 2 * (n : ℝ) < ((triCeil n : ℝ) + 1 / 2) ^ 2 := by linarith
  have hlt := (Real.sqrt_lt' hpos).mpr hsq
  linarith

/-- Non-strict lower bound `√(2n) - 1/2 ≤ triCeil n` for all `n : ℕ`. -/
theorem sqrt_sub_half_le_triCeil (n : ℕ) :
    Real.sqrt (2 * (n : ℝ)) - 1 / 2 ≤ (triCeil n : ℝ) := by
  have hround : ((triCeil n : ℤ) : ℝ) = (round (Real.sqrt (2 * (n : ℝ))) : ℝ) := by
    exact_mod_cast triCeil_eq_round_sqrt n
  rw [← Int.cast_natCast (triCeil n), hround]
  exact (sub_half_lt_round (Real.sqrt (2 * (n : ℝ)))).le

/-- Strict square-root bound `triDeficit n < √(2n)` for `1 ≤ n`. -/
theorem triDeficit_lt_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (triDeficit n : ℝ) < Real.sqrt (2 * (n : ℝ)) := by
  have hlt : (triDeficit n : ℝ) + 1 ≤ (triCeil n : ℝ) := by
    exact_mod_cast triDeficit_lt_triCeil hn
  have hup := triCeil_lt_sqrt_add_half n
  linarith

/-- Square-root bound `triDeficit n ≤ √(2n)` for all `n : ℕ`. -/
theorem triDeficit_le_sqrt (n : ℕ) :
    (triDeficit n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (triDeficit_lt_sqrt hn).le

end Analytic

/-! ### Iterated Deficit Bounds and Orbit Steps -/

section Orbit

/-- Iterated triangular deficit bound `g^[L](n) ≤ 2 * (n / 2) ^ (1 / 2 ^ L)` for all
`L, n : ℕ`. -/
theorem triDeficit_iterate_le (L n : ℕ) :
    (triDeficit^[L] n : ℝ) ≤ 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 2 ^ L) := by
  induction L with
  | zero =>
    simp
    linarith
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    calc
      (triDeficit (triDeficit^[L] n) : ℝ)
        ≤ Real.sqrt (2 * (triDeficit^[L] n : ℝ)) := triDeficit_le_sqrt _
      _ ≤ Real.sqrt (2 * (2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 2 ^ L))) := by
        gcongr
      _ = Real.sqrt (2 ^ 2) * Real.sqrt (((n : ℝ) / 2) ^ ((1 : ℝ) / 2 ^ L)) := by
        rw [← mul_assoc, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity)]
      _ = 2 * ((n : ℝ) / 2) ^ ((1 : ℝ) / 2 ^ (L + 1)) := by
        rw [Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        congr 2
        rw [pow_succ]
        ring

/-- Every `triDeficit`-orbit eventually falls below any threshold `N : ℕ`. -/
theorem exists_iterate_triDeficit_le (n N : ℕ) : ∃ i, triDeficit^[i] n ≤ N := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ N
    · exact ⟨0, hn⟩
    · have hpos : 1 ≤ n := by omega
      obtain ⟨i, hi⟩ := ih (triDeficit n) (triDeficit_lt_self hpos)
      exact ⟨i + 1, by simpa [Function.iterate_succ_apply] using hi⟩

/-- The orbit step count `φ(n; N)` is the smallest `i : ℕ` with `triDeficit^[i] n ≤ N`. -/
def orbitSteps (n N : ℕ) : ℕ :=
  Nat.find (exists_iterate_triDeficit_le n N)

/-- Definitional equality unfolding `orbitSteps`. -/
theorem orbitSteps_def (n N : ℕ) :
    orbitSteps n N = Nat.find (exists_iterate_triDeficit_le n N) :=
  rfl

/-- At step `orbitSteps n N`, the iterated deficit is at most `N`. -/
theorem iterate_triDeficit_orbitSteps_le (n N : ℕ) :
    triDeficit^[orbitSteps n N] n ≤ N :=
  Nat.find_spec (exists_iterate_triDeficit_le n N)

/-- Before step `orbitSteps n N`, the iterated deficit strictly exceeds `N`. -/
theorem lt_of_lt_orbitSteps {n N i : ℕ} (hi : i < orbitSteps n N) :
    N < triDeficit^[i] n :=
  Nat.lt_of_not_le (Nat.find_min (exists_iterate_triDeficit_le n N) hi)

/-- Any step `i` achieving `triDeficit^[i] n ≤ N` bounds `orbitSteps n N` from above. -/
theorem orbitSteps_le {n N i : ℕ} (hi : triDeficit^[i] n ≤ N) : orbitSteps n N ≤ i :=
  Nat.find_min' (exists_iterate_triDeficit_le n N) hi

/-- `orbitSteps n N = 0` iff `n ≤ N`. -/
@[simp]
theorem orbitSteps_eq_zero_iff {n N : ℕ} : orbitSteps n N = 0 ↔ n ≤ N := by
  simp [orbitSteps_def]

/-- When `N < n`, `orbitSteps n N = orbitSteps (triDeficit n) N + 1`. -/
theorem orbitSteps_eq_succ {n N : ℕ} (hn : N < n) :
    orbitSteps n N = orbitSteps (triDeficit n) N + 1 := by
  rw [orbitSteps_def, Nat.find_eq_iff]
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [Function.iterate_succ_apply]
    exact iterate_triDeficit_orbitSteps_le (triDeficit n) N
  · cases m with
    | zero => simpa using hn
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact not_le_of_gt (lt_of_lt_orbitSteps (Nat.succ_lt_succ_iff.mp hm))

end Orbit

end Papers.arxiv_1202_1331
