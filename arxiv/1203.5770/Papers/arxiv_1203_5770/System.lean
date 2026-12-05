module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elias Camouzis, "On the Boundedness of Solutions of a Rational System with a Variable
Coefficient", arXiv:1203.5770v1, https://arxiv.org/abs/1203.5770. Original paper copyright (c)
2012 the author, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rational Difference System, Conjugate Dual System, and Constant-Coefficient Regimes

Formalization of the introductory framework of Elias Camouzis, *On the Boundedness of Solutions
of a Rational System with a Variable Coefficient* (`arXiv:1203.5770v1`,
`main.tex`, lines 72--155): the positive rational system
System (1.1), its explicit orbit recursion, the conjugate sequence `dualW` satisfying
Eqs. (1.2)--(1.3), Eq. (1.4), and Eq. (1.5), and the asymptotic behavior of
solutions in the two constant-coefficient introductory regimes `\gamma_n = g > 1` and
`\gamma_n = 1`.

## Main declarations

* `Papers.arxiv_1203_5770.Dynamics.IsSolution`: solution predicate for System (1.1) with
  positivity, recurrence, inequality, and time-shift API.
* `Papers.arxiv_1203_5770.Dynamics.ratOrbit`, `Papers.arxiv_1203_5770.Dynamics.ratX`,
  `Papers.arxiv_1203_5770.Dynamics.ratY`: canonical recursive orbit generated
  from initial values `(x₀, y₀)` with existence and uniqueness (`isSolution_ratOrbit`,
  `IsSolution.eq_ratOrbit`).
* `Papers.arxiv_1203_5770.Dynamics.gammaExt`, `Papers.arxiv_1203_5770.Dynamics.dualW`:
  integer-indexed coefficient extension (`\gamma_{-1} = \gamma_0`) and conjugate variable
  `w_n = (\gamma_{n-1} + x_n) / y_n` satisfying Eq. (1.4), Eq. (1.5), and constant-coefficient
  Eqs. (1.2)--(1.3).
* `Papers.arxiv_1203_5770.Dynamics.tendsto_y_atTop_of_const_gt_one`,
  `Papers.arxiv_1203_5770.Dynamics.tendsto_x_zero_of_const_gt_one`,
  `Papers.arxiv_1203_5770.Dynamics.not_bddAbove_y_of_const_gt_one`: divergence of `y` to `+\infty`
  and convergence of `x` to `0` when `\gamma_n = g > 1`.
* `Papers.arxiv_1203_5770.Dynamics.lyapunovInvariant`,
  `Papers.arxiv_1203_5770.Dynamics.lyapunovInvariant_eq_of_const_one`,
  `Papers.arxiv_1203_5770.Dynamics.two_lt_lyapunovInvariant_of_const_one`,
  `Papers.arxiv_1203_5770.Dynamics.y_strictMono_of_const_one`,
  `Papers.arxiv_1203_5770.Dynamics.tendsto_x_zero_of_const_one`,
  `Papers.arxiv_1203_5770.Dynamics.tendsto_y_of_const_one`,
  `Papers.arxiv_1203_5770.Dynamics.bddAbove_of_const_one`: exact invariant, convergence to
  `(0, (A + \sqrt{A^2 - 4}) / 2)`, and upper boundedness when `\gamma_n = 1`.
* `Papers.arxiv_1203_5770.Dynamics.isSolution_witness_nonconst`,
  `Papers.arxiv_1203_5770.Dynamics.tendsto_witness_const_gt_one`,
  `Papers.arxiv_1203_5770.Dynamics.tendsto_witness_const_one`: concrete non-vacuity witnesses
  across variable, `g > 1`, and `g = 1` regimes.

## Source correspondence

* `main.tex` (`arXiv:1203.5770v1`):
  - System (1.1) (lines 76--82): `Papers.arxiv_1203_5770.Dynamics.IsSolution`,
    `Papers.arxiv_1203_5770.Dynamics.ratOrbit`, `Papers.arxiv_1203_5770.Dynamics.ratX`,
    `Papers.arxiv_1203_5770.Dynamics.ratY`, `Papers.arxiv_1203_5770.Dynamics.isSolution_ratOrbit`,
    `Papers.arxiv_1203_5770.Dynamics.IsSolution.eq_ratOrbit`.
  - Constant coefficient `\gamma_n = \gamma > 1` (lines 84--86):
    `Papers.arxiv_1203_5770.Dynamics.tendsto_y_atTop_of_const_gt_one`,
    `Papers.arxiv_1203_5770.Dynamics.tendsto_x_zero_of_const_gt_one`,
    `Papers.arxiv_1203_5770.Dynamics.not_bddAbove_y_of_const_gt_one`.
  - Constant coefficient `\gamma_n = 1` (lines 86--95):
    `Papers.arxiv_1203_5770.Dynamics.lyapunovInvariant`,
    `Papers.arxiv_1203_5770.Dynamics.lyapunovInvariant_eq_of_const_one`,
    `Papers.arxiv_1203_5770.Dynamics.two_lt_lyapunovInvariant_of_const_one`,
    `Papers.arxiv_1203_5770.Dynamics.y_strictMono_of_const_one`,
    `Papers.arxiv_1203_5770.Dynamics.tendsto_x_zero_of_const_one`,
    `Papers.arxiv_1203_5770.Dynamics.tendsto_y_of_const_one`,
    `Papers.arxiv_1203_5770.Dynamics.bddAbove_of_const_one`.
  - Conjugate system Eqs. (1.2)--(1.3) (lines 122--137), Eq. (1.4) (lines 146--149), and
    Eq. (1.5) (lines 151--153):
    `Papers.arxiv_1203_5770.Dynamics.gammaExt`, `Papers.arxiv_1203_5770.Dynamics.dualW`,
    `Papers.arxiv_1203_5770.Dynamics.IsSolution.dualW_succ_eq_inv`,
    `Papers.arxiv_1203_5770.Dynamics.IsSolution.x_succ_eq_dualW`,
    `Papers.arxiv_1203_5770.Dynamics.IsSolution.dualW_succ_eq`,
    `Papers.arxiv_1203_5770.Dynamics.IsSolution.dualW_eq_x_succ_add`,
    `Papers.arxiv_1203_5770.Dynamics.IsSolution.dualW_const_eq`.
-/

public section

namespace Papers.arxiv_1203_5770.Dynamics

open _root_.Filter
open scoped Topology

/-! ### System Definition and Positivity / Recurrence API -/

section System

/-- Predicate stating that `(x, y)` is a positive solution of the rational difference system
$x_{n+1} = x_n / y_n$ and $y_{n+1} = x_n + \gamma_n y_n$ with positive coefficient sequence
$\gamma : \mathbb{N} \to \mathbb{R}$ and positive initial conditions $x_0, y_0 > 0$. -/
@[expose] def IsSolution (γ x y : ℕ → ℝ) : Prop :=
  (∀ n, 0 < γ n) ∧ 0 < x 0 ∧ 0 < y 0 ∧
    ∀ n, x (n + 1) = x n / y n ∧ y (n + 1) = x n + γ n * y n

/-- Definitional unfolding of `Dynamics.IsSolution`. -/
lemma isSolution_def (γ x y : ℕ → ℝ) :
    IsSolution γ x y ↔
      (∀ n, 0 < γ n) ∧ 0 < x 0 ∧ 0 < y 0 ∧
        ∀ n, x (n + 1) = x n / y n ∧ y (n + 1) = x n + γ n * y n :=
  Iff.rfl

/-- Characterization of `Dynamics.IsSolution`. -/
@[simp, grind =]
lemma isSolution_iff (γ x y : ℕ → ℝ) :
    IsSolution γ x y ↔
      (∀ n, 0 < γ n) ∧ 0 < x 0 ∧ 0 < y 0 ∧
        ∀ n, x (n + 1) = x n / y n ∧ y (n + 1) = x n + γ n * y n :=
  Iff.rfl

/-- Every coefficient $\gamma_n$ of a solution is strictly positive. -/
lemma IsSolution.gamma_pos {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) : 0 < γ n :=
  h.1 n

/-- Both components $x_n$ and $y_n$ remain strictly positive for all $n \in \mathbb{N}$. -/
private lemma IsSolution.xy_pos {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) :
    0 < x n ∧ 0 < y n := by
  induction n with
  | zero => exact ⟨h.2.1, h.2.2.1⟩
  | succ n ih =>
    rcases (h.2.2.2 n) with ⟨hx, hy⟩
    refine ⟨?_, ?_⟩
    · rw [hx]
      exact div_pos ih.1 ih.2
    · rw [hy]
      exact add_pos ih.1 (mul_pos (h.1 n) ih.2)

/-- Every term $x_n$ of a solution is strictly positive. -/
lemma IsSolution.x_pos {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) : 0 < x n :=
  (h.xy_pos n).1

/-- Every term $y_n$ of a solution is strictly positive. -/
lemma IsSolution.y_pos {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) : 0 < y n :=
  (h.xy_pos n).2

/-- Recurrence relation $x_{n+1} = x_n / y_n$ along a solution. -/
lemma IsSolution.x_succ {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) :
    x (n + 1) = x n / y n :=
  (h.2.2.2 n).1

/-- Recurrence relation $y_{n+1} = x_n + \gamma_n y_n$ along a solution. -/
lemma IsSolution.y_succ {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) :
    y (n + 1) = x n + γ n * y n :=
  (h.2.2.2 n).2

/-- Strict inequality $\gamma_n y_n < y_{n+1}$ along a solution. -/
lemma IsSolution.mul_lt_y_succ {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) :
    γ n * y n < y (n + 1) := by
  rw [h.y_succ n]
  exact lt_add_of_pos_left (γ n * y n) (h.x_pos n)

/-- Strict inequality $x_n < y_{n+1}$ along a solution. -/
lemma IsSolution.x_lt_y_succ {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) :
    x n < y (n + 1) := by
  rw [h.y_succ n]
  exact lt_add_of_pos_right (x n) (mul_pos (h.gamma_pos n) (h.y_pos n))

/-- Shifting a solution by $k \in \mathbb{N}$ yields a solution for the shifted coefficient
sequence $n \mapsto \gamma_{n + k}$. -/
lemma IsSolution.shift {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (k : ℕ) :
    IsSolution (fun n ↦ γ (n + k)) (fun n ↦ x (n + k)) (fun n ↦ y (n + k)) := by
  refine ⟨fun n ↦ h.gamma_pos (n + k), ?_, ?_, fun n ↦ ?_⟩
  · simpa using h.x_pos k
  · simpa using h.y_pos k
  · constructor
    · dsimp only
      rw [Nat.add_right_comm, h.x_succ (n + k)]
    · dsimp only
      rw [Nat.add_right_comm, h.y_succ (n + k)]

end System

/-! ### Recursive Orbit Construction and Uniqueness -/

section Orbit

/-- Pair sequence $(x_n, y_n)$ recursively generated by the rational difference system from
coefficient sequence $\gamma$ and initial conditions $(x_0, y_0)$. -/
@[expose] noncomputable def ratOrbit (γ : ℕ → ℝ) (x₀ y₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, y₀)
  | n + 1 =>
    let p := ratOrbit γ x₀ y₀ n
    (p.1 / p.2, p.1 + γ n * p.2)

/-- First component $x_n$ of `ratOrbit`. -/
@[expose] noncomputable def ratX (γ : ℕ → ℝ) (x₀ y₀ : ℝ) (n : ℕ) : ℝ :=
  (ratOrbit γ x₀ y₀ n).1

/-- Second component $y_n$ of `ratOrbit`. -/
@[expose] noncomputable def ratY (γ : ℕ → ℝ) (x₀ y₀ : ℝ) (n : ℕ) : ℝ :=
  (ratOrbit γ x₀ y₀ n).2

/-- Definitional unfolding of `Dynamics.ratX`. -/
lemma ratX_def (γ : ℕ → ℝ) (x₀ y₀ : ℝ) (n : ℕ) :
    ratX γ x₀ y₀ n = (ratOrbit γ x₀ y₀ n).1 :=
  rfl

/-- Definitional unfolding of `Dynamics.ratY`. -/
lemma ratY_def (γ : ℕ → ℝ) (x₀ y₀ : ℝ) (n : ℕ) :
    ratY γ x₀ y₀ n = (ratOrbit γ x₀ y₀ n).2 :=
  rfl

/-- Initial value of `Dynamics.ratOrbit` at $n = 0$. -/
@[simp, grind =]
lemma ratOrbit_zero (γ : ℕ → ℝ) (x₀ y₀ : ℝ) :
    ratOrbit γ x₀ y₀ 0 = (x₀, y₀) :=
  rfl

/-- Initial value of `Dynamics.ratX` at $n = 0$. -/
@[simp, grind =]
lemma ratX_zero (γ : ℕ → ℝ) (x₀ y₀ : ℝ) :
    ratX γ x₀ y₀ 0 = x₀ :=
  rfl

/-- Initial value of `Dynamics.ratY` at $n = 0$. -/
@[simp, grind =]
lemma ratY_zero (γ : ℕ → ℝ) (x₀ y₀ : ℝ) :
    ratY γ x₀ y₀ 0 = y₀ :=
  rfl

/-- Step recurrence for `Dynamics.ratX`. -/
@[simp, grind =]
lemma ratX_succ (γ : ℕ → ℝ) (x₀ y₀ : ℝ) (n : ℕ) :
    ratX γ x₀ y₀ (n + 1) = ratX γ x₀ y₀ n / ratY γ x₀ y₀ n :=
  rfl

/-- Step recurrence for `Dynamics.ratY`. -/
@[simp, grind =]
lemma ratY_succ (γ : ℕ → ℝ) (x₀ y₀ : ℝ) (n : ℕ) :
    ratY γ x₀ y₀ (n + 1) = ratX γ x₀ y₀ n + γ n * ratY γ x₀ y₀ n :=
  rfl

/-- For positive coefficients $\gamma_n > 0$ and positive initial conditions $x_0, y_0 > 0$,
`Dynamics.ratX` and `Dynamics.ratY` satisfy `Dynamics.IsSolution`. -/
lemma isSolution_ratOrbit {γ : ℕ → ℝ} {x₀ y₀ : ℝ}
    (hγ : ∀ n, 0 < γ n) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    IsSolution γ (ratX γ x₀ y₀) (ratY γ x₀ y₀) :=
  ⟨hγ, hx₀, hy₀, fun n ↦ ⟨ratX_succ γ x₀ y₀ n, ratY_succ γ x₀ y₀ n⟩⟩

/-- Uniqueness of solutions: any solution `(x, y)` agrees termwise with `Dynamics.ratOrbit`
started from `(x 0, y 0)`. -/
lemma IsSolution.eq_ratOrbit {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) :
    (x n, y n) = ratOrbit γ (x 0) (y 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hx : x n = (ratOrbit γ (x 0) (y 0) n).1 := congrArg Prod.fst ih
    have hy : y n = (ratOrbit γ (x 0) (y 0) n).2 := congrArg Prod.snd ih
    ext <;> simp [ratOrbit, h.x_succ n, h.y_succ n, hx, hy]

/-- Termwise identification of the $x$-component with `Dynamics.ratX`. -/
lemma IsSolution.eq_ratX {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) :
    x n = ratX γ (x 0) (y 0) n :=
  congrArg Prod.fst (h.eq_ratOrbit n)

/-- Termwise identification of the $y$-component with `Dynamics.ratY`. -/
lemma IsSolution.eq_ratY {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) :
    y n = ratY γ (x 0) (y 0) n :=
  congrArg Prod.snd (h.eq_ratOrbit n)

end Orbit

/-! ### Coefficient Extension and Conjugate Dual System -/

section Dual

/-- Extension of $\gamma : \mathbb{N} \to \mathbb{R}$ to $\mathbb{Z}$ setting
$\gamma_j = \gamma_0$ for negative indices $j < 0$, in particular $\gamma_{-1} = \gamma_0$. -/
@[expose] def gammaExt (γ : ℕ → ℝ) (j : ℤ) : ℝ :=
  match j with
  | Int.ofNat m => γ m
  | Int.negSucc _ => γ 0

/-- Definitional unfolding of `Dynamics.gammaExt`. -/
lemma gammaExt_def (γ : ℕ → ℝ) (j : ℤ) :
    gammaExt γ j = match j with | Int.ofNat m => γ m | Int.negSucc _ => γ 0 :=
  rfl

/-- Evaluation of `Dynamics.gammaExt` at $-1$. -/
@[simp, grind =]
lemma gammaExt_neg_one (γ : ℕ → ℝ) : gammaExt γ (-1) = γ 0 :=
  rfl

/-- Evaluation of `Dynamics.gammaExt` at `Int.ofNat m`. -/
@[simp, grind =]
lemma gammaExt_ofNat (γ : ℕ → ℝ) (m : ℕ) : gammaExt γ (Int.ofNat m) = γ m :=
  rfl

/-- Evaluation of `Dynamics.gammaExt` at a natural number cast `(m : ℤ)`. -/
@[simp, grind =]
lemma gammaExt_natCast (γ : ℕ → ℝ) (m : ℕ) : gammaExt γ (m : ℤ) = γ m :=
  rfl

/-- Evaluation of `Dynamics.gammaExt` at `Int.negSucc m`. -/
@[simp, grind =]
lemma gammaExt_negSucc (γ : ℕ → ℝ) (m : ℕ) : gammaExt γ (Int.negSucc m) = γ 0 :=
  rfl

/-- Evaluation of `Dynamics.gammaExt` at any negative integer index $j < 0$. -/
lemma gammaExt_of_neg {γ : ℕ → ℝ} {j : ℤ} (hj : j < 0) : gammaExt γ j = γ 0 := by
  cases j with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast] at hj
    omega
  | negSucc _ => rfl

/-- Every value of `Dynamics.gammaExt` lies in the range of $\gamma$. -/
lemma gammaExt_mem_range (γ : ℕ → ℝ) (j : ℤ) : gammaExt γ j ∈ Set.range γ := by
  cases j with
  | ofNat m => exact ⟨m, rfl⟩
  | negSucc _ => exact ⟨0, rfl⟩

/-- Positivity of `Dynamics.gammaExt` everywhere on $\mathbb{Z}$ when $\gamma_m > 0$ for all
$m \in \mathbb{N}$. -/
@[simp]
lemma gammaExt_pos {γ : ℕ → ℝ} (hγ : ∀ m, 0 < γ m) (j : ℤ) : 0 < gammaExt γ j := by
  cases j with
  | ofNat m => simpa using hγ m
  | negSucc _ => exact hγ 0

/-- Specialization of `Dynamics.gammaExt` to a constant sequence. -/
@[simp]
lemma gammaExt_const (g : ℝ) (j : ℤ) : gammaExt (fun _ ↦ g) j = g := by
  cases j <;> rfl

/-- Conjugate variable $w_n = (\gamma_{n-1} + x_n) / y_n$ with $\gamma_{-1} = \gamma_0$. -/
@[expose] noncomputable def dualW (γ x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  (gammaExt γ ((n : ℤ) - 1) + x n) / y n

/-- Definitional unfolding of `dualW`. -/
lemma dualW_def (γ x y : ℕ → ℝ) (n : ℕ) :
    dualW γ x y n = (gammaExt γ ((n : ℤ) - 1) + x n) / y n :=
  rfl

/-- Positivity of `dualW` at index $n$ when $\gamma > 0$, $x_n > 0$, and $y_n > 0$. -/
lemma dualW_pos {γ x y : ℕ → ℝ} (hγ : ∀ m, 0 < γ m) {n : ℕ}
    (hx : 0 < x n) (hy : 0 < y n) : 0 < dualW γ x y n := by
  rw [dualW_def]
  exact div_pos (add_pos (gammaExt_pos hγ _) hx) hy

/-- Positivity of `dualW` along any solution. -/
lemma IsSolution.dualW_pos {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) :
    0 < dualW γ x y n :=
  Dynamics.dualW_pos h.gamma_pos (h.x_pos n) (h.y_pos n)

/-- Initial value $w_0 = (\gamma_0 + x_0) / y_0$. -/
@[simp, grind =]
lemma dualW_zero (γ x y : ℕ → ℝ) : dualW γ x y 0 = (γ 0 + x 0) / y 0 := by
  simp [dualW_def]

/-- Reciprocal identity $w_{n+1} = y_n^{-1}$ for every $n \ge 0$ along a solution. -/
lemma IsSolution.dualW_succ_eq_inv {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) :
    dualW γ x y (n + 1) = (y n)⁻¹ := by
  have hy : y n ≠ 0 := (h.y_pos n).ne'
  have hxy : x n + γ n * y n ≠ 0 := (add_pos (h.x_pos n) (mul_pos (h.gamma_pos n) (h.y_pos n))).ne'
  rw [dualW_def]
  have hidx : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
  rw [hidx, gammaExt_natCast, h.x_succ n, h.y_succ n]
  field_simp
  ring

/-- First conjugate recurrence $x_{n+1} = x_n w_n / (x_n + \gamma_{n-1})$ along a solution. -/
lemma IsSolution.x_succ_eq_dualW {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) :
    x (n + 1) = x n * dualW γ x y n / (x n + gammaExt γ ((n : ℤ) - 1)) := by
  have hy : y n ≠ 0 := (h.y_pos n).ne'
  have hden : x n + gammaExt γ ((n : ℤ) - 1) ≠ 0 :=
    (add_pos (h.x_pos n) (gammaExt_pos h.gamma_pos _)).ne'
  rw [dualW_def, h.x_succ n]
  field_simp
  ring

/-- Second conjugate recurrence $w_{n+1} = w_n / (x_n + \gamma_{n-1})$ along a solution. -/
lemma IsSolution.dualW_succ_eq {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) :
    dualW γ x y (n + 1) = dualW γ x y n / (x n + gammaExt γ ((n : ℤ) - 1)) := by
  have hy : y n ≠ 0 := (h.y_pos n).ne'
  have hden : x n + gammaExt γ ((n : ℤ) - 1) ≠ 0 :=
    (add_pos (h.x_pos n) (gammaExt_pos h.gamma_pos _)).ne'
  rw [h.dualW_succ_eq_inv n, dualW_def]
  field_simp
  ring

/-- Telescoping identity $w_n = x_{n+1} + \gamma_{n-1} w_{n+1}$ along a solution. -/
lemma IsSolution.dualW_eq_x_succ_add {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (n : ℕ) :
    dualW γ x y n = x (n + 1) + gammaExt γ ((n : ℤ) - 1) * dualW γ x y (n + 1) := by
  have hy : y n ≠ 0 := (h.y_pos n).ne'
  rw [dualW_def, h.x_succ n, h.dualW_succ_eq_inv n]
  field_simp
  ring

/-- Formula for `Dynamics.dualW` when the coefficient sequence is constant. -/
lemma dualW_const (g : ℝ) (x y : ℕ → ℝ) (n : ℕ) :
    dualW (fun _ ↦ g) x y n = (g + x n) / y n := by
  simp [dualW_def]

/-- Constant-coefficient specialization of the conjugate system for $\gamma_n = g$. -/
lemma IsSolution.dualW_const_eq {g : ℝ} {x y : ℕ → ℝ} (h : IsSolution (fun _ ↦ g) x y) (n : ℕ) :
    x (n + 1) = x n * dualW (fun _ ↦ g) x y n / (x n + g) ∧
      dualW (fun _ ↦ g) x y (n + 1) = dualW (fun _ ↦ g) x y n / (x n + g) := by
  constructor
  · simpa using h.x_succ_eq_dualW n
  · simpa using h.dualW_succ_eq n

end Dual

/-! ### Introductory Constant-Coefficient Regimes -/

section ConstantRegimes

/-- When $\gamma_n = g > 1$ for all $n$, the second component $y_n$ diverges to $+\infty$. -/
theorem tendsto_y_atTop_of_const_gt_one {g : ℝ} {x y : ℕ → ℝ}
    (h : IsSolution (fun _ ↦ g) x y) (hg : 1 < g) :
    Tendsto y atTop atTop :=
  tendsto_atTop_of_geom_le (h.y_pos 0) hg (fun n ↦ (h.mul_lt_y_succ n).le)

/-- When $\gamma_n = g > 1$ for all $n$, the first component $x_n$ converges to $0$. -/
theorem tendsto_x_zero_of_const_gt_one {g : ℝ} {x y : ℕ → ℝ}
    (h : IsSolution (fun _ ↦ g) x y) (hg : 1 < g) :
    Tendsto x atTop (𝓝 0) := by
  have hyTop : Tendsto y atTop atTop := tendsto_y_atTop_of_const_gt_one h hg
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hyTop.eventually_ge_atTop (1 : ℝ))
  have hx_le : ∀ k : ℕ, x (N + k) ≤ x N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : 1 ≤ y (N + k) := hN (N + k) (Nat.le_add_right N k)
      have hdiv : x (N + (k + 1)) ≤ x (N + k) := by
        rw [← Nat.add_assoc, h.x_succ (N + k)]
        exact div_le_self (h.x_pos (N + k)).le hk1
      exact hdiv.trans ih
  have hx_bound : ∀ n ≥ N, x (n + 1) ≤ x N * (y n)⁻¹ := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [h.x_succ (N + k), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hx_le k) (inv_nonneg.mpr (h.y_pos (N + k)).le)
  have hInv : Tendsto (fun n ↦ x N * (y n)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hyTop)
  have hShift : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hInv
      (Eventually.of_forall fun n ↦ (h.x_pos (n + 1)).le)
      (eventually_atTop.mpr ⟨N, hx_bound⟩)
  exact (tendsto_add_atTop_iff_nat 1).mp hShift

/-- When $\gamma_n = g > 1$ for all $n$, the second component $y_n$ is not bounded above. -/
theorem not_bddAbove_y_of_const_gt_one {g : ℝ} {x y : ℕ → ℝ}
    (h : IsSolution (fun _ ↦ g) x y) (hg : 1 < g) :
    ¬ BddAbove (Set.range y) := by
  intro hb
  obtain ⟨M, hM⟩ := hb
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp ((tendsto_y_atTop_of_const_gt_one h hg).eventually_ge_atTop (M + 1))
  have hle : M + 1 ≤ y N := hN N le_rfl
  have hyM : y N ≤ M := hM ⟨N, rfl⟩
  linarith

/-- Conserved Lyapunov invariant $x_n + y_n + x_n / y_n + y_n^{-1}$ for $\gamma_n = 1$. -/
@[expose] noncomputable def lyapunovInvariant (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  x n + y n + x n / y n + (y n)⁻¹

/-- Definitional unfolding of `Dynamics.lyapunovInvariant`. -/
lemma lyapunovInvariant_def (x y : ℕ → ℝ) (n : ℕ) :
    lyapunovInvariant x y n = x n + y n + x n / y n + (y n)⁻¹ :=
  rfl

/-- Conservation of `Dynamics.lyapunovInvariant` along any solution with $\gamma_n = 1$. -/
theorem lyapunovInvariant_eq_of_const_one {x y : ℕ → ℝ}
    (h : IsSolution (fun _ ↦ 1) x y) :
    ∀ n, lyapunovInvariant x y n = lyapunovInvariant x y 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    have hy : y n ≠ 0 := (h.y_pos n).ne'
    have hxy : x n + y n ≠ 0 := (add_pos (h.x_pos n) (h.y_pos n)).ne'
    simp only [lyapunovInvariant_def, h.x_succ n, h.y_succ n, one_mul]
    field_simp
    ring

/-- Strict lower bound $2 < A$ on the conserved invariant for $\gamma_n = 1$. -/
theorem two_lt_lyapunovInvariant_of_const_one {x y : ℕ → ℝ}
    (h : IsSolution (fun _ ↦ 1) x y) :
    2 < lyapunovInvariant x y 0 := by
  have hx0 : 0 < x 0 := h.x_pos 0
  have hy0 : 0 < y 0 := h.y_pos 0
  have hsq : 0 ≤ (y 0 - 1) ^ 2 := sq_nonneg (y 0 - 1)
  have hdiv : 0 ≤ (y 0 - 1) ^ 2 / y 0 := div_nonneg hsq hy0.le
  have hid : (y 0 - 1) ^ 2 / y 0 = y 0 + (y 0)⁻¹ - 2 := by
    have hy0_ne : y 0 ≠ 0 := hy0.ne'
    field_simp
    ring
  have hsum : 2 ≤ y 0 + (y 0)⁻¹ := by linarith
  have hfrac : 0 < x 0 / y 0 := div_pos hx0 hy0
  rw [lyapunovInvariant_def]
  linarith

/-- Strict monotonicity of $y_n$ when $\gamma_n = 1$. -/
theorem y_strictMono_of_const_one {x y : ℕ → ℝ}
    (h : IsSolution (fun _ ↦ 1) x y) :
    StrictMono y := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [h.y_succ n, one_mul]
  exact lt_add_of_pos_left (y n) (h.x_pos n)

/-- Both components $x_n$ and $y_n$ are bounded above when $\gamma_n = 1$. -/
theorem bddAbove_of_const_one {x y : ℕ → ℝ}
    (h : IsSolution (fun _ ↦ 1) x y) :
    BddAbove (Set.range x) ∧ BddAbove (Set.range y) := by
  set A := lyapunovInvariant x y 0
  refine ⟨⟨A, ?_⟩, ⟨A, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    have hinv : x n + y n + x n / y n + (y n)⁻¹ = A := by
      simpa [A, lyapunovInvariant_def] using lyapunovInvariant_eq_of_const_one h n
    have hy : 0 < y n := h.y_pos n
    have hxy : 0 < x n / y n := div_pos (h.x_pos n) hy
    have hinv_y : 0 < (y n)⁻¹ := inv_pos.mpr hy
    linarith
  · rintro _ ⟨n, rfl⟩
    have hinv : x n + y n + x n / y n + (y n)⁻¹ = A := by
      simpa [A, lyapunovInvariant_def] using lyapunovInvariant_eq_of_const_one h n
    have hx : 0 < x n := h.x_pos n
    have hxy : 0 < x n / y n := div_pos hx (h.y_pos n)
    have hinv_y : 0 < (y n)⁻¹ := inv_pos.mpr (h.y_pos n)
    linarith

/-- Convergence of $x_n$ to $0$ when $\gamma_n = 1$. -/
theorem tendsto_x_zero_of_const_one {x y : ℕ → ℝ}
    (h : IsSolution (fun _ ↦ 1) x y) :
    Tendsto x atTop (𝓝 0) := by
  have hy_mono : Monotone y := (y_strictMono_of_const_one h).monotone
  have hy_bdd : BddAbove (Set.range y) := (bddAbove_of_const_one h).2
  have hy_tend : Tendsto y atTop (𝓝 (sSup (Set.range y))) :=
    tendsto_atTop_isLUB hy_mono (isLUB_csSup (Set.range_nonempty y) hy_bdd)
  have hy_shift : Tendsto (fun n ↦ y (n + 1)) atTop (𝓝 (sSup (Set.range y))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hy_tend
  have hsub : Tendsto (fun n ↦ y (n + 1) - y n) atTop (𝓝 0) := by
    simpa using hy_shift.sub hy_tend
  refine hsub.congr fun n ↦ ?_
  rw [h.y_succ n, one_mul]
  ring

/-- Convergence of $y_n$ to $(A + \sqrt{A^2 - 4}) / 2$ when $\gamma_n = 1$, where
$A = x_0 + y_0 + x_0 / y_0 + y_0^{-1}$. -/
theorem tendsto_y_of_const_one {x y : ℕ → ℝ}
    (h : IsSolution (fun _ ↦ 1) x y) :
    Tendsto y atTop (𝓝 ((lyapunovInvariant x y 0 +
      Real.sqrt (lyapunovInvariant x y 0 ^ 2 - 4)) / 2)) := by
  set A := lyapunovInvariant x y 0
  set L := sSup (Set.range y)
  have hy_smono : StrictMono y := y_strictMono_of_const_one h
  have hy_bdd : BddAbove (Set.range y) := (bddAbove_of_const_one h).2
  have hy_tend : Tendsto y atTop (𝓝 L) :=
    tendsto_atTop_isLUB hy_smono.monotone (isLUB_csSup (Set.range_nonempty y) hy_bdd)
  have hx_tend : Tendsto x atTop (𝓝 0) := tendsto_x_zero_of_const_one h
  have hy_le_L : ∀ n, y n ≤ L := fun n ↦ le_csSup hy_bdd ⟨n, rfl⟩
  have hL_pos : 0 < L := lt_of_lt_of_le (h.y_pos 0) (hy_le_L 0)
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have h_one_lt_L : 1 < L := by
    by_contra hle
    push Not at hle
    have hy_lt_one : ∀ n, y n < 1 := fun n ↦
      lt_of_lt_of_le (hy_smono (Nat.lt_succ_self n)) ((hy_le_L (n + 1)).trans hle)
    have hx_mono : ∀ n, x 0 ≤ x n := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        have hstep : x n ≤ x (n + 1) := by
          rw [h.x_succ n]
          exact le_div_self (h.x_pos n).le (h.y_pos n) (hy_lt_one n).le
        exact ih.trans hstep
    have hx0_le : x 0 ≤ 0 := ge_of_tendsto hx_tend (Eventually.of_forall hx_mono)
    linarith [h.x_pos 0]
  have hdiv_tend : Tendsto (fun n ↦ x n / y n) atTop (𝓝 (0 / L)) :=
    hx_tend.div hy_tend hL_ne
  have hinv_tend : Tendsto (fun n ↦ (y n)⁻¹) atTop (𝓝 L⁻¹) :=
    hy_tend.inv₀ hL_ne
  have hsum_tend : Tendsto (fun n ↦ lyapunovInvariant x y n) atTop (𝓝 (0 + L + 0 / L + L⁻¹)) :=
    ((hx_tend.add hy_tend).add hdiv_tend).add hinv_tend
  have hconst_tend : Tendsto (fun n ↦ lyapunovInvariant x y n) atTop (𝓝 A) :=
    tendsto_const_nhds.congr (fun n ↦ (lyapunovInvariant_eq_of_const_one h n).symm)
  have hEq : L + L⁻¹ = A := by
    have hlim := tendsto_nhds_unique hsum_tend hconst_tend
    simpa using hlim
  have hA_gt : 2 < A := two_lt_lyapunovInvariant_of_const_one h
  have hdisc_pos : 0 < A ^ 2 - 4 := by nlinarith
  set d := Real.sqrt (A ^ 2 - 4)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc_pos
  have hd_sq : d ^ 2 = A ^ 2 - 4 := Real.sq_sqrt hdisc_pos.le
  have hquad : L ^ 2 - A * L + 1 = 0 := by
    have hmul : (L + L⁻¹) * L = A * L := by rw [hEq]
    field_simp at hmul
    linarith
  have hdiff_sq : (2 * L - A) ^ 2 = d ^ 2 := by
    calc
      (2 * L - A) ^ 2 = 4 * (L ^ 2 - A * L + 1) + (A ^ 2 - 4) := by ring
      _ = d ^ 2 := by rw [hquad, hd_sq]; ring
  have hdiff_pos : 0 < 2 * L - A := by
    have hmul : (2 * L - A) * L = L ^ 2 - 1 := by
      rw [← hEq]
      field_simp
      ring
    have hnum_pos : 0 < L ^ 2 - 1 := by nlinarith
    exact (mul_pos_iff_of_pos_right hL_pos).mp (hmul ▸ hnum_pos)
  have hprod : (2 * L - A - d) * (2 * L - A + d) = 0 := by linarith [hdiff_sq]
  have hsum_pos : 2 * L - A + d ≠ 0 := (add_pos hdiff_pos hd_pos).ne'
  have h2LA : 2 * L - A = d := by
    have hsub_zero : 2 * L - A - d = 0 := (mul_eq_zero.mp hprod).resolve_right hsum_pos
    linarith
  have hL_eq : L = (A + d) / 2 := by linarith
  simpa [A, d, ← hL_eq] using hy_tend

end ConstantRegimes

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness with a non-constant coefficient sequence $\gamma_n = (n + 2)^{-1}$ and
distinct positive initial conditions $(x_0, y_0) = (2, 3)$. -/
theorem isSolution_witness_nonconst :
    IsSolution (fun n ↦ ((n : ℝ) + 2)⁻¹)
      (ratX (fun n ↦ ((n : ℝ) + 2)⁻¹) 2 3)
      (ratY (fun n ↦ ((n : ℝ) + 2)⁻¹) 2 3) :=
  isSolution_ratOrbit (fun _ ↦ by positivity) (by norm_num) (by norm_num)

/-- Concrete non-vacuity witness for the constant-coefficient regime $\gamma_n = 2 > 1$ with
initial conditions $(x_0, y_0) = (2, 3)$. -/
theorem tendsto_witness_const_gt_one :
    IsSolution (fun _ ↦ (2 : ℝ)) (ratX (fun _ ↦ 2) 2 3) (ratY (fun _ ↦ 2) 2 3) ∧
      Tendsto (ratX (fun _ ↦ 2) 2 3) atTop (𝓝 0) ∧
      Tendsto (ratY (fun _ ↦ 2) 2 3) atTop atTop ∧
      ¬ BddAbove (Set.range (ratY (fun _ ↦ 2) 2 3)) := by
  have hsol : IsSolution (fun _ ↦ (2 : ℝ)) (ratX (fun _ ↦ 2) 2 3) (ratY (fun _ ↦ 2) 2 3) :=
    isSolution_ratOrbit (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
  exact ⟨hsol, tendsto_x_zero_of_const_gt_one hsol (by norm_num),
    tendsto_y_atTop_of_const_gt_one hsol (by norm_num),
    not_bddAbove_y_of_const_gt_one hsol (by norm_num)⟩

/-- Concrete non-vacuity witness for the constant-coefficient regime $\gamma_n = 1$ with
initial conditions $(x_0, y_0) = (2, 3)$ and exact invariant $A = 6$, yielding limit
$(0, 3 + 2\sqrt{2})$. -/
theorem tendsto_witness_const_one :
    IsSolution (fun _ ↦ (1 : ℝ)) (ratX (fun _ ↦ 1) 2 3) (ratY (fun _ ↦ 1) 2 3) ∧
      lyapunovInvariant (ratX (fun _ ↦ 1) 2 3) (ratY (fun _ ↦ 1) 2 3) 0 = 6 ∧
      Tendsto (ratX (fun _ ↦ 1) 2 3) atTop (𝓝 0) ∧
      Tendsto (ratY (fun _ ↦ 1) 2 3) atTop (𝓝 (3 + 2 * Real.sqrt 2)) ∧
      BddAbove (Set.range (ratX (fun _ ↦ 1) 2 3)) ∧
      BddAbove (Set.range (ratY (fun _ ↦ 1) 2 3)) := by
  have hsol : IsSolution (fun _ ↦ (1 : ℝ)) (ratX (fun _ ↦ 1) 2 3) (ratY (fun _ ↦ 1) 2 3) :=
    isSolution_ratOrbit (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
  have hA : lyapunovInvariant (ratX (fun _ ↦ 1) 2 3) (ratY (fun _ ↦ 1) 2 3) 0 = 6 := by
    simp only [lyapunovInvariant_def, ratX_zero, ratY_zero]
    norm_num
  have hlim_eq : (lyapunovInvariant (ratX (fun _ ↦ 1) 2 3) (ratY (fun _ ↦ 1) 2 3) 0 +
      Real.sqrt (lyapunovInvariant (ratX (fun _ ↦ 1) 2 3) (ratY (fun _ ↦ 1) 2 3) 0 ^ 2 - 4)) / 2 =
      3 + 2 * Real.sqrt 2 := by
    rw [hA]
    have h32 : Real.sqrt (6 ^ 2 - 4) = 4 * Real.sqrt 2 := by
      have hsq : (6 : ℝ) ^ 2 - 4 = 4 ^ 2 * 2 := by norm_num
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [h32]
    ring
  have hy := tendsto_y_of_const_one hsol
  rw [hlim_eq] at hy
  exact ⟨hsol, hA, tendsto_x_zero_of_const_one hsol, hy, bddAbove_of_const_one hsol⟩

end Witnesses

end Papers.arxiv_1203_5770.Dynamics
