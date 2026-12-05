module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elias Camouzis, "On the Boundedness of Solutions of a Rational System with a Variable
Coefficient", arXiv:1203.5770v1, https://arxiv.org/abs/1203.5770. Original paper copyright (c)
2012 the author, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1203_5770.DoubleSequences
public import Papers.arxiv_1203_5770.System

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Double-Sum Framework and Asymptotic Lemmas for the Rational System

Formalization of the Section 2 double-sum framework and auxiliary lemmas from Elias Camouzis,
*On the Boundedness of Solutions of a Rational System with a Variable Coefficient*
(`arXiv:1203.5770v1`, `main.tex`, lines 290--624): the cumulative
product weights `mu`, the double sequence of finite sums `phi`, uniform and joint convergence of
`mu` to `0`, divergence of `y (i + n) / mu γ i (n + 2)` to `+\infty`, the exact identity
`dualW γ x y i = phi γ x i n + mu γ i (n + 1) * dualW γ x y (i + n)` and resulting infinite
series expansion, and the asymptotic properties of `phi γ x (k i) n` along subsequences where
`dualW γ x y (k i)` converges.

## Main declarations

* `Papers.arxiv_1203_5770.Dynamics.mu`: cumulative product weight
  `\prod_{j=0}^{k-2} \gamma_{i - 1 + j}` with API (`mu_def`, `mu_zero`, `mu_one`, `mu_two`,
  `mu_succ_of_one_le`, `mu_succ_of_two_le`, `mu_succ_add_two`, `mu_pos`, `mu_nonneg`, `mu_le_pow`).
* `Papers.arxiv_1203_5770.Dynamics.phi`: finite double-sum sequence
  `\sum_{k=1}^n \mu(i, k) x_{i+k}` with API (`phi_def`, `phi_zero`, `phi_one`, `phi_succ`,
  `phi_pos`, `phi_nonneg`, `phi_strictMono`).
* `Papers.arxiv_1203_5770.Dynamics.literalPhiShifted`,
  `Papers.arxiv_1203_5770.Dynamics.erratum_phidef_shift_disproof`: concrete disproof on a positive
  solution showing the Eq. (2.1) index shift relative to the expanded sum and Lemma 2.4 / Eq. (2.2).
* `Papers.arxiv_1203_5770.Dynamics.mu_tendsto_zero_uniform_eps`,
  `Papers.arxiv_1203_5770.Dynamics.mu_tendsto_row_zero`,
  `Papers.arxiv_1203_5770.Dynamics.mu_tendstoUniformly`,
  `Papers.arxiv_1203_5770.Dynamics.mu_tendsto_prod_zero`,
  `Papers.arxiv_1203_5770.Dynamics.mu_iterated_tendsto_zero`: uniform row convergence,
  `atTop ×ˢ atTop` joint convergence, and iterated limit of `mu` to `0`.
* `Papers.arxiv_1203_5770.Dynamics.y_div_mu_succ_eq`,
  `Papers.arxiv_1203_5770.Dynamics.y_div_mu_strictMono`,
  `Papers.arxiv_1203_5770.Dynamics.tendsto_y_div_mu_atTop`: strict monotonicity and divergence to
  `+\infty` of `y (i + n) / mu γ i (n + 2)`.
* `Papers.arxiv_1203_5770.Dynamics.dualW_eq_phi_add_mu_mul_dualW`,
  `Papers.arxiv_1203_5770.Dynamics.phi_lt_dualW`,
  `Papers.arxiv_1203_5770.Dynamics.tendsto_phi_eq_dualW`,
  `Papers.arxiv_1203_5770.Dynamics.hasSum_mu_mul_x_eq_dualW`: exact remainder formula, strict upper
  bound, row convergence, and infinite series representation of `dualW`.
* `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part1`,
  `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part2`,
  `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part3`,
  `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part4_of_uniform_tail`,
  `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part4_of_y_ge_pos`,
  `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part5_of_liminf_phi_pos`,
  `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part5_of_y_ge_pos`: asymptotic analysis of
  `phi γ x (k i) n` and `x (k i + 1)` along subsequences with `dualW γ x y (k i) → M > 0`,
  including conditional forms of Lemma 2.6(4)--(5).
* `Papers.arxiv_1203_5770.Dynamics.witness_period_two_doubleSums`: concrete non-vacuity witness on
  a non-constant period-2 bounded solution.

## Source correspondence

* `main.tex` (`arXiv:1203.5770v1`):
  - Double-sum and weight definitions Eq. (2.1) (lines 293--315):
    `Papers.arxiv_1203_5770.Dynamics.mu`, `Papers.arxiv_1203_5770.Dynamics.phi`.
  - Section 2, Lemma 2.2 (lines 317--335):
    `Papers.arxiv_1203_5770.Dynamics.mu_tendsto_zero_uniform_eps`,
    `Papers.arxiv_1203_5770.Dynamics.mu_tendsto_row_zero`,
    `Papers.arxiv_1203_5770.Dynamics.mu_tendstoUniformly`,
    `Papers.arxiv_1203_5770.Dynamics.mu_tendsto_prod_zero`,
    `Papers.arxiv_1203_5770.Dynamics.mu_iterated_tendsto_zero` (requiring only positivity and an
    upper bound `g < 1` on `γ`, without `IsSolution`).
  - Section 2, Lemma 2.3 (lines 337--388):
    `Papers.arxiv_1203_5770.Dynamics.y_div_mu_succ_eq`,
    `Papers.arxiv_1203_5770.Dynamics.y_div_mu_strictMono`,
    `Papers.arxiv_1203_5770.Dynamics.tendsto_y_div_mu_atTop` (omitting the unused lower bound
    `γ' ≤ γ n`).
  - Section 2, Lemma 2.4 / Eq. (2.2) (lines 390--424):
    `Papers.arxiv_1203_5770.Dynamics.dualW_eq_phi_add_mu_mul_dualW`,
    `Papers.arxiv_1203_5770.Dynamics.phi_lt_dualW`.
  - Section 2, Lemma 2.5 / Eq. (2.3) (lines 426--441):
    `Papers.arxiv_1203_5770.Dynamics.tendsto_phi_eq_dualW`,
    `Papers.arxiv_1203_5770.Dynamics.hasSum_mu_mul_x_eq_dualW`.
  - Section 2, Lemma 2.6 (lines 445--624):
    - Parts 1--3: `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part1`,
      `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part2`,
      `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part3` (generalized by omitting unused
      `BddAbove (Set.range (x ∘ k))`, `γ'`, `StrictMono k`, and `0 < M` hypotheses, plus `g < 1`
      in Part 3).
    - Repaired Part 4: `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part4_of_uniform_tail`,
      `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part4_of_y_ge_pos` (also omitting unused
      `StrictMono k` and boundedness of `{x_{k_i}}`).
    - Repaired Part 5: `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part5_of_liminf_phi_pos`,
      `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part5_of_y_ge_pos` (omitting unused `StrictMono k`
      and boundedness of `{x_{k_i}}`).
  - See `Papers/arxiv_1203_5770/README.md` (`## Formalization Notes`) for details on the Eq. (2.1)
    and Eq. (2.3) index-shift adjustment and the refutation and conditional repair of Lemma
    2.6(4)--(5).
-/

public section

namespace Papers.arxiv_1203_5770.Dynamics

open _root_.Filter
open scoped Topology

/-! ### Cumulative Weights `mu` and Double Sums `phi` -/

section Definitions

/-- Cumulative product weight $\mu(i, k) = \prod_{j=0}^{k-2} \gamma_{i - 1 + j}$ with
$\mu(i, 0) = \mu(i, 1) = 1$ and $\gamma_{-1} = \gamma_0$. -/
@[expose] noncomputable def mu (γ : ℕ → ℝ) (i k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (k - 1), gammaExt γ ((i : ℤ) - 1 + j)

/-- Definitional unfolding of `Dynamics.mu`. -/
lemma mu_def (γ : ℕ → ℝ) (i k : ℕ) :
    mu γ i k = ∏ j ∈ Finset.range (k - 1), gammaExt γ ((i : ℤ) - 1 + j) :=
  rfl

/-- Evaluation of `Dynamics.mu` at $k = 0$. -/
@[simp, grind =]
lemma mu_zero (γ : ℕ → ℝ) (i : ℕ) : mu γ i 0 = 1 := by
  simp [mu_def]

/-- Evaluation of `Dynamics.mu` at $k = 1$. -/
@[simp, grind =]
lemma mu_one (γ : ℕ → ℝ) (i : ℕ) : mu γ i 1 = 1 := by
  simp [mu_def]

/-- Evaluation of `Dynamics.mu` at $k = 2$. -/
@[simp, grind =]
lemma mu_two (γ : ℕ → ℝ) (i : ℕ) : mu γ i 2 = gammaExt γ ((i : ℤ) - 1) := by
  simp [mu_def]

/-- One-step product recurrence for `Dynamics.mu` when $1 \le k$. -/
lemma mu_succ_of_one_le (γ : ℕ → ℝ) (i : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    mu γ i (k + 1) = mu γ i k * gammaExt γ ((i : ℤ) + k - 2) := by
  rw [mu_def, mu_def]
  have hsub : (k + 1) - 1 = (k - 1) + 1 := by omega
  rw [hsub, Finset.prod_range_succ]
  have hidx : (i : ℤ) - 1 + ↑(k - 1) = (i : ℤ) + k - 2 := by
    have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hcast]
    ring
  rw [hidx]

/-- One-step product recurrence for `Dynamics.mu` when $2 \le k$. -/
lemma mu_succ_of_two_le (γ : ℕ → ℝ) (i : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    mu γ i (k + 1) = mu γ i k * γ (i + k - 2) := by
  rw [mu_succ_of_one_le γ i (by omega)]
  have hcast : ((i + k - 2 : ℕ) : ℤ) = (i : ℤ) + k - 2 := by omega
  rw [← hcast, gammaExt_natCast]

/-- Recurrence $\mu(i, n + 3) = \gamma_{i + n} \mu(i, n + 2)$ for all $n \in \mathbb{N}$. -/
lemma mu_succ_add_two (γ : ℕ → ℝ) (i n : ℕ) :
    mu γ i (n + 3) = γ (i + n) * mu γ i (n + 2) := by
  have h := mu_succ_of_two_le γ i (k := n + 2) (by omega)
  have hidx : i + (n + 2) - 2 = i + n := by omega
  rw [hidx] at h
  rw [show n + 3 = (n + 2) + 1 by omega, h, mul_comm]

/-- Positivity of `Dynamics.mu` when all coefficients $\gamma_n$ are strictly positive. -/
lemma mu_pos {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (i k : ℕ) : 0 < mu γ i k := by
  rw [mu_def]
  exact Finset.prod_pos fun _ _ ↦ gammaExt_pos hγ _

/-- Nonnegativity of `Dynamics.mu` when all coefficients $\gamma_n$ are nonnegative. -/
lemma mu_nonneg {γ : ℕ → ℝ} (hγ : ∀ n, 0 ≤ γ n) (i k : ℕ) : 0 ≤ mu γ i k := by
  rw [mu_def]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  obtain ⟨m, hm⟩ := gammaExt_mem_range γ ((i : ℤ) - 1 + j)
  rw [← hm]
  exact hγ m

/-- Geometric upper bound $\mu(i, k) \le g^{k - 1}$ when $0 \le \gamma_n \le g$ for all $n$.
Nonnegativity of $\gamma$ implies $0 \le g$ and ensures products preserve the upper bound. -/
lemma mu_le_pow {γ : ℕ → ℝ} {g : ℝ} (hγ_nonneg : ∀ n, 0 ≤ γ n) (hγ_le : ∀ n, γ n ≤ g)
    (i k : ℕ) : mu γ i k ≤ g ^ (k - 1) := by
  rw [mu_def]
  have hle :
      ∏ j ∈ Finset.range (k - 1), gammaExt γ ((i : ℤ) - 1 + j) ≤
        ∏ _j ∈ Finset.range (k - 1), g := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · obtain ⟨m, hm⟩ := gammaExt_mem_range γ ((i : ℤ) - 1 + j)
      rw [← hm]
      exact hγ_nonneg m
    · obtain ⟨m, hm⟩ := gammaExt_mem_range γ ((i : ℤ) - 1 + j)
      rw [← hm]
      exact hγ_le m
  simpa using hle

/-- Finite double-sum sequence $\phi(i, n) = \sum_{k=1}^n \mu(i, k) x_{i + k}$. -/
@[expose] noncomputable def phi (γ x : ℕ → ℝ) (i n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, mu γ i k * x (i + k)

/-- Definitional unfolding of `Dynamics.phi`. -/
lemma phi_def (γ x : ℕ → ℝ) (i n : ℕ) :
    phi γ x i n = ∑ k ∈ Finset.Icc 1 n, mu γ i k * x (i + k) :=
  rfl

/-- Evaluation of `Dynamics.phi` at $n = 0$. -/
@[simp, grind =]
lemma phi_zero (γ x : ℕ → ℝ) (i : ℕ) : phi γ x i 0 = 0 := by
  simp [phi_def]

/-- Evaluation of `Dynamics.phi` at $n = 1$. -/
@[grind =]
lemma phi_one (γ x : ℕ → ℝ) (i : ℕ) : phi γ x i 1 = x (i + 1) := by
  simp [phi_def]

/-- One-step sum recurrence for `Dynamics.phi`. -/
@[simp, grind =]
lemma phi_succ (γ x : ℕ → ℝ) (i n : ℕ) :
    phi γ x i (n + 1) = phi γ x i n + mu γ i (n + 1) * x (i + n + 1) := by
  rw [phi_def, phi_def, Finset.sum_Icc_succ_top (by omega), add_assoc]

/-- Positivity of `Dynamics.phi` for $1 \le n$ when $\gamma_m > 0$ and $x_m > 0$. -/
lemma phi_pos {γ x : ℕ → ℝ} (hγ : ∀ m, 0 < γ m) (hx : ∀ m, 0 < x m)
    (i : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 < phi γ x i n := by
  rw [phi_def]
  exact Finset.sum_pos
    (fun k _ ↦ mul_pos (mu_pos hγ i k) (hx (i + k)))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩

/-- Nonnegativity of `Dynamics.phi` for all $n \in \mathbb{N}$ when $\gamma_m \ge 0$ and
$x_m \ge 0$. -/
lemma phi_nonneg {γ x : ℕ → ℝ} (hγ : ∀ m, 0 ≤ γ m) (hx : ∀ m, 0 ≤ x m) (i n : ℕ) :
    0 ≤ phi γ x i n := by
  rw [phi_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mu_nonneg hγ i k) (hx (i + k))

/-- Strict monotonicity of $n \mapsto \phi(i, n)$ for every fixed $i \in \mathbb{N}$ when
$\gamma_m > 0$ and $x_m > 0$. -/
lemma phi_strictMono {γ x : ℕ → ℝ} (hγ : ∀ m, 0 < γ m) (hx : ∀ m, 0 < x m) (i : ℕ) :
    StrictMono (phi γ x i) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [phi_succ]
  exact lt_add_of_pos_right _ (mul_pos (mu_pos hγ i (n + 1)) (hx (i + n + 1)))

end Definitions

/-! ### Index-Shift Discrepancy Disproof -/

section Erratum

/-- Literal unshifted sum $\sum_{k=0}^{n-1} \mu(i, k) x_{i + k + 1}$ with unshifted second
argument in $\mu$, used to witness the index-shift discrepancy relative to `Dynamics.phi`. -/
@[expose] noncomputable def literalPhiShifted (γ x : ℕ → ℝ) (i n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, mu γ i k * x (i + k + 1)

/-- Definitional unfolding of `Dynamics.literalPhiShifted`. -/
lemma literalPhiShifted_def (γ x : ℕ → ℝ) (i n : ℕ) :
    literalPhiShifted γ x i n = ∑ k ∈ Finset.range n, mu γ i k * x (i + k + 1) :=
  rfl

/-- Evaluation of `Dynamics.literalPhiShifted` at $n = 0$. -/
@[simp, grind =]
lemma literalPhiShifted_zero (γ x : ℕ → ℝ) (i : ℕ) : literalPhiShifted γ x i 0 = 0 := by
  simp [literalPhiShifted_def]

/-- One-step sum recurrence for `Dynamics.literalPhiShifted`. -/
@[simp, grind =]
lemma literalPhiShifted_succ (γ x : ℕ → ℝ) (i n : ℕ) :
    literalPhiShifted γ x i (n + 1) =
      literalPhiShifted γ x i n + mu γ i n * x (i + n + 1) := by
  rw [literalPhiShifted_def, literalPhiShifted_def, Finset.sum_range_succ]

/-- Explicit counterexample on the genuine constant-coefficient solution $\gamma_n = 1/2$,
$x_0 = 1$, $y_0 = 1$: `Dynamics.phi` and `Dynamics.literalPhiShifted` disagree already at
$(i, n) = (0, 2)$, and `Dynamics.literalPhiShifted` violates the telescoping identity for
`Dynamics.dualW`. -/
theorem erratum_phidef_shift_disproof :
    let γ : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let x := ratX γ 1 1
    let y := ratY γ 1 1
    IsSolution γ x y ∧
      phi γ x 0 2 ≠ literalPhiShifted γ x 0 2 ∧
      dualW γ x y 0 ≠ literalPhiShifted γ x 0 2 + mu γ 0 3 * dualW γ x y 2 := by
  intro γ x y
  have hsol : IsSolution γ x y :=
    isSolution_ratOrbit (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
  have hx0 : x 0 = 1 := ratX_zero γ 1 1
  have hy0 : y 0 = 1 := ratY_zero γ 1 1
  have hx1 : x 1 = 1 := by
    rw [show x 1 = ratX γ 1 1 (0 + 1) from rfl, ratX_succ]
    change x 0 / y 0 = 1
    rw [hx0, hy0]
    norm_num
  have hy1 : y 1 = 3 / 2 := by
    rw [show y 1 = ratY γ 1 1 (0 + 1) from rfl, ratY_succ]
    change x 0 + γ 0 * y 0 = 3 / 2
    rw [hx0, hy0]
    norm_num [γ]
  have hx2 : x 2 = 2 / 3 := by
    rw [show x 2 = ratX γ 1 1 (1 + 1) from rfl, ratX_succ]
    change x 1 / y 1 = 2 / 3
    rw [hx1, hy1]
    norm_num
  have hphi2 : phi γ x 0 2 = 4 / 3 := by
    rw [phi_succ, phi_one, mu_two, Nat.cast_zero, zero_sub, gammaExt_neg_one]
    change x 1 + γ 0 * x 2 = 4 / 3
    rw [hx1, hx2]
    norm_num [γ]
  have hlit2 : literalPhiShifted γ x 0 2 = 5 / 3 := by
    rw [literalPhiShifted_succ, literalPhiShifted_succ, literalPhiShifted_zero, mu_zero, mu_one]
    rw [hx1, hx2]
    norm_num
  have hw0 : dualW γ x y 0 = 3 / 2 := by
    rw [dualW_zero, hx0, hy0]
    norm_num [γ]
  have hw2 : dualW γ x y 2 = 2 / 3 := by
    rw [hsol.dualW_succ_eq_inv 1, hy1]
    norm_num
  have hmu3 : mu γ 0 3 = 1 / 4 := by
    rw [mu_succ_add_two, mu_two, Nat.cast_zero, zero_sub, gammaExt_neg_one]
    norm_num [γ]
  refine ⟨hsol, ?_, ?_⟩
  · rw [hphi2, hlit2]
    norm_num
  · rw [hw0, hlit2, hmu3, hw2]
    norm_num

end Erratum

/-! ### Uniform and Iterated Convergence of `mu` to Zero -/

section MuConvergence

/-- Uniform $\varepsilon$-$K$ convergence $\mu(i, k) \to 0$ as $k \to \infty$ uniformly over all
$i \in \mathbb{N}$ when $0 < \gamma_n \le g < 1$. -/
theorem mu_tendsto_zero_uniform_eps {γ : ℕ → ℝ} {g : ℝ}
    (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1) :
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ i : ℕ, |mu γ i k - 0| < ε := by
  intro ε hε
  have hg0 : 0 ≤ g := (hγ_pos 0).le.trans (hγ_le 0)
  have hpow : Tendsto (fun m : ℕ ↦ g ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hg0 hg
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hpow.eventually (gt_mem_nhds hε))
  refine ⟨K₀ + 1, fun k hk i ↦ ?_⟩
  have hpos : 0 < mu γ i k := mu_pos hγ_pos i k
  have hle : mu γ i k ≤ g ^ (k - 1) := mu_le_pow (fun n ↦ (hγ_pos n).le) hγ_le i k
  have hpow_lt : g ^ (k - 1) < ε := hK₀ (k - 1) (by omega)
  rw [sub_zero, abs_of_pos hpos]
  exact hle.trans_lt hpow_lt

/-- Rowwise convergence $\lim_{k \to \infty} \mu(i, k) = 0$ for each $i \in \mathbb{N}$ when
$0 < \gamma_n \le g < 1$. -/
theorem mu_tendsto_row_zero {γ : ℕ → ℝ} {g : ℝ}
    (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1) (i : ℕ) :
    Tendsto (fun k ↦ mu γ i k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := mu_tendsto_zero_uniform_eps hγ_pos hγ_le hg ε hε
  exact ⟨K, fun k hk ↦ by simpa only [Real.dist_eq] using hK k hk i⟩

/-- Uniform convergence of $i \mapsto \mu(i, k)$ to $0$ on $\mathrm{Ici}\; 1$ as $k \to \infty$
when $0 < \gamma_n \le g < 1$. -/
theorem mu_tendstoUniformly {γ : ℕ → ℝ} {g : ℝ}
    (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1) :
    TendstoUniformlyOn (fun k i ↦ mu γ i k) (fun _ ↦ 0) atTop (Set.Ici 1) := by
  rw [Papers.arxiv_1203_5770.Filter.tendstoUniformlyOn_Ici_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := mu_tendsto_zero_uniform_eps hγ_pos hγ_le hg ε hε
  exact ⟨K, fun k hk i _ ↦ hK k hk i⟩

/-- Joint convergence of $\mu(i, k)$ to $0$ along `atTop ×ˢ atTop` when
$0 < \gamma_n \le g < 1$. -/
theorem mu_tendsto_prod_zero {γ : ℕ → ℝ} {g : ℝ}
    (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1) :
    Tendsto (Function.uncurry (mu γ)) (atTop ×ˢ atTop) (𝓝 0) :=
  Papers.arxiv_1203_5770.Filter.doubleSeq_tendsto_prod_of_tendstoUniformly
    (mu_tendstoUniformly hγ_pos hγ_le hg) tendsto_const_nhds

/-- Iterated limit $\lim_{i \to \infty} \lim_{k \to \infty} \mu(i, k) = 0$ when
$0 < \gamma_n \le g < 1$. -/
theorem mu_iterated_tendsto_zero {γ : ℕ → ℝ} {g : ℝ}
    (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1) :
    Tendsto (fun i ↦ atTop.limUnder (fun k ↦ mu γ i k)) atTop (𝓝 0) := by
  have hrow : ∀ i, atTop.limUnder (fun k ↦ mu γ i k) = 0 := fun i ↦
    (mu_tendsto_row_zero hγ_pos hγ_le hg i).limUnder_eq
  exact tendsto_const_nhds.congr fun i ↦ (hrow i).symm

end MuConvergence

/-! ### Monotonicity and Divergence of `y (i + n) / mu γ i (n + 2)` -/

section RatioDivergence

/-- One-step ratio identity
$y_{i + n + 1} / \mu(i, n + 3) = x_{i + n} / \mu(i, n + 3) + y_{i + n} / \mu(i, n + 2)$
along any positive solution. -/
lemma y_div_mu_succ_eq {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (i n : ℕ) :
    y (i + n + 1) / mu γ i (n + 3) =
      x (i + n) / mu γ i (n + 3) + y (i + n) / mu γ i (n + 2) := by
  have hγ_ne : γ (i + n) ≠ 0 := (h.gamma_pos (i + n)).ne'
  have hmu_ne : mu γ i (n + 2) ≠ 0 := (mu_pos h.gamma_pos i (n + 2)).ne'
  rw [h.y_succ (i + n), mu_succ_add_two]
  field_simp

/-- Strict monotonicity of $n \mapsto y_{i + n} / \mu(i, n + 2)$ for every $i \in \mathbb{N}$
along any positive solution. -/
theorem y_div_mu_strictMono {γ x y : ℕ → ℝ} (h : IsSolution γ x y) (i : ℕ) :
    StrictMono (fun n ↦ y (i + n) / mu γ i (n + 2)) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hstep := y_div_mu_succ_eq h i n
  have hpos : 0 < x (i + n) / mu γ i (n + 3) :=
    div_pos (h.x_pos (i + n)) (mu_pos h.gamma_pos i (n + 3))
  have heq1 : i + (n + 1) = i + n + 1 := by omega
  have heq2 : n + 1 + 2 = n + 3 := by omega
  rw [heq1, heq2, hstep]
  exact lt_add_of_pos_left _ hpos

/-- Divergence $\lim_{n \to \infty} y_{i + n} / \mu(i, n + 2) = +\infty$ for every
$i \in \mathbb{N}$ along any positive solution with $\gamma_n \le g < 1$. -/
theorem tendsto_y_div_mu_atTop {γ x y : ℕ → ℝ} {g : ℝ}
    (h : IsSolution γ x y) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1) (i : ℕ) :
    Tendsto (fun n ↦ y (i + n) / mu γ i (n + 2)) atTop atTop := by
  let f : ℕ → ℝ := fun n ↦ y (i + n) / mu γ i (n + 2)
  have hf_mono : Monotone f := (y_div_mu_strictMono h i).monotone
  by_cases hbdd : BddAbove (Set.range f)
  · exfalso
    obtain ⟨C, hC⟩ := hbdd
    have hy_le : ∀ n, y (i + n) ≤ C * mu γ i (n + 2) := fun n ↦ by
      have hfn : y (i + n) / mu γ i (n + 2) ≤ C := hC ⟨n, rfl⟩
      exact (div_le_iff₀ (mu_pos h.gamma_pos i (n + 2))).mp hfn
    have hmu0 : Tendsto (fun n ↦ mu γ i (n + 2)) atTop (𝓝 0) :=
      (mu_tendsto_row_zero h.gamma_pos hγ_le hg i).comp (tendsto_add_atTop_nat 2)
    have hCmu0 : Tendsto (fun n ↦ C * mu γ i (n + 2)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hmu0
    have hy0 : Tendsto (fun n ↦ y (i + n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCmu0
        (Eventually.of_forall fun n ↦ (h.y_pos (i + n)).le) (Eventually.of_forall hy_le)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hy0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hx_grow : ∀ k : ℕ, 2 ^ k * x (i + N) ≤ x (i + N + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hy_half : y (i + (N + k)) ≤ 1 / 2 := hN (N + k) (Nat.le_add_right N k)
        have hx_step : 2 * x (i + (N + k)) ≤ x (i + (N + k) + 1) := by
          rw [h.x_succ (i + (N + k))]
          have hy_pos : 0 < y (i + (N + k)) := h.y_pos _
          rw [le_div_iff₀ hy_pos]
          nlinarith [(h.x_pos (i + (N + k))).le]
        calc
          2 ^ (k + 1) * x (i + N) = 2 * (2 ^ k * x (i + N)) := by ring
          _ ≤ 2 * x (i + N + k) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ ≤ x (i + N + (k + 1)) := by
            simpa only [Nat.add_assoc] using hx_step
    have hpow_top : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * x (i + N)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
        (h.x_pos (i + N))
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hpow_top.eventually_ge_atTop (1 : ℝ))
    have h1_le_x : 1 ≤ x (i + N + k) := (hk k le_rfl).trans (hx_grow k)
    have hx_lt_y : x (i + N + k) < y (i + (N + k + 1)) := by
      simpa only [Nat.add_assoc] using h.x_lt_y_succ (i + N + k)
    have hy_half : y (i + (N + k + 1)) ≤ 1 / 2 := hN (N + k + 1) (by omega)
    linarith
  · rw [tendsto_atTop]
    intro b
    have hnb : ¬ ∀ n, f n ≤ b := fun hall ↦ hbdd ⟨b, by rintro _ ⟨n, rfl⟩; exact hall n⟩
    push Not at hnb
    obtain ⟨N, hN⟩ := hnb
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ hN.le.trans (hf_mono hn)⟩

end RatioDivergence

/-! ### Exact Decomposition and Infinite Series Representation of `dualW` -/

section SeriesExpansion

/-- Exact decomposition $w_i = \phi(i, n) + \mu(i, n + 1) w_{i + n}$ for all $i \in \mathbb{N}$
and $n \ge 1$ along any positive solution. -/
theorem dualW_eq_phi_add_mu_mul_dualW {γ x y : ℕ → ℝ} (h : IsSolution γ x y)
    (i : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    dualW γ x y i = phi γ x i n + mu γ i (n + 1) * dualW γ x y (i + n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [phi_one, mu_two]
    exact h.dualW_eq_x_succ_add i
  | succ k hk ih =>
    rw [ih, h.dualW_eq_x_succ_add (i + k)]
    have hmu : mu γ i (k + 1 + 1) =
        mu γ i (k + 1) * gammaExt γ (((i + k : ℕ) : ℤ) - 1) := by
      rw [mu_succ_of_one_le γ i (by omega)]
      have hidx : (i : ℤ) + ↑(k + 1) - 2 = ((i + k : ℕ) : ℤ) - 1 := by
        push_cast
        ring
      rw [hidx]
    rw [phi_succ, hmu]
    have hadd : i + (k + 1) = i + k + 1 := by omega
    rw [hadd]
    ring

/-- Strict upper bound $\phi(i, n) < w_i$ for all $i \in \mathbb{N}$ and $n \ge 1$ along any
positive solution. -/
theorem phi_lt_dualW {γ x y : ℕ → ℝ} (h : IsSolution γ x y)
    (i n : ℕ) (hn : 1 ≤ n) : phi γ x i n < dualW γ x y i := by
  rw [dualW_eq_phi_add_mu_mul_dualW h i hn]
  exact lt_add_of_pos_right _ (mul_pos (mu_pos h.gamma_pos i (n + 1)) (h.dualW_pos (i + n)))

/-- Rowwise convergence $\lim_{n \to \infty} \phi(i, n) = w_i$ for every $i \in \mathbb{N}$
along any positive solution with $\gamma_n \le g < 1$. -/
theorem tendsto_phi_eq_dualW {γ x y : ℕ → ℝ} {g : ℝ}
    (h : IsSolution γ x y) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1) (i : ℕ) :
    Tendsto (fun n ↦ phi γ x i n) atTop (𝓝 (dualW γ x y i)) := by
  have hdiv : Tendsto (fun m ↦ y (i + m) / mu γ i (m + 2)) atTop atTop :=
    tendsto_y_div_mu_atTop h hγ_le hg i
  have htail_shift :
      Tendsto (fun m ↦ mu γ i (m + 2) * dualW γ x y (i + (m + 1))) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hdiv).congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    rw [show i + (m + 1) = (i + m) + 1 by omega, h.dualW_succ_eq_inv (i + m)]
    rw [inv_div, div_eq_mul_inv]
  have htail : Tendsto (fun n ↦ mu γ i (n + 1) * dualW γ x y (i + n)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp htail_shift
  have hdiff :
      Tendsto (fun n ↦ dualW γ x y i - mu γ i (n + 1) * dualW γ x y (i + n))
        atTop (𝓝 (dualW γ x y i)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub htail
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  linarith [dualW_eq_phi_add_mu_mul_dualW h i hn]

/-- Infinite series expansion $\sum_{k=0}^\infty \mu(i, k + 1) x_{i + k + 1} = w_i$ for every
$i \in \mathbb{N}$ along any positive solution with $\gamma_n \le g < 1$. -/
theorem hasSum_mu_mul_x_eq_dualW {γ x y : ℕ → ℝ} {g : ℝ}
    (h : IsSolution γ x y) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1) (i : ℕ) :
    HasSum (fun k ↦ mu γ i (k + 1) * x (i + k + 1)) (dualW γ x y i) := by
  have hnonneg : ∀ k, 0 ≤ mu γ i (k + 1) * x (i + k + 1) := fun k ↦
    mul_nonneg (mu_pos h.gamma_pos i (k + 1)).le (h.x_pos (i + k + 1)).le
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  refine (tendsto_phi_eq_dualW h hγ_le hg i).congr fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, phi_succ]

end SeriesExpansion

/-! ### Double-Sequence Asymptotics Along Convergent `dualW` Subsequences -/

section DoubleSequenceAsymptotics

private lemma eventually_phi_mem_Icc {γ x y : ℕ → ℝ} {k : ℕ → ℕ} {M : ℝ}
    (h : IsSolution γ x y) (hw : Tendsto (fun i ↦ dualW γ x y (k i)) atTop (𝓝 M)) :
    ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, phi γ x (k p.1) p.2 ∈ Set.Icc 0 (M + 1) := by
  have hw_le : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, dualW γ x y (k p.1) ≤ M + 1 :=
    (hw.comp (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ atTop) atTop)).eventually
      (ge_mem_nhds (lt_add_one M))
  have hp2 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.2 :=
    tendsto_snd.eventually (eventually_ge_atTop 1)
  filter_upwards [hw_le, hp2] with p hwp hp2_ge
  exact ⟨(phi_pos h.gamma_pos h.x_pos (k p.1) hp2_ge).le,
    (phi_lt_dualW h (k p.1) p.2 hp2_ge).le.trans hwp⟩

private lemma eventually_dualW_mem_Icc {γ x y : ℕ → ℝ} {k : ℕ → ℕ} {M : ℝ}
    (hw : Tendsto (fun i ↦ dualW γ x y (k i)) atTop (𝓝 M)) :
    ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, dualW γ x y (k p.1) ∈ Set.Icc (M - 1) (M + 1) := by
  have hcomp : Tendsto (fun p : ℕ × ℕ ↦ dualW γ x y (k p.1)) (atTop ×ˢ atTop) (𝓝 M) :=
    hw.comp tendsto_fst
  exact (hcomp.eventually (le_mem_nhds (sub_one_lt M))).and
    (hcomp.eventually (ge_mem_nhds (lt_add_one M)))

/-- Part 1: If $\gamma_n \le g < 1$ along a positive solution and $w_{k_i} \to M$, then
$\lim_{i \to \infty} \lim_{n \to \infty} \phi(k_i, n) = M$. Generalized by omitting unused
boundedness of $\{x_{k_i}\}$, lower bounds $\gamma'$ on $\gamma$, strict monotonicity of $k$,
and positivity of $M$. -/
theorem lemma2_6_part1 {γ x y : ℕ → ℝ} {k : ℕ → ℕ} {g M : ℝ}
    (h : IsSolution γ x y) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1)
    (hw : Tendsto (fun i ↦ dualW γ x y (k i)) atTop (𝓝 M)) :
    Tendsto (fun i ↦ atTop.limUnder (fun n ↦ phi γ x (k i) n)) atTop (𝓝 M) := by
  have hinner : ∀ i, atTop.limUnder (fun n ↦ phi γ x (k i) n) = dualW γ x y (k i) := fun i ↦
    (tendsto_phi_eq_dualW h hγ_le hg (k i)).limUnder_eq
  exact hw.congr fun i ↦ (hinner i).symm

/-- Part 2: If $\gamma_n \le g < 1$ along a positive solution and $w_{k_i} \to M$, then for any
double subsequence $(i_s, n_j)$, the iterated limit
$\lim_{s \to \infty} \lim_{j \to \infty} \phi(k_{i_s}, n_j)$ equals $M$. Generalized by omitting
unused boundedness of $\{x_{k_i}\}$, lower bounds $\gamma'$ on $\gamma$, strict monotonicity
of $k$, positivity of $M$, and $1 \le i_s, n_j$. -/
theorem lemma2_6_part2 {γ x y : ℕ → ℝ} {k iSub nSub : ℕ → ℕ} {g M : ℝ}
    (h : IsSolution γ x y) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1)
    (hw : Tendsto (fun i ↦ dualW γ x y (k i)) atTop (𝓝 M))
    (hsub : Papers.arxiv_1203_5770.Filter.IsDoubleSubseq iSub nSub) :
    Tendsto (fun s ↦ atTop.limUnder (fun t ↦ phi γ x (k (iSub s)) (nSub t))) atTop (𝓝 M) := by
  have hsub_shift : Papers.arxiv_1203_5770.Filter.IsDoubleSubseq (fun s ↦ iSub (s + 1)) nSub :=
    ⟨fun a b hab ↦ hsub.strictMono_fst (Nat.add_lt_add_right hab 1), hsub.strictMono_snd⟩
  have hk_ge : ∀ s, 1 ≤ iSub (s + 1) := fun s ↦
    (Nat.succ_pos s).trans_le (hsub.strictMono_fst.id_le (s + 1))
  have hiter := Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_iterated_tendsto
    (ϕ := fun i n ↦ phi γ x (k i) n) (w := fun i ↦ dualW γ x y (k i))
    (fun i _ ↦ tendsto_phi_eq_dualW h hγ_le hg (k i)) hw hsub_shift hk_ge
  exact (tendsto_add_atTop_iff_nat 1).mp hiter

/-- Part 3: Along any positive solution with $w_{k_i} \to M$,
$\limsup_{i, n \to \infty} \phi(k_i, n) \le M$. Generalized by omitting unused boundedness of
$\{x_{k_i}\}$, bounds on $\gamma$, strict monotonicity of $k$, and positivity of $M$. -/
theorem lemma2_6_part3 {γ x y : ℕ → ℝ} {k : ℕ → ℕ} {M : ℝ}
    (h : IsSolution γ x y) (hw : Tendsto (fun i ↦ dualW γ x y (k i)) atTop (𝓝 M)) :
    limsup (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) ≤ M := by
  have hle : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, phi γ x (k p.1) p.2 ≤ dualW γ x y (k p.1) := by
    filter_upwards [tendsto_snd.eventually (eventually_ge_atTop 1)] with p hp2
    exact (phi_lt_dualW h (k p.1) p.2 hp2).le
  have hsup := _root_.Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc
    (eventually_phi_mem_Icc h hw) (eventually_dualW_mem_Icc hw) hle
  have hw_comp : Tendsto (fun p : ℕ × ℕ ↦ dualW γ x y (k p.1)) (atTop ×ˢ atTop) (𝓝 M) :=
    hw.comp tendsto_fst
  have hw_sup : limsup (fun p : ℕ × ℕ ↦ dualW γ x y (k p.1)) (atTop ×ˢ atTop) = M :=
    hw_comp.limsup_eq
  exact hsup.trans_eq hw_sup

/-- Repaired Part 4 (uniform-tail form): if $w_{k_i} \to M > 0$ along a positive solution and the
remainder $\mu(k_i, N + 1) w_{k_i + N}$ can be made arbitrarily small uniformly in $i$, then
$M \le \liminf_{i, n \to \infty} \phi(k_i, n)$ and hence
$0 < \liminf_{i, n \to \infty} \phi(k_i, n)$. -/
theorem lemma2_6_part4_of_uniform_tail {γ x y : ℕ → ℝ} {k : ℕ → ℕ} {M : ℝ}
    (h : IsSolution γ x y)
    (hw : Tendsto (fun i ↦ dualW γ x y (k i)) atTop (𝓝 M)) (hM : 0 < M)
    (htail : ∀ ε > 0, ∃ N : ℕ, ∀ i, mu γ (k i) (N + 1) * dualW γ x y (k i + N) < ε) :
    M ≤ liminf (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) ∧
      0 < liminf (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) := by
  have hM_le : M ≤ liminf (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) := by
    refine le_of_forall_lt fun a ha ↦ ?_
    set b := (a + M) / 2 with hb_def
    have hb : b < M := by linarith [hb_def]
    have hab : a < b := by linarith [hb_def]
    have hε : 0 < (M - b) / 2 := by linarith
    obtain ⟨N, hN⟩ := htail ((M - b) / 2) hε
    have hw_gt : ∀ᶠ i in atTop, M - (M - b) / 2 < dualW γ x y (k i) :=
      hw.eventually (lt_mem_nhds (by linarith))
    obtain ⟨I, hI⟩ := eventually_atTop.mp hw_gt
    have hmem : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
        phi γ x (k p.1) p.2 ∈ Set.Icc b (M + 1) := by
      have hp_ge : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, I ≤ p.1 ∧ N ≤ p.2 :=
        (tendsto_fst.eventually (eventually_ge_atTop I)).and
          (tendsto_snd.eventually (eventually_ge_atTop N))
      filter_upwards [eventually_phi_mem_Icc h hw, hp_ge] with p hp_Icc ⟨hp1, hp2⟩
      refine ⟨?_, hp_Icc.2⟩
      have hmono : phi γ x (k p.1) N ≤ phi γ x (k p.1) p.2 :=
        (phi_strictMono h.gamma_pos h.x_pos (k p.1)).monotone hp2
      have hdecomp :
          dualW γ x y (k p.1) =
            phi γ x (k p.1) N + mu γ (k p.1) (N + 1) * dualW γ x y (k p.1 + N) := by
        cases N with
        | zero => simp
        | succ m => exact dualW_eq_phi_add_mu_mul_dualW h (k p.1) (Nat.succ_pos m)
      have hwi : M - (M - b) / 2 < dualW γ x y (k p.1) := hI p.1 hp1
      have htail_i : mu γ (k p.1) (N + 1) * dualW γ x y (k p.1 + N) < (M - b) / 2 := hN p.1
      linarith
    exact hab.trans_le (_root_.Filter.le_liminf_of_eventually_mem_Icc hmem)
  exact ⟨hM_le, hM.trans_le hM_le⟩

/-- Repaired Part 4 (uniform positive lower bound on $y$): if $\gamma_n \le g < 1$,
$0 < m \le y_n$ for all $n$, and $w_{k_i} \to M > 0$ along a positive solution, then
$M \le \liminf_{i, n \to \infty} \phi(k_i, n)$ and $0 < \liminf_{i, n \to \infty} \phi(k_i, n)$. -/
theorem lemma2_6_part4_of_y_ge_pos {γ x y : ℕ → ℝ} {k : ℕ → ℕ} {g m M : ℝ}
    (h : IsSolution γ x y) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1)
    (hm : 0 < m) (hy_ge : ∀ n, m ≤ y n)
    (hw : Tendsto (fun i ↦ dualW γ x y (k i)) atTop (𝓝 M)) (hM : 0 < M) :
    M ≤ liminf (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) ∧
      0 < liminf (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) := by
  refine lemma2_6_part4_of_uniform_tail h hw hM fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := mu_tendsto_zero_uniform_eps h.gamma_pos hγ_le hg (ε * m) (mul_pos hε hm)
  refine ⟨max K 1, fun i ↦ ?_⟩
  set N := max K 1
  have hN1 : 1 ≤ N := le_max_right K 1
  have hmu_lt : mu γ (k i) (N + 1) < ε * m := by
    have hpos : 0 < mu γ (k i) (N + 1) := mu_pos h.gamma_pos (k i) (N + 1)
    have habs := hK (N + 1) (by omega) (k i)
    rwa [sub_zero, abs_of_pos hpos] at habs
  have hw_le : dualW γ x y (k i + N) ≤ m⁻¹ := by
    have hidx : k i + N = (k i + N - 1) + 1 := by omega
    rw [hidx, h.dualW_succ_eq_inv (k i + N - 1)]
    exact inv_anti₀ hm (hy_ge (k i + N - 1))
  have hmul : mu γ (k i) (N + 1) * dualW γ x y (k i + N) ≤ mu γ (k i) (N + 1) * m⁻¹ :=
    mul_le_mul_of_nonneg_left hw_le (mu_pos h.gamma_pos (k i) (N + 1)).le
  have hmul_lt : mu γ (k i) (N + 1) * m⁻¹ < (ε * m) * m⁻¹ :=
    mul_lt_mul_of_pos_right hmu_lt (inv_pos.mpr hm)
  have heqm : (ε * m) * m⁻¹ = ε := by
    field_simp [hm.ne']
  exact (hmul.trans_lt hmul_lt).trans_eq heqm

private noncomputable def stepBound (B γ' : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => (B / γ' ^ (m + 2)) * stepBound B γ' m

private lemma stepBound_pos {B γ' : ℝ} (hB : 0 < B) (hγ' : 0 < γ') (m : ℕ) :
    0 < stepBound B γ' m := by
  induction m with
  | zero =>
    dsimp [stepBound]
    norm_num
  | succ m ih =>
    dsimp [stepBound]
    exact mul_pos (div_pos hB (pow_pos hγ' (m + 2))) ih

private lemma dualW_add_le_div_pow {γ x y : ℕ → ℝ} {γ' : ℝ}
    (hγ'_pos : 0 < γ') (hγ_lb : ∀ n, γ' ≤ γ n) (h : IsSolution γ x y) (n m : ℕ) :
    dualW γ x y (n + m) ≤ dualW γ x y n / γ' ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : dualW γ x y (n + m + 1) ≤ dualW γ x y (n + m) / γ' := by
      have hmul_le :
          γ' * dualW γ x y (n + m + 1) ≤
            gammaExt γ (((n + m : ℕ) : ℤ) - 1) * dualW γ x y (n + m + 1) := by
        obtain ⟨r, hr⟩ := gammaExt_mem_range γ (((n + m : ℕ) : ℤ) - 1)
        refine mul_le_mul_of_nonneg_right ?_ (h.dualW_pos (n + m + 1)).le
        rw [← hr]
        exact hγ_lb r
      have hle_w : gammaExt γ (((n + m : ℕ) : ℤ) - 1) * dualW γ x y (n + m + 1) ≤
          dualW γ x y (n + m) := by
        linarith [h.dualW_eq_x_succ_add (n + m), h.x_pos (n + m + 1)]
      exact (le_div_iff₀ hγ'_pos).mpr (by rw [mul_comm]; exact hmul_le.trans hle_w)
    have hdiv : dualW γ x y (n + m) / γ' ≤ (dualW γ x y n / γ' ^ m) / γ' :=
      div_le_div_of_nonneg_right ih hγ'_pos.le
    calc
      dualW γ x y (n + (m + 1)) = dualW γ x y (n + m + 1) := by rw [← Nat.add_assoc]
      _ ≤ (dualW γ x y n / γ' ^ m) / γ' := hstep.trans hdiv
      _ = dualW γ x y n / γ' ^ (m + 1) := by rw [div_div, ← pow_succ]

private lemma x_add_succ_le_stepBound {γ x y : ℕ → ℝ} {γ' B : ℝ}
    (hγ'_pos : 0 < γ') (hγ_lb : ∀ n, γ' ≤ γ n) (h : IsSolution γ x y)
    {n : ℕ} (hn : dualW γ x y n ≤ B) (m : ℕ) :
    x (n + m + 1) ≤ stepBound B γ' m * x (n + 1) := by
  induction m with
  | zero =>
    dsimp [stepBound]
    simp
  | succ m ih =>
    have hw_bound : dualW γ x y (n + m + 1) ≤ B / γ' ^ (m + 1) := by
      have h1 := dualW_add_le_div_pow hγ'_pos hγ_lb h n (m + 1)
      have h2 : dualW γ x y n / γ' ^ (m + 1) ≤ B / γ' ^ (m + 1) :=
        div_le_div_of_nonneg_right hn (pow_pos hγ'_pos (m + 1)).le
      simpa only [Nat.add_assoc] using h1.trans h2
    have hden_ge : γ' ≤ x (n + m + 1) + gammaExt γ (((n + m + 1 : ℕ) : ℤ) - 1) := by
      obtain ⟨r, hr⟩ := gammaExt_mem_range γ (((n + m + 1 : ℕ) : ℤ) - 1)
      have hx_pos := h.x_pos (n + m + 1)
      rw [← hr]
      linarith [hγ_lb r]
    have hstep : x (n + m + 2) ≤ (B / γ' ^ (m + 2)) * x (n + m + 1) := by
      rw [h.x_succ_eq_dualW (n + m + 1)]
      have hdiv1 :
          x (n + m + 1) * dualW γ x y (n + m + 1) /
              (x (n + m + 1) + gammaExt γ (((n + m + 1 : ℕ) : ℤ) - 1)) ≤
            x (n + m + 1) * dualW γ x y (n + m + 1) / γ' :=
        div_le_div_of_nonneg_left
          (mul_pos (h.x_pos (n + m + 1)) (h.dualW_pos (n + m + 1))).le hγ'_pos hden_ge
      have hdiv2 :
          x (n + m + 1) * dualW γ x y (n + m + 1) / γ' ≤
            x (n + m + 1) * (B / γ' ^ (m + 1)) / γ' :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw_bound (h.x_pos (n + m + 1)).le) hγ'_pos.le
      have heq : x (n + m + 1) * (B / γ' ^ (m + 1)) / γ' =
          (B / γ' ^ (m + 2)) * x (n + m + 1) := by
        rw [pow_succ]
        ring
      exact (hdiv1.trans hdiv2).trans_eq heq
    have hmul : (B / γ' ^ (m + 2)) * x (n + m + 1) ≤
        (B / γ' ^ (m + 2)) * (stepBound B γ' m * x (n + 1)) := by
      have hB_pos : 0 ≤ B := (h.dualW_pos n).le.trans hn
      exact mul_le_mul_of_nonneg_left ih (div_nonneg hB_pos (pow_pos hγ'_pos (m + 2)).le)
    have heq_idx : n + (m + 1) + 1 = n + m + 2 := by omega
    rw [heq_idx]
    dsimp [stepBound]
    linarith [hstep.trans hmul]

/-- Repaired Part 5 (from `0 < liminf phi`): under $0 < \gamma' \le \gamma_n \le g < 1$ along a
positive solution, if $w_{k_i} \to M > 0$ and $0 < \liminf_{i, n \to \infty} \phi(k_i, n)$, then
$0 < \liminf_{i \to \infty} x_{k_i + 1}$. Generalized by omitting unused boundedness of
$\{x_{k_i}\}$ and strict monotonicity of $k$. -/
theorem lemma2_6_part5_of_liminf_phi_pos {γ x y : ℕ → ℝ} {k : ℕ → ℕ} {γ' g M : ℝ}
    (hγ'_pos : 0 < γ') (hγ_lb : ∀ n, γ' ≤ γ n) (hγ_ub : ∀ n, γ n ≤ g) (hg : g < 1)
    (h : IsSolution γ x y) (hw : Tendsto (fun i ↦ dualW γ x y (k i)) atTop (𝓝 M))
    (hM : 0 < M) (hphi : 0 < liminf (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop)) :
    0 < liminf (fun i ↦ x (k i + 1)) atTop := by
  set L := liminf (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop)
  have hphi_Icc := eventually_phi_mem_Icc h hw
  have hphi_gt : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, L / 2 < phi γ x (k p.1) p.2 :=
    _root_.Filter.eventually_lt_of_lt_liminf (half_lt_self hphi)
      (_root_.Filter.isBoundedUnder_ge_of_eventually_mem_Icc hphi_Icc)
  rw [_root_.Filter.prod_atTop_atTop_eq, eventually_atTop] at hphi_gt
  obtain ⟨⟨I₁, N₁⟩, hIN₁⟩ := hphi_gt
  set N := max N₁ 1
  have hN1 : 1 ≤ N := le_max_right N₁ 1
  have hw_le : ∀ᶠ i in atTop, dualW γ x y (k i) ≤ 2 * M :=
    hw.eventually (ge_mem_nhds (by linarith))
  obtain ⟨I₂, hI₂⟩ := eventually_atTop.mp hw_le
  set C : ℝ := ∑ j ∈ Finset.Icc 1 N, stepBound (2 * M) γ' (j - 1)
  have hB : 0 < 2 * M := by linarith
  have hC_pos : 0 < C := Finset.sum_pos
    (fun j _ ↦ stepBound_pos hB hγ'_pos (j - 1)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩⟩
  have hγ_le_one : ∀ n, γ n ≤ 1 := fun n ↦ (hγ_ub n).trans hg.le
  have hx_mem : ∀ᶠ i in atTop, x (k i + 1) ∈ Set.Icc (L / (2 * C)) (2 * M) := by
    refine eventually_atTop.mpr ⟨max I₁ I₂, fun i hi ↦ ?_⟩
    have hi1 : I₁ ≤ i := (le_max_left I₁ I₂).trans hi
    have hi2 : I₂ ≤ i := (le_max_right I₁ I₂).trans hi
    have hw_i : dualW γ x y (k i) ≤ 2 * M := hI₂ i hi2
    have hphi_i : L / 2 < phi γ x (k i) N := hIN₁ (i, N) ⟨hi1, le_max_left N₁ 1⟩
    have hphi_le : phi γ x (k i) N ≤ C * x (k i + 1) := by
      rw [phi_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hmu_le : mu γ (k i) j ≤ 1 := by
        simpa only [one_pow] using mu_le_pow (fun n ↦ (h.gamma_pos n).le) hγ_le_one (k i) j
      have hx_le : x (k i + j) ≤ stepBound (2 * M) γ' (j - 1) * x (k i + 1) := by
        have hidx : k i + j = k i + (j - 1) + 1 := by omega
        rw [hidx]
        exact x_add_succ_le_stepBound hγ'_pos hγ_lb h hw_i (j - 1)
      have hprod1 : mu γ (k i) j * x (k i + j) ≤ 1 * x (k i + j) :=
        mul_le_mul_of_nonneg_right hmu_le (h.x_pos (k i + j)).le
      exact hprod1.trans (by simpa only [one_mul] using hx_le)
    have hlo : L / (2 * C) ≤ x (k i + 1) := by
      have hlt : L / 2 < C * x (k i + 1) := hphi_i.trans_le hphi_le
      rw [div_le_iff₀ (mul_pos (by norm_num) hC_pos)]
      linarith
    have hhi : x (k i + 1) ≤ 2 * M := by
      have hlt : x (k i + 1) < dualW γ x y (k i) := by
        rw [← phi_one γ x (k i)]
        exact phi_lt_dualW h (k i) 1 le_rfl
      exact hlt.le.trans hw_i
    exact ⟨hlo, hhi⟩
  have hpos_lo : 0 < L / (2 * C) := div_pos hphi (mul_pos (by norm_num) hC_pos)
  exact hpos_lo.trans_le (_root_.Filter.le_liminf_of_eventually_mem_Icc hx_mem)

/-- Repaired Part 5 (from uniform positive lower bound on $y$): under
$0 < \gamma' \le \gamma_n \le g < 1$ and $0 < m \le y_n$ along a positive solution, if
$w_{k_i} \to M > 0$, then $0 < \liminf_{i \to \infty} x_{k_i + 1}$. Generalized by omitting unused
boundedness of $\{x_{k_i}\}$ and strict monotonicity of $k$. -/
theorem lemma2_6_part5_of_y_ge_pos {γ x y : ℕ → ℝ} {k : ℕ → ℕ} {γ' g m M : ℝ}
    (hγ'_pos : 0 < γ') (hγ_lb : ∀ n, γ' ≤ γ n) (hγ_ub : ∀ n, γ n ≤ g) (hg : g < 1)
    (h : IsSolution γ x y) (hm : 0 < m) (hy_ge : ∀ n, m ≤ y n)
    (hw : Tendsto (fun i ↦ dualW γ x y (k i)) atTop (𝓝 M)) (hM : 0 < M) :
    0 < liminf (fun i ↦ x (k i + 1)) atTop :=
  lemma2_6_part5_of_liminf_phi_pos hγ'_pos hγ_lb hγ_ub hg h hw hM
    (lemma2_6_part4_of_y_ge_pos h hγ_ub hg hm hy_ge hw hM).2

end DoubleSequenceAsymptotics

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness on a non-constant period-2 bounded solution with $x_0 = 4/5$,
$y_0 = 10/9$, $\gamma_{2k} = 9/100$, $\gamma_{2k+1} = 176/405$, subsequence $k_i = 2i + 1$,
$M = 9/10$, and uniform lower bound $9/10 \le y_n$, simultaneously satisfying the hypotheses and
conclusions of all double-sum lemmas. -/
theorem witness_period_two_doubleSums :
    let γ : ℕ → ℝ := fun n ↦ if n % 2 = 0 then (9 / 100 : ℝ) else 176 / 405
    let x := ratX γ (4 / 5) (10 / 9)
    let y := ratY γ (4 / 5) (10 / 9)
    let k : ℕ → ℕ := fun i ↦ 2 * i + 1
    γ 0 ≠ γ 1 ∧ x 0 ≠ x 1 ∧ y 0 ≠ y 1 ∧
      IsSolution γ x y ∧
      StrictMono k ∧
      (∀ n, 9 / 100 ≤ γ n ∧ γ n ≤ 176 / 405) ∧
      (∀ n, 9 / 10 ≤ y n) ∧
      Tendsto (fun i ↦ dualW γ x y (k i)) atTop (𝓝 (9 / 10)) ∧
      Tendsto (fun i ↦ atTop.limUnder (fun n ↦ phi γ x (k i) n)) atTop (𝓝 (9 / 10)) ∧
      limsup (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) = 9 / 10 ∧
      liminf (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) = 9 / 10 ∧
      0 < liminf (fun i ↦ x (k i + 1)) atTop := by
  intro γ x y k
  have hγ_pos : ∀ n, 0 < γ n := fun n ↦ by
    dsimp only [γ]
    split_ifs <;> norm_num
  have hγ_bds : ∀ n, 9 / 100 ≤ γ n ∧ γ n ≤ 176 / 405 := fun n ↦ by
    dsimp only [γ]
    split_ifs <;> constructor <;> norm_num
  have hsol : IsSolution γ x y :=
    isSolution_ratOrbit hγ_pos (by norm_num) (by norm_num)
  have hper : ∀ m : ℕ,
      x (2 * m) = 4 / 5 ∧ y (2 * m) = 10 / 9 ∧
        x (2 * m + 1) = 18 / 25 ∧ y (2 * m + 1) = 9 / 10 := by
    intro m
    induction m with
    | zero =>
      have hx0 : x 0 = 4 / 5 := ratX_zero γ (4 / 5) (10 / 9)
      have hy0 : y 0 = 10 / 9 := ratY_zero γ (4 / 5) (10 / 9)
      have hx1 : x 1 = 18 / 25 := by
        rw [show x 1 = ratX γ (4 / 5) (10 / 9) (0 + 1) from rfl, ratX_succ]
        change x 0 / y 0 = 18 / 25
        rw [hx0, hy0]
        norm_num
      have hy1 : y 1 = 9 / 10 := by
        rw [show y 1 = ratY γ (4 / 5) (10 / 9) (0 + 1) from rfl, ratY_succ]
        change x 0 + γ 0 * y 0 = 9 / 10
        rw [hx0, hy0]
        norm_num [γ]
      exact ⟨hx0, hy0, hx1, hy1⟩
    | succ m ih =>
      rcases ih with ⟨_, _, hx_odd, hy_odd⟩
      have hγ_odd : γ (2 * m + 1) = 176 / 405 := by
        dsimp only [γ]
        simp
      have hγ_even : γ (2 * (m + 1)) = 9 / 100 := by
        dsimp only [γ]
        simp [Nat.mul_mod_right]
      have hx_even' : x (2 * (m + 1)) = 4 / 5 := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
        rw [show x ((2 * m + 1) + 1) = ratX γ (4 / 5) (10 / 9) ((2 * m + 1) + 1) from rfl,
          ratX_succ]
        change x (2 * m + 1) / y (2 * m + 1) = 4 / 5
        rw [hx_odd, hy_odd]
        norm_num
      have hy_even' : y (2 * (m + 1)) = 10 / 9 := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
        rw [show y ((2 * m + 1) + 1) = ratY γ (4 / 5) (10 / 9) ((2 * m + 1) + 1) from rfl,
          ratY_succ]
        change x (2 * m + 1) + γ (2 * m + 1) * y (2 * m + 1) = 10 / 9
        rw [hx_odd, hy_odd, hγ_odd]
        norm_num
      have hx_odd' : x (2 * (m + 1) + 1) = 18 / 25 := by
        rw [show x (2 * (m + 1) + 1) = ratX γ (4 / 5) (10 / 9) (2 * (m + 1) + 1) from rfl,
          ratX_succ]
        change x (2 * (m + 1)) / y (2 * (m + 1)) = 18 / 25
        rw [hx_even', hy_even']
        norm_num
      have hy_odd' : y (2 * (m + 1) + 1) = 9 / 10 := by
        rw [show y (2 * (m + 1) + 1) = ratY γ (4 / 5) (10 / 9) (2 * (m + 1) + 1) from rfl,
          ratY_succ]
        change x (2 * (m + 1)) + γ (2 * (m + 1)) * y (2 * (m + 1)) = 9 / 10
        rw [hx_even', hy_even', hγ_even]
        norm_num
      exact ⟨hx_even', hy_even', hx_odd', hy_odd'⟩
  have hy_ge : ∀ n, 9 / 10 ≤ y n := fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [(hper m).2.1]
      norm_num
    · rw [(hper m).2.2.2]
  have hw_const : ∀ i, dualW γ x y (k i) = 9 / 10 := fun i ↦ by
    dsimp only [k]
    rw [hsol.dualW_succ_eq_inv (2 * i), (hper i).2.1]
    norm_num
  have hw : Tendsto (fun i ↦ dualW γ x y (k i)) atTop (𝓝 (9 / 10)) :=
    tendsto_const_nhds.congr fun i ↦ (hw_const i).symm
  have hk_mono : StrictMono k := fun a b hab ↦ by
    dsimp only [k]
    omega
  have hpart1 := lemma2_6_part1 hsol (fun n ↦ (hγ_bds n).2) (by norm_num) hw
  have hpart3 := lemma2_6_part3 hsol hw
  have hpart4 := lemma2_6_part4_of_y_ge_pos hsol (fun n ↦ (hγ_bds n).2) (by norm_num)
    (by norm_num : (0 : ℝ) < 9 / 10) hy_ge hw (by norm_num)
  have hpart5 := lemma2_6_part5_of_y_ge_pos (by norm_num : (0 : ℝ) < 9 / 100)
    (fun n ↦ (hγ_bds n).1) (fun n ↦ (hγ_bds n).2) (by norm_num)
    hsol (by norm_num : (0 : ℝ) < 9 / 10) hy_ge hw (by norm_num)
  have hle_sup : liminf (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) ≤
      limsup (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) :=
    _root_.Filter.liminf_le_limsup_of_eventually_mem_Icc (eventually_phi_mem_Icc hsol hw)
  have hsup_eq : limsup (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) = 9 / 10 :=
    le_antisymm hpart3 (hpart4.1.trans hle_sup)
  have hinf_eq : liminf (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) = 9 / 10 :=
    le_antisymm (hle_sup.trans hpart3) hpart4.1
  refine ⟨?_, ?_, ?_, hsol, hk_mono, hγ_bds, hy_ge, hw, hpart1, hsup_eq, hinf_eq, hpart5⟩
  · dsimp only [γ]
    norm_num
  · rw [(hper 0).1, (hper 0).2.2.1]
    norm_num
  · rw [(hper 0).2.1, (hper 0).2.2.2]
    norm_num

end Witnesses

end Papers.arxiv_1203_5770.Dynamics
