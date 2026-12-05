module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Crowley, "A Finite Reflection
   Formula For A Polynomial Approximation To The Riemann Zeta Function", arXiv:1210.7357,
   https://arxiv.org/abs/1210.7357. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import TauCeti.Analysis.Contour.Residue.Basic

/-!
# Core Definitions for `arXiv:1210.7357`

This module defines the harmonic sawtooth map $w(x)$, the truncated zeta function
$\zeta_w(N; s)$ and its infinite-series counterpart $\zeta_w(s)$, the exponential integral
$\mathrm{Ei}_1(t)$, the finite reflection function $\chi(N; s)$, the auxiliary logarithmic
sums $a(N), b(N), c(N)$, the limiting reflection function $\nu(s) = \zeta(1-s)/\zeta(s)$,
and proves the fundamental algebraic identities used throughout `Papers/arxiv_1210_7357/`.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_7357

open Complex Finset MeasureTheory

/-- The harmonic sawtooth unit-interval map
$w(x) = \lfloor x^{-1} \rfloor (x \lfloor x^{-1} \rfloor + x - 1)$ (Section 1). -/
def harmonicSawtooth (x : ℝ) : ℝ :=
  (⌊x⁻¹⌋ : ℝ) * (x * (⌊x⁻¹⌋ : ℝ) + x - 1)

/-- Definitional unfolding of `harmonicSawtooth`. -/
lemma harmonicSawtooth_def :
    harmonicSawtooth = fun x : ℝ ↦ (⌊x⁻¹⌋ : ℝ) * (x * (⌊x⁻¹⌋ : ℝ) + x - 1) := by rfl

/-- Pointwise evaluation of `harmonicSawtooth`. -/
@[simp]
lemma harmonicSawtooth_apply (x : ℝ) :
    harmonicSawtooth x = (⌊x⁻¹⌋ : ℝ) * (x * (⌊x⁻¹⌋ : ℝ) + x - 1) := by rfl

/-- The `n`-th summand $n(n+1)^{-s} - n^{1-s} + s n^{-s}$ appearing in Equations (1) and (2). -/
def sawtoothTerm (n : ℕ) (s : ℂ) : ℂ :=
  (n : ℂ) * ((n + 1 : ℂ) ^ (-s)) - (n : ℂ) ^ (1 - s) + s * (n : ℂ) ^ (-s)

/-- Definitional unfolding of `sawtoothTerm`. -/
lemma sawtoothTerm_def :
    sawtoothTerm = fun (n : ℕ) (s : ℂ) ↦
      (n : ℂ) * ((n + 1 : ℂ) ^ (-s)) - (n : ℂ) ^ (1 - s) + s * (n : ℂ) ^ (-s) := by rfl

/-- Pointwise evaluation of `sawtoothTerm`. -/
@[simp]
lemma sawtoothTerm_apply (n : ℕ) (s : ℂ) :
    sawtoothTerm n s =
      (n : ℂ) * ((n + 1 : ℂ) ^ (-s)) - (n : ℂ) ^ (1 - s) + s * (n : ℂ) ^ (-s) := by rfl

/-- The finite sum $F(N; s) = \sum_{n=1}^N (n(n+1)^{-s} - n^{1-s} + s n^{-s})$. -/
def sawtoothSum (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, sawtoothTerm n s

/-- Definitional unfolding of `sawtoothSum`. -/
lemma sawtoothSum_def :
    sawtoothSum = fun (N : ℕ) (s : ℂ) ↦ ∑ n ∈ Finset.Icc 1 N, sawtoothTerm n s := by rfl

/-- Pointwise evaluation of `sawtoothSum`. -/
@[simp]
lemma sawtoothSum_apply (N : ℕ) (s : ℂ) :
    sawtoothSum N s = ∑ n ∈ Finset.Icc 1 N, sawtoothTerm n s := by rfl

/-- The truncated zeta function $\zeta_w(N; s)$ from Equation (2):
$\zeta_w(N; s) = \frac{1}{s - 1} \sum_{n=1}^N (n(n+1)^{-s} - n^{1-s} + s n^{-s})$. -/
def zetaW (N : ℕ) (s : ℂ) : ℂ :=
  (s - 1)⁻¹ * sawtoothSum N s

/-- Definitional unfolding of `zetaW`. -/
lemma zetaW_def :
    zetaW = fun (N : ℕ) (s : ℂ) ↦ (s - 1)⁻¹ * sawtoothSum N s := by rfl

/-- Pointwise evaluation of `zetaW`. -/
@[simp]
lemma zetaW_apply (N : ℕ) (s : ℂ) :
    zetaW N s = (s - 1)⁻¹ * sawtoothSum N s := by rfl

/-- The infinite-series form $\zeta_w(s) = \frac{1}{s - 1} \sum_{n=1}^\infty
(n(n+1)^{-s} - n^{1-s} + s n^{-s})$ from Equation (1). -/
def zetaWInf (s : ℂ) : ℂ :=
  (s - 1)⁻¹ * ∑' n : ℕ, sawtoothTerm (n + 1) s

/-- Definitional unfolding of `zetaWInf`. -/
lemma zetaWInf_def :
    zetaWInf = fun s : ℂ ↦ (s - 1)⁻¹ * ∑' n : ℕ, sawtoothTerm (n + 1) s := by rfl

/-- Pointwise evaluation of `zetaWInf`. -/
@[simp]
lemma zetaWInf_apply (s : ℂ) :
    zetaWInf s = (s - 1)⁻¹ * ∑' n : ℕ, sawtoothTerm (n + 1) s := by rfl

/-- The exponential integral $\mathrm{Ei}_1(t) = t \int_0^1 \int_0^1 e^{-txy}\,dy\,dx - \gamma
- \ln(t)$ from Equation (8). -/
def expIntegralEi1 (t : ℂ) : ℂ :=
  t * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Complex.exp (-t * (x : ℂ) * (y : ℂ))) -
    (Real.eulerMascheroniConstant : ℂ) - Complex.log t

/-- Definitional unfolding of `expIntegralEi1`. -/
lemma expIntegralEi1_def :
    expIntegralEi1 = fun t : ℂ ↦
      t * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Complex.exp (-t * (x : ℂ) * (y : ℂ))) -
        (Real.eulerMascheroniConstant : ℂ) - Complex.log t := by rfl

/-- Pointwise evaluation of `expIntegralEi1`. -/
@[simp]
lemma expIntegralEi1_apply (t : ℂ) :
    expIntegralEi1 t =
      t * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Complex.exp (-t * (x : ℂ) * (y : ℂ))) -
        (Real.eulerMascheroniConstant : ℂ) - Complex.log t := by rfl

/-- The finite reflection function $\chi(N; s) = \zeta_w(N; 1 - s) / \zeta_w(N; s)$
from Equations (10)–(11). -/
def chiW (N : ℕ) (s : ℂ) : ℂ :=
  zetaW N (1 - s) / zetaW N s

/-- Definitional unfolding of `chiW`. -/
lemma chiW_def :
    chiW = fun (N : ℕ) (s : ℂ) ↦ zetaW N (1 - s) / zetaW N s := by rfl

/-- Pointwise evaluation of `chiW`. -/
@[simp]
lemma chiW_apply (N : ℕ) (s : ℂ) :
    chiW N s = zetaW N (1 - s) / zetaW N s := by rfl

/-- The auxiliary logarithmic sum $a(N) = \sum_{n=1}^N n (\ln(n+1) - \ln n)$ from
Equation (13). -/
def auxA (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (Real.log (n + 1) - Real.log n)

/-- Definitional unfolding of `auxA`. -/
lemma auxA_def :
    auxA = fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (Real.log (n + 1) - Real.log n) := by rfl

/-- Pointwise evaluation of `auxA`. -/
@[simp]
lemma auxA_apply (N : ℕ) :
    auxA N = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (Real.log (n + 1) - Real.log n) := by rfl

/-- The auxiliary logarithmic sum
$b(N) = \sum_{n=1}^N \frac{\ln(n) n^2 - \ln(n+1) n^2 - \ln(n)}{n(n+1)}$ from Equation (13). -/
def auxB (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    (Real.log n * (n : ℝ) ^ 2 - Real.log (n + 1) * (n : ℝ) ^ 2 - Real.log n) /
      ((n : ℝ) * ((n : ℝ) + 1))

/-- Definitional unfolding of `auxB`. -/
lemma auxB_def :
    auxB = fun N : ℕ ↦
      ∑ n ∈ Finset.Icc 1 N,
        (Real.log n * (n : ℝ) ^ 2 - Real.log (n + 1) * (n : ℝ) ^ 2 - Real.log n) /
          ((n : ℝ) * ((n : ℝ) + 1)) := by rfl

/-- Pointwise evaluation of `auxB`. -/
@[simp]
lemma auxB_apply (N : ℕ) :
    auxB N =
      ∑ n ∈ Finset.Icc 1 N,
        (Real.log n * (n : ℝ) ^ 2 - Real.log (n + 1) * (n : ℝ) ^ 2 - Real.log n) /
          ((n : ℝ) * ((n : ℝ) + 1)) := by rfl

/-- The auxiliary logarithmic sum
$c(N) = \frac{1}{2} \sum_{n=1}^N n (\ln(n+1)^2 - \ln(n)^2)$ from Equation (13). -/
def auxC (N : ℕ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ((Real.log (n + 1)) ^ 2 - (Real.log n) ^ 2)

/-- Definitional unfolding of `auxC`. -/
lemma auxC_def :
    auxC = fun N : ℕ ↦
      (1 / 2 : ℝ) *
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ((Real.log (n + 1)) ^ 2 - (Real.log n) ^ 2) := by rfl

/-- Pointwise evaluation of `auxC`. -/
@[simp]
lemma auxC_apply (N : ℕ) :
    auxC N =
      (1 / 2 : ℝ) *
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ((Real.log (n + 1)) ^ 2 - (Real.log n) ^ 2) := by rfl

/-- The closed-form real expression for $\mathrm{Res}_{s=0}(\chi(N; s))$ in Equation (14)
(with the typographical $\Psi(n+2)$ corrected to $\Psi(N+2)$). -/
def chiWZeroResidueExpr (N : ℕ) : ℝ :=
  (1 + Real.eulerMascheroniConstant + Real.digamma ((N : ℝ) + 2) - 2 / ((N : ℝ) + 1) + auxB N -
      (N : ℝ) * (Real.log (Real.Gamma ((N : ℝ) + 1)) - auxC N) /
        (((N : ℝ) - auxA N) * ((N : ℝ) + 1))) /
    (auxA N - (N : ℝ))

/-- Definitional unfolding of `chiWZeroResidueExpr`. -/
lemma chiWZeroResidueExpr_def :
    chiWZeroResidueExpr = fun N : ℕ ↦
      (1 + Real.eulerMascheroniConstant + Real.digamma ((N : ℝ) + 2) - 2 / ((N : ℝ) + 1) +
        auxB N - (N : ℝ) * (Real.log (Real.Gamma ((N : ℝ) + 1)) - auxC N) /
          (((N : ℝ) - auxA N) * ((N : ℝ) + 1))) /
        (auxA N - (N : ℝ)) := by rfl

/-- Pointwise evaluation of `chiWZeroResidueExpr`. -/
@[simp]
lemma chiWZeroResidueExpr_apply (N : ℕ) :
    chiWZeroResidueExpr N =
      (1 + Real.eulerMascheroniConstant + Real.digamma ((N : ℝ) + 2) - 2 / ((N : ℝ) + 1) +
        auxB N - (N : ℝ) * (Real.log (Real.Gamma ((N : ℝ) + 1)) - auxC N) /
          (((N : ℝ) - auxA N) * ((N : ℝ) + 1))) /
        (auxA N - (N : ℝ)) := by rfl

attribute [irreducible] chiWZeroResidueExpr

/-- The limiting reflection function $\nu(s) = \zeta(1 - s) / \zeta(s)$ from Equation (25). -/
def nuFn (s : ℂ) : ℂ :=
  riemannZeta (1 - s) / riemannZeta s

/-- Definitional unfolding of `nuFn`. -/
lemma nuFn_def : nuFn = fun s : ℂ ↦ riemannZeta (1 - s) / riemannZeta s := by rfl

/-- Pointwise evaluation of `nuFn`. -/
@[simp]
lemma nuFn_apply (s : ℂ) : nuFn s = riemannZeta (1 - s) / riemannZeta s := by rfl

/-! ### Master algebraic identities for `sawtoothSum` and `zetaW` -/

/-- Rewriting `sawtoothTerm n s` as a telescoping difference plus `(s - 1) * n ^ (-s)`. -/
lemma sawtoothTerm_eq_telescope (n : ℕ) (s : ℂ) :
    sawtoothTerm n s =
      ((n + 1 : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) +
        (s * (n : ℂ) ^ (-s) - (n + 1 : ℂ) ^ (-s)) := by
  have h1 : (n + 1 : ℂ) ^ (1 - s) = (n + 1 : ℂ) * (n + 1 : ℂ) ^ (-s) := by
    have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hne, Complex.cpow_one]
  simp only [sawtoothTerm_apply]
  rw [h1]
  ring

/-- Master telescoping identity for `sawtoothSum`:
$F(N; s) = (s - 1) \sum_{n=1}^N n^{-s} + N (N + 1)^{-s}$ for all $N$ and $s \in \mathbb{C}$. -/
theorem sawtoothSum_eq_partial_sum_add (N : ℕ) (s : ℂ) :
    sawtoothSum N s =
      (s - 1) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) +
        (N : ℂ) * ((N + 1 : ℂ) ^ (-s)) := by
  induction N with
  | zero =>
    simp [sawtoothSum_apply]
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    simp only [sawtoothSum_apply] at ih ⊢
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih]
    simp only [sawtoothTerm_apply, Nat.cast_add, Nat.cast_one]
    have hpow : ((N : ℂ) + 1) ^ (1 - s) = ((N : ℂ) + 1) * ((N : ℂ) + 1) ^ (-s) := by
      have hne : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hne, Complex.cpow_one]
    rw [hpow]
    ring

/-- Master identity for `zetaW`:
$\zeta_w(N; s) = \sum_{n=1}^N n^{-s} + \frac{N}{(s - 1)(N + 1)^s}$ for $s \ne 1$. -/
theorem zetaW_eq_partial_sum_add (N : ℕ) {s : ℂ} (hs : s ≠ 1) :
    zetaW N s =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) +
        (N : ℂ) / ((s - 1) * (N + 1 : ℂ) ^ s) := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [zetaW_apply, sawtoothSum_eq_partial_sum_add, mul_add, inv_mul_cancel_left₀ hs1]
  rw [Complex.cpow_neg, div_eq_mul_inv, mul_inv]
  ring

/-- Equation (2), line 2: alternative finite-sum form of `sawtoothSum`:
$F(N; s) = s + (N + 1)^{1 - s} - 1 + s \sum_{n=2}^N n^{-s} - \sum_{n=2}^{N+1} n^{-s}$
for all $N \ge 1$. -/
theorem sawtoothSum_eq_alt {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    sawtoothSum N s =
      s + (N + 1 : ℂ) ^ (1 - s) - 1 +
        s * (∑ n ∈ Finset.Icc 2 N, (n : ℂ) ^ (-s)) -
        (∑ n ∈ Finset.Icc 2 (N + 1), (n : ℂ) ^ (-s)) := by
  rw [sawtoothSum_eq_partial_sum_add]
  have h1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2 : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  have hnotN : N + 1 ∉ Finset.Icc 2 N := by simp
  rw [h1, Finset.sum_insert hnot1, h2, Finset.sum_insert hnotN]
  have hpow : (N + 1 : ℂ) ^ (1 - s) = (N + 1 : ℂ) * (N + 1 : ℂ) ^ (-s) := by
    have hne : (N + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hne, Complex.cpow_one]
  rw [hpow]
  simp only [Nat.cast_one, one_cpow, Nat.cast_add]
  ring

/-- Equation (2), line 2 for `zetaW`:
$\zeta_w(N; s) = \frac{1}{s - 1}(s + (N + 1)^{1 - s} - 1 + s \sum_{n=2}^N n^{-s}
- \sum_{n=2}^{N+1} n^{-s})$ for $N \ge 1$. -/
theorem zetaW_eq_alt {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    zetaW N s =
      (s - 1)⁻¹ *
        (s + (N + 1 : ℂ) ^ (1 - s) - 1 +
          s * (∑ n ∈ Finset.Icc 2 N, (n : ℂ) ^ (-s)) -
          (∑ n ∈ Finset.Icc 2 (N + 1), (n : ℂ) ^ (-s))) := by
  rw [zetaW_apply, sawtoothSum_eq_alt hN]

/-- `sawtoothSum N 0 = 0` for all $N$. -/
theorem sawtoothSum_zero (N : ℕ) : sawtoothSum N 0 = 0 := by
  rw [sawtoothSum_eq_partial_sum_add]
  simp [Finset.sum_const, Nat.card_Icc]

/-- `zetaW N 0 = 0` for all $N$. -/
theorem zetaW_zero (N : ℕ) : zetaW N 0 = 0 := by
  rw [zetaW_apply, sawtoothSum_zero, mul_zero]

/-- `sawtoothSum N (-1) = 0` for all $N$. -/
theorem sawtoothSum_neg_one (N : ℕ) : sawtoothSum N (-1) = 0 := by
  simp only [sawtoothSum_apply, sawtoothTerm_apply]
  apply Finset.sum_eq_zero
  intro n _
  have h2 : (1 : ℂ) - (-1 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
  rw [neg_neg, Complex.cpow_one, Complex.cpow_one, h2, Complex.cpow_natCast]
  ring

/-- `zetaW N (-1) = 0` for all $N$. -/
theorem zetaW_neg_one (N : ℕ) : zetaW N (-1) = 0 := by
  rw [zetaW_apply, sawtoothSum_neg_one, mul_zero]

/-- `sawtoothSum N 1 = N / (N + 1)` for all $N$. -/
theorem sawtoothSum_one (N : ℕ) : sawtoothSum N 1 = (N : ℂ) / ((N : ℂ) + 1) := by
  rw [sawtoothSum_eq_partial_sum_add]
  simp [Complex.cpow_neg_one, div_eq_mul_inv]

private lemma natCast_cpow_conj (m : ℕ) (w : ℂ) :
    (m : ℂ) ^ (starRingEnd ℂ w) = starRingEnd ℂ ((m : ℂ) ^ w) := by
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.cast_zero]
    by_cases hw : w = 0
    · subst hw; simp
    · have hw' : starRingEnd ℂ w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw
      rw [Complex.zero_cpow hw, Complex.zero_cpow hw', map_zero]
  · have harg : ((m : ℂ).arg) ≠ Real.pi := by
      rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg m)]
      exact Real.pi_ne_zero.symm
    have h := Complex.cpow_conj (m : ℂ) w harg
    simp only [map_natCast] at h
    exact h

/-- Complex conjugation symmetry of `sawtoothTerm`:
`sawtoothTerm n (conj s) = conj (sawtoothTerm n s)`. -/
theorem sawtoothTerm_conj (n : ℕ) (s : ℂ) :
    sawtoothTerm n (starRingEnd ℂ s) = starRingEnd ℂ (sawtoothTerm n s) := by
  simp only [sawtoothTerm_apply, map_add, map_sub, map_mul, map_natCast]
  have h1 : ((n : ℂ) + 1) ^ (-starRingEnd ℂ s) = starRingEnd ℂ (((n : ℂ) + 1) ^ (-s)) := by
    have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
    rw [← hcast, ← map_neg, natCast_cpow_conj]
  have h2 : (n : ℂ) ^ (1 - starRingEnd ℂ s) = starRingEnd ℂ ((n : ℂ) ^ (1 - s)) := by
    rw [show (1 : ℂ) - starRingEnd ℂ s = starRingEnd ℂ (1 - s) by simp, natCast_cpow_conj]
  have h3 : (n : ℂ) ^ (-starRingEnd ℂ s) = starRingEnd ℂ ((n : ℂ) ^ (-s)) := by
    rw [← map_neg, natCast_cpow_conj]
  rw [h1, h2, h3]

/-- Complex conjugation symmetry of `sawtoothSum`. -/
theorem sawtoothSum_conj (N : ℕ) (s : ℂ) :
    sawtoothSum N (starRingEnd ℂ s) = starRingEnd ℂ (sawtoothSum N s) := by
  simp only [sawtoothSum_apply, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ sawtoothTerm_conj n s

/-- Complex conjugation symmetry of `zetaW`. -/
theorem zetaW_conj (N : ℕ) (s : ℂ) :
    zetaW N (starRingEnd ℂ s) = starRingEnd ℂ (zetaW N s) := by
  simp only [zetaW_apply, map_mul, map_inv₀, map_sub, map_one, sawtoothSum_conj]

/-! ### Identities for the auxiliary sums `auxA`, `auxB`, `auxC` -/

/-- Summation-by-parts identity $a(N) = N \ln(N + 1) - \sum_{n=1}^N \ln n$. -/
theorem auxA_eq_mul_log_sub_sum_log (N : ℕ) :
    auxA N = (N : ℝ) * Real.log (N + 1) - ∑ n ∈ Finset.Icc 1 N, Real.log n := by
  induction N with
  | zero => simp [auxA_apply]
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    simp only [auxA_apply] at ih ⊢
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, ih]
    push_cast
    ring

/-- Strict inequality $a(N) < N$ for every $N \ge 1$. -/
theorem auxA_lt {N : ℕ} (hN : 1 ≤ N) : auxA N < (N : ℝ) := by
  rw [auxA_apply]
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hsum : (N : ℝ) = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
    simp [Finset.sum_const, Nat.card_Icc]
  rw [hsum]
  apply Finset.sum_lt_sum_of_nonempty hne
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiv : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
    rw [← Real.log_div (by positivity) hn_pos.ne']
    congr 1; field_simp
  rw [hdiv]
  have hne1 : 1 + 1 / (n : ℝ) ≠ 1 := by
    have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith
  have hlt : Real.log (1 + 1 / (n : ℝ)) < 1 / (n : ℝ) := by
    have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (n : ℝ) by positivity) hne1
    linarith
  calc (n : ℝ) * Real.log (1 + 1 / (n : ℝ))
      < (n : ℝ) * (1 / (n : ℝ)) := mul_lt_mul_of_pos_left hlt hn_pos
    _ = 1 := by field_simp

/-- Summation-by-parts identity
$c(N) = \frac{1}{2} (N \ln(N + 1)^2 - \sum_{n=1}^N \ln(n)^2)$. -/
theorem auxC_eq_half_mul_log_sq_sub_sum_log_sq (N : ℕ) :
    auxC N =
      (1 / 2 : ℝ) * ((N : ℝ) * (Real.log (N + 1)) ^ 2 -
        ∑ n ∈ Finset.Icc 1 N, (Real.log n) ^ 2) := by
  induction N with
  | zero => simp [auxC_apply]
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    simp only [auxC_apply] at ih ⊢
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot]
    have hmul : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ((Real.log (n + 1)) ^ 2 - (Real.log n) ^ 2) =
        (N : ℝ) * (Real.log (N + 1)) ^ 2 - ∑ n ∈ Finset.Icc 1 N, (Real.log n) ^ 2 := by
      linarith
    rw [hmul]
    push_cast
    ring

/-- Telescoping evaluation of $b(N)$:
$b(N) = -\frac{N}{N + 1} \ln(N + 1)$ for all $N \ge 0$. -/
theorem auxB_eq (N : ℕ) :
    auxB N = -((N : ℝ) / ((N : ℝ) + 1)) * Real.log (N + 1) := by
  induction N with
  | zero => simp [auxB_apply]
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    simp only [auxB_apply] at ih ⊢
    rw [hIcc, Finset.sum_insert hnot, ih]
    have h1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((N : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

end Papers.arxiv_1210_7357
