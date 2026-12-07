module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Erdoğan Şen,
   "Some New Identities of Genocchi Numbers and Polynomials involving Bernoulli and Euler
   polynomials", arXiv:1209.0628 (v2), https://arxiv.org/abs/1209.0628, DOI:
   https://doi.org/10.1155/2014/760613. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_1209_0628.GenocchiBasic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bernoulli, Euler, and Genocchi Bases of $\mathcal{P}_n$

This module formalizes the polynomial-space basis framework from Section 1 and Section 2 of
Serkan Araci, Mehmet Acikgoz, and Erdoğan Şen, *Some New Identities of Genocchi Numbers and
Polynomials involving Bernoulli and Euler polynomials* (`arXiv:1209.0628v2`), working on the
canonical $(n + 1)$-dimensional $\mathbb{Q}$-vector space
$\mathcal{P}_n = \mathrm{Polynomial.degreeLE}\ \mathbb{Q}\ n$:

* exact coefficient expansion of any $p \in \mathcal{P}_n$ in the Bernoulli basis
  $\{B_0(X), \dots, B_n(X)\}$ via `bernoulli_basis_expansion`;
* exact coefficient expansion of any $p \in \mathcal{P}_n$ in the Euler basis
  $\{E_0(X), \dots, E_n(X)\}$ via `euler_basis_expansion`;
* exact coefficient expansion of any $p \in \mathcal{P}_n$ in the Genocchi basis
  $\{G_1(X), \dots, G_{n+1}(X)\}$ via `genocchi_basis_expansion`, together with the explicit
  `Module.Basis` `genocchiBasis n` of `Polynomial.degreeLE ℚ n`.

## Main declarations

- `bernoulli_basis_expansion`: expansion of $p \in \mathbb{Q}[X]$ ($\deg p \le n$) in Bernoulli
  polynomials
- `euler_basis_expansion`: expansion of $p \in \mathbb{Q}[X]$ ($\deg p \le n$) in Euler polynomials
- `genocchi_basis_expansion`: expansion of $p \in \mathbb{Q}[X]$ ($\deg p \le n$) in Genocchi
  polynomials
- `genocchiCoordEquiv`, `genocchiBasis`, `genocchiBasis_apply`: coordinate linear equivalence and
  explicit `Module.Basis` $\{G_1(X), \dots, G_{n+1}(X)\}$ of `Polynomial.degreeLE ℚ n`

## Source correspondence

- `main.tex` (`arXiv:1209.0628v2`):
  - Section 1 polynomial-space basis remark (lines 148–162): `genocchiCoordEquiv`, `genocchiBasis`,
    `genocchiBasis_apply`
  - Section 2 Bernoulli-basis coefficient formulas (Eqs. (22), (24), (29), (31)):
    `bernoulli_basis_expansion`
  - Section 2 Euler-basis coefficient formula (lines 382–398): `euler_basis_expansion`
  - Section 2 Genocchi-basis coefficient formulas (Eqs. (25), (27), (35)):
    `genocchi_basis_expansion`
-/

@[expose] public section

namespace Papers.arxiv_1209_0628

open Finset Polynomial

section AppellBasisExpansions

private lemma iteratedDerivative_bernoulli {n k : ℕ} (hk : k ≤ n) :
    Polynomial.derivative^[k] (Polynomial.bernoulli n) =
      C ((n.factorial : ℚ) / ((n - k).factorial : ℚ)) * Polynomial.bernoulli (n - k) := by
  induction k with
  | zero =>
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [div_self hn]
  | succ k ih =>
    have hkle : k ≤ n := Nat.le_of_succ_le hk
    rw [Function.iterate_succ_apply', ih hkle, derivative_C_mul]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, Polynomial.derivative_bernoulli_add_one, ← mul_assoc]
    have hcast : (((n - (k + 1) : ℕ) : ℚ[X]) + 1) = C (((n - (k + 1)) + 1 : ℕ) : ℚ) := by simp
    rw [hcast, ← C_mul]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : (((n - (k + 1)) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h2 : ((n - (k + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2]

private lemma iteratedDerivative_bernoulli_eq_zero {n k : ℕ} (hk : n < k) :
    Polynomial.derivative^[k] (Polynomial.bernoulli n) = 0 := by
  have hk' : k = (k - (n + 1)) + (n + 1) := by omega
  rw [hk', Function.iterate_add_apply, Function.iterate_succ_apply',
    iteratedDerivative_bernoulli (le_refl n), Nat.sub_self, Polynomial.bernoulli_zero, mul_one,
    derivative_C]
  clear hk hk'
  induction (k - (n + 1)) with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, derivative_zero]

private lemma iteratedDerivative_euler {n k : ℕ} (hk : k ≤ n) :
    Polynomial.derivative^[k] (Polynomial.euler n) =
      C ((n.factorial : ℚ) / ((n - k).factorial : ℚ)) * Polynomial.euler (n - k) := by
  induction k with
  | zero =>
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [div_self hn]
  | succ k ih =>
    have hkle : k ≤ n := Nat.le_of_succ_le hk
    rw [Function.iterate_succ_apply', ih hkle, derivative_C_mul]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, Polynomial.derivative_euler_add_one, ← mul_assoc]
    have hcast : (((n - (k + 1) : ℕ) : ℚ[X]) + 1) = C (((n - (k + 1)) + 1 : ℕ) : ℚ) := by simp
    rw [hcast, ← C_mul]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : (((n - (k + 1)) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h2 : ((n - (k + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2]

private lemma iteratedDerivative_euler_eq_zero {n k : ℕ} (hk : n < k) :
    Polynomial.derivative^[k] (Polynomial.euler n) = 0 := by
  have hk' : k = (k - (n + 1)) + (n + 1) := by omega
  rw [hk', Function.iterate_add_apply, Function.iterate_succ_apply',
    iteratedDerivative_euler (le_refl n), Nat.sub_self, Polynomial.euler_zero, mul_one,
    derivative_C]
  clear hk hk'
  induction (k - (n + 1)) with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, derivative_zero]

private lemma uniformUmbralEval_bernoulli (m : ℕ) :
    Polynomial.uniformUmbralEval (Polynomial.bernoulli m) = if m = 0 then 1 else 0 := by
  apply Rat.cast_injective (α := ℝ)
  rw [← integral_aeval_eq_uniformUmbralEval]
  let P : ℝ[X] := (Polynomial.bernoulli (m + 1)).map (algebraMap ℚ ℝ)
  let Q : ℝ[X] := (Polynomial.bernoulli m).map (algebraMap ℚ ℝ)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ P.eval t / ((m + 1 : ℕ) : ℝ)) (Q.eval x) x := by
    intro x _
    have hP := P.hasDerivAt x
    have hPd : P.derivative = C ((m + 1 : ℕ) : ℝ) * Q := by
      dsimp only [P, Q]
      rw [Polynomial.derivative_map, Polynomial.derivative_bernoulli_add_one, Polynomial.map_mul,
        Polynomial.map_add, Polynomial.map_natCast, Polynomial.map_one]
      simp
    rw [hPd, eval_mul, eval_C] at hP
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    exact (hP.div_const ((m + 1 : ℕ) : ℝ)).congr_deriv (mul_div_cancel_left₀ _ hm1)
  have hcongr : (∫ u in (0 : ℝ)..1, aeval u (Polynomial.bernoulli m)) =
      ∫ u in (0 : ℝ)..1, Q.eval u :=
    intervalIntegral.integral_congr fun u _ ↦
      (Polynomial.eval_map_algebraMap (Polynomial.bernoulli m) u).symm
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Q.continuous.intervalIntegrable 0 1)]
  have hP1 : P.eval 1 = (((Polynomial.bernoulli (m + 1)).eval (1 : ℚ) : ℚ) : ℝ) := by
    dsimp only [P]
    rw [Polynomial.eval_map_algebraMap, ← map_one (algebraMap ℚ ℝ),
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, eq_ratCast]
  have hP0 : P.eval 0 = (((Polynomial.bernoulli (m + 1)).eval (0 : ℚ) : ℚ) : ℝ) := by
    dsimp only [P]
    rw [Polynomial.eval_map_algebraMap, ← map_zero (algebraMap ℚ ℝ),
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, eq_ratCast]
  rw [hP1, hP0, ← sub_div, ← Rat.cast_sub, bernoulli_eval_one_sub_zero (m + 1)]
  cases m with
  | zero => norm_num
  | succ k => simp

private lemma iterate_derivative_add (k : ℕ) (p q : ℚ[X]) :
    Polynomial.derivative^[k] (p + q) =
      Polynomial.derivative^[k] p + Polynomial.derivative^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, derivative_add]

private lemma iterate_derivative_C_mul (k : ℕ) (c : ℚ) (p : ℚ[X]) :
    Polynomial.derivative^[k] (C c * p) = C c * Polynomial.derivative^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_C_mul]

private lemma iterate_derivative_sum {ι : Type*} (s : Finset ι) (k : ℕ) (g : ι → ℚ[X]) :
    Polynomial.derivative^[k] (∑ i ∈ s, g i) = ∑ i ∈ s, Polynomial.derivative^[k] (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, iterate_derivative_add, ih, Finset.sum_insert ha]

private lemma mem_span_of_monic_family (f : ℕ → ℚ[X]) (hdeg : ∀ m, (f m).natDegree = m)
    (hmon : ∀ m, (f m).Monic) :
    ∀ n (p : ℚ[X]), p.natDegree ≤ n →
      ∃ c : ℕ → ℚ, p = ∑ m ∈ Finset.range (n + 1), C (c m) * f m := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have h0 : f 0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hmon 0) (hdeg 0)
    refine ⟨fun _ ↦ p.coeff 0, ?_⟩
    rw [Finset.sum_range_one, h0, mul_one]
    exact Polynomial.eq_C_of_natDegree_le_zero hp
  | succ n ih =>
    intro p hp
    by_cases hle : p.natDegree ≤ n
    · obtain ⟨c, hc⟩ := ih p hle
      refine ⟨fun m ↦ if m ≤ n then c m else 0, ?_⟩
      rw [Finset.sum_range_succ]
      dsimp only
      rw [ite_eq_right (by omega : ¬ n + 1 ≤ n), map_zero, zero_mul, add_zero, hc]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    · have hdeq : p.natDegree = n + 1 := by omega
      let q : ℚ[X] := p - C p.leadingCoeff * f (n + 1)
      have hqle : q.natDegree ≤ n := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        have h1 : q.coeff m = p.coeff m - p.leadingCoeff * (f (n + 1)).coeff m := by
          simp [q]
        rw [h1]
        rcases eq_or_ne m (n + 1) with rfl | hne
        · have hlc : (f (n + 1)).coeff (n + 1) = 1 := by
            have h1' := (hmon (n + 1)).leadingCoeff
            rwa [Polynomial.leadingCoeff, hdeg (n + 1)] at h1'
          rw [hlc, mul_one, ← hdeq, Polynomial.leadingCoeff, sub_self]
        · have hgt : n + 1 < m := by omega
          have hgt_f : (f (n + 1)).natDegree < m := by rw [hdeg (n + 1)]; exact hgt
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeq ▸ hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt hgt_f, mul_zero, sub_zero]
      obtain ⟨c, hc⟩ := ih q hqle
      refine ⟨fun m ↦ if m ≤ n then c m else p.leadingCoeff, ?_⟩
      rw [Finset.sum_range_succ]
      dsimp only
      rw [ite_eq_right (by omega : ¬ n + 1 ≤ n)]
      have hsum : (∑ m ∈ Finset.range (n + 1),
            C (if m ≤ n then c m else p.leadingCoeff) * f m) = q := by
        rw [hc]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
      rw [hsum]
      simp [q]

/-- Bernoulli polynomial basis expansion: every polynomial $p \in \mathbb{Q}[X]$ of degree at most
$n$ admits the expansion
$p(X) = \mathcal{L}_U(p) + \sum_{k=1}^n \frac{p^{(k-1)}(1) - p^{(k-1)}(0)}{k!} B_k(X)$. -/
theorem bernoulli_basis_expansion {n : ℕ} {p : ℚ[X]} (hp : p.natDegree ≤ n) :
    p = C (Polynomial.uniformUmbralEval p) +
      ∑ k ∈ Finset.Icc 1 n,
        C (((Polynomial.derivative^[k - 1] p).eval 1 -
            (Polynomial.derivative^[k - 1] p).eval 0) / (k.factorial : ℚ)) *
          Polynomial.bernoulli k := by
  have hdeg : ∀ m, (Polynomial.bernoulli m).natDegree = m := fun m ↦ by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
      rw [Polynomial.coeff_bernoulli, ite_eq_right (by omega)]
    · rw [Polynomial.coeff_bernoulli, ite_eq_left (le_refl m),
        Nat.sub_self, Nat.choose_self, _root_.bernoulli_zero]
      norm_num
  have hmon : ∀ m, (Polynomial.bernoulli m).Monic := fun m ↦ by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg m, Polynomial.coeff_bernoulli,
      ite_eq_left (le_refl m), Nat.sub_self, Nat.choose_self, _root_.bernoulli_zero]
    norm_num
  obtain ⟨c, rfl⟩ := mem_span_of_monic_family Polynomial.bernoulli hdeg hmon n p hp
  have hbase : ∀ m ≤ n,
      Polynomial.bernoulli m =
        C (Polynomial.uniformUmbralEval (Polynomial.bernoulli m)) +
          ∑ k ∈ Finset.Icc 1 n,
            C (((Polynomial.derivative^[k - 1] (Polynomial.bernoulli m)).eval 1 -
                (Polynomial.derivative^[k - 1] (Polynomial.bernoulli m)).eval 0) /
                (k.factorial : ℚ)) * Polynomial.bernoulli k := by
    intro m hm
    rw [uniformUmbralEval_bernoulli]
    cases m with
    | zero =>
      simp only [↓reduceIte, map_one, Polynomial.bernoulli_zero]
      have hz : (∑ k ∈ Finset.Icc 1 n,
            C (((Polynomial.derivative^[k - 1] (1 : ℚ[X])).eval 1 -
                (Polynomial.derivative^[k - 1] (1 : ℚ[X])).eval 0) /
                (k.factorial : ℚ)) * Polynomial.bernoulli k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases eq_or_ne k 1 with rfl | hk1
        · simp
        · have hgt : 0 < k - 1 := by
            have := (Finset.mem_Icc.mp hk).1
            omega
          have h0 : Polynomial.derivative^[k - 1] (1 : ℚ[X]) = 0 := by
            simpa [Polynomial.bernoulli_zero] using
              iteratedDerivative_bernoulli_eq_zero (n := 0) (k := k - 1) hgt
          simp [h0]
      rw [hz, add_zero]
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, map_zero, zero_add]
      rw [Finset.sum_eq_single (r + 1)]
      · rw [Nat.add_sub_cancel, iteratedDerivative_bernoulli (by omega),
          Nat.add_sub_cancel_left]
        simp only [eval_mul, eval_C, ← mul_sub, bernoulli_eval_one_sub_zero, ↓reduceIte,
          mul_one, Nat.factorial_one, Nat.cast_one, div_one]
        have hf : ((r + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [div_self hf, map_one, one_mul]
      · intro k hk hne
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        by_cases hle : k - 1 ≤ r + 1
        · rw [iteratedDerivative_bernoulli hle]
          have hne1 : r + 1 - (k - 1) ≠ 1 := by omega
          rw [eval_mul, eval_C, eval_mul, eval_C, ← mul_sub, bernoulli_eval_one_sub_zero,
            ite_eq_right hne1, mul_zero, zero_div, map_zero, zero_mul]
        · rw [iteratedDerivative_bernoulli_eq_zero (by omega)]
          simp
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos r, hm⟩) hnot
  let L : ℚ[X] → ℚ[X] := fun q ↦
    C (Polynomial.uniformUmbralEval q) +
      ∑ k ∈ Finset.Icc 1 n,
        C (((Polynomial.derivative^[k - 1] q).eval 1 -
            (Polynomial.derivative^[k - 1] q).eval 0) / (k.factorial : ℚ)) *
          Polynomial.bernoulli k
  have hL_add : ∀ q₁ q₂, L (q₁ + q₂) = L q₁ + L q₂ := fun q₁ q₂ ↦ by
    dsimp only [L]
    rw [map_add, map_add]
    have hsum :
        (∑ k ∈ Finset.Icc 1 n,
          C (((Polynomial.derivative^[k - 1] (q₁ + q₂)).eval 1 -
              (Polynomial.derivative^[k - 1] (q₁ + q₂)).eval 0) / (k.factorial : ℚ)) *
            Polynomial.bernoulli k) =
        ∑ k ∈ Finset.Icc 1 n,
          (C (((Polynomial.derivative^[k - 1] q₁).eval 1 -
              (Polynomial.derivative^[k - 1] q₁).eval 0) / (k.factorial : ℚ)) *
            Polynomial.bernoulli k +
          C (((Polynomial.derivative^[k - 1] q₂).eval 1 -
              (Polynomial.derivative^[k - 1] q₂).eval 0) / (k.factorial : ℚ)) *
            Polynomial.bernoulli k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iterate_derivative_add, eval_add, eval_add, ← add_mul, ← map_add]
      congr 2; ring
    rw [hsum, Finset.sum_add_distrib]; ring
  have hL_smul : ∀ (a : ℚ) (q : ℚ[X]), L (C a * q) = C a * L q := fun a q ↦ by
    dsimp only [L]
    rw [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul, map_mul, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_C_mul, iterate_derivative_C_mul, eval_mul, eval_C, eval_mul, eval_C,
      ← mul_sub, mul_div_assoc, map_mul, mul_assoc]
  have hL_sum : ∀ (s : Finset ℕ) (g : ℕ → ℚ[X]), L (∑ m ∈ s, g m) = ∑ m ∈ s, L (g m) := by
    classical
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      dsimp only [L]
      simp
    | insert a s ha ih => rw [Finset.sum_insert ha, hL_add, ih, Finset.sum_insert ha]
  change (∑ m ∈ Finset.range (n + 1), C (c m) * Polynomial.bernoulli m) =
    L (∑ m ∈ Finset.range (n + 1), C (c m) * Polynomial.bernoulli m)
  rw [hL_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hL_smul]
  dsimp only [L]
  rw [← hbase m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

/-- Euler polynomial basis expansion: every polynomial $p \in \mathbb{Q}[X]$ of degree at most $n$
admits the expansion
$p(X) = \sum_{k=0}^n \frac{p^{(k)}(1) + p^{(k)}(0)}{2 k!} E_k(X)$. -/
theorem euler_basis_expansion {n : ℕ} {p : ℚ[X]} (hp : p.natDegree ≤ n) :
    p = ∑ k ∈ Finset.range (n + 1),
      C (((Polynomial.derivative^[k] p).eval 1 +
          (Polynomial.derivative^[k] p).eval 0) / (2 * (k.factorial : ℚ))) *
        Polynomial.euler k := by
  obtain ⟨c, rfl⟩ := mem_span_of_monic_family Polynomial.euler natDegree_euler monic_euler n p hp
  have hbase : ∀ m ≤ n,
      Polynomial.euler m =
        ∑ k ∈ Finset.range (n + 1),
          C (((Polynomial.derivative^[k] (Polynomial.euler m)).eval 1 +
              (Polynomial.derivative^[k] (Polynomial.euler m)).eval 0) /
              (2 * (k.factorial : ℚ))) * Polynomial.euler k := by
    intro m hm
    rw [Finset.sum_eq_single m]
    · rw [iteratedDerivative_euler (le_refl m), Nat.sub_self]
      simp only [eval_mul, eval_C, ← mul_add, euler_eval_one_add_zero, ↓reduceIte,
        Nat.factorial_zero, Nat.cast_one, div_one]
      have hf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hdiv : (m.factorial : ℚ) * 2 / (2 * (m.factorial : ℚ)) = 1 := by
        rw [mul_comm (m.factorial : ℚ) 2, div_self (mul_ne_zero two_ne_zero hf)]
      rw [hdiv, map_one, one_mul]
    · intro k _ hne
      by_cases hle : k ≤ m
      · rw [iteratedDerivative_euler hle]
        have hne0 : m - k ≠ 0 := by omega
        rw [eval_mul, eval_C, eval_mul, eval_C, ← mul_add, euler_eval_one_add_zero,
          ite_eq_right hne0, mul_zero, zero_div, map_zero, zero_mul]
      · rw [iteratedDerivative_euler_eq_zero (by omega)]
        simp
    · intro hnot
      exact absurd (Finset.mem_range_succ_iff.mpr hm) hnot
  let L : ℚ[X] → ℚ[X] := fun q ↦
    ∑ k ∈ Finset.range (n + 1),
      C (((Polynomial.derivative^[k] q).eval 1 +
          (Polynomial.derivative^[k] q).eval 0) / (2 * (k.factorial : ℚ))) *
        Polynomial.euler k
  have hL_add : ∀ q₁ q₂, L (q₁ + q₂) = L q₁ + L q₂ := fun q₁ q₂ ↦ by
    dsimp only [L]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iterate_derivative_add, eval_add, eval_add, ← add_mul, ← map_add]
    congr 2; ring
  have hL_smul : ∀ (a : ℚ) (q : ℚ[X]), L (C a * q) = C a * L q := fun a q ↦ by
    dsimp only [L]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_mul, eval_C, ← mul_add, mul_div_assoc,
      map_mul, mul_assoc]
  have hL_sum : ∀ (s : Finset ℕ) (g : ℕ → ℚ[X]), L (∑ m ∈ s, g m) = ∑ m ∈ s, L (g m) := by
    classical
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      dsimp only [L]
      simp
    | insert a s ha ih => rw [Finset.sum_insert ha, hL_add, ih, Finset.sum_insert ha]
  change (∑ m ∈ Finset.range (n + 1), C (c m) * Polynomial.euler m) =
    L (∑ m ∈ Finset.range (n + 1), C (c m) * Polynomial.euler m)
  rw [hL_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hL_smul]
  dsimp only [L]
  rw [← hbase m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

/-- Genocchi polynomial basis expansion: every polynomial $p \in \mathbb{Q}[X]$ of degree at most
$n$ admits the expansion
$p(X) = \sum_{k=1}^{n+1} \frac{p^{(k-1)}(1) + p^{(k-1)}(0)}{2 k!} G_k(X)$. -/
theorem genocchi_basis_expansion {n : ℕ} {p : ℚ[X]} (hp : p.natDegree ≤ n) :
    p = ∑ k ∈ Finset.Icc 1 (n + 1),
      C (((Polynomial.derivative^[k - 1] p).eval 1 +
          (Polynomial.derivative^[k - 1] p).eval 0) / (2 * (k.factorial : ℚ))) *
        Polynomial.genocchi k := by
  conv_lhs => rw [euler_basis_expansion hp]
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h; omega
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [Nat.add_sub_cancel, genocchi_add_one_eq_mul_euler, ← mul_assoc, ← C_mul]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hj1, hjf]

/-- Linear equivalence identifying $\mathcal{P}_n = \{p \in \mathbb{Q}[X] : \deg p \le n\}$ with
$\mathbb{Q}^{n+1}$ via Genocchi basis coordinates. -/
noncomputable def genocchiCoordEquiv (n : ℕ) :
    Polynomial.degreeLE ℚ n ≃ₗ[ℚ] (Fin (n + 1) → ℚ) where
  toFun p j :=
    ((Polynomial.derivative^[(j : ℕ)] (p : ℚ[X])).eval 1 +
      (Polynomial.derivative^[(j : ℕ)] (p : ℚ[X])).eval 0) /
      (2 * (((j : ℕ) + 1).factorial : ℚ))
  invFun c :=
    ⟨∑ j : Fin (n + 1), C (c j) * Polynomial.genocchi ((j : ℕ) + 1),
      Submodule.sum_mem _ fun j _ ↦ by
        rw [Polynomial.mem_degreeLE]
        refine (Polynomial.degree_mul_le _ _).trans ?_
        have hC : (C (c j)).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
        have hG : (Polynomial.genocchi ((j : ℕ) + 1)).degree = ((j : ℕ) : WithBot ℕ) :=
          degree_genocchi_add_one j
        rw [hG]
        have h1 : (C (c j)).degree + ((j : ℕ) : WithBot ℕ) ≤
            (0 : WithBot ℕ) + ((j : ℕ) : WithBot ℕ) := add_le_add hC le_rfl
        have h2 : (0 : WithBot ℕ) + ((j : ℕ) : WithBot ℕ) = ((j : ℕ) : WithBot ℕ) :=
          zero_add _
        have hj : ((j : ℕ) : WithBot ℕ) ≤ (n : WithBot ℕ) :=
          WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp j.isLt)
        exact h1.trans (h2.le.trans hj)⟩
  map_add' p q := by
    ext j
    simp only [Submodule.coe_add, iterate_derivative_add, eval_add, Pi.add_apply]
    ring
  map_smul' a p := by
    ext j
    simp only [SetLike.val_smul, smul_eq_C_mul, iterate_derivative_C_mul, eval_mul, eval_C,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring
  left_inv p := by
    ext1
    dsimp only
    have hp : (p : ℚ[X]).natDegree ≤ n :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp p.2)
    conv_rhs => rw [genocchi_basis_expansion hp]
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ) + 1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h; ext; omega
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro j _; rw [Nat.add_sub_cancel]
  right_inv c := by
    ext i
    dsimp only
    rw [iterate_derivative_sum, eval_finsetSum, eval_finsetSum, ← Finset.sum_add_distrib,
      Finset.sum_div]
    rw [Finset.sum_eq_single i]
    · rw [iterate_derivative_C_mul, iteratedDerivative_genocchi (by omega : (i : ℕ) ≤ (i : ℕ) + 1),
        Nat.add_sub_cancel_left]
      simp only [eval_mul, eval_C, ← mul_add, Polynomial.genocchi_one, eval_one,
        Nat.factorial_one, Nat.cast_one, div_one]
      have hf : (((i : ℕ) + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hf]
      ring
    · intro j _ hne
      rw [iterate_derivative_C_mul]
      by_cases hle : (i : ℕ) ≤ (j : ℕ) + 1
      · rw [iteratedDerivative_genocchi hle]
        have hne1 : (j : ℕ) + 1 - (i : ℕ) ≠ 1 := by
          intro heq
          apply hne
          ext
          omega
        simp only [eval_mul, eval_C, ← mul_add]
        have hG := Polynomial.eval_genocchi_one_add_genocchiNumber ((j : ℕ) + 1 - (i : ℕ))
        rw [ite_eq_right hne1, ← Polynomial.eval_genocchi_zero] at hG
        rw [hG, mul_zero, mul_zero, zero_div]
      · rw [iteratedDerivative_genocchi_eq_zero (by omega)]
        simp
    · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- The explicit Genocchi polynomial basis $\{G_1(X), G_2(X), \dots, G_{n+1}(X)\}$ of the
$(n + 1)$-dimensional $\mathbb{Q}$-vector space $\mathcal{P}_n = \mathrm{degreeLE}\ \mathbb{Q}\ n$.
-/
noncomputable def genocchiBasis (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℚ (Polynomial.degreeLE ℚ n) :=
  Module.Basis.ofEquivFun (genocchiCoordEquiv n)

/-- The $j$-th basis vector of `genocchiBasis n` is the Genocchi polynomial $G_{j+1}(X)$. -/
@[simp]
theorem genocchiBasis_apply (n : ℕ) (j : Fin (n + 1)) :
    ((genocchiBasis n j : Polynomial.degreeLE ℚ n) : ℚ[X]) =
      Polynomial.genocchi ((j : ℕ) + 1) := by
  have h := congr_fun (Module.Basis.coe_ofEquivFun (genocchiCoordEquiv n)) j
  rw [genocchiBasis, h]
  change (∑ i : Fin (n + 1), C ((Pi.single j (1 : ℚ) : Fin (n + 1) → ℚ) i) *
      Polynomial.genocchi ((i : ℕ) + 1)) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne; simp [Pi.single_eq_of_ne hne]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

end AppellBasisExpansions

end Papers.arxiv_1209_0628
