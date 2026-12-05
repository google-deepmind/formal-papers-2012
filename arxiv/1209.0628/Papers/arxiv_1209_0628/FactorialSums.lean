module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Erdoğan Şen,
   "Some New Identities of Genocchi Numbers and Polynomials involving Bernoulli and Euler
   polynomials", arXiv:1209.0628 (v1), https://arxiv.org/abs/1209.0628, DOI:
   https://doi.org/10.1155/2014/760613. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1209_0628.MomentsAndSums

/-!
# Factorial-Weighted Genocchi Sums (Theorems 2.5–2.6 and Corollaries 2.7–2.8)

This module formalizes the second polynomial family
$p_n(X) = \sum_{l=0}^n \frac{1}{l!(n - l)!} G_l(X) X^{n-l} = \frac{1}{n!} G_n(2 X)$, its exact
$k$-th derivative formula (Equation (26)), its Genocchi-basis expansion (Theorem 2.5), its
Bernoulli-basis expansion (Theorem 2.6, Equation (28)), and the two corollaries expressing the
coefficients via Euler numbers $E_m(0)$ and via $\frac{1}{n!} G_n(2 X)$ (Corollaries 2.7 and 2.8)
from Serkan Araci, Mehmet Acikgoz, and Erdoğan Şen, *Some New Identities of Genocchi Numbers and
Polynomials involving Bernoulli and Euler polynomials* (`arXiv:1209.0628v1`).

## Main declarations

- `genocchiFactorialPoly`, `genocchiFactorialPoly_eq_double_arg`: the factorial-weighted polynomial
  $\sum_{l=0}^n \frac{1}{l!(n-l)!} G_l(X) X^{n-l}$ and its identification with $\frac{1}{n!}G_n(2X)$
- `iteratedDerivative_genocchiFactorialPoly`: exact $k$-th derivative formula (Equation (26))
- `theorem_2_5_genocchi_expansion`: repaired Genocchi-basis expansion of `genocchiFactorialPoly n`
- `theorem_2_6_bernoulli_expansion`: repaired Bernoulli-basis expansion of `genocchiFactorialPoly n`
- `corollary_2_7_euler_coeff`: repaired Euler-number coefficient corollary
- `corollary_2_8_genocchi_double_arg`: repaired double-argument identity for $\frac{1}{n!} G_n(2X)$

## Source correspondence

- `main.tex` (`arXiv:1209.0628v1`):
  - Eqs. (25), (26): `genocchiFactorialPoly`, `iteratedDerivative_genocchiFactorialPoly`
  - Theorem 2.5 (lines 423–461, Eq. (27)): `theorem_2_5_genocchi_expansion` (repaired)
  - Theorem 2.6 (Eq. (28), Eqs. (29)–(31)): `theorem_2_6_bernoulli_expansion` (repaired)
  - Corollary 2.7 (lines 516–532): `corollary_2_7_euler_coeff` (repaired)
  - Corollary 2.8 (lines 549–554): `corollary_2_8_genocchi_double_arg` (repaired)

For Theorems 2.5 and 2.6 and Corollaries 2.7 and 2.8, this module proves the sharp repaired
identities; compiling counterexamples appear in `ErrataCounterexamples.lean` and
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_1209_0628

open Finset Polynomial

section FactorialWeightedFamily

/-- The second polynomial family
$q_n(X) = \sum_{l=0}^n \frac{1}{l!(n - l)!} G_l(X) X^{n-l} \in \mathbb{Q}[X]$. -/
noncomputable def genocchiFactorialPoly (n : ℕ) : ℚ[X] :=
  ∑ l ∈ Finset.range (n + 1),
    C (1 / ((l.factorial : ℚ) * ((n - l).factorial : ℚ))) *
      (Polynomial.genocchi l * X ^ (n - l))

/-- Definitional formula for `genocchiFactorialPoly`. -/
theorem genocchiFactorialPoly_def (n : ℕ) :
    genocchiFactorialPoly n =
      ∑ l ∈ Finset.range (n + 1),
        C (1 / ((l.factorial : ℚ) * ((n - l).factorial : ℚ))) *
          (Polynomial.genocchi l * X ^ (n - l)) := rfl

/-- Identification with the scaled double-argument Genocchi polynomial:
$q_n(X) = \frac{1}{n!} G_n(2 X)$. -/
theorem genocchiFactorialPoly_eq_double_arg (n : ℕ) :
    genocchiFactorialPoly n =
      C ((n.factorial : ℚ)⁻¹) * (Polynomial.genocchi n).comp (2 * X) :=
  (genocchi_comp_two_mul_X n).symm

/-- Degree bound for `genocchiFactorialPoly n`: $\deg q_n \le n$. -/
theorem natDegree_genocchiFactorialPoly_le (n : ℕ) : (genocchiFactorialPoly n).natDegree ≤ n := by
  rw [genocchiFactorialPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl ↦ ?_
  have hln : l ≤ n := Finset.mem_range_succ_iff.mp hl
  cases l with
  | zero => simp
  | succ m =>
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [natDegree_C, zero_add]
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [natDegree_genocchi_add_one, natDegree_X_pow]
    omega

private lemma derivative_genocchi_comp_two_mul_X (m : ℕ) :
    ((Polynomial.genocchi (m + 1)).comp (2 * X)).derivative =
      C (2 * ((m + 1 : ℕ) : ℚ)) * (Polynomial.genocchi m).comp (2 * X) := by
  rw [derivative_comp, derivative_genocchi_add_one, mul_comp, C_comp]
  have hd : ((2 : ℚ[X]) * X).derivative = C (2 : ℚ) := by
    rw [show (2 : ℚ[X]) = C (2 : ℚ) from (map_ofNat C 2).symm, derivative_C_mul, derivative_X,
      mul_one]
  rw [hd, map_mul]
  ring

private lemma iteratedDerivative_genocchi_comp_two_mul_X {n k : ℕ} (hk : k ≤ n) :
    Polynomial.derivative^[k] (C ((n.factorial : ℚ)⁻¹) * (Polynomial.genocchi n).comp (2 * X)) =
      C ((2 : ℚ) ^ k * (((n - k).factorial : ℚ)⁻¹)) *
        (Polynomial.genocchi (n - k)).comp (2 * X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkle : k ≤ n := Nat.le_of_succ_le hk
    rw [Function.iterate_succ_apply', ih hkle, derivative_C_mul]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, derivative_genocchi_comp_two_mul_X, ← mul_assoc, ← C_mul]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have h1 : (((n - (k + 1)) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h2 : ((n - (k + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2]

/-- Exact $k$-th formal derivative of $q_n(X) = \sum_{l=0}^n \frac{1}{l!(n-l)!} G_l(X) X^{n-l}$
for $k \le n$ (Equation (26)):
$q_n^{(k)}(X) = 2^k \sum_{l=k}^n \frac{1}{(l - k)!(n - l)!} G_{l-k}(X) X^{n-l}$. -/
theorem iteratedDerivative_genocchiFactorialPoly {n k : ℕ} (hk : k ≤ n) :
    Polynomial.derivative^[k] (genocchiFactorialPoly n) =
      C ((2 : ℚ) ^ k) *
        ∑ l ∈ Finset.Icc k n,
          C (1 / (((l - k).factorial : ℚ) * ((n - l).factorial : ℚ))) *
            (Polynomial.genocchi (l - k) * X ^ (n - l)) := by
  rw [genocchiFactorialPoly_eq_double_arg, iteratedDerivative_genocchi_comp_two_mul_X hk,
    map_mul, mul_assoc, genocchi_comp_two_mul_X (n - k)]
  congr 1
  refine Finset.sum_bij (fun r _ ↦ r + k) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_range] at hr
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro r₁ _ r₂ _ h; omega
  · intro l hl
    rcases Finset.mem_Icc.mp hl with ⟨h1, h2⟩
    exact ⟨l - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r _
    have h1 : r + k - k = r := by omega
    have h2 : n - k - r = n - (r + k) := by omega
    rw [h1, h2]

private lemma sum_factorial_eval_genocchi_one {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ j ∈ Finset.Icc (m - 1) n,
        (1 / (((j + 1 - m).factorial : ℚ) * ((n - j).factorial : ℚ))) *
          (Polynomial.genocchi (j + 1 - m)).eval 1) =
      2 / ((n - m).factorial : ℚ) -
        ∑ j ∈ Finset.Icc (m - 1) n,
          genocchiNumber (j + 1 - m) /
            (((j + 1 - m).factorial : ℚ) * ((n - j).factorial : ℚ)) := by
  have hterm : ∀ j,
      (1 / (((j + 1 - m).factorial : ℚ) * ((n - j).factorial : ℚ))) *
          (Polynomial.genocchi (j + 1 - m)).eval 1 =
        (if j = m then (2 : ℚ) / ((n - m).factorial : ℚ) else 0) -
          genocchiNumber (j + 1 - m) /
            (((j + 1 - m).factorial : ℚ) * ((n - j).factorial : ℚ)) := fun j ↦ by
    have hG := Polynomial.eval_genocchi_one_add_genocchiNumber (j + 1 - m)
    have hval : (Polynomial.genocchi (j + 1 - m)).eval 1 =
        (if j + 1 - m = 1 then (2 : ℚ) else 0) - genocchiNumber (j + 1 - m) := by linarith
    rw [hval, mul_sub]
    congr 1
    · by_cases hjm : j = m
      · subst hjm
        have h1 : j + 1 - j = 1 := by omega
        rw [ite_eq_left rfl, ite_eq_left h1, h1, Nat.factorial_one, Nat.cast_one, one_mul]
        ring
      · have h1 : j + 1 - m ≠ 1 := by omega
        rw [ite_eq_right hjm, ite_eq_right h1, mul_zero]
    · ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, hmn⟩)]

/-- Repaired Theorem 2.5 (Genocchi-basis expansion of the factorial-weighted sum): for every
$n \in \mathbb{N}$,
$$\sum_{l=0}^n \frac{1}{l!(n - l)!} G_l(X) X^{n-l} =
\sum_{l=1}^n C\!\left(\frac{2^{l-1}}{l!(n - l)!} -
  \frac{2^{l-1}}{2 \cdot l!} \sum_{j=l-1}^{n-1}
    \frac{G_{j+1-l}}{(j + 1 - l)!(n - j)!}\right) G_l(X).$$ -/
theorem theorem_2_5_genocchi_expansion (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1),
        C (1 / ((l.factorial : ℚ) * ((n - l).factorial : ℚ))) *
          (Polynomial.genocchi l * X ^ (n - l)) =
      ∑ l ∈ Finset.Icc 1 n,
        C ((2 : ℚ) ^ (l - 1) / ((l.factorial : ℚ) * ((n - l).factorial : ℚ)) -
            ((2 : ℚ) ^ (l - 1) / (2 * (l.factorial : ℚ))) *
              ∑ j ∈ Finset.Ico (l - 1) n,
                genocchiNumber (j + 1 - l) /
                  (((j + 1 - l).factorial : ℚ) * ((n - j).factorial : ℚ))) *
          Polynomial.genocchi l := by
  change genocchiFactorialPoly n = _
  conv_lhs => rw [genocchi_basis_expansion (natDegree_genocchiFactorialPoly_le n)]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have htop : C (((Polynomial.derivative^[n + 1 - 1] (genocchiFactorialPoly n)).eval 1 +
        (Polynomial.derivative^[n + 1 - 1] (genocchiFactorialPoly n)).eval 0) /
        (2 * ((n + 1).factorial : ℚ))) * Polynomial.genocchi (n + 1) = 0 := by
    rw [Nat.add_sub_cancel, iteratedDerivative_genocchiFactorialPoly (le_refl n)]
    simp [Finset.Icc_self]
  rw [htop, zero_add]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rcases Finset.mem_Icc.mp hl with ⟨hl1, hln⟩
  congr 1
  congr 1
  rw [iteratedDerivative_genocchiFactorialPoly (by omega : l - 1 ≤ n)]
  simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X, one_pow, mul_one]
  have h1 : (∑ j ∈ Finset.Icc (l - 1) n,
        1 / (((j - (l - 1)).factorial : ℚ) * ((n - j).factorial : ℚ)) *
          (Polynomial.genocchi (j - (l - 1))).eval 1) =
      2 / ((n - l).factorial : ℚ) -
        (∑ j ∈ Finset.Ico (l - 1) n,
          genocchiNumber (j + 1 - l) /
            (((j + 1 - l).factorial : ℚ) * ((n - j).factorial : ℚ))) -
        genocchiNumber (n + 1 - l) / ((n + 1 - l).factorial : ℚ) := by
    have hcongr : (∑ j ∈ Finset.Icc (l - 1) n,
          1 / (((j - (l - 1)).factorial : ℚ) * ((n - j).factorial : ℚ)) *
            (Polynomial.genocchi (j - (l - 1))).eval 1) =
        ∑ j ∈ Finset.Icc (l - 1) n,
          1 / (((j + 1 - l).factorial : ℚ) * ((n - j).factorial : ℚ)) *
            (Polynomial.genocchi (j + 1 - l)).eval 1 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : l - 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have heq : j - (l - 1) = j + 1 - l := by omega
      rw [heq]
    rw [hcongr, sum_factorial_eval_genocchi_one hl1 hln]
    have hsplit : Finset.Icc (l - 1) n = insert n (Finset.Ico (l - 1) n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
    ring
  have h0 : (∑ j ∈ Finset.Icc (l - 1) n,
        1 / (((j - (l - 1)).factorial : ℚ) * ((n - j).factorial : ℚ)) *
          ((Polynomial.genocchi (j - (l - 1))).eval 0 * (0 : ℚ) ^ (n - j))) =
      genocchiNumber (n + 1 - l) / ((n + 1 - l).factorial : ℚ) := by
    rw [Finset.sum_eq_single n]
    · have heq : n - (l - 1) = n + 1 - l := by omega
      rw [heq, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, mul_one,
        Polynomial.eval_genocchi_zero]
      ring
    · intro j hj hne
      rcases Finset.mem_Icc.mp hj with ⟨_, hjn⟩
      rw [zero_pow (by omega : n - j ≠ 0), mul_zero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩) hnot
  rw [h1, h0]
  ring

/-- Repaired Theorem 2.6 (Equation (28), Bernoulli-basis expansion of the factorial-weighted sum)
for all $n \ge 1$:
$$\sum_{l=0}^n \frac{1}{l!(n - l)!} G_l(X) X^{n-l} =
C\!\left(-2\frac{G_{n+1}}{(n + 1)!} +
  \sum_{l=1}^{n-1}\left(\sum_{j=1}^{n-l}
    \frac{(-1)^j \binom{n-l+1}{j}}{l!(n-l+1)!\binom{l+j}{l}} G_{l+j} +
    \frac{2(-1)^{n-l+1} G_{n+1}}{l!(n - l)!(n + 1)\binom{n}{l}}\right)\right) +
\sum_{k=1}^n C\!\left(\frac{2^{k-1}}{k!}
  \left(\frac{2}{(n - k)!} -
    \sum_{l=k-1}^n \frac{G_{l+1-k}}{(l + 1 - k)!(n - l)!} -
    \frac{G_{n+1-k}}{(n + 1 - k)!}\right)\right) B_k(X).$$ -/
theorem theorem_2_6_bernoulli_expansion {n : ℕ} (hn : 1 ≤ n) :
    ∑ l ∈ Finset.range (n + 1),
        C (1 / ((l.factorial : ℚ) * ((n - l).factorial : ℚ))) *
          (Polynomial.genocchi l * X ^ (n - l)) =
      C (-2 * genocchiNumber (n + 1) / ((n + 1).factorial : ℚ) +
          ∑ l ∈ Finset.Ico 1 n,
            ((∑ j ∈ Finset.Icc 1 (n - l),
                (((-1 : ℚ) ^ j) / ((l.factorial : ℚ) * ((n - l + 1).factorial : ℚ))) *
                  (((n - l + 1).choose j : ℚ) / ((l + j).choose l : ℚ)) *
                  genocchiNumber (l + j)) +
              2 * (((-1 : ℚ) ^ (n - l + 1)) * genocchiNumber (n + 1)) /
                ((l.factorial : ℚ) * ((n - l).factorial : ℚ) *
                  (((n + 1 : ℕ) : ℚ) * (n.choose l : ℚ))))) +
        ∑ k ∈ Finset.Icc 1 n,
          C (((2 : ℚ) ^ (k - 1) / (k.factorial : ℚ)) *
              (2 / ((n - k).factorial : ℚ) -
                (∑ l ∈ Finset.Icc (k - 1) n,
                  genocchiNumber (l + 1 - k) /
                    (((l + 1 - k).factorial : ℚ) * ((n - l).factorial : ℚ))) -
                genocchiNumber (n + 1 - k) / ((n + 1 - k).factorial : ℚ))) *
            Polynomial.bernoulli k := by
  change genocchiFactorialPoly n = _
  conv_lhs => rw [bernoulli_basis_expansion (natDegree_genocchiFactorialPoly_le n)]
  congr 1
  · congr 1
    rw [genocchiFactorialPoly_def, map_sum, Finset.sum_range_succ']
    simp only [Polynomial.genocchi_zero, zero_mul, mul_zero, map_zero, add_zero]
    have hre : (∑ l ∈ Finset.range n,
          Polynomial.uniformUmbralEval
            (C (1 / (((l + 1).factorial : ℚ) * ((n - (l + 1)).factorial : ℚ))) *
              (Polynomial.genocchi (l + 1) * X ^ (n - (l + 1))))) =
        ∑ l ∈ Finset.Icc 1 n,
          (1 / ((l.factorial : ℚ) * ((n - l).factorial : ℚ))) *
            Polynomial.uniformUmbralEval (Polynomial.genocchi l * X ^ (n - l)) := by
      refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_range] at hl; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro l₁ _ l₂ _ h; omega
      · intro l hl
        rcases Finset.mem_Icc.mp hl with ⟨h1, h2⟩
        exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro l _
        rw [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul]
    rw [hre]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
      mul_one, pow_zero, mul_one, uniformUmbralEval_genocchi hn]
    have hfirst : (1 / (n.factorial : ℚ)) *
          (-2 * genocchiNumber (n + 1) / ((n + 1 : ℕ) : ℚ)) =
        -2 * genocchiNumber (n + 1) / ((n + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      ring
    rw [hfirst]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rcases Finset.mem_Ico.mp hl with ⟨hl1, hln⟩
    rw [uniformUmbralEval_genocchi_mul_X_pow hl1 (n - l)]
    have hidx : n - l + l = n := Nat.sub_add_cancel (le_of_lt hln)
    rw [hidx, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfac : ((n - l + 1).factorial : ℚ) =
          ((n - l + 1 : ℕ) : ℚ) * ((n - l).factorial : ℚ) :=
        mod_cast Nat.factorial_succ (n - l)
      rw [hfac]
      ring
    · ring
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    congr 1
    congr 1
    rw [iteratedDerivative_genocchiFactorialPoly (by omega : k - 1 ≤ n)]
    simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X, one_pow, mul_one]
    have h1 : (∑ l ∈ Finset.Icc (k - 1) n,
          1 / (((l - (k - 1)).factorial : ℚ) * ((n - l).factorial : ℚ)) *
            (Polynomial.genocchi (l - (k - 1))).eval 1) =
        2 / ((n - k).factorial : ℚ) -
          ∑ l ∈ Finset.Icc (k - 1) n,
            genocchiNumber (l + 1 - k) /
              (((l + 1 - k).factorial : ℚ) * ((n - l).factorial : ℚ)) := by
      have hcongr : (∑ l ∈ Finset.Icc (k - 1) n,
            1 / (((l - (k - 1)).factorial : ℚ) * ((n - l).factorial : ℚ)) *
              (Polynomial.genocchi (l - (k - 1))).eval 1) =
          ∑ l ∈ Finset.Icc (k - 1) n,
            1 / (((l + 1 - k).factorial : ℚ) * ((n - l).factorial : ℚ)) *
              (Polynomial.genocchi (l + 1 - k)).eval 1 := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl1 : k - 1 ≤ l := (Finset.mem_Icc.mp hl).1
        have heq : l - (k - 1) = l + 1 - k := by omega
        rw [heq]
      rw [hcongr, sum_factorial_eval_genocchi_one hk1 hkn]
    have h0 : (∑ l ∈ Finset.Icc (k - 1) n,
          1 / (((l - (k - 1)).factorial : ℚ) * ((n - l).factorial : ℚ)) *
            ((Polynomial.genocchi (l - (k - 1))).eval 0 * (0 : ℚ) ^ (n - l))) =
        genocchiNumber (n + 1 - k) / ((n + 1 - k).factorial : ℚ) := by
      rw [Finset.sum_eq_single n]
      · have heq : n - (k - 1) = n + 1 - k := by omega
        rw [heq, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, mul_one,
          Polynomial.eval_genocchi_zero]
        ring
      · intro l hl hne
        rcases Finset.mem_Icc.mp hl with ⟨_, hln⟩
        rw [zero_pow (by omega : n - l ≠ 0), mul_zero, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩) hnot
    rw [h1, h0]
    ring

/-- Repaired Corollary 2.7: substituting $G_{m+1} = (m + 1) E_m(0)$ into
`theorem_2_6_bernoulli_expansion` (and dropping the vanishing $l = k - 1$ term $G_0 = 0$) for
$n \ge 1$. -/
theorem corollary_2_7_euler_coeff {n : ℕ} (hn : 1 ≤ n) :
    ∑ l ∈ Finset.range (n + 1),
        C (1 / ((l.factorial : ℚ) * ((n - l).factorial : ℚ))) *
          (Polynomial.genocchi l * X ^ (n - l)) =
      C (-2 * (Polynomial.euler n).eval 0 / (n.factorial : ℚ) +
          ∑ l ∈ Finset.Ico 1 n,
            ((∑ j ∈ Finset.Icc 1 (n - l),
                (((-1 : ℚ) ^ j) / ((l.factorial : ℚ) * ((n - l + 1).factorial : ℚ))) *
                  ((((l + j : ℕ) : ℚ) * ((n - l + 1).choose j : ℚ)) / ((l + j).choose l : ℚ)) *
                  (Polynomial.euler (l + j - 1)).eval 0) +
              2 * (((-1 : ℚ) ^ (n - l + 1)) * (Polynomial.euler n).eval 0) /
                ((l.factorial : ℚ) * ((n - l).factorial : ℚ) * (n.choose l : ℚ)))) +
        ∑ k ∈ Finset.Icc 1 n,
          C (((2 : ℚ) ^ (k - 1) / (k.factorial : ℚ)) *
              (2 / ((n - k).factorial : ℚ) -
                (∑ l ∈ Finset.Icc k n,
                  (Polynomial.euler (l - k)).eval 0 /
                    (((l - k).factorial : ℚ) * ((n - l).factorial : ℚ))) -
                (Polynomial.euler (n - k)).eval 0 / ((n - k).factorial : ℚ))) *
            Polynomial.bernoulli k := by
  rw [theorem_2_6_bernoulli_expansion hn]
  congr 1
  · congr 1
    have hfirst : -2 * genocchiNumber (n + 1) / ((n + 1).factorial : ℚ) =
        -2 * (Polynomial.euler n).eval 0 / (n.factorial : ℚ) := by
      rw [genocchiNumber_add_one_eq_mul_eval_euler_zero, Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1, hnf]
    rw [hfirst]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
      have hidx : l + j = (l + j - 1) + 1 := by omega
      conv_lhs => rw [hidx, genocchiNumber_add_one_eq_mul_eval_euler_zero, ← hidx]
      ring
    · rw [genocchiNumber_add_one_eq_mul_eval_euler_zero]
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn1]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    congr 2
    have hdrop : (∑ l ∈ Finset.Icc (k - 1) n,
          genocchiNumber (l + 1 - k) /
            (((l + 1 - k).factorial : ℚ) * ((n - l).factorial : ℚ))) =
        ∑ l ∈ Finset.Icc k n,
          (Polynomial.euler (l - k)).eval 0 /
            (((l - k).factorial : ℚ) * ((n - l).factorial : ℚ)) := by
      have hIcc : Finset.Icc (k - 1) n = insert (k - 1) (Finset.Icc k n) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp; omega)]
      have h0 : k - 1 + 1 - k = 0 := by omega
      rw [h0, genocchiNumber_zero, zero_div, zero_add]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hkl : k ≤ l := (Finset.mem_Icc.mp hl).1
      have hidx : l + 1 - k = (l - k) + 1 := by omega
      rw [hidx, genocchiNumber_add_one_eq_mul_eval_euler_zero, Nat.factorial_succ, Nat.cast_mul]
      have hne : ((l - k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [hne]
    have hlast : genocchiNumber (n + 1 - k) / ((n + 1 - k).factorial : ℚ) =
        (Polynomial.euler (n - k)).eval 0 / ((n - k).factorial : ℚ) := by
      have hidx : n + 1 - k = (n - k) + 1 := by omega
      rw [hidx, genocchiNumber_add_one_eq_mul_eval_euler_zero, Nat.factorial_succ, Nat.cast_mul]
      have hne : ((n - k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [hne]
    rw [hdrop, hlast]

/-- Repaired Corollary 2.8: Bernoulli-basis expansion of $\frac{1}{n!} G_n(2 X)$ for $n \ge 1$,
obtained by combining Equation (33) (`genocchi_comp_two_mul_X`) with
`theorem_2_6_bernoulli_expansion`. -/
theorem corollary_2_8_genocchi_double_arg {n : ℕ} (hn : 1 ≤ n) :
    C ((n.factorial : ℚ)⁻¹) * (Polynomial.genocchi n).comp (2 * X) =
      C (-2 * genocchiNumber (n + 1) / ((n + 1).factorial : ℚ) +
          ∑ l ∈ Finset.Ico 1 n,
            ((∑ j ∈ Finset.Icc 1 (n - l),
                (((-1 : ℚ) ^ j) / ((l.factorial : ℚ) * ((n - l + 1).factorial : ℚ))) *
                  (((n - l + 1).choose j : ℚ) / ((l + j).choose l : ℚ)) *
                  genocchiNumber (l + j)) +
              2 * (((-1 : ℚ) ^ (n - l + 1)) * genocchiNumber (n + 1)) /
                ((l.factorial : ℚ) * ((n - l).factorial : ℚ) *
                  (((n + 1 : ℕ) : ℚ) * (n.choose l : ℚ))))) +
        ∑ k ∈ Finset.Icc 1 n,
          C (((2 : ℚ) ^ (k - 1) / (k.factorial : ℚ)) *
              (2 / ((n - k).factorial : ℚ) -
                (∑ l ∈ Finset.Icc (k - 1) n,
                  genocchiNumber (l + 1 - k) /
                    (((l + 1 - k).factorial : ℚ) * ((n - l).factorial : ℚ))) -
                genocchiNumber (n + 1 - k) / ((n + 1 - k).factorial : ℚ))) *
            Polynomial.bernoulli k := by
  rw [genocchi_comp_two_mul_X, theorem_2_6_bernoulli_expansion hn]

end FactorialWeightedFamily

end Papers.arxiv_1209_0628
