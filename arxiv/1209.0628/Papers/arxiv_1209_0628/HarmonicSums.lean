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

public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_1209_0628.Basis

/-!
# Harmonic-Number Genocchi Sums (Theorem 2.9 and Corollary 2.10)

This module formalizes the third polynomial family
$p_n(X) = \sum_{k=1}^{n-1} \frac{1}{k(n - k)} G_k(X) X^{n-k}$, the harmonic coefficient sequence
$C_k$, its harmonic-number evaluations (repaired Equation (36) and $C_{n-1} = (n - 1)! H_{n-1}$),
the repaired $k$-th derivative formula (repaired Equation (34)), and the Genocchi-basis and
Euler-basis expansions (repaired Theorem 2.9 and Corollary 2.10) from Serkan Araci, Mehmet
Acikgoz, and Erdoğan Şen, *Some New Identities of Genocchi Numbers and Polynomials involving
Bernoulli and Euler polynomials* (`arXiv:1209.0628v2`).

## Main declarations

- `genocchiRecipPoly`: the polynomial $\sum_{k=1}^{n-1} \frac{1}{k(n - k)} G_k(X) X^{n-k}$
- `harmonicCoeff`, `harmonicCoeff_eq_harmonic_sub`, `harmonicCoeff_div_factorial`,
  `harmonicCoeff_top`: the coefficient $C_k$, its closed form via Mathlib's `harmonic`, repaired
  Equation (36), and $C_{n-1} = (n - 1)! H_{n-1}$
- `iteratedDerivative_genocchiRecipPoly`: repaired Equation (34) for $p_n^{(k)}(X)$
- `theorem_2_9_genocchi_expansion`: repaired Theorem 2.9 (Genocchi-basis expansion)
- `corollary_2_10_euler_expansion`: repaired Corollary 2.10 (Euler-basis expansion)

## Source correspondence

- `main.tex` (`arXiv:1209.0628v2`):
  - Theorem 2.9 (lines 556–638):
    - lines 572–573: `genocchiRecipPoly`
    - lines 584–586, 596–601: `harmonicCoeff`, `harmonicCoeff_eq_harmonic_sub`, `harmonicCoeff_top`
    - Eq. (34): `iteratedDerivative_genocchiRecipPoly` (repaired)
    - Eq. (36): `harmonicCoeff_div_factorial` (repaired)
    - Theorem 2.9 statement: `theorem_2_9_genocchi_expansion` (repaired)
  - Corollary 2.10 (lines 642–651): `corollary_2_10_euler_expansion` (repaired)

This module proves the sharp repaired statements; compiling counterexamples appear in
`ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_1209_0628

open Finset Polynomial

section HarmonicCoefficients

/-- The third polynomial family
$p_n(X) = \sum_{k=1}^{n-1} \frac{1}{k(n - k)} G_k(X) X^{n-k} \in \mathbb{Q}[X]$. -/
noncomputable def genocchiRecipPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.Ico 1 n,
    C (1 / ((k : ℚ) * ((n - k : ℕ) : ℚ))) * (Polynomial.genocchi k * X ^ (n - k))

/-- Definitional formula for `genocchiRecipPoly`. -/
theorem genocchiRecipPoly_def (n : ℕ) :
    genocchiRecipPoly n =
      ∑ k ∈ Finset.Ico 1 n,
        C (1 / ((k : ℚ) * ((n - k : ℕ) : ℚ))) * (Polynomial.genocchi k * X ^ (n - k)) := rfl

/-- Degree bound for `genocchiRecipPoly n`: $\deg p_n \le n - 1$ (and hence $\le n$). -/
theorem natDegree_genocchiRecipPoly_le {n : ℕ} (hn : 1 ≤ n) :
    (genocchiRecipPoly n).natDegree ≤ n - 1 := by
  rw [genocchiRecipPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [natDegree_C, zero_add]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [natDegree_genocchi_add_one, natDegree_X_pow]
  omega

/-- The coefficient sequence $C_k$ from the proof of Theorem 2.9: $C_0 = 0$ and for
$1 \le k \le n - 1$,
$C_k = \frac{1}{n - k}\sum_{j=1}^k \prod_{i \in \{1,\dots,k\} \setminus \{j\}} (n - i)$. -/
def harmonicCoeff (n k : ℕ) : ℚ :=
  if k = 0 then 0
  else
    (∑ j ∈ Finset.Icc 1 k,
      ∏ i ∈ (Finset.Icc 1 k).erase j, ((n - i : ℕ) : ℚ)) / ((n - k : ℕ) : ℚ)

/-- At $k = 0$, $C_0 = 0$. -/
@[simp]
theorem harmonicCoeff_zero (n : ℕ) : harmonicCoeff n 0 = 0 := by simp [harmonicCoeff]

private lemma prod_Icc_sub_eq_factorial_div {n k : ℕ} (hk : k < n) :
    (∏ i ∈ Finset.Icc 1 k, ((n - i : ℕ) : ℚ)) =
      ((n - 1).factorial : ℚ) / ((n - 1 - k).factorial : ℚ) := by
  induction k with
  | zero =>
    have hf : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [div_self hf]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih (by omega)]
    have hsub : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
    have hval : n - (k + 1) = (n - 1 - (k + 1)) + 1 := by omega
    rw [hval, hsub, Nat.factorial_succ, Nat.cast_mul]
    have h1 : (((n - 1 - (k + 1)) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h2 : ((n - 1 - (k + 1)).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2]

private lemma sum_Icc_inv_sub_eq_harmonic_sub {n k : ℕ} (hk : k < n) :
    (∑ j ∈ Finset.Icc 1 k, (((n - j : ℕ) : ℚ)⁻¹)) =
      harmonic (n - 1) - harmonic (n - 1 - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih (by omega)]
    have hsub : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
    have hval : n - (k + 1) = (n - 1 - (k + 1)) + 1 := by omega
    rw [hval, hsub, harmonic_succ]
    ring

/-- Closed form of $C_k$ in terms of harmonic numbers: for all $k < n$,
$C_k = \frac{(n - 1)!}{(n - k)!}(H_{n - 1} - H_{n - 1 - k})$. -/
theorem harmonicCoeff_eq_harmonic_sub {n k : ℕ} (hk : k < n) :
    harmonicCoeff n k =
      ((n - 1).factorial : ℚ) / ((n - k).factorial : ℚ) *
        (harmonic (n - 1) - harmonic (n - 1 - k)) := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [harmonicCoeff, Nat.succ_ne_zero, ↓reduceIte]
    have hterm : ∀ j ∈ Finset.Icc 1 (m + 1),
        (∏ i ∈ (Finset.Icc 1 (m + 1)).erase j, ((n - i : ℕ) : ℚ)) =
          ((n - 1).factorial : ℚ) / ((n - 1 - (m + 1)).factorial : ℚ) *
            (((n - j : ℕ) : ℚ)⁻¹) := fun j hj ↦ by
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
      have hmul := Finset.mul_prod_erase (Finset.Icc 1 (m + 1))
        (fun i ↦ ((n - i : ℕ) : ℚ)) hj
      rw [prod_Icc_sub_eq_factorial_div hk] at hmul
      have hne : ((n - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne2 : ((n - 1 - (m + 1)).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne, hne2] at hmul ⊢
      linarith [hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_inv_sub_eq_harmonic_sub hk]
    have hsub : n - (m + 1) = (n - 1 - (m + 1)) + 1 := by omega
    have hfac : ((n - (m + 1)).factorial : ℚ) =
        ((n - (m + 1) : ℕ) : ℚ) * ((n - 1 - (m + 1)).factorial : ℚ) := by
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub, Nat.cast_mul]
    rw [hfac]
    have h1 : ((n - (m + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((n - 1 - (m + 1)).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2]

/-- Top value of the harmonic coefficient sequence: for every $n \ge 1$,
$C_{n - 1} = (n - 1)! H_{n - 1}$. -/
theorem harmonicCoeff_top {n : ℕ} (hn : 1 ≤ n) :
    harmonicCoeff n (n - 1) = ((n - 1).factorial : ℚ) * harmonic (n - 1) := by
  rw [harmonicCoeff_eq_harmonic_sub (by omega : n - 1 < n)]
  have h1 : n - (n - 1) = 1 := by omega
  have h2 : n - 1 - (n - 1) = 0 := by omega
  rw [h1, h2, Nat.factorial_one, Nat.cast_one, div_one, harmonic_zero, sub_zero]

/-- Repaired Equation (36): for all $1 \le k \le n$,
$\frac{C_{k - 1}}{k!} = \frac{\binom{n}{k}}{n(n - k + 1)}(H_{n - 1} - H_{n - k})$. -/
theorem harmonicCoeff_div_factorial {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    harmonicCoeff n (k - 1) / (k.factorial : ℚ) =
      (n.choose k : ℚ) / ((n : ℚ) * ((n - k + 1 : ℕ) : ℚ)) *
        (harmonic (n - 1) - harmonic (n - k)) := by
  rw [harmonicCoeff_eq_harmonic_sub (by omega : k - 1 < n)]
  have h1 : n - 1 - (k - 1) = n - k := by omega
  have h2 : n - (k - 1) = (n - k) + 1 := by omega
  rw [h1, h2]
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hnf : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    cases n with
    | zero => omega
    | succ m => exact_mod_cast Nat.factorial_succ m
  have hnkf : (((n - k) + 1).factorial : ℚ) =
      ((n - k + 1 : ℕ) : ℚ) * ((n - k).factorial : ℚ) :=
    mod_cast Nat.factorial_succ (n - k)
  rw [hnkf]
  have hne1 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne2 : ((n - k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hne3 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hne4 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcomb : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n : ℚ) * ((n - 1).factorial : ℚ) := hch.trans hnf
  field_simp [hne1, hne2, hne3, hne4]
  linear_combination -(harmonic (n - 1) - harmonic (n - k)) * hcomb

private lemma harmonicCoeff_step {n k : ℕ} (hk : k + 1 < n) :
    ((n - k : ℕ) : ℚ) * harmonicCoeff n k +
        ((n - 1).factorial : ℚ) /
          (((n - 1 - k).factorial : ℚ) * ((n - 1 - k : ℕ) : ℚ)) =
      harmonicCoeff n (k + 1) := by
  rw [harmonicCoeff_eq_harmonic_sub (by omega : k < n),
    harmonicCoeff_eq_harmonic_sub hk]
  have hsub1 : n - k = (n - 1 - k) + 1 := by omega
  have hsub2 : n - (k + 1) = n - 1 - k := by omega
  have hsub3 : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
  rw [hsub2]
  have hfac : ((n - k).factorial : ℚ) =
      ((n - k : ℕ) : ℚ) * ((n - 1 - k).factorial : ℚ) := by
    conv_lhs => rw [hsub1, Nat.factorial_succ]
    rw [← hsub1, Nat.cast_mul]
  rw [hfac]
  have hharm : harmonic (n - 1 - k) =
      harmonic (n - 1 - (k + 1)) + (((n - 1 - k : ℕ) : ℚ)⁻¹) := by
    conv_lhs => rw [hsub3, harmonic_succ]
    rw [← hsub3]
  rw [hharm]
  have h1 : ((n - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((n - 1 - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((n - 1 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [h1, h2, h3]
  ring

private lemma derivative_recip_sum {n k : ℕ} (hk : k + 1 < n) :
    (∑ l ∈ Finset.Ico (k + 1) n,
        C (1 / (((n - l : ℕ) : ℚ) * ((l - k : ℕ) : ℚ))) *
          (Polynomial.genocchi (l - k) * X ^ (n - l))).derivative =
      C (1 / ((n - 1 - k : ℕ) : ℚ)) * Polynomial.genocchi (n - (k + 1)) +
        C ((n - 1 - k : ℕ) : ℚ) *
          ∑ l ∈ Finset.Ico (k + 2) n,
            C (1 / (((n - l : ℕ) : ℚ) * ((l - (k + 1) : ℕ) : ℚ))) *
              (Polynomial.genocchi (l - (k + 1)) * X ^ (n - l)) := by
  rw [derivative_sum]
  have hdiff :
      (∑ l ∈ Finset.Ico (k + 1) n,
          (C (1 / (((n - l : ℕ) : ℚ) * ((l - k : ℕ) : ℚ))) *
            (Polynomial.genocchi (l - k) * X ^ (n - l))).derivative) =
        (∑ l ∈ Finset.Ico (k + 1) n,
          C (1 / ((n - l : ℕ) : ℚ)) * (Polynomial.genocchi (l - k - 1) * X ^ (n - l))) +
        ∑ l ∈ Finset.Ico (k + 1) n,
          C (1 / ((l - k : ℕ) : ℚ)) * (Polynomial.genocchi (l - k) * X ^ (n - l - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rcases Finset.mem_Ico.mp hl with ⟨hl1, hl2⟩
    rw [derivative_C_mul, derivative_mul, derivative_genocchi, derivative_X_pow]
    have hnl : ((n - l : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlk : ((l - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : C (1 / (((n - l : ℕ) : ℚ) * ((l - k : ℕ) : ℚ))) * C ((l - k : ℕ) : ℚ) =
        C (1 / ((n - l : ℕ) : ℚ)) := by
      rw [← C_mul]; congr 1; field_simp [hnl, hlk]
    have h2 : C (1 / (((n - l : ℕ) : ℚ) * ((l - k : ℕ) : ℚ))) * C ((n - l : ℕ) : ℚ) =
        C (1 / ((l - k : ℕ) : ℚ)) := by
      rw [← C_mul]; congr 1; field_simp [hnl, hlk]
    calc
      C (1 / (((n - l : ℕ) : ℚ) * ((l - k : ℕ) : ℚ))) *
            (C ((l - k : ℕ) : ℚ) * Polynomial.genocchi (l - k - 1) * X ^ (n - l) +
              Polynomial.genocchi (l - k) * (C ((n - l : ℕ) : ℚ) * X ^ (n - l - 1)))
          = (C (1 / (((n - l : ℕ) : ℚ) * ((l - k : ℕ) : ℚ))) * C ((l - k : ℕ) : ℚ)) *
              (Polynomial.genocchi (l - k - 1) * X ^ (n - l)) +
            (C (1 / (((n - l : ℕ) : ℚ) * ((l - k : ℕ) : ℚ))) * C ((n - l : ℕ) : ℚ)) *
              (Polynomial.genocchi (l - k) * X ^ (n - l - 1)) := by ring
      _ = C (1 / ((n - l : ℕ) : ℚ)) * (Polynomial.genocchi (l - k - 1) * X ^ (n - l)) +
            C (1 / ((l - k : ℕ) : ℚ)) * (Polynomial.genocchi (l - k) * X ^ (n - l - 1)) := by
          rw [h1, h2]
  rw [hdiff]
  have h1 :
      (∑ l ∈ Finset.Ico (k + 1) n,
          C (1 / ((n - l : ℕ) : ℚ)) * (Polynomial.genocchi (l - k - 1) * X ^ (n - l))) =
        ∑ l ∈ Finset.Ico (k + 2) n,
          C (1 / ((n - l : ℕ) : ℚ)) * (Polynomial.genocchi (l - (k + 1)) * X ^ (n - l)) := by
    have hIco : Finset.Ico (k + 1) n = insert (k + 1) (Finset.Ico (k + 2) n) := by
      ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have h0 : k + 1 - k - 1 = 0 := by omega
    rw [h0, Polynomial.genocchi_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl1 : k + 2 ≤ l := (Finset.mem_Ico.mp hl).1
    have hsub : l - k - 1 = l - (k + 1) := by omega
    rw [hsub]
  have h2 :
      (∑ l ∈ Finset.Ico (k + 1) n,
          C (1 / ((l - k : ℕ) : ℚ)) * (Polynomial.genocchi (l - k) * X ^ (n - l - 1))) =
        C (1 / ((n - 1 - k : ℕ) : ℚ)) * Polynomial.genocchi (n - (k + 1)) +
          ∑ l ∈ Finset.Ico (k + 2) n,
            C (1 / ((l - (k + 1) : ℕ) : ℚ)) *
              (Polynomial.genocchi (l - (k + 1)) * X ^ (n - l)) := by
    have hIco : Finset.Ico (k + 1) n = insert (n - 1) (Finset.Ico (k + 1) (n - 1)) := by
      ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have ha : n - (n - 1) - 1 = 0 := by omega
    have hb : n - 1 - k = n - (k + 1) := by omega
    rw [ha, pow_zero, mul_one, hb]
    congr 1
    refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ ?_ ?_ ?_
    · intro l hl
      rcases Finset.mem_Ico.mp hl with ⟨h1, h2⟩
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro l₁ _ l₂ _ h; omega
    · intro r hr
      rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
      exact ⟨r - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l hl
      rcases Finset.mem_Ico.mp hl with ⟨h1, h2⟩
      have hsub1 : l - k = l + 1 - (k + 1) := by omega
      have hsub2 : n - l - 1 = n - (l + 1) := by omega
      rw [hsub1, hsub2]
  rw [h1, h2, add_left_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rcases Finset.mem_Ico.mp hl with ⟨hl1, hl2⟩
  have hnl : ((n - l : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlk : ((l - (k + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_nat : (l - (k + 1)) + (n - l) = n - 1 - k := by omega
  have hrat : (1 / ((n - l : ℕ) : ℚ)) + (1 / ((l - (k + 1) : ℕ) : ℚ)) =
      ((n - 1 - k : ℕ) : ℚ) * (1 / (((n - l : ℕ) : ℚ) * ((l - (k + 1) : ℕ) : ℚ))) := by
    have hq : ((l - (k + 1) : ℕ) : ℚ) + ((n - l : ℕ) : ℚ) = ((n - 1 - k : ℕ) : ℚ) := by
      exact_mod_cast hsum_nat
    field_simp [hnl, hlk]
    linarith [hq]
  rw [← add_mul, ← map_add, hrat, map_mul, mul_assoc]

/-- Repaired Equation (34): for all $k < n$, the $k$-th formal derivative of
$p_n(X) = \sum_{j=1}^{n-1} \frac{1}{j(n - j)} G_j(X) X^{n-j}$ equals
$p_n^{(k)}(X) = C_k G_{n - k}(X) + \frac{(n - 1)!}{(n - 1 - k)!}
\sum_{l=k+1}^{n-1} \frac{G_{l - k}(X) X^{n - l}}{(n - l)(l - k)}$
(without the extraneous $C_k X^{n-k}$ term printed in `arXiv:1209.0628v2`). -/
theorem iteratedDerivative_genocchiRecipPoly {n k : ℕ} (hk : k < n) :
    Polynomial.derivative^[k] (genocchiRecipPoly n) =
      C (harmonicCoeff n k) * Polynomial.genocchi (n - k) +
        C (((n - 1).factorial : ℚ) / ((n - 1 - k).factorial : ℚ)) *
          ∑ l ∈ Finset.Ico (k + 1) n,
            C (1 / (((n - l : ℕ) : ℚ) * ((l - k : ℕ) : ℚ))) *
              (Polynomial.genocchi (l - k) * X ^ (n - l)) := by
  induction k with
  | zero =>
    have hf : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [Function.iterate_zero, id_eq, harmonicCoeff_zero, map_zero, zero_mul, zero_add,
      Nat.sub_zero, div_self hf, map_one, one_mul, zero_add, genocchiRecipPoly_def]
    refine Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm ((n - l : ℕ) : ℚ) (l : ℚ)]
  | succ k ih =>
    have hklt : k < n := by omega
    rw [Function.iterate_succ_apply', ih hklt, derivative_add, derivative_C_mul, derivative_C_mul,
      derivative_genocchi, derivative_recip_sum hk]
    have hsub : n - k - 1 = n - (k + 1) := by omega
    rw [hsub, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← C_mul]
    have hcoeff :
        C (harmonicCoeff n k * ((n - k : ℕ) : ℚ)) * Polynomial.genocchi (n - (k + 1)) +
            C (((n - 1).factorial : ℚ) / ((n - 1 - k).factorial : ℚ) *
                (1 / ((n - 1 - k : ℕ) : ℚ))) * Polynomial.genocchi (n - (k + 1)) =
          C (harmonicCoeff n (k + 1)) * Polynomial.genocchi (n - (k + 1)) := by
      rw [← add_mul, ← map_add]
      congr 2
      have hstep := harmonicCoeff_step hk
      linarith [hstep, show ((n - 1).factorial : ℚ) / ((n - 1 - k).factorial : ℚ) *
          (1 / ((n - 1 - k : ℕ) : ℚ)) =
          ((n - 1).factorial : ℚ) /
            (((n - 1 - k).factorial : ℚ) * ((n - 1 - k : ℕ) : ℚ)) by ring]
    have hfac :
        ((n - 1).factorial : ℚ) / ((n - 1 - k).factorial : ℚ) * ((n - 1 - k : ℕ) : ℚ) =
          ((n - 1).factorial : ℚ) / ((n - 1 - (k + 1)).factorial : ℚ) := by
      have hsub' : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
      have hfac' : ((n - 1 - k).factorial : ℚ) =
          ((n - 1 - k : ℕ) : ℚ) * ((n - 1 - (k + 1)).factorial : ℚ) := by
        conv_lhs => rw [hsub', Nat.factorial_succ]
        rw [← hsub', Nat.cast_mul]
      rw [hfac']
      have h1 : ((n - 1 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((n - 1 - (k + 1)).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [h1, h2]
    rw [hfac]
    linear_combination hcoeff

/-- Repaired Theorem 2.9 (Genocchi-basis expansion): for every $n \ge 1$,
$$\sum_{k=1}^{n-1} \frac{1}{k(n - k)} G_k(X) X^{n - k} =
C\!\left(\frac{H_{n - 1}}{n}\right) G_n(X) +
\sum_{k=1}^{n-1} C\!\left(\frac{\binom{n}{k}}{2 n}
  \left(\frac{2}{n - k} - \sum_{l=k}^{n-1}
    \frac{G_{l - k + 1}}{(n - l)(l - k + 1)}\right)\right) G_k(X).$$ -/
theorem theorem_2_9_genocchi_expansion {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n,
        C (1 / ((k : ℚ) * ((n - k : ℕ) : ℚ))) * (Polynomial.genocchi k * X ^ (n - k)) =
      C (harmonic (n - 1) / (n : ℚ)) * Polynomial.genocchi n +
        ∑ k ∈ Finset.Ico 1 n,
          C (((n.choose k : ℚ) / (2 * (n : ℚ))) *
              (2 / ((n - k : ℕ) : ℚ) -
                ∑ l ∈ Finset.Ico k n,
                  genocchiNumber (l - k + 1) /
                    (((n - l : ℕ) : ℚ) * ((l - k + 1 : ℕ) : ℚ)))) *
            Polynomial.genocchi k := by
  change genocchiRecipPoly n = _
  conv_lhs => rw [genocchi_basis_expansion (natDegree_genocchiRecipPoly_le hn)]
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hn1]
  have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  congr 1
  · congr 1
    congr 1
    rw [iteratedDerivative_genocchiRecipPoly (by omega : n - 1 < n)]
    have hIco_empty : Finset.Ico (n - 1 + 1) n = ∅ := by
      rw [hn1, Finset.Ico_self]
    have hsub1 : n - (n - 1) = 1 := by omega
    rw [hIco_empty, Finset.sum_empty, mul_zero, add_zero, hsub1, Polynomial.genocchi_one,
      mul_one, harmonicCoeff_top hn]
    simp only [eval_C]
    have hnf : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
      cases n with
      | zero => omega
      | succ m => exact_mod_cast Nat.factorial_succ m
    rw [hnf]
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnf_ne : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hn_ne, hnf_ne]
    ring
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
    congr 1
    congr 1
    rw [iteratedDerivative_genocchiRecipPoly (by omega : k - 1 < n)]
    have hks : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hnk1 : n - 1 - (k - 1) = n - k := by omega
    rw [hks, hnk1]
    simp only [eval_add, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X, one_pow, mul_one]
    have hGsum : (Polynomial.genocchi (n - (k - 1))).eval 1 +
        (Polynomial.genocchi (n - (k - 1))).eval 0 = 0 := by
      have h := Polynomial.eval_genocchi_one_add_genocchiNumber (n - (k - 1))
      rw [ite_eq_right (by omega : n - (k - 1) ≠ 1), ← Polynomial.eval_genocchi_zero] at h
      exact h
    have h0 : (∑ l ∈ Finset.Ico k n,
          1 / (((n - l : ℕ) : ℚ) * ((l - (k - 1) : ℕ) : ℚ)) *
            ((Polynomial.genocchi (l - (k - 1))).eval 0 * (0 : ℚ) ^ (n - l))) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hln : l < n := (Finset.mem_Ico.mp hl).2
      rw [zero_pow (by omega : n - l ≠ 0), mul_zero, mul_zero]
    have h1 : (∑ l ∈ Finset.Ico k n,
          1 / (((n - l : ℕ) : ℚ) * ((l - (k - 1) : ℕ) : ℚ)) *
            (Polynomial.genocchi (l - (k - 1))).eval 1) =
        2 / ((n - k : ℕ) : ℚ) -
          ∑ l ∈ Finset.Ico k n,
            genocchiNumber (l - k + 1) /
              (((n - l : ℕ) : ℚ) * ((l - k + 1 : ℕ) : ℚ)) := by
      have hterm : ∀ l ∈ Finset.Ico k n,
          1 / (((n - l : ℕ) : ℚ) * ((l - (k - 1) : ℕ) : ℚ)) *
              (Polynomial.genocchi (l - (k - 1))).eval 1 =
            (if l = k then (2 : ℚ) / ((n - k : ℕ) : ℚ) else 0) -
              genocchiNumber (l - k + 1) /
                (((n - l : ℕ) : ℚ) * ((l - k + 1 : ℕ) : ℚ)) := fun l hl ↦ by
        rcases Finset.mem_Ico.mp hl with ⟨hkl, hln⟩
        have heq : l - (k - 1) = l - k + 1 := by omega
        rw [heq]
        have hG := Polynomial.eval_genocchi_one_add_genocchiNumber (l - k + 1)
        have hval : (Polynomial.genocchi (l - k + 1)).eval 1 =
            (if l - k + 1 = 1 then (2 : ℚ) else 0) - genocchiNumber (l - k + 1) := by linarith
        rw [hval, mul_sub]
        congr 1
        · by_cases hlk : l = k
          · subst hlk
            simp only [Nat.sub_self, zero_add, ↓reduceIte, Nat.cast_one, mul_one]
            ring
          · have hne1 : l - k + 1 ≠ 1 := by omega
            rw [ite_eq_right hlk, ite_eq_right hne1, mul_zero]
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Ico.mpr ⟨le_refl k, hkn⟩)]
    have hch : ((n - 1).factorial : ℚ) / ((n - k).factorial : ℚ) / (2 * (k.factorial : ℚ)) =
        (n.choose k : ℚ) / (2 * (n : ℚ)) := by
      have hc : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
          (n.factorial : ℚ) :=
        mod_cast Nat.choose_mul_factorial_mul_factorial (le_of_lt hkn)
      have hnf : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
        cases n with
        | zero => omega
        | succ m => exact_mod_cast Nat.factorial_succ m
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnk_ne : ((n - k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hn_ne, hk_ne, hnk_ne]
      linarith [hc, hnf]
    rw [h0, h1, mul_zero, add_zero]
    calc
      (harmonicCoeff n (k - 1) * (Polynomial.genocchi (n - (k - 1))).eval 1 +
            ((n - 1).factorial : ℚ) / ((n - k).factorial : ℚ) *
              (2 / ((n - k : ℕ) : ℚ) -
                ∑ l ∈ Finset.Ico k n,
                  genocchiNumber (l - k + 1) /
                    (((n - l : ℕ) : ℚ) * ((l - k + 1 : ℕ) : ℚ))) +
            harmonicCoeff n (k - 1) * (Polynomial.genocchi (n - (k - 1))).eval 0) /
          (2 * (k.factorial : ℚ))
          = (harmonicCoeff n (k - 1) *
                ((Polynomial.genocchi (n - (k - 1))).eval 1 +
                  (Polynomial.genocchi (n - (k - 1))).eval 0)) / (2 * (k.factorial : ℚ)) +
            (((n - 1).factorial : ℚ) / ((n - k).factorial : ℚ) / (2 * (k.factorial : ℚ))) *
              (2 / ((n - k : ℕ) : ℚ) -
                ∑ l ∈ Finset.Ico k n,
                  genocchiNumber (l - k + 1) /
                    (((n - l : ℕ) : ℚ) * ((l - k + 1 : ℕ) : ℚ))) := by ring
      _ = ((n.choose k : ℚ) / (2 * (n : ℚ))) *
            (2 / ((n - k : ℕ) : ℚ) -
              ∑ l ∈ Finset.Ico k n,
                genocchiNumber (l - k + 1) /
                  (((n - l : ℕ) : ℚ) * ((l - k + 1 : ℕ) : ℚ))) := by
          rw [hGsum, hch]
          ring

/-- Repaired Corollary 2.10 (Euler-basis expansion): substituting $G_{m+1} = (m + 1) E_m(0)$ and
$G_k(X) = k E_{k-1}(X)$ into `theorem_2_9_genocchi_expansion` for every $n \ge 1$,
$$\sum_{k=1}^{n-1} \frac{1}{k(n - k)} G_k(X) X^{n - k} =
C(H_{n - 1}) E_{n - 1}(X) +
\sum_{k=1}^{n-1} C\!\left(\frac{\binom{n}{k}}{2 n}
  \left(\frac{2}{n - k} - \sum_{l=k}^{n-1} \frac{E_{l - k}(0)}{n - l}\right) \cdot k\right)
  E_{k - 1}(X).$$ -/
theorem corollary_2_10_euler_expansion {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n,
        C (1 / ((k : ℚ) * ((n - k : ℕ) : ℚ))) * (Polynomial.genocchi k * X ^ (n - k)) =
      C (harmonic (n - 1)) * Polynomial.euler (n - 1) +
        ∑ k ∈ Finset.Ico 1 n,
          C (((n.choose k : ℚ) / (2 * (n : ℚ))) *
              (2 / ((n - k : ℕ) : ℚ) -
                ∑ l ∈ Finset.Ico k n,
                  (Polynomial.euler (l - k)).eval 0 / ((n - l : ℕ) : ℚ)) * (k : ℚ)) *
            Polynomial.euler (k - 1) := by
  rw [theorem_2_9_genocchi_expansion hn]
  congr 1
  · have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hn_eq, genocchi_add_one_eq_mul_euler, ← hn_eq]
    rw [← mul_assoc, ← C_mul]
    congr 2
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_mul_cancel₀ _ hn_ne
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    conv_lhs => rw [hk_eq, genocchi_add_one_eq_mul_euler, ← hk_eq]
    rw [← mul_assoc, ← C_mul]
    have hsum :
        (∑ l ∈ Finset.Ico k n,
            genocchiNumber (l - k + 1) / (((n - l : ℕ) : ℚ) * ((l - k + 1 : ℕ) : ℚ))) =
          ∑ l ∈ Finset.Ico k n,
            (Polynomial.euler (l - k)).eval 0 / ((n - l : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [genocchiNumber_add_one_eq_mul_eval_euler_zero]
      have hne : ((l - k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [hne]
    rw [hsum]

end HarmonicCoefficients

end Papers.arxiv_1209_0628
