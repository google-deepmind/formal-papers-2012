/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.QCalculus.QGamma
public import Papers.arxiv_1211_0308.FockOperators

import Papers.arxiv_1211_0308.FockHamiltonian

/-!
# Ladder Power Matrix Elements and Normal-Ordered Phase-Space Monomials

Formalization of the ladder matrix elements and normal-ordered
monomials $:\hat{x}^l \hat{p}^r:$ in Section 3 ("Matrix elements",
`main.tex`, lines 564–584) of M. N. Hounkonnou, D. Ousmane Samary,
E. Baloïtcha, and S. Arjika, *$\theta(\hat{x}, \hat{p})$-deformation of the harmonic oscillator in
a $2D$-phase space* (`arXiv:1211.0308v1`).

Working on `FockSpace := lp (fun _ : ℕ ↦ ℂ) 2` and its dense finite-support core `fockCore` from
`Papers.arxiv_1211_0308.FockOperators`, this module establishes:
1. **Iterated ladder powers and matrix elements**:
   basis actions of $\hat{b}^r$ and $(\hat{b}^\dagger)^l$, formal adjointness of ladder powers,
   normal-ordered and anti-normal-ordered ladder matrix elements in terms of `QCalculus.qGammaNat`
   for all $q \ge 0$ (and $q = q(\alpha, \beta)$ on $\alpha, \beta > 0, \alpha\beta < 1$), and
   complex `QCalculus.qGamma` forms on $0 < q < 1$.
2. **Normal-ordered monomials $:\hat{x}^l \hat{p}^r:$ (`normalOrderXP`)**:
   operator definition on `fockCore` retaining the binomial sign $(-1)^{r - t}$ from
   $(\hat{b}^\dagger - \hat{b})^r$, benchmarks at $(l, r) \in \{(0, 0), (1, 0), (0, 1), (1, 1)\}$,
   exact matrix-element formulas, and a disproof of the unsigned double sum on line 581 at
   $:\hat{x}^0 \hat{p}^1: = \hat{p}$.

## Main declarations

* `Papers.arxiv_1211_0308.annihilCore_pow_fockBasis_of_le`,
  `Papers.arxiv_1211_0308.annihilCore_pow_fockBasis_of_lt`,
  `Papers.arxiv_1211_0308.createCore_pow_fockBasis`,
  `Papers.arxiv_1211_0308.annihilCore_pow_isFormalAdjoint_createCore_pow`,
  `Papers.arxiv_1211_0308.createCore_pow_isFormalAdjoint_annihilCore_pow`.
* `Papers.arxiv_1211_0308.normalOrderedLadder_matrixElement`,
  `Papers.arxiv_1211_0308.normalOrderedLadder_matrixElement_of_le`,
  `Papers.arxiv_1211_0308.normalOrderedLadder_matrixElement_qGamma`,
  `Papers.arxiv_1211_0308.normalOrderedLadder_matrixElement_qParam`,
  `Papers.arxiv_1211_0308.normalOrderedLadder_matrixElement_qParam_of_le`.
* `Papers.arxiv_1211_0308.antiNormalOrderedLadder_matrixElement`,
  `Papers.arxiv_1211_0308.antiNormalOrderedLadder_matrixElement_qGamma`,
  `Papers.arxiv_1211_0308.antiNormalOrderedLadder_matrixElement_qParam`.
* `Papers.arxiv_1211_0308.normalOrderXP`, `Papers.arxiv_1211_0308.normalOrderXP_def`,
  `Papers.arxiv_1211_0308.normalOrderXP_zero_zero`,
  `Papers.arxiv_1211_0308.normalOrderXP_one_zero`,
  `Papers.arxiv_1211_0308.normalOrderXP_zero_one`,
  `Papers.arxiv_1211_0308.normalOrderXP_one_one`,
  `Papers.arxiv_1211_0308.normalOrderXP_matrixElement`,
  `Papers.arxiv_1211_0308.normalOrderXP_matrixElement_qGammaNat`,
  `Papers.arxiv_1211_0308.unsignedNormalOrderSum`,
  `Papers.arxiv_1211_0308.unsignedNormalOrderSum_def`,
  `Papers.arxiv_1211_0308.unsignedNormalOrderSum_zero_one_ne_momOpCore`,
  `Papers.arxiv_1211_0308.erratum4_witness_half_half`.

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 564–584):
* Lines 565–570 ($\hat{x}$ and $\hat{p}$ actions on $|n, q\rangle$):
  `normalOrderXP_one_zero`, `normalOrderXP_zero_one`.
* `\label{sol1}` (line 574): `normalOrderedLadder_matrixElement`,
  `normalOrderedLadder_matrixElement_of_le`, `normalOrderedLadder_matrixElement_qGamma`,
  `normalOrderedLadder_matrixElement_qParam`, `normalOrderedLadder_matrixElement_qParam_of_le`.
* `\label{sol2}` (line 575): `antiNormalOrderedLadder_matrixElement`,
  `antiNormalOrderedLadder_matrixElement_qGamma`,
  `antiNormalOrderedLadder_matrixElement_qParam`.
* Lines 578–583 ($:\hat{x}^l \hat{p}^r:$ matrix elements): `normalOrderXP`,
  `normalOrderXP_matrixElement`, `normalOrderXP_matrixElement_qGammaNat`,
  `unsignedNormalOrderSum`, `unsignedNormalOrderSum_zero_one_ne_momOpCore`.

## Formalization Notes

4. **Missing sign $(-1)^{r - t}$ in the normal-ordered expansion of $:\hat{x}^l \hat{p}^r:$
   (Section 3, line 581)**:
   Since $\hat{p} = i m_\beta^{-1}(\hat{b}^\dagger - \hat{b})$, expanding $(\hat{b}^\dagger -
   \hat{b})^r = \sum_{t=0}^r (-1)^{r - t} \binom{r}{t} (\hat{b}^\dagger)^t \hat{b}^{r - t}$
   carries the alternating sign $(-1)^{r - t}$, omitted in line 581. Already at $l = 0, r = 1,
   m = 0, n = 1$ ($:\hat{x}^0 \hat{p}^1: = \hat{p}$), this statement discrepancy reverses
   $\langle 0, q | \hat{p} | 1, q \rangle = -i m_\beta^{-1}$ to $+i m_\beta^{-1}$
   (`unsignedNormalOrderSum_zero_one_ne_momOpCore`, `erratum4_witness_half_half`).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_1211_0308

/-! ### Section 3.1: Ladder powers and matrix elements -/

section LadderPowers

private lemma ofReal_sqrt_eq_cpow_half {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) = (x : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx (1 / 2 : ℝ)]; push_cast; rfl

private lemma ofReal_qFactorial_eq (q : ℝ) (k : ℕ) :
    ((QAnalogue.qFactorial q k : ℝ) : ℂ) = QAnalogue.qFactorial (q : ℂ) k := by
  simpa using QAnalogue.map_qFactorial Complex.ofRealHom q k

private lemma qGamma_nat_add_one_eq_ofReal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    QCalculus.qGamma q (k + 1 : ℕ) = ((QCalculus.qGammaNat q (k + 1) : ℝ) : ℂ) := by
  rw [QCalculus.qGamma_natCast_add_one hq0 hq1 k, QCalculus.qGammaNat_def,
    QCalculus.qGammaNat_def, ofReal_qFactorial_eq]

/-- Exact action of $\hat{b}^r$ on $|n, q\rangle$ for $q \ge 0$ and $r \le n$:
$\hat{b}^r |n, q\rangle = \sqrt{[n]_q! / [n - r]_q!}\, |n - r, q\rangle$. -/
theorem annihilCore_pow_fockBasis_of_le {q : ℝ} (hq : 0 ≤ q) {r n : ℕ} (hrn : r ≤ n) :
    ((annihilCore q) ^ r) (fockBasisCore n) =
      (Real.sqrt (QAnalogue.qFactorial q n / QAnalogue.qFactorial q (n - r)) : ℂ) •
        fockBasisCore (n - r) := by
  induction r with
  | zero => simp [div_self (QCalculus.qFactorial_pos hq n).ne']
  | succ r ih =>
    have hrn' : r ≤ n := Nat.le_of_succ_le hrn
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    rw [pow_succ', mul_apply_eq_comp, ih hrn', map_smul, hsub, annihilCore_fockBasis_succ,
      smul_smul, ← Complex.ofReal_mul]
    have hdiv_nn : 0 ≤ QAnalogue.qFactorial q n / QAnalogue.qFactorial q (n - (r + 1) + 1) :=
      div_nonneg (QCalculus.qFactorial_pos hq n).le
        (QCalculus.qFactorial_pos hq (n - (r + 1) + 1)).le
    rw [← Real.sqrt_mul hdiv_nn]
    congr 2
    rw [QAnalogue.qFactorial_succ]
    have hqi_ne := (QCalculus.qInt_pos hq (Nat.succ_pos (n - (r + 1)))).ne'
    have hqf_ne := (QCalculus.qFactorial_pos hq (n - (r + 1))).ne'
    field_simp [hqi_ne, hqf_ne]

/-- Exact vanishing $\hat{b}^r |n, q\rangle = 0$ whenever $n < r$, valid for all $q \in
\mathbb{R}$. -/
theorem annihilCore_pow_fockBasis_of_lt (q : ℝ) {r n : ℕ} (hnr : n < r) :
    ((annihilCore q) ^ r) (fockBasisCore n) = 0 := by
  induction r generalizing n with
  | zero => exact absurd hnr (Nat.not_lt_zero n)
  | succ r ih =>
    rw [pow_succ, mul_apply_eq_comp]
    cases n with
    | zero => rw [annihilCore_fockBasis_zero, map_zero]
    | succ k =>
      rw [annihilCore_fockBasis_succ, map_smul, ih (Nat.lt_of_succ_lt_succ hnr), smul_zero]

/-- Exact action of $(\hat{b}^\dagger)^l$ on $|n, q\rangle$ for $q \ge 0$:
$(\hat{b}^\dagger)^l |n, q\rangle = \sqrt{[n + l]_q! / [n]_q!}\, |n + l, q\rangle$. -/
theorem createCore_pow_fockBasis {q : ℝ} (hq : 0 ≤ q) (l n : ℕ) :
    ((createCore q) ^ l) (fockBasisCore n) =
      (Real.sqrt (QAnalogue.qFactorial q (n + l) / QAnalogue.qFactorial q n) : ℂ) •
        fockBasisCore (n + l) := by
  induction l with
  | zero => simp [div_self (QCalculus.qFactorial_pos hq n).ne']
  | succ l ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, createCore_fockBasis, smul_smul,
      ← Complex.ofReal_mul]
    have hdiv_nn : 0 ≤ QAnalogue.qFactorial q (n + l) / QAnalogue.qFactorial q n :=
      div_nonneg (QCalculus.qFactorial_pos hq (n + l)).le (QCalculus.qFactorial_pos hq n).le
    rw [← Real.sqrt_mul hdiv_nn]
    congr 2
    rw [← Nat.add_assoc, QAnalogue.qFactorial_succ (n := n + l), div_mul_eq_mul_div]

/-- Formal adjointness of iterated ladder operators:
$\langle \hat{b}^r u, v \rangle = \langle u, (\hat{b}^\dagger)^r v \rangle$ on `fockCore`. -/
theorem annihilCore_pow_isFormalAdjoint_createCore_pow (q : ℝ) (r : ℕ) (u v : fockCore) :
    ⟪((annihilCore q) ^ r) u, v⟫_ℂ = ⟪u, ((createCore q) ^ r) v⟫_ℂ := by
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, annihilCore_isFormalAdjoint_createCore, ih,
      ← mul_apply_eq_comp, ← pow_succ]

/-- Symmetric formal adjointness of iterated ladder operators:
$\langle (\hat{b}^\dagger)^l u, v \rangle = \langle u, \hat{b}^l v \rangle$ on `fockCore`. -/
theorem createCore_pow_isFormalAdjoint_annihilCore_pow (q : ℝ) (l : ℕ) (u v : fockCore) :
    ⟪((createCore q) ^ l) u, v⟫_ℂ = ⟪u, ((annihilCore q) ^ l) v⟫_ℂ := by
  rw [← inner_conj_symm (((createCore q) ^ l) u) v,
    ← annihilCore_pow_isFormalAdjoint_createCore_pow q l v u, inner_conj_symm]

/-- **Normal-ordered ladder matrix elements (`\label{sol1}`, $r \le n$ form)**: for $q \ge 0$ and
$r \le n$,
$\langle m, q | (\hat{b}^\dagger)^l \hat{b}^r | n, q \rangle =
\sqrt{\frac{\Gamma_q(n + 1) \Gamma_q(n - r + l + 1)}{\Gamma_q(n - r + 1)^2}} \,
\delta_{m, n - r + l}$. -/
theorem normalOrderedLadder_matrixElement_of_le {q : ℝ} (hq : 0 ≤ q) {n r : ℕ} (hrn : r ≤ n)
    (m l : ℕ) :
    ⟪fockBasisCore m, (((createCore q) ^ l) * ((annihilCore q) ^ r)) (fockBasisCore n)⟫_ℂ =
      (Real.sqrt ((QCalculus.qGammaNat q (n + 1) * QCalculus.qGammaNat q (n - r + l + 1)) /
        (QCalculus.qGammaNat q (n - r + 1) * QCalculus.qGammaNat q (n - r + 1))) : ℂ) *
        (if m = n - r + l then (1 : ℂ) else 0) := by
  rw [mul_apply_eq_comp, annihilCore_pow_fockBasis_of_le hq hrn, map_smul,
    createCore_pow_fockBasis hq, smul_smul, inner_smul_right, inner_fockBasisCore]
  congr 1
  have hnn : 0 ≤ QAnalogue.qFactorial q n / QAnalogue.qFactorial q (n - r) :=
    div_nonneg (QCalculus.qFactorial_pos hq n).le (QCalculus.qFactorial_pos hq (n - r)).le
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul hnn, div_mul_div_comm]
  simp only [QCalculus.qGammaNat_succ]

/-- **Normal-ordered ladder matrix elements (`\label{sol1}`, unrestricted indices)**: for all
$m, n, l, r \in \mathbb{N}$ and $q \ge 0$, guarding $r \le n$ explicitly so truncated natural
subtraction is never evaluated when $n < r$. -/
theorem normalOrderedLadder_matrixElement {q : ℝ} (hq : 0 ≤ q) (m n l r : ℕ) :
    ⟪fockBasisCore m, (((createCore q) ^ l) * ((annihilCore q) ^ r)) (fockBasisCore n)⟫_ℂ =
      if r ≤ n ∧ m = n - r + l then
        (Real.sqrt ((QCalculus.qGammaNat q (n + 1) * QCalculus.qGammaNat q (n - r + l + 1)) /
          (QCalculus.qGammaNat q (n - r + 1) * QCalculus.qGammaNat q (n - r + 1))) : ℂ)
      else 0 := by
  rcases le_or_gt r n with hrn | hnr
  · rw [normalOrderedLadder_matrixElement_of_le hq hrn]
    split_ifs with h1 h2 <;> simp_all
  · have hnot : ¬ (r ≤ n ∧ m = n - r + l) := fun h ↦ not_le_of_gt hnr h.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_apply_eq_comp,
      annihilCore_pow_fockBasis_of_lt q hnr, map_zero, inner_zero_right]

/-- **Normal-ordered ladder matrix elements via complex `QCalculus.qGamma`**:
for $0 < q < 1$ and $r \le n$, expressed directly in terms of Jackson's complex $q$-Gamma
function with complex integer arguments (avoiding truncated natural subtraction). -/
theorem normalOrderedLadder_matrixElement_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n r : ℕ} (hrn : r ≤ n) (m l : ℕ) :
    ⟪fockBasisCore m, (((createCore q) ^ l) * ((annihilCore q) ^ r)) (fockBasisCore n)⟫_ℂ =
      ((QCalculus.qGamma q ((n : ℂ) + 1) * QCalculus.qGamma q ((n : ℂ) - r + l + 1)) /
        (QCalculus.qGamma q ((n : ℂ) - r + 1) * QCalculus.qGamma q ((n : ℂ) - r + 1))) ^
          (1 / 2 : ℂ) *
        (if m = n - r + l then (1 : ℂ) else 0) := by
  rw [normalOrderedLadder_matrixElement_of_le hq0.le hrn]
  congr 1
  have h1 : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  have h2 : (n : ℂ) - r + 1 = ((n - r + 1 : ℕ) : ℂ) := by
    rw [Nat.cast_add, Nat.cast_sub hrn, Nat.cast_one]
  have h3 : (n : ℂ) - r + l + 1 = ((n - r + l + 1 : ℕ) : ℂ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hrn, Nat.cast_one]
  have hpos :
      0 ≤ (QCalculus.qGammaNat q (n + 1) * QCalculus.qGammaNat q (n - r + l + 1)) /
        (QCalculus.qGammaNat q (n - r + 1) * QCalculus.qGammaNat q (n - r + 1)) :=
    div_nonneg
      (mul_pos (QCalculus.qGammaNat_pos hq0.le _) (QCalculus.qGammaNat_pos hq0.le _)).le
      (mul_pos (QCalculus.qGammaNat_pos hq0.le _) (QCalculus.qGammaNat_pos hq0.le _)).le
  rw [h1, h2, h3, ofReal_sqrt_eq_cpow_half hpos]
  simp only [qGamma_nat_add_one_eq_ofReal hq0 hq1]; push_cast; rfl

/-- Specialization of `\label{sol1}` to $q = q(\alpha, \beta)$ on the admissible domain
$\alpha > 0, \beta > 0, \alpha\beta < 1$ for all $m, n, l, r \in \mathbb{N}$. -/
theorem normalOrderedLadder_matrixElement_qParam {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) (m n l r : ℕ) :
    ⟪fockBasisCore m,
        (((createCore (qParam α β)) ^ l) * ((annihilCore (qParam α β)) ^ r))
          (fockBasisCore n)⟫_ℂ =
      if r ≤ n ∧ m = n - r + l then
        (Real.sqrt
          ((QCalculus.qGammaNat (qParam α β) (n + 1) *
              QCalculus.qGammaNat (qParam α β) (n - r + l + 1)) /
            (QCalculus.qGammaNat (qParam α β) (n - r + 1) *
              QCalculus.qGammaNat (qParam α β) (n - r + 1))) : ℂ)
      else 0 :=
  normalOrderedLadder_matrixElement (qParam_pos hα hβ hαβ).le m n l r

/-- Specialization of `\label{sol1}` ($r \le n$ form) to $q = q(\alpha, \beta)$ on the admissible
domain $\alpha > 0, \beta > 0, \alpha\beta < 1$. -/
theorem normalOrderedLadder_matrixElement_qParam_of_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) {n r : ℕ} (hrn : r ≤ n) (m l : ℕ) :
    ⟪fockBasisCore m,
        (((createCore (qParam α β)) ^ l) * ((annihilCore (qParam α β)) ^ r))
          (fockBasisCore n)⟫_ℂ =
      (Real.sqrt
        ((QCalculus.qGammaNat (qParam α β) (n + 1) *
            QCalculus.qGammaNat (qParam α β) (n - r + l + 1)) /
          (QCalculus.qGammaNat (qParam α β) (n - r + 1) *
            QCalculus.qGammaNat (qParam α β) (n - r + 1))) : ℂ) *
        (if m = n - r + l then (1 : ℂ) else 0) :=
  normalOrderedLadder_matrixElement_of_le (qParam_pos hα hβ hαβ).le hrn m l

/-- **Anti-normal-ordered ladder matrix elements**: for all $m, n, l, r \in
\mathbb{N}$ and $q \ge 0$ (with zero side conditions on the indices, since $(m : \mathbb{Z}) =
(n : \mathbb{Z}) - r + l$ automatically implies $r \le n + l$),
$\langle m, q | \hat{b}^r (\hat{b}^\dagger)^l | n, q \rangle =
\sqrt{\frac{\Gamma_q(n + l + 1)^2}{\Gamma_q(n + 1) \Gamma_q(n + l - r + 1)}} \,
\delta_{m, n - r + l}$. -/
theorem antiNormalOrderedLadder_matrixElement {q : ℝ} (hq : 0 ≤ q) (m n l r : ℕ) :
    ⟪fockBasisCore m, (((annihilCore q) ^ r) * ((createCore q) ^ l)) (fockBasisCore n)⟫_ℂ =
      (Real.sqrt ((QCalculus.qGammaNat q (n + l + 1) * QCalculus.qGammaNat q (n + l + 1)) /
        (QCalculus.qGammaNat q (n + 1) * QCalculus.qGammaNat q (n + l - r + 1))) : ℂ) *
        (if (m : ℤ) = (n : ℤ) - r + l then (1 : ℂ) else 0) := by
  rcases le_or_gt r (n + l) with hr | hgt
  · rw [mul_apply_eq_comp, createCore_pow_fockBasis hq, map_smul,
      annihilCore_pow_fockBasis_of_le hq hr, smul_smul, inner_smul_right, inner_fockBasisCore]
    have hiff : (m = n + l - r) ↔ ((m : ℤ) = (n : ℤ) - r + l) := by omega
    have hnn : 0 ≤ QAnalogue.qFactorial q (n + l) / QAnalogue.qFactorial q n :=
      div_nonneg (QCalculus.qFactorial_pos hq (n + l)).le (QCalculus.qFactorial_pos hq n).le
    congr 1
    · rw [← Complex.ofReal_mul, ← Real.sqrt_mul hnn, div_mul_div_comm]
      simp only [QCalculus.qGammaNat_succ]
    · simp [hiff]
  · have hne : ¬ ((m : ℤ) = (n : ℤ) - r + l) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero, mul_apply_eq_comp,
      createCore_pow_fockBasis hq, map_smul, annihilCore_pow_fockBasis_of_lt q hgt, smul_zero,
      inner_zero_right]

/-- **Anti-normal-ordered ladder matrix elements via complex
`QCalculus.qGamma`**: for $0 < q < 1$ and $r \le n + l$, expressed directly in terms of Jackson's
complex $q$-Gamma function with complex integer arguments. -/
theorem antiNormalOrderedLadder_matrixElement_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n l r : ℕ} (hr : r ≤ n + l) (m : ℕ) :
    ⟪fockBasisCore m, (((annihilCore q) ^ r) * ((createCore q) ^ l)) (fockBasisCore n)⟫_ℂ =
      ((QCalculus.qGamma q ((n : ℂ) + l + 1) * QCalculus.qGamma q ((n : ℂ) + l + 1)) /
        (QCalculus.qGamma q ((n : ℂ) + 1) * QCalculus.qGamma q ((n : ℂ) - r + l + 1))) ^
          (1 / 2 : ℂ) *
        (if (m : ℤ) = (n : ℤ) - r + l then (1 : ℂ) else 0) := by
  rw [antiNormalOrderedLadder_matrixElement hq0.le]
  congr 1
  have h1 : (n : ℂ) + l + 1 = ((n + l + 1 : ℕ) : ℂ) := by push_cast; ring
  have h2 : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  have h3 : (n : ℂ) - r + l + 1 = ((n + l - r + 1 : ℕ) : ℂ) := by
    rw [Nat.cast_add, Nat.cast_sub hr, Nat.cast_add, Nat.cast_one]; ring
  have hpos :
      0 ≤ (QCalculus.qGammaNat q (n + l + 1) * QCalculus.qGammaNat q (n + l + 1)) /
        (QCalculus.qGammaNat q (n + 1) * QCalculus.qGammaNat q (n + l - r + 1)) :=
    div_nonneg
      (mul_pos (QCalculus.qGammaNat_pos hq0.le _) (QCalculus.qGammaNat_pos hq0.le _)).le
      (mul_pos (QCalculus.qGammaNat_pos hq0.le _) (QCalculus.qGammaNat_pos hq0.le _)).le
  rw [h1, h2, h3, ofReal_sqrt_eq_cpow_half hpos]
  simp only [qGamma_nat_add_one_eq_ofReal hq0 hq1]; push_cast; rfl

/-- Specialization of `\label{sol2}` to $q = q(\alpha, \beta)$ on the admissible domain
$\alpha > 0, \beta > 0, \alpha\beta < 1$ for all $m, n, l, r \in \mathbb{N}$. -/
theorem antiNormalOrderedLadder_matrixElement_qParam {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) (m n l r : ℕ) :
    ⟪fockBasisCore m,
        (((annihilCore (qParam α β)) ^ r) * ((createCore (qParam α β)) ^ l))
          (fockBasisCore n)⟫_ℂ =
      (Real.sqrt
        ((QCalculus.qGammaNat (qParam α β) (n + l + 1) *
            QCalculus.qGammaNat (qParam α β) (n + l + 1)) /
          (QCalculus.qGammaNat (qParam α β) (n + 1) *
            QCalculus.qGammaNat (qParam α β) (n + l - r + 1))) : ℂ) *
        (if (m : ℤ) = (n : ℤ) - r + l then (1 : ℂ) else 0) :=
  antiNormalOrderedLadder_matrixElement (qParam_pos hα hβ hαβ).le m n l r

end LadderPowers

/-! ### Section 3.2: Normal-ordered monomials $:\hat{x}^l \hat{p}^r:$ and sign discrepancy -/

section NormalOrderXP

/-- The normal-ordered phase-space monomial $:\hat{x}^l \hat{p}^r:$ on `fockCore`, placing all
creation operators $\hat{b}^\dagger$ to the left of all annihilation operators $\hat{b}$ in the
binomial expansions of $\hat{x}^l = m_\alpha^{-l}(\hat{b}^\dagger + \hat{b})^l$ and
$\hat{p}^r = i^r m_\beta^{-r}(\hat{b}^\dagger - \hat{b})^r$. -/
def normalOrderXP (α β : ℝ) (l r : ℕ) : fockCore →ₗ[ℂ] fockCore :=
  ((Complex.I ^ r) * ((mAlpha α β : ℂ) ^ l * (mBeta α β : ℂ) ^ r)⁻¹) •
    ∑ s ∈ Finset.range (l + 1), ∑ t ∈ Finset.range (r + 1),
      (((-1 : ℂ) ^ (r - t)) * (Nat.choose l s : ℂ) * (Nat.choose r t : ℂ)) •
        (((createCore (qParam α β)) ^ (l - s + t)) *
          ((annihilCore (qParam α β)) ^ (s + r - t)))

/-- Defining double-sum formula for `normalOrderXP`. -/
lemma normalOrderXP_def (α β : ℝ) (l r : ℕ) :
    normalOrderXP α β l r =
      ((Complex.I ^ r) * ((mAlpha α β : ℂ) ^ l * (mBeta α β : ℂ) ^ r)⁻¹) •
        ∑ s ∈ Finset.range (l + 1), ∑ t ∈ Finset.range (r + 1),
          (((-1 : ℂ) ^ (r - t)) * (Nat.choose l s : ℂ) * (Nat.choose r t : ℂ)) •
            (((createCore (qParam α β)) ^ (l - s + t)) *
              ((annihilCore (qParam α β)) ^ (s + r - t))) := by rfl

/-- Benchmark $(l, r) = (0, 0)$: $:\hat{x}^0 \hat{p}^0: = 1$. -/
@[simp, grind =]
theorem normalOrderXP_zero_zero (α β : ℝ) : normalOrderXP α β 0 0 = 1 := by
  simp [normalOrderXP_def]

/-- Benchmark $(l, r) = (1, 0)$: $:\hat{x}^1 \hat{p}^0: = \hat{x}$. -/
@[simp, grind =]
theorem normalOrderXP_one_zero (α β : ℝ) : normalOrderXP α β 1 0 = posOpCore α β := by
  rw [normalOrderXP_def, posOpCore_def]; simp [Finset.sum_range_succ]

/-- Benchmark $(l, r) = (0, 1)$: $:\hat{x}^0 \hat{p}^1: = \hat{p}$. -/
@[simp, grind =]
theorem normalOrderXP_zero_one (α β : ℝ) : normalOrderXP α β 0 1 = momOpCore α β := by
  rw [normalOrderXP_def, momOpCore_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mul,
    Nat.sub_zero, Nat.sub_self, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
    one_smul]
  congr 1; module

/-- Benchmark $(l, r) = (1, 1)$:
$:\hat{x} \hat{p}: = \frac{i}{m_\alpha m_\beta}\big((\hat{b}^\dagger)^2 - \hat{b}^2\big)$. -/
theorem normalOrderXP_one_one (α β : ℝ) :
    normalOrderXP α β 1 1 =
      (Complex.I * (mAlpha α β * mBeta α β : ℂ)⁻¹) •
        ((createCore (qParam α β)) ^ 2 - (annihilCore (qParam α β)) ^ 2) := by
  rw [normalOrderXP_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, pow_zero,
    Nat.sub_zero, Nat.sub_self, Nat.add_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one, one_mul, one_smul]
  congr 1; module

/-- Exact Fock-basis matrix elements of `normalOrderXP` in terms of normal-ordered ladder matrix
elements. -/
theorem normalOrderXP_matrixElement (α β : ℝ) (l r m n : ℕ) :
    ⟪fockBasisCore m, normalOrderXP α β l r (fockBasisCore n)⟫_ℂ =
      ((Complex.I ^ r) * ((mAlpha α β : ℂ) ^ l * (mBeta α β : ℂ) ^ r)⁻¹) *
        ∑ s ∈ Finset.range (l + 1), ∑ t ∈ Finset.range (r + 1),
          ((-1 : ℂ) ^ (r - t) * (Nat.choose l s : ℂ) * (Nat.choose r t : ℂ)) *
            ⟪fockBasisCore m,
              (((createCore (qParam α β)) ^ (l - s + t)) *
                ((annihilCore (qParam α β)) ^ (s + r - t))) (fockBasisCore n)⟫_ℂ := by
  rw [normalOrderXP_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum]

/-- Explicit `QCalculus.qGammaNat` evaluation of $\langle m, q | :\hat{x}^l \hat{p}^r: | n, q
\rangle$ on the admissible domain $\alpha > 0, \beta > 0, \alpha\beta < 1$. -/
theorem normalOrderXP_matrixElement_qGammaNat {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) (l r m n : ℕ) :
    ⟪fockBasisCore m, normalOrderXP α β l r (fockBasisCore n)⟫_ℂ =
      ((Complex.I ^ r) * ((mAlpha α β : ℂ) ^ l * (mBeta α β : ℂ) ^ r)⁻¹) *
        ∑ s ∈ Finset.range (l + 1), ∑ t ∈ Finset.range (r + 1),
          ((-1 : ℂ) ^ (r - t) * (Nat.choose l s : ℂ) * (Nat.choose r t : ℂ)) *
            if s + r - t ≤ n ∧ m = n - (s + r - t) + (l - s + t) then
              (Real.sqrt
                ((QCalculus.qGammaNat (qParam α β) (n + 1) *
                    QCalculus.qGammaNat (qParam α β) (n - (s + r - t) + (l - s + t) + 1)) /
                  (QCalculus.qGammaNat (qParam α β) (n - (s + r - t) + 1) *
                    QCalculus.qGammaNat (qParam α β) (n - (s + r - t) + 1))) : ℂ)
            else 0 := by
  rw [normalOrderXP_matrixElement]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [normalOrderedLadder_matrixElement_qParam hα hβ hαβ]

/-- The literal unsigned double sum printed on the right-hand side of line 581, omitting the
binomial sign $(-1)^{r - t}$. -/
def unsignedNormalOrderSum (α β : ℝ) (l r m n : ℕ) : ℂ :=
  ((Complex.I ^ r) * ((mAlpha α β : ℂ) ^ l * (mBeta α β : ℂ) ^ r)⁻¹) *
    ∑ s ∈ Finset.range (l + 1), ∑ t ∈ Finset.range (r + 1),
      ((Nat.choose l s : ℂ) * (Nat.choose r t : ℂ)) *
        ⟪fockBasisCore m,
          (((createCore (qParam α β)) ^ (l - s + t)) *
            ((annihilCore (qParam α β)) ^ (s + r - t))) (fockBasisCore n)⟫_ℂ

/-- Defining double-sum formula for `unsignedNormalOrderSum`. -/
lemma unsignedNormalOrderSum_def (α β : ℝ) (l r m n : ℕ) :
    unsignedNormalOrderSum α β l r m n =
      ((Complex.I ^ r) * ((mAlpha α β : ℂ) ^ l * (mBeta α β : ℂ) ^ r)⁻¹) *
        ∑ s ∈ Finset.range (l + 1), ∑ t ∈ Finset.range (r + 1),
          ((Nat.choose l s : ℂ) * (Nat.choose r t : ℂ)) *
            ⟪fockBasisCore m,
              (((createCore (qParam α β)) ^ (l - s + t)) *
                ((annihilCore (qParam α β)) ^ (s + r - t))) (fockBasisCore n)⟫_ℂ := by rfl

/-- **Disproof of the unsigned normal-ordering formula (line 581)**: on the admissible domain
$\alpha > 0, \beta > 0, \alpha\beta < 1$, at $l = 0, r = 1, m = 0, n = 1$ (where
$:\hat{x}^0 \hat{p}^1: = \hat{p}$), $\langle 0, q | \hat{p} | 1, q \rangle = -i m_\beta^{-1}$
whereas `unsignedNormalOrderSum` evaluates to $+i m_\beta^{-1} \ne -i m_\beta^{-1}$. -/
theorem unsignedNormalOrderSum_zero_one_ne_momOpCore {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) :
    ⟪fockBasisCore 0, momOpCore α β (fockBasisCore 1)⟫_ℂ =
        -Complex.I * (mBeta α β : ℂ)⁻¹ ∧
      unsignedNormalOrderSum α β 0 1 0 1 = Complex.I * (mBeta α β : ℂ)⁻¹ ∧
      unsignedNormalOrderSum α β 0 1 0 1 ≠
        ⟪fockBasisCore 0, momOpCore α β (fockBasisCore 1)⟫_ℂ := by
  have hq : 0 ≤ qParam α β := (qParam_pos hα hβ hαβ).le
  have hm : ⟪fockBasisCore 0, momOpCore α β (fockBasisCore 1)⟫_ℂ =
      -Complex.I * (mBeta α β : ℂ)⁻¹ := by rw [momOpCore_matrixElement]; simp
  have hu : unsignedNormalOrderSum α β 0 1 0 1 = Complex.I * (mBeta α β : ℂ)⁻¹ := by
    rw [unsignedNormalOrderSum_def, Finset.sum_range_one, Finset.sum_range_succ,
      Finset.sum_range_one, normalOrderedLadder_matrixElement hq 0 1 0 1,
      normalOrderedLadder_matrixElement hq 0 1 1 0]
    simp [QCalculus.qGammaNat_succ]
  refine ⟨hm, hu, ?_⟩
  rw [hu, hm]
  intro heq
  have hmb : (mBeta α β : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (mBeta_pos hα hβ hαβ).ne')
  have him : (1 : ℝ) = -1 := by simpa using congrArg Complex.im (mul_right_cancel₀ hmb heq)
  norm_num at him

/-- Concrete witness at $\alpha = \beta = \frac{1}{2}$ ($q = 3$, $m_\alpha = m_\beta = 1$):
$\langle 0, 3 | :\hat{x}^0 \hat{p}^1: | 1, 3 \rangle = -i$ whereas the unsigned sum gives $+i \ne
-i$. -/
theorem erratum4_witness_half_half :
    ⟪fockBasisCore 0, normalOrderXP (1 / 2) (1 / 2) 0 1 (fockBasisCore 1)⟫_ℂ = -Complex.I ∧
      unsignedNormalOrderSum (1 / 2) (1 / 2) 0 1 0 1 = Complex.I ∧
      unsignedNormalOrderSum (1 / 2) (1 / 2) 0 1 0 1 ≠
        ⟪fockBasisCore 0, normalOrderXP (1 / 2) (1 / 2) 0 1 (fockBasisCore 1)⟫_ℂ := by
  obtain ⟨hm, hu, hne⟩ :=
    unsignedNormalOrderSum_zero_one_ne_momOpCore (α := 1 / 2) (β := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  rw [normalOrderXP_zero_one]
  exact ⟨by rw [hm, mBeta_half_half]; simp, by rw [hu, mBeta_half_half]; simp, hne⟩

end NormalOrderXP

end Papers.arxiv_1211_0308

end

end
