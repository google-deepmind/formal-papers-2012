module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Hassan
   Jolany, Yuan He, "Identities involving q-Genocchi numbers and polynomials", arXiv:1210.0847,
   https://arxiv.org/abs/1210.0847. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1210_0847.Preliminaries

/-!
# Algebraic Identities for $q$-Genocchi Numbers and Polynomials

Formalization of Section 2 of Serkan Araci, Mehmet Acikgoz, Hassan Jolany, and Yuan He,
*"Identities involving $q$-Genocchi numbers and polynomials"* (`arXiv:1210.0847`, compiled
`main.tex` before `\end{document}`): Appell binomial addition over
arbitrary fields $F$, binomial-divided identities, $y \mapsto -y$ reflections, even-index
parity-cancellation sums, the $y = 1$ specialization and $q$-difference equation for $1 + q \neq 0$,
closed forms, $q = 1$ specializations via `Polynomial.genocchi`, and $q \to 1$ limits in normed
$\mathbb{Q}$-fields.

## Main declarations

- `aeval_qGenocchiPoly_add`, `qGenocchiPoly_comp_add`, `qGenocchiPoly_comp_X_add_C`,
  `eval_qGenocchiPoly_add`, `eval_qGenocchiPoly_add_sub_Icc`,
  `eval_qGenocchiPoly_sum_choose_div_add`, `eval_qGenocchiPoly_sum_choose_div_sub`,
  `eval_qGenocchiPoly_sum_choose_mul_neg_one_pow_div`,
  `eval_qGenocchiPoly_sum_choose_two_mul_div`, `eval_qGenocchiPoly_sum_Icc_two`,
  `eval_qGenocchiPoly_div_eq_sum_add_one_div_two`, `q_mul_sum_choose_div_eval_qGenocchiPoly`,
  `q_mul_eval_qGenocchiPoly_add_one_add`, `eval_qGenocchiPoly_sum_choose_div`,
  `eval_qGenocchiPoly_sum_choose_two_mul_div_eq`,
  `eval_qGenocchiPoly_sum_choose_two_mul_add_one_div_eq`, `aeval_genocchi_sum_choose_div`,
  `aeval_genocchi_sum_choose_two_mul_even_div`, `aeval_genocchi_sum_choose_two_mul_odd_div`,
  `tendsto_eval_qGenocchiPoly_one`, `tendsto_q_one_sum_choose_div`,
  `tendsto_q_one_sum_choose_two_mul_even_div`, `tendsto_q_one_sum_choose_two_mul_odd_div`

## Source correspondence (`main.tex`, ll. 377–641)

- Thm. 1 / `(101)` & $k \ge 2$ shift: `aeval_qGenocchiPoly_add`, `qGenocchiPoly_comp_add`,
  `qGenocchiPoly_comp_X_add_C`, `qGenocchiPoly_comp_C_add_X`, `eval_qGenocchiPoly_add`,
  `eval_qGenocchiPoly_add_sub_succ_succ`, `qGenocchiPoly_comp_X_add_C_sub`,
  `eval_qGenocchiPoly_add_sub_Icc`, `eval_qGenocchiPoly_add_sub_Icc_qInt`
- Thm. 2 / `(102)` & `(103)`–`(104)`: `eval_qGenocchiPoly_sum_choose_div_add`,
  `qGenocchiPoly_sum_choose_div_comp_X_add_C`, `eval_qGenocchiPoly_sum_choose_div_sub`,
  `qGenocchiPoly_sum_choose_div_comp_X_sub_C`, `eval_qGenocchiPoly_sum_choose_mul_neg_one_pow_div`,
  `qGenocchiPoly_sum_choose_mul_neg_one_pow_div`
- Thm. 3 / `(105)`, repaired `(106)`, & Thm. 4 / `(107)`:
  `eval_qGenocchiPoly_sum_choose_two_mul_div`, `qGenocchiPoly_sum_choose_two_mul_div`,
  `eval_qGenocchiPoly_sum_Icc_two`, `qGenocchiPoly_sum_Icc_two`,
  `eval_qGenocchiPoly_div_eq_sum_add_one_div_two`, `qGenocchiPoly_div_eq_sum_add_one_div_two`
- `(109)`–`(110)`, Thm. 5 / `(111)`, & Cor. 1: `q_mul_sum_choose_div_eval_qGenocchiPoly`,
  `q_mul_sum_choose_div_qGenocchiPoly`, `q_mul_eval_qGenocchiPoly_add_one_add`,
  `q_mul_qGenocchiPoly_comp_X_add_one_add`, `q_mul_eval_qGenocchiPoly_add_sub_one`,
  `q_mul_eval_qGenocchiPoly_add_one_add_nat`, `eval_qGenocchiPoly_sum_choose_div`,
  `eval_qGenocchiPoly_sum_choose_div_qInt`, `qGenocchiPoly_sum_choose_div`,
  `aeval_genocchi_sum_choose_div`, `genocchi_sum_choose_div`, `tendsto_q_one_sum_choose_div`
- Repaired `(112)`, Thm. 6 / `(113)`, & Cor. 2 / `(114)`:
  `eval_qGenocchiPoly_sum_choose_two_mul_div_one`,
  `eval_qGenocchiPoly_sum_choose_two_mul_div_eq_split`,
  `eval_qGenocchiPoly_sum_choose_two_mul_div_eq`, `qGenocchiPoly_sum_choose_two_mul_div_eq`,
  `aeval_genocchi_sum_choose_two_mul_even_div`, `genocchi_sum_choose_two_mul_even_div`,
  `tendsto_q_one_sum_choose_two_mul_even_div`
- Repaired Thm. 7 & Cor. 3: `eval_qGenocchiPoly_sum_choose_two_mul_add_one_div_one`,
  `eval_qGenocchiPoly_sum_choose_two_mul_add_one_div_eq`,
  `qGenocchiPoly_sum_choose_two_mul_add_one_div_eq`, `aeval_genocchi_sum_choose_two_mul_odd_div`,
  `genocchi_sum_choose_two_mul_odd_div`, `tendsto_q_one_sum_choose_two_mul_odd_div`

## Formalization Notes

- Eq. `(106)` (`main.tex`, ll. 460–465) prints $\binom{n}{k}$ inside $\sum_{k=2}^n$; reindexing
  Eq. `(104)` gives $\binom{n-2}{k-2}$ for $n \ge 2$.
- Eq. `(112)`, Thm. 6 / `(113)`, and Cor. 2 / `(114)` (`main.tex`, ll. 544–593) use $2(n+2)x^{n+1}$
  instead of $2(2n+2)x^{2n+1}$ from `(110)` and drop $1/q$ on $x^{2n+1}$; the repaired leading
  terms are $\frac{2x^{2n+1}}{q(2n+1)} + \frac{2(x-1)^{2n+1}}{2n+1}$ (and $\frac{2x^{2n+1}}{2n+1}
  + \frac{2(x-1)^{2n+1}}{2n+1}$ at $q = 1$).
- Preceding Thm. 7 (`main.tex`, ll. 597–623), subtracting $G_{2n+3,q}(x) + G_{2n+3,q}(x-1)$
  instead of $q G_{2n+3,q}(x) + G_{2n+3,q}(x-1)$ yields $(q - 1)/q$ instead of $(q^2 - 1)/q$, and
  Thm. 7 prints denominator $(2n+3)(n+1)$ instead of $(2n+3)(2n+2)$.
- Cor. 3 (`main.tex`, ll. 628–641) keeps subscript $G_{2k+2,q}(x)$ under $q \to 1$; the limit
  holds for $G_{2k+2}(x)$.
-/

@[expose] public section

open Finset
open scoped Polynomial

namespace Papers.arxiv_1210_0847

private lemma qInt_two_eq_one_add {A : Type*} [Semiring A] (q : A) :
    QAnalogue.qInt q 2 = 1 + q := by
  rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one]

private lemma poly_funext {F : Type*} [Field F] [CharZero F] {P Q : F[X]}
    (h : ∀ x : F, P.eval x = Q.eval x) : P = Q :=
  have : Infinite F := Infinite.of_injective Nat.cast Nat.cast_injective
  Polynomial.funext h

private lemma charZero_of_algebra_rat {F : Type*} [Field F] [Algebra ℚ F] : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap ℚ F).injective

private lemma one_add_one_ne_zero {F : Type*} [Field F] [CharZero F] : (1 + (1 : F)) ≠ 0 := by
  rw [one_add_one_eq_two]; exact two_ne_zero

private lemma nat_succ_cast_ne_zero {F : Type*} [Field F] [CharZero F] (k : ℕ) :
    ((k + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)

/-! ### 1. Appell addition and shifted binomial decomposition -/

section AppellAddition

variable {F : Type*} [Field F]

/-- Algebra-valued Appell binomial addition formula for $q$-Genocchi polynomials in $A$. -/
theorem aeval_qGenocchiPoly_add {A : Type*} [CommSemiring A] [Algebra F A] (q : F) (x y : A)
    (n : ℕ) :
    Polynomial.aeval (x + y) (qGenocchiPoly q n) = ∑ k ∈ range (n + 1),
      (n.choose k : A) * Polynomial.aeval x (qGenocchiPoly q k) * y ^ (n - k) := by
  simp_rw [qGenocchiPoly_eq_sum_sub, map_sum, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X, add_pow, Finset.mul_sum, Finset.sum_mul]
  rw [sum_sigma', sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
    (fun ⟨l, j⟩ h ↦ by simp only [mem_sigma, mem_range] at h ⊢; omega)
    (fun ⟨l₁, j₁⟩ _ ⟨l₂, j₂⟩ _ h ↦ by simp only [Sigma.mk.inj_iff, heq_eq_eq] at h ⊢; omega)
    (fun ⟨k, l⟩ h ↦ by simp only [mem_sigma, mem_range] at h; exact ⟨⟨l, k - l⟩,
      by simp only [mem_sigma, mem_range]; omega, Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)⟩)
    fun ⟨l, j⟩ h ↦ ?_
  simp only [mem_sigma, mem_range] at h; dsimp only
  have hnat := (Nat.choose_mul (n := n) (Nat.le_add_right l j)).symm
  rw [show l + j - l = j by omega] at hnat
  have hch : (n.choose l : A) * ((n - l).choose j : A) =
      (n.choose (l + j) : A) * ((l + j).choose l : A) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
  rw [show n - l - j = n - (l + j) by omega, show l + j - l = j by omega]; simp only [map_natCast]
  calc (n.choose l : A) * algebraMap F A (qGenocchiNumber q l) *
        (x ^ j * y ^ (n - (l + j)) * ((n - l).choose j : A))
      = ((n.choose l : A) * ((n - l).choose j : A)) *
          algebraMap F A (qGenocchiNumber q l) * (x ^ j * y ^ (n - (l + j))) := by ring
    _ = _ := by rw [hch]; ring

private lemma aeval_poly_eq_comp (P R : F[X]) : Polynomial.aeval P R = R.comp P := by
  induction R using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, Polynomial.add_comp, hf, hg]
  | monomial n a => simp only [Polynomial.aeval_monomial, Polynomial.monomial_comp]; rfl

/-- General polynomial Appell addition formula in $F[X]$. -/
theorem qGenocchiPoly_comp_add (q : F) (P Q : F[X]) (n : ℕ) :
    (qGenocchiPoly q n).comp (P + Q) = ∑ k ∈ range (n + 1),
      Polynomial.C (n.choose k : F) * (qGenocchiPoly q k).comp P * Q ^ (n - k) := by
  simpa only [aeval_poly_eq_comp, Polynomial.C_eq_natCast] using
    aeval_qGenocchiPoly_add (A := F[X]) q P Q n

/-- Appell binomial translation identity in $F[X]$. -/
theorem qGenocchiPoly_comp_X_add_C (q y : F) (n : ℕ) :
    (qGenocchiPoly q n).comp (Polynomial.X + Polynomial.C y) =
      ∑ k ∈ range (n + 1), Polynomial.C ((n.choose k : F) * y ^ (n - k)) * qGenocchiPoly q k := by
  rw [qGenocchiPoly_comp_add]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.comp_X, ← Polynomial.C_pow, Polynomial.C_mul]; ring

/-- Commuted Appell translation identity in $F[X]$. -/
theorem qGenocchiPoly_comp_C_add_X (q y : F) (n : ℕ) :
    (qGenocchiPoly q n).comp (Polynomial.C y + Polynomial.X) =
      ∑ k ∈ range (n + 1), Polynomial.C ((n.choose k : F) * y ^ (n - k)) * qGenocchiPoly q k := by
  rw [add_comm (Polynomial.C y) Polynomial.X, qGenocchiPoly_comp_X_add_C]

/-- Pointwise Appell binomial addition formula:
$G_{n, q}(x + y) = \sum_{k=0}^n \binom{n}{k} G_{k, q}(x) y^{n-k}$. -/
theorem eval_qGenocchiPoly_add (q x y : F) (n : ℕ) :
    (qGenocchiPoly q n).eval (x + y) =
      ∑ k ∈ range (n + 1), (n.choose k : F) * (qGenocchiPoly q k).eval x * y ^ (n - k) := by
  simpa only [Polynomial.coe_aeval_eq_eval, Nat.cast_id] using
    aeval_qGenocchiPoly_add (A := F) q x y n

/-- Shifted Appell addition at index $n + 2$ after removing the $k = 0, 1$ terms. -/
theorem eval_qGenocchiPoly_add_sub_succ_succ (q x y : F) (n : ℕ) :
    (qGenocchiPoly q (n + 2)).eval (x + y) - (2 / (1 + q)) * ((n + 2 : ℕ) : F) * y ^ (n + 1) =
      ∑ k ∈ range (n + 1), ((n + 2).choose (k + 2) : F) * (qGenocchiPoly q (k + 2)).eval x *
        y ^ (n - k) := by
  rw [eval_qGenocchiPoly_add, sum_range_succ', sum_range_succ', qGenocchiPoly_zero,
    Polynomial.eval_zero, mul_zero, zero_mul, add_zero, qGenocchiPoly_one, Polynomial.eval_C,
    Nat.choose_one_right, show n + 2 - (0 + 1) = n + 1 by omega]
  simp only [show ∀ k : ℕ, k + 1 + 1 = k + 2 by omega,
    show ∀ k : ℕ, n + 2 - (k + 2) = n - k by omega]
  rw [sub_eq_iff_eq_add]; ring

private lemma sum_Icc_two_add_two {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    ∑ k ∈ Icc 2 (r + 2), f k = ∑ k ∈ range (r + 1), f (k + 2) :=
  Finset.sum_bij (fun k _ ↦ k - 2) (fun k hk ↦ by rw [mem_Icc] at hk; rw [mem_range]; omega)
    (fun a ha b hb hab ↦ by rw [mem_Icc] at ha hb; omega)
    (fun k hk ↦ ⟨k + 2, mem_Icc.mpr ⟨by omega, by rw [mem_range] at hk; omega⟩, by omega⟩)
    fun k hk ↦ by rw [mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1]

/-- Polynomial shifted Appell identity after subtracting the linear $k = 1$ term. -/
theorem qGenocchiPoly_comp_X_add_C_sub (q y : F) (n : ℕ) :
    (qGenocchiPoly q n).comp (Polynomial.X + Polynomial.C y) -
        Polynomial.C ((2 / (1 + q)) * (n : F) * y ^ (n - 1)) =
      ∑ k ∈ Icc 2 n, Polynomial.C ((n.choose k : F) * y ^ (n - k)) * qGenocchiPoly q k := by
  cases n with
  | zero => simp
  | succ m => cases m with
    | zero => simp
    | succ r =>
      rw [qGenocchiPoly_comp_X_add_C, sum_range_succ', sum_range_succ', sum_Icc_two_add_two,
        zero_add, qGenocchiPoly_zero, mul_zero, add_zero, qGenocchiPoly_one, Nat.choose_one_right,
        Nat.add_sub_cancel, ← Polynomial.C_mul, show ((r + 2 : ℕ) : F) * y ^ (r + 1) *
          (2 / (1 + q)) = (2 / (1 + q)) * ((r + 2 : ℕ) : F) * y ^ (r + 1) by ring,
        add_sub_cancel_right]

/-- Pointwise shifted Appell identity over $k \in [2, n]$. -/
theorem eval_qGenocchiPoly_add_sub_Icc (q x y : F) (n : ℕ) :
    (qGenocchiPoly q n).eval (x + y) - (2 / (1 + q)) * (n : F) * y ^ (n - 1) =
      ∑ k ∈ Icc 2 n, (n.choose k : F) * (qGenocchiPoly q k).eval x * y ^ (n - k) := by
  have h := congr_arg (Polynomial.eval x) (qGenocchiPoly_comp_X_add_C_sub q y n)
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul] at h
  rw [h]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Pointwise shifted Appell identity over $k \in [2, n]$ written with $[2]_q = 1 + q$. -/
theorem eval_qGenocchiPoly_add_sub_Icc_qInt (q x y : F) (n : ℕ) :
    (qGenocchiPoly q n).eval (x + y) - (2 / QAnalogue.qInt q 2) * (n : F) * y ^ (n - 1) =
      ∑ k ∈ Icc 2 n, (n.choose k : F) * (qGenocchiPoly q k).eval x * y ^ (n - k) := by
  rw [qInt_two_eq_one_add]; exact eval_qGenocchiPoly_add_sub_Icc q x y n

end AppellAddition

/-! ### 2. Binomial-divided identities and parity cancellation sums -/

section BinomialDividedIdentities

variable {F : Type*} [Field F] [CharZero F]

private lemma choose_div_add_two_mul_add_one (n k : ℕ) :
    (n.choose k : F) / (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) =
      ((n + 2).choose (k + 2) : F) / (((n + 2 : ℕ) : F) * ((n + 1 : ℕ) : F)) := by
  have hk1 := nat_succ_cast_ne_zero (F := F) k
  have hk2 := nat_succ_cast_ne_zero (F := F) (k + 1)
  have hn1 := nat_succ_cast_ne_zero (F := F) n
  have hn2 := nat_succ_cast_ne_zero (F := F) (n + 1)
  rw [div_eq_div_iff (mul_ne_zero hk2 hk1) (mul_ne_zero hn2 hn1)]
  have hnat : n.choose k * ((n + 2) * (n + 1)) = (n + 2).choose (k + 2) * ((k + 2) * (k + 1)) := by
    calc n.choose k * ((n + 2) * (n + 1)) = (n + 2) * ((n + 1) * n.choose k) := by ring
      _ = (n + 2) * ((n + 1).choose (k + 1) * (k + 1)) := by rw [Nat.add_one_mul_choose_eq]
      _ = ((n + 2).choose (k + 2) * (k + 2)) * (k + 1) := by
          rw [← mul_assoc, Nat.add_one_mul_choose_eq]
      _ = (n + 2).choose (k + 2) * ((k + 2) * (k + 1)) := by ring
  exact_mod_cast hnat

private lemma sum_range_one_add_neg_one_pow_mul {M : Type*} [Ring M] (n : ℕ) (g : ℕ → M) :
    ∑ k ∈ range (n + 1), (1 + (-1 : M) ^ k) * g k =
      ∑ k ∈ range (n / 2 + 1), (2 : M) * g (2 * k) := by
  induction n with
  | zero => simp [one_add_one_eq_two]
  | succ m ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show (r + r + 1) / 2 = r by omega, show (r + r) / 2 = r by omega, pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, pow_one, one_mul, add_neg_cancel, zero_mul, add_zero]
    · rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1) / 2 = r by omega]
      conv_rhs => rw [sum_range_succ]
      rw [show (-1 : M) ^ (2 * r + 1 + 1) = 1 by
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul, neg_one_sq, one_pow],
        one_add_one_eq_two, show 2 * (r + 1) = 2 * r + 1 + 1 by omega]

private lemma neg_one_pow_sub_eq_mul {M : Type*} [CommRing M] {k n : ℕ} (hkn : k ≤ n) :
    (-1 : M) ^ (n - k) = (-1 : M) ^ n * (-1 : M) ^ k := by
  have h1 : (-1 : M) ^ n = (-1 : M) ^ (n - k) * (-1 : M) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  calc (-1 : M) ^ (n - k) = (-1 : M) ^ (n - k) * ((-1 : M) ^ k * (-1 : M) ^ k) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (-1 : M) ^ n * (-1 : M) ^ k := by linear_combination -((-1 : M) ^ k) * h1

/-- Pointwise binomial-divided translation identity:
$\sum_{k=0}^n \frac{\binom{n}{k}}{(k+2)(k+1)} G_{k+2, q}(x) y^{n-k} =
\frac{G_{n+2, q}(x+y) - \frac{2}{1+q}(n+2) y^{n+1}}{(n+2)(n+1)}$. -/
theorem eval_qGenocchiPoly_sum_choose_div_add (q x y : F) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : F) / (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) *
        (qGenocchiPoly q (k + 2)).eval x * y ^ (n - k) =
      ((qGenocchiPoly q (n + 2)).eval (x + y) - (2 / (1 + q)) * ((n + 2 : ℕ) : F) * y ^ (n + 1)) /
        (((n + 2 : ℕ) : F) * ((n + 1 : ℕ) : F)) := by
  rw [show ∑ k ∈ range (n + 1), (n.choose k : F) / (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) *
      (qGenocchiPoly q (k + 2)).eval x * y ^ (n - k) = (∑ k ∈ range (n + 1),
      ((n + 2).choose (k + 2) : F) * (qGenocchiPoly q (k + 2)).eval x * y ^ (n - k)) /
      (((n + 2 : ℕ) : F) * ((n + 1 : ℕ) : F)) from by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [choose_div_add_two_mul_add_one (F := F) n k]; ring, eval_qGenocchiPoly_add_sub_succ_succ]

/-- Polynomial binomial-divided translation identity in $F[X]$. -/
theorem qGenocchiPoly_sum_choose_div_comp_X_add_C (q y : F) (n : ℕ) :
    ∑ k ∈ range (n + 1), Polynomial.C ((n.choose k : F) /
        (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) * y ^ (n - k)) * qGenocchiPoly q (k + 2) =
      Polynomial.C ((((n + 2 : ℕ) : F) * ((n + 1 : ℕ) : F))⁻¹) *
        ((qGenocchiPoly q (n + 2)).comp (Polynomial.X + Polynomial.C y) -
          Polynomial.C ((2 / (1 + q)) * ((n + 2 : ℕ) : F) * y ^ (n + 1))) :=
  poly_funext fun x ↦ by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    simp_rw [mul_right_comm _ (y ^ _) _]; rw [eval_qGenocchiPoly_sum_choose_div_add]; ring

/-- Pointwise reflected binomial-divided translation identity under $y \mapsto -y$. -/
theorem eval_qGenocchiPoly_sum_choose_div_sub (q x y : F) (n : ℕ) :
    ((qGenocchiPoly q (n + 2)).eval (x - y) -
        (2 / (1 + q)) * ((n + 2 : ℕ) : F) * (-1 : F) ^ (n + 1) * y ^ (n + 1)) /
        (((n + 2 : ℕ) : F) * ((n + 1 : ℕ) : F)) =
      ∑ k ∈ range (n + 1), (n.choose k : F) * (-1 : F) ^ (n - k) /
        (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) * (qGenocchiPoly q (k + 2)).eval x *
        y ^ (n - k) := by
  have h := (eval_qGenocchiPoly_sum_choose_div_add q x (-y) n).symm
  simp_rw [← sub_eq_add_neg, neg_eq_neg_one_mul y, mul_pow] at h
  rw [show ((qGenocchiPoly q (n + 2)).eval (x - y) - 2 / (1 + q) * ((n + 2 : ℕ) : F) *
      (-1 : F) ^ (n + 1) * y ^ (n + 1)) / (((n + 2 : ℕ) : F) * ((n + 1 : ℕ) : F)) =
      ((qGenocchiPoly q (n + 2)).eval (x - y) - 2 / (1 + q) * ((n + 2 : ℕ) : F) *
      ((-1 : F) ^ (n + 1) * y ^ (n + 1))) / (((n + 2 : ℕ) : F) * ((n + 1 : ℕ) : F)) by ring, h]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Polynomial reflected binomial-divided translation identity under $y \mapsto -y$. -/
theorem qGenocchiPoly_sum_choose_div_comp_X_sub_C (q y : F) (n : ℕ) :
    Polynomial.C ((((n + 2 : ℕ) : F) * ((n + 1 : ℕ) : F))⁻¹) *
        ((qGenocchiPoly q (n + 2)).comp (Polynomial.X - Polynomial.C y) -
          Polynomial.C ((2 / (1 + q)) * ((n + 2 : ℕ) : F) * (-1 : F) ^ (n + 1) * y ^ (n + 1))) =
      ∑ k ∈ range (n + 1), Polynomial.C ((n.choose k : F) * (-1 : F) ^ (n - k) /
        (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) * y ^ (n - k)) * qGenocchiPoly q (k + 2) :=
  poly_funext fun x ↦ by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X]
    simp_rw [mul_right_comm _ (y ^ _) _]; rw [← eval_qGenocchiPoly_sum_choose_div_sub]; ring

/-- Pointwise alternating binomial-divided identity with factor $(-1)^k$. -/
theorem eval_qGenocchiPoly_sum_choose_mul_neg_one_pow_div (q x y : F) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : F) * (-1 : F) ^ k /
        (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) * (qGenocchiPoly q (k + 2)).eval x * y ^ (n - k) =
      ((-1 : F) ^ n * (qGenocchiPoly q (n + 2)).eval (x - y) +
          (2 / (1 + q)) * ((n + 2 : ℕ) : F) * y ^ (n + 1)) /
        (((n + 1 : ℕ) : F) * ((n + 2 : ℕ) : F)) := by
  have h := congr_arg ((-1 : F) ^ n * ·) (eval_qGenocchiPoly_sum_choose_div_sub q x y n)
  have hsq : (-1 : F) ^ n * (-1 : F) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsign : (-1 : F) ^ n * (-1 : F) ^ (n + 1) = -1 := by rw [pow_succ, ← mul_assoc, hsq, one_mul]
  rw [Finset.mul_sum, show ∑ k ∈ range (n + 1), (-1 : F) ^ n * ((n.choose k : F) *
      (-1 : F) ^ (n - k) / (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) *
      (qGenocchiPoly q (k + 2)).eval x * y ^ (n - k)) = ∑ k ∈ range (n + 1), (n.choose k : F) *
      (-1 : F) ^ k / (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) *
      (qGenocchiPoly q (k + 2)).eval x * y ^ (n - k) from Finset.sum_congr rfl fun k hk ↦ by
    rw [neg_one_pow_sub_eq_mul (M := F) (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    linear_combination ((n.choose k : F) * (-1 : F) ^ k / (((k + 2 : ℕ) : F) *
      ((k + 1 : ℕ) : F)) * (qGenocchiPoly q (k + 2)).eval x * y ^ (n - k)) * hsq] at h
  rw [← h]; linear_combination -((2 / (1 + q) * ((n + 2 : ℕ) : F) * y ^ (n + 1)) /
    (((n + 1 : ℕ) : F) * ((n + 2 : ℕ) : F))) * hsign

/-- Alternating polynomial binomial-divided identity with factor $(-1)^k$. -/
theorem qGenocchiPoly_sum_choose_mul_neg_one_pow_div (q y : F) (n : ℕ) :
    ∑ k ∈ range (n + 1), Polynomial.C ((n.choose k : F) * (-1 : F) ^ k /
        (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) * y ^ (n - k)) * qGenocchiPoly q (k + 2) =
      Polynomial.C ((((n + 1 : ℕ) : F) * ((n + 2 : ℕ) : F))⁻¹) *
        (Polynomial.C ((-1 : F) ^ n) *
            (qGenocchiPoly q (n + 2)).comp (Polynomial.X - Polynomial.C y) +
          Polynomial.C ((2 / (1 + q)) * ((n + 2 : ℕ) : F) * y ^ (n + 1))) :=
  poly_funext fun x ↦ by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
    simp_rw [mul_right_comm _ (y ^ _) _]
    rw [eval_qGenocchiPoly_sum_choose_mul_neg_one_pow_div]; ring

/-- Pointwise even-index parity-cancellation identity up to $\lfloor n / 2 \rfloor$. -/
theorem eval_qGenocchiPoly_sum_choose_two_mul_div (q x y : F) (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) * (qGenocchiPoly q (2 * k + 2)).eval x *
        y ^ (n - 2 * k) =
      ((-1 : F) ^ n * (qGenocchiPoly q (n + 2)).eval (x - y) +
          (qGenocchiPoly q (n + 2)).eval (x + y)) /
        (((n + 1 : ℕ) : F) * ((n + 2 : ℕ) : F)) := by
  have hadd := congr_arg₂ (· + ·) (eval_qGenocchiPoly_sum_choose_div_add q x y n)
    (eval_qGenocchiPoly_sum_choose_mul_neg_one_pow_div q x y n)
  rw [← Finset.sum_add_distrib, show ∑ k ∈ range (n + 1), ((n.choose k : F) /
      (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) * (qGenocchiPoly q (k + 2)).eval x * y ^ (n - k) +
      (n.choose k : F) * (-1 : F) ^ k / (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) *
      (qGenocchiPoly q (k + 2)).eval x * y ^ (n - k)) = ∑ k ∈ range (n + 1), (1 + (-1 : F) ^ k) *
      ((n.choose k : F) / (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) *
      (qGenocchiPoly q (k + 2)).eval x * y ^ (n - k)) from Finset.sum_congr rfl fun k _ ↦ by ring,
    sum_range_one_add_neg_one_pow_mul, show ∑ k ∈ range (n / 2 + 1), 2 * ((n.choose (2 * k) : F) /
      (((2 * k + 2 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) * (qGenocchiPoly q (2 * k + 2)).eval x *
      y ^ (n - 2 * k)) = ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : F) / (((k + 1 : ℕ) : F) *
      ((2 * k + 1 : ℕ) : F)) * (qGenocchiPoly q (2 * k + 2)).eval x * y ^ (n - 2 * k) from
      Finset.sum_congr rfl fun k _ ↦ by
        have hk1 := nat_succ_cast_ne_zero (F := F) k
        have h2k1 := nat_succ_cast_ne_zero (F := F) (2 * k)
        rw [show ((2 * k + 2 : ℕ) : F) = 2 * ((k + 1 : ℕ) : F) by push_cast; ring]
        field_simp [hk1, h2k1]] at hadd
  rw [hadd, mul_comm ((n + 2 : ℕ) : F) ((n + 1 : ℕ) : F)]; ring

/-- Polynomial even-index parity-cancellation sum up to $\lfloor n / 2 \rfloor$. -/
theorem qGenocchiPoly_sum_choose_two_mul_div (q y : F) (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1), Polynomial.C ((n.choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) * y ^ (n - 2 * k)) *
        qGenocchiPoly q (2 * k + 2) =
      Polynomial.C ((((n + 1 : ℕ) : F) * ((n + 2 : ℕ) : F))⁻¹) *
        (Polynomial.C ((-1 : F) ^ n) *
            (qGenocchiPoly q (n + 2)).comp (Polynomial.X - Polynomial.C y) +
          (qGenocchiPoly q (n + 2)).comp (Polynomial.X + Polynomial.C y)) :=
  poly_funext fun x ↦ by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
    simp_rw [mul_right_comm _ (y ^ _) _]; rw [eval_qGenocchiPoly_sum_choose_two_mul_div]; ring

/-- Repaired alternating pointwise sum over $[2, n]$ for $n \ge 2$ with $\binom{n-2}{k-2}$. -/
theorem eval_qGenocchiPoly_sum_Icc_two (q x y : F) {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Icc 2 n, ((n - 2).choose (k - 2) : F) * (-1 : F) ^ k / ((k : F) * ((k - 1 : ℕ) : F)) *
        (qGenocchiPoly q k).eval x * y ^ (n - k) =
      ((-1 : F) ^ n * (qGenocchiPoly q n).eval (x - y) + (2 / (1 + q)) * (n : F) * y ^ (n - 1)) /
        ((n : F) * ((n - 1 : ℕ) : F)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega,
    show (-1 : F) ^ (m + 2) = (-1 : F) ^ m by rw [pow_add, neg_one_sq, mul_one],
    sum_Icc_two_add_two, mul_comm ((m + 2 : ℕ) : F),
    ← eval_qGenocchiPoly_sum_choose_mul_neg_one_pow_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, Nat.add_sub_add_right, pow_add,
    neg_one_sq, mul_one]

/-- Repaired alternating polynomial sum over $[2, n]$ for $n \ge 2$ with $\binom{n-2}{k-2}$. -/
theorem qGenocchiPoly_sum_Icc_two (q y : F) {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Icc 2 n, Polynomial.C (((n - 2).choose (k - 2) : F) * (-1 : F) ^ k /
        ((k : F) * ((k - 1 : ℕ) : F)) * y ^ (n - k)) * qGenocchiPoly q k =
      Polynomial.C (((n : F) * ((n - 1 : ℕ) : F))⁻¹) *
        (Polynomial.C ((-1 : F) ^ n) * (qGenocchiPoly q n).comp (Polynomial.X - Polynomial.C y) +
          Polynomial.C ((2 / (1 + q)) * (n : F) * y ^ (n - 1))) :=
  poly_funext fun x ↦ by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
    simp_rw [mul_right_comm _ (y ^ _) _]; rw [eval_qGenocchiPoly_sum_Icc_two q x y hn]; ring

/-- Pointwise even-index sum up to $\lfloor (n + 1) / 2 \rfloor$. -/
theorem eval_qGenocchiPoly_div_eq_sum_add_one_div_two (q x y : F) (n : ℕ) :
    ((-1 : F) ^ n * (qGenocchiPoly q (n + 2)).eval (x - y) +
        (qGenocchiPoly q (n + 2)).eval (x + y)) / (((n + 2 : ℕ) : F) * ((n + 1 : ℕ) : F)) =
      ∑ k ∈ range ((n + 1) / 2 + 1), (n.choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) * (qGenocchiPoly q (2 * k + 2)).eval x *
        y ^ (n - 2 * k) := by
  rw [mul_comm ((n + 2 : ℕ) : F), ← eval_qGenocchiPoly_sum_choose_two_mul_div]
  refine Finset.sum_subset (range_mono (Nat.succ_le_succ (Nat.div_le_div_right (Nat.le_succ n))))
    fun k hk hnk ↦ ?_
  have hlt : n < 2 * k := by rw [mem_range] at hk hnk; omega
  rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div, zero_mul, zero_mul]

/-- Polynomial even-index sum extended to upper bound $\lfloor (n + 1) / 2 \rfloor$. -/
theorem qGenocchiPoly_div_eq_sum_add_one_div_two (q y : F) (n : ℕ) :
    Polynomial.C ((((n + 2 : ℕ) : F) * ((n + 1 : ℕ) : F))⁻¹) *
        (Polynomial.C ((-1 : F) ^ n) *
            (qGenocchiPoly q (n + 2)).comp (Polynomial.X - Polynomial.C y) +
          (qGenocchiPoly q (n + 2)).comp (Polynomial.X + Polynomial.C y)) =
      ∑ k ∈ range ((n + 1) / 2 + 1), Polynomial.C ((n.choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) * y ^ (n - 2 * k)) *
        qGenocchiPoly q (2 * k + 2) :=
  poly_funext fun x ↦ by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
    simp_rw [mul_right_comm _ (y ^ _) _]; rw [← eval_qGenocchiPoly_div_eq_sum_add_one_div_two]; ring

end BinomialDividedIdentities

/-! ### 3. Difference equation, $y = 1$ identities, and $q = 1$ specializations -/

section DifferenceAndUnitShift

variable {F : Type*} [Field F] [CharZero F]

/-- Pointwise $y = 1$ specialization multiplied by $q$. -/
theorem q_mul_sum_choose_div_eval_qGenocchiPoly (q x : F) (n : ℕ) :
    q * ∑ k ∈ range (n + 1), (n.choose k : F) / (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) *
        (qGenocchiPoly q (k + 2)).eval x =
      q * (qGenocchiPoly q (n + 2)).eval (x + 1) / (((n + 1 : ℕ) : F) * ((n + 2 : ℕ) : F)) -
        2 * q / ((1 + q) * ((n + 1 : ℕ) : F)) := by
  have h := congr_arg (q * ·) (eval_qGenocchiPoly_sum_choose_div_add q x 1 n)
  simp only [one_pow, mul_one] at h; rw [h]
  have hn2 := nat_succ_cast_ne_zero (F := F) (n + 1)
  field_simp [hn2]

/-- Polynomial $y = 1$ specialization multiplied by $q$. -/
theorem q_mul_sum_choose_div_qGenocchiPoly (q : F) (n : ℕ) :
    Polynomial.C q * ∑ k ∈ range (n + 1),
        Polynomial.C ((n.choose k : F) / (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F))) *
          qGenocchiPoly q (k + 2) =
      Polynomial.C (q / (((n + 1 : ℕ) : F) * ((n + 2 : ℕ) : F))) *
          (qGenocchiPoly q (n + 2)).comp (Polynomial.X + 1) -
        Polynomial.C (2 * q / ((1 + q) * ((n + 1 : ℕ) : F))) :=
  poly_funext fun x ↦ by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    rw [q_mul_sum_choose_div_eval_qGenocchiPoly]; ring

/-- Pointwise $q$-difference equation $q G_{n+1, q}(x + 1) + G_{n+1, q}(x) = 2 (n + 1) x^n$
for $1 + q \neq 0$. -/
theorem q_mul_eval_qGenocchiPoly_add_one_add {q : F} (hq1 : 1 + q ≠ 0) (x : F) (n : ℕ) :
    q * (qGenocchiPoly q (n + 1)).eval (x + 1) + (qGenocchiPoly q (n + 1)).eval x =
      ((n + 1 : ℕ) : F) * 2 * x ^ n := by
  have hc := congr_arg (PowerSeries.coeff (n + 1)) (qGenocchiPolySeries_add_one_add hq1 x)
  rw [map_add, PowerSeries.coeff_C_mul, coeff_qGenocchiPolySeries, coeff_qGenocchiPolySeries,
    smul_mul_assoc, map_nsmul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp] at hc
  have hn : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 := nat_succ_cast_ne_zero (F := F) n
  have hc' := congr_arg (· * ((n + 1).factorial : F)) hc
  simp only [add_mul, mul_div_assoc', div_mul_cancel₀ _ (mul_ne_zero hn1 hn),
    (by exact_mod_cast Nat.factorial_succ n :
      ((n + 1).factorial : F) = ((n + 1 : ℕ) : F) * (n.factorial : F)),
    map_div₀, map_one, map_natCast, nsmul_eq_mul, Nat.cast_ofNat] at hc'
  rw [hc']; field_simp [hn]

/-- Polynomial $q$-difference equation in $F[X]$ for $1 + q \neq 0$. -/
theorem q_mul_qGenocchiPoly_comp_X_add_one_add {q : F} (hq1 : 1 + q ≠ 0) (n : ℕ) :
    Polynomial.C q * (qGenocchiPoly q (n + 1)).comp (Polynomial.X + 1) + qGenocchiPoly q (n + 1) =
      Polynomial.C (((n + 1 : ℕ) : F) * 2) * Polynomial.X ^ n :=
  poly_funext fun x ↦ by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow]
    exact q_mul_eval_qGenocchiPoly_add_one_add hq1 x n

/-- Shifted $q$-difference equation at $x - 1$ for $1 + q \neq 0$. -/
theorem q_mul_eval_qGenocchiPoly_add_sub_one {q : F} (hq1 : 1 + q ≠ 0) (x : F) (n : ℕ) :
    q * (qGenocchiPoly q (n + 1)).eval x + (qGenocchiPoly q (n + 1)).eval (x - 1) =
      ((n + 1 : ℕ) : F) * 2 * (x - 1) ^ n := by
  simpa only [sub_add_cancel] using q_mul_eval_qGenocchiPoly_add_one_add hq1 (x - 1) n

/-- General-index $q$-difference equation $q G_{n, q}(x + 1) + G_{n, q}(x) = 2 n x^{n-1}$ for
$1 + q \neq 0$. -/
theorem q_mul_eval_qGenocchiPoly_add_one_add_nat {q : F} (hq1 : 1 + q ≠ 0) (x : F) (n : ℕ) :
    q * (qGenocchiPoly q n).eval (x + 1) + (qGenocchiPoly q n).eval x =
      (n : F) * 2 * x ^ (n - 1) := by
  cases n with | zero => simp | succ m => simpa using q_mul_eval_qGenocchiPoly_add_one_add hq1 x m

private lemma eval_qGenocchiPoly_succ_add_one {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (x : F)
    (m : ℕ) :
    (qGenocchiPoly q (m + 1)).eval (x + 1) =
      q⁻¹ * (((m + 1 : ℕ) : F) * 2 * x ^ m - (qGenocchiPoly q (m + 1)).eval x) := by
  simpa only [← mul_assoc, inv_mul_cancel₀ hq0, one_mul] using
    congr_arg (q⁻¹ * ·) (eq_sub_of_add_eq (q_mul_eval_qGenocchiPoly_add_one_add hq1 x m))

private lemma eval_qGenocchiPoly_succ_sub_one {q : F} (hq1 : 1 + q ≠ 0) (x : F) (m : ℕ) :
    (qGenocchiPoly q (m + 1)).eval (x - 1) =
      ((m + 1 : ℕ) : F) * 2 * (x - 1) ^ m - q * (qGenocchiPoly q (m + 1)).eval x := by
  linear_combination q_mul_eval_qGenocchiPoly_add_sub_one hq1 x m

/-- Pointwise closed form for $\sum_{k=0}^n \frac{\binom{n}{k}}{(k+2)(k+1)} G_{k+2, q}(x)$ when
$q \neq 0$ and $1 + q \neq 0$. -/
theorem eval_qGenocchiPoly_sum_choose_div {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (x : F)
    (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : F) / (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) *
        (qGenocchiPoly q (k + 2)).eval x =
      2 * x ^ (n + 1) / (q * (n : F) + q) -
        (qGenocchiPoly q (n + 2)).eval x / ((q * (n : F) + q) * ((n + 2 : ℕ) : F)) -
        2 / ((1 + q) * ((n + 1 : ℕ) : F)) := by
  have h109 := q_mul_sum_choose_div_eval_qGenocchiPoly q x n
  rw [show q * (qGenocchiPoly q (n + 2)).eval (x + 1) = ((n + 2 : ℕ) : F) * 2 * x ^ (n + 1) -
      (qGenocchiPoly q (n + 2)).eval x by
    linear_combination q_mul_eval_qGenocchiPoly_add_one_add hq1 x (n + 1)] at h109
  have hmul := congr_arg (q⁻¹ * ·) h109
  rw [← mul_assoc, inv_mul_cancel₀ hq0, one_mul] at hmul
  rw [hmul, show q * (n : F) + q = q * ((n + 1 : ℕ) : F) by push_cast; ring]
  have hn1 := nat_succ_cast_ne_zero (F := F) n
  have hn2 := nat_succ_cast_ne_zero (F := F) (n + 1)
  field_simp [hq0, hq1, hn1, hn2]

/-- Pointwise closed form for $\sum_{k=0}^n \frac{\binom{n}{k}}{(k+2)(k+1)} G_{k+2, q}(x)$
written with $[2]_q = 1 + q$. -/
theorem eval_qGenocchiPoly_sum_choose_div_qInt {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (x : F)
    (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : F) / (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) *
        (qGenocchiPoly q (k + 2)).eval x =
      2 * x ^ (n + 1) / (q * ((n + 1 : ℕ) : F)) -
        (qGenocchiPoly q (n + 2)).eval x / (q * ((n + 1 : ℕ) : F) * ((n + 2 : ℕ) : F)) -
        2 / (QAnalogue.qInt q 2 * ((n + 1 : ℕ) : F)) := by
  rw [qInt_two_eq_one_add, eval_qGenocchiPoly_sum_choose_div hq0 hq1,
    show q * (n : F) + q = q * ((n + 1 : ℕ) : F) by push_cast; ring]

/-- Polynomial closed form for $\sum_{k=0}^n \frac{\binom{n}{k}}{(k+2)(k+1)} G_{k+2, q}(X)$ in
$F[X]$ when $q \neq 0$ and $1 + q \neq 0$. -/
theorem qGenocchiPoly_sum_choose_div {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), Polynomial.C ((n.choose k : F) /
        (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F))) * qGenocchiPoly q (k + 2) =
      Polynomial.C (2 / (q * (n : F) + q)) * Polynomial.X ^ (n + 1) -
        Polynomial.C (((q * (n : F) + q) * ((n + 2 : ℕ) : F))⁻¹) * qGenocchiPoly q (n + 2) -
        Polynomial.C (2 / ((1 + q) * ((n + 1 : ℕ) : F))) :=
  poly_funext fun x ↦ by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [eval_qGenocchiPoly_sum_choose_div hq0 hq1]; ring

/-- Even-index $y = 1$ identity in terms of $G_{2n+2, q}(x - 1) + G_{2n+2, q}(x + 1)$. -/
theorem eval_qGenocchiPoly_sum_choose_two_mul_div_one (q x : F) (n : ℕ) :
    ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) * (qGenocchiPoly q (2 * k + 2)).eval x =
      ((qGenocchiPoly q (2 * n + 2)).eval (x - 1) + (qGenocchiPoly q (2 * n + 2)).eval (x + 1)) /
        (((2 * n + 1 : ℕ) : F) * ((2 * n + 2 : ℕ) : F)) := by
  have h := eval_qGenocchiPoly_sum_choose_two_mul_div q x 1 (2 * n)
  rw [show (2 * n) / 2 = n by omega,
    show (-1 : F) ^ (2 * n) = 1 by rw [pow_mul, neg_one_sq, one_pow]] at h
  simpa only [one_pow, mul_one, one_mul] using h

/-- Repaired even-index $y = 1$ closed form with split $G_{2n+2, q}(x)$ denominators for
$q \neq 0$ and $1 + q \neq 0$. -/
theorem eval_qGenocchiPoly_sum_choose_two_mul_div_eq_split {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    (x : F) (n : ℕ) :
    ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) * (qGenocchiPoly q (2 * k + 2)).eval x =
      2 * x ^ (2 * n + 1) / (q * ((2 * n + 1 : ℕ) : F)) +
        2 * (x - 1) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : F) -
        (qGenocchiPoly q (2 * n + 2)).eval x /
          (q * ((2 * n + 1 : ℕ) : F) * ((2 * n + 2 : ℕ) : F)) -
        q * (qGenocchiPoly q (2 * n + 2)).eval x /
          (((2 * n + 1 : ℕ) : F) * ((2 * n + 2 : ℕ) : F)) := by
  rw [eval_qGenocchiPoly_sum_choose_two_mul_div_one,
    eval_qGenocchiPoly_succ_add_one hq0 hq1 x (2 * n + 1),
    eval_qGenocchiPoly_succ_sub_one hq1 x (2 * n + 1)]
  have h1 := nat_succ_cast_ne_zero (F := F) (2 * n)
  have h2 := nat_succ_cast_ne_zero (F := F) (2 * n + 1)
  field_simp [hq0, h1, h2]; ring

/-- Repaired even-index $y = 1$ closed form for $q \neq 0$ and $1 + q \neq 0$. -/
theorem eval_qGenocchiPoly_sum_choose_two_mul_div_eq {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    (x : F) (n : ℕ) :
    ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) * (qGenocchiPoly q (2 * k + 2)).eval x =
      2 * x ^ (2 * n + 1) / (q * ((2 * n + 1 : ℕ) : F)) +
        2 * (x - 1) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : F) -
        (q + q⁻¹) * (qGenocchiPoly q (2 * n + 2)).eval x /
          (((2 * n + 1 : ℕ) : F) * ((2 * n + 2 : ℕ) : F)) := by
  rw [eval_qGenocchiPoly_sum_choose_two_mul_div_eq_split hq0 hq1]
  have h1 := nat_succ_cast_ne_zero (F := F) (2 * n)
  have h2 := nat_succ_cast_ne_zero (F := F) (2 * n + 1)
  field_simp [hq0, h1, h2]; ring

/-- Repaired polynomial even-index $y = 1$ closed form in $F[X]$ for $q \neq 0$ and
$1 + q \neq 0$. -/
theorem qGenocchiPoly_sum_choose_two_mul_div_eq {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), Polynomial.C (((2 * n).choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F))) * qGenocchiPoly q (2 * k + 2) =
      Polynomial.C (2 / (q * ((2 * n + 1 : ℕ) : F))) * Polynomial.X ^ (2 * n + 1) +
        Polynomial.C (2 / ((2 * n + 1 : ℕ) : F)) * (Polynomial.X - 1) ^ (2 * n + 1) -
        Polynomial.C ((q + q⁻¹) / (((2 * n + 1 : ℕ) : F) * ((2 * n + 2 : ℕ) : F))) *
          qGenocchiPoly q (2 * n + 2) :=
  poly_funext fun x ↦ by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    rw [eval_qGenocchiPoly_sum_choose_two_mul_div_eq hq0 hq1]; ring

/-- Odd-index $y = 1$ identity in terms of $G_{2n+3, q}(x + 1) - G_{2n+3, q}(x - 1)$. -/
theorem eval_qGenocchiPoly_sum_choose_two_mul_add_one_div_one (q x : F) (n : ℕ) :
    ∑ k ∈ range (n + 1), ((2 * n + 1).choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) * (qGenocchiPoly q (2 * k + 2)).eval x =
      ((qGenocchiPoly q (2 * n + 3)).eval (x + 1) - (qGenocchiPoly q (2 * n + 3)).eval (x - 1)) /
        (((2 * n + 3 : ℕ) : F) * ((2 * n + 2 : ℕ) : F)) := by
  have h := eval_qGenocchiPoly_sum_choose_two_mul_div q x 1 (2 * n + 1)
  have hneg : (-1 : F) ^ (2 * n + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  rw [show (2 * n + 1) / 2 = n by omega, hneg] at h
  simp only [one_pow, mul_one, neg_one_mul] at h
  rw [h, add_comm, ← sub_eq_add_neg, mul_comm ((2 * n + 1 + 1 : ℕ) : F),
    show 2 * n + 1 + 1 = 2 * n + 2 by omega, show 2 * n + 1 + 2 = 2 * n + 3 by omega]

/-- Repaired odd-index $y = 1$ closed form for $q \neq 0$ and $1 + q \neq 0$. -/
theorem eval_qGenocchiPoly_sum_choose_two_mul_add_one_div_eq {q : F} (hq0 : q ≠ 0)
    (hq1 : 1 + q ≠ 0) (x : F) (n : ℕ) :
    ∑ k ∈ range (n + 1), ((2 * n + 1).choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) * (qGenocchiPoly q (2 * k + 2)).eval x =
      x ^ (2 * n + 2) / (q * ((n + 1 : ℕ) : F)) - (x - 1) ^ (2 * n + 2) / ((n + 1 : ℕ) : F) +
        ((q ^ 2 - 1) / q) * (qGenocchiPoly q (2 * n + 3)).eval x /
          (((2 * n + 3 : ℕ) : F) * ((2 * n + 2 : ℕ) : F)) := by
  rw [eval_qGenocchiPoly_sum_choose_two_mul_add_one_div_one,
    eval_qGenocchiPoly_succ_add_one hq0 hq1 x (2 * n + 2),
    eval_qGenocchiPoly_succ_sub_one hq1 x (2 * n + 2),
    show ((2 * n + 2 : ℕ) : F) = 2 * ((n + 1 : ℕ) : F) by push_cast; ring]
  have hn1 := nat_succ_cast_ne_zero (F := F) n
  have h3 := nat_succ_cast_ne_zero (F := F) (2 * n + 2)
  field_simp [hq0, hn1, h3]; ring

/-- Repaired polynomial odd-index $y = 1$ closed form in $F[X]$ for $q \neq 0$ and
$1 + q \neq 0$. -/
theorem qGenocchiPoly_sum_choose_two_mul_add_one_div_eq {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    (n : ℕ) :
    ∑ k ∈ range (n + 1), Polynomial.C (((2 * n + 1).choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F))) * qGenocchiPoly q (2 * k + 2) =
      Polynomial.C ((q * ((n + 1 : ℕ) : F))⁻¹) * Polynomial.X ^ (2 * n + 2) -
        Polynomial.C ((((n + 1 : ℕ) : F))⁻¹) * (Polynomial.X - 1) ^ (2 * n + 2) +
        Polynomial.C (((q ^ 2 - 1) / q) / (((2 * n + 3 : ℕ) : F) * ((2 * n + 2 : ℕ) : F))) *
          qGenocchiPoly q (2 * n + 3) :=
  poly_funext fun x ↦ by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    rw [eval_qGenocchiPoly_sum_choose_two_mul_add_one_div_eq hq0 hq1]; ring

end DifferenceAndUnitShift

section ClassicalGenocchiSpecializations

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- Specialization at $q = 1$ of the unweighted binomial-divided sum for `Polynomial.genocchi`. -/
theorem aeval_genocchi_sum_choose_div (x : F) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : F) / (((k + 2 : ℕ) : F) * ((k + 1 : ℕ) : F)) *
        Polynomial.aeval x (Polynomial.genocchi (k + 2)) =
      2 * x ^ (n + 1) / ((n + 1 : ℕ) : F) - Polynomial.aeval x (Polynomial.genocchi (n + 2)) /
        (((n + 1 : ℕ) : F) * ((n + 2 : ℕ) : F)) - 1 / ((n + 1 : ℕ) : F) := by
  have : CharZero F := charZero_of_algebra_rat
  simp_rw [← eval_qGenocchiPoly_one_left]
  rw [eval_qGenocchiPoly_sum_choose_div (q := (1 : F)) one_ne_zero one_add_one_ne_zero x n,
    show (1 : F) * (n : F) + 1 = ((n + 1 : ℕ) : F) by push_cast; ring, one_add_one_eq_two]
  have hn1 := nat_succ_cast_ne_zero (F := F) n; field_simp [hn1]

/-- Classical polynomial identity in $\mathbb{Q}[X]$ for `Polynomial.genocchi`. -/
theorem genocchi_sum_choose_div (n : ℕ) :
    ∑ k ∈ range (n + 1), Polynomial.C ((n.choose k : ℚ) /
        (((k + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ))) * Polynomial.genocchi (k + 2) =
      Polynomial.C (2 / ((n + 1 : ℕ) : ℚ)) * Polynomial.X ^ (n + 1) -
        Polynomial.C ((((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ))⁻¹) * Polynomial.genocchi (n + 2) -
        Polynomial.C (1 / ((n + 1 : ℕ) : ℚ)) :=
  poly_funext fun x ↦ by
    have h := aeval_genocchi_sum_choose_div x n
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coe_aeval_eq_eval]
      at h ⊢
    rw [h]; ring

/-- Repaired specialization at $q = 1$ of the even-index sum for `Polynomial.genocchi`. -/
theorem aeval_genocchi_sum_choose_two_mul_even_div (x : F) (n : ℕ) :
    ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) *
        Polynomial.aeval x (Polynomial.genocchi (2 * k + 2)) =
      2 * x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : F) + 2 * (x - 1) ^ (2 * n + 1) /
        ((2 * n + 1 : ℕ) : F) - 2 * Polynomial.aeval x (Polynomial.genocchi (2 * n + 2)) /
        (((2 * n + 1 : ℕ) : F) * ((2 * n + 2 : ℕ) : F)) := by
  have : CharZero F := charZero_of_algebra_rat
  simp_rw [← eval_qGenocchiPoly_one_left]
  simpa only [one_mul, inv_one, one_add_one_eq_two] using
    eval_qGenocchiPoly_sum_choose_two_mul_div_eq (q := (1 : F)) one_ne_zero one_add_one_ne_zero x n

/-- Repaired polynomial identity in $\mathbb{Q}[X]$ for the even-index `Polynomial.genocchi`
sum. -/
theorem genocchi_sum_choose_two_mul_even_div (n : ℕ) :
    ∑ k ∈ range (n + 1), Polynomial.C (((2 * n).choose (2 * k) : ℚ) /
        (((k + 1 : ℕ) : ℚ) * ((2 * k + 1 : ℕ) : ℚ))) * Polynomial.genocchi (2 * k + 2) =
      Polynomial.C (2 / ((2 * n + 1 : ℕ) : ℚ)) * Polynomial.X ^ (2 * n + 1) +
        Polynomial.C (2 / ((2 * n + 1 : ℕ) : ℚ)) * (Polynomial.X - 1) ^ (2 * n + 1) -
        Polynomial.C (2 / (((2 * n + 1 : ℕ) : ℚ) * ((2 * n + 2 : ℕ) : ℚ))) *
          Polynomial.genocchi (2 * n + 2) :=
  poly_funext fun x ↦ by
    have h := aeval_genocchi_sum_choose_two_mul_even_div x n
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.coe_aeval_eq_eval] at h ⊢
    rw [h]; ring

/-- Specialization at $q = 1$ of the odd-index sum for `Polynomial.genocchi`. -/
theorem aeval_genocchi_sum_choose_two_mul_odd_div (x : F) (n : ℕ) :
    ∑ k ∈ range (n + 1), ((2 * n + 1).choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) *
        Polynomial.aeval x (Polynomial.genocchi (2 * k + 2)) =
      x ^ (2 * n + 2) / ((n + 1 : ℕ) : F) - (x - 1) ^ (2 * n + 2) / ((n + 1 : ℕ) : F) := by
  have : CharZero F := charZero_of_algebra_rat
  simp_rw [← eval_qGenocchiPoly_one_left]
  simpa only [one_pow, sub_self, zero_div, zero_mul, add_zero, one_mul] using
    eval_qGenocchiPoly_sum_choose_two_mul_add_one_div_eq (q := (1 : F)) one_ne_zero
      one_add_one_ne_zero x n

/-- Classical polynomial identity in $\mathbb{Q}[X]$ for the odd-index `Polynomial.genocchi`
sum. -/
theorem genocchi_sum_choose_two_mul_odd_div (n : ℕ) :
    ∑ k ∈ range (n + 1), Polynomial.C (((2 * n + 1).choose (2 * k) : ℚ) /
        (((k + 1 : ℕ) : ℚ) * ((2 * k + 1 : ℕ) : ℚ))) * Polynomial.genocchi (2 * k + 2) =
      Polynomial.C ((((n + 1 : ℕ) : ℚ))⁻¹) * Polynomial.X ^ (2 * n + 2) -
        Polynomial.C ((((n + 1 : ℕ) : ℚ))⁻¹) * (Polynomial.X - 1) ^ (2 * n + 2) :=
  poly_funext fun x ↦ by
    have h := aeval_genocchi_sum_choose_two_mul_odd_div x n
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.coe_aeval_eq_eval] at h ⊢
    rw [h]; ring

end ClassicalGenocchiSpecializations

/-! ### 4. Analytic $q \to 1$ limits in normed $\mathbb{Q}$-fields -/

section LimitAtOne

open Filter Topology

variable {K : Type*} [NormedField K] [Algebra ℚ K]

/-- Continuity of $q \mapsto G_{n, q}$ at $q = 1$ in any normed $\mathbb{Q}$-field. -/
theorem continuousAt_qGenocchiNumber_one (n : ℕ) :
    ContinuousAt (fun q : K ↦ qGenocchiNumber q n) (1 : K) := by
  have : CharZero K := charZero_of_algebra_rat
  induction n using Nat.strong_induction_on with
  | ind n ih => cases n with
    | zero => simpa only [qGenocchiNumber_zero] using continuousAt_const
    | succ m =>
      rw [show (fun q : K ↦ qGenocchiNumber q (m + 1)) = fun q : K ↦ (1 + q)⁻¹ *
          ((if m = 0 then (2 : K) else 0) - q * ∑ k ∈ range (m + 1),
            ((m + 1).choose k : K) * qGenocchiNumber q k) from funext fun q ↦
        qGenocchiNumber_succ q m]
      exact ((continuousAt_const.add continuousAt_id).inv₀ one_add_one_ne_zero).mul
        (continuousAt_const.sub (continuousAt_id.mul (tendsto_finsetSum _ fun k hk ↦
          continuousAt_const.mul (ih k (mem_range.mp hk)))))

/-- Continuity of $q \mapsto G_{n, q}(x)$ at $q = 1$ in any normed $\mathbb{Q}$-field. -/
theorem continuousAt_eval_qGenocchiPoly_one (x : K) (n : ℕ) :
    ContinuousAt (fun q : K ↦ (qGenocchiPoly q n).eval x) (1 : K) := by
  rw [show (fun q : K ↦ (qGenocchiPoly q n).eval x) = fun q : K ↦ ∑ l ∈ range (n + 1),
      (n.choose l : K) * qGenocchiNumber q (n - l) * x ^ l from funext fun q ↦
    eval_qGenocchiPoly q x n]
  exact tendsto_finsetSum _ fun l _ ↦
    (continuousAt_const.mul (continuousAt_qGenocchiNumber_one (n - l))).mul continuousAt_const

/-- Limit $\lim_{q \to 1} G_{n, q}(x) = G_n(x)$ in any normed $\mathbb{Q}$-field. -/
theorem tendsto_eval_qGenocchiPoly_one (x : K) (n : ℕ) :
    Tendsto (fun q : K ↦ (qGenocchiPoly q n).eval x) (𝓝 (1 : K))
      (𝓝 (Polynomial.aeval x (Polynomial.genocchi n))) := by
  simpa only [ContinuousAt, eval_qGenocchiPoly_one_left] using
    continuousAt_eval_qGenocchiPoly_one x n

/-- Analytic $q \to 1$ limit of the unweighted binomial-divided $q$-Genocchi identity. -/
theorem tendsto_q_one_sum_choose_div (x : K) (n : ℕ) :
    Tendsto (fun q : K ↦ ∑ k ∈ range (n + 1), (n.choose k : K) /
        (((k + 2 : ℕ) : K) * ((k + 1 : ℕ) : K)) * (qGenocchiPoly q (k + 2)).eval x) (𝓝 (1 : K))
      (𝓝 (2 * x ^ (n + 1) / ((n + 1 : ℕ) : K) - Polynomial.aeval x (Polynomial.genocchi (n + 2)) /
        (((n + 1 : ℕ) : K) * ((n + 2 : ℕ) : K)) - 1 / ((n + 1 : ℕ) : K))) := by
  rw [← aeval_genocchi_sum_choose_div x n]
  exact tendsto_finsetSum _ fun k _ ↦ (tendsto_eval_qGenocchiPoly_one x (k + 2)).const_mul _

/-- Analytic $q \to 1$ limit of the repaired even-index $q$-Genocchi identity. -/
theorem tendsto_q_one_sum_choose_two_mul_even_div (x : K) (n : ℕ) :
    Tendsto (fun q : K ↦ ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : K) /
        (((k + 1 : ℕ) : K) * ((2 * k + 1 : ℕ) : K)) * (qGenocchiPoly q (2 * k + 2)).eval x)
        (𝓝 (1 : K))
      (𝓝 (2 * x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : K) + 2 * (x - 1) ^ (2 * n + 1) /
        ((2 * n + 1 : ℕ) : K) - 2 * Polynomial.aeval x (Polynomial.genocchi (2 * n + 2)) /
        (((2 * n + 1 : ℕ) : K) * ((2 * n + 2 : ℕ) : K)))) := by
  rw [← aeval_genocchi_sum_choose_two_mul_even_div x n]
  exact tendsto_finsetSum _ fun k _ ↦ (tendsto_eval_qGenocchiPoly_one x (2 * k + 2)).const_mul _

/-- Analytic $q \to 1$ limit of the odd-index $q$-Genocchi identity. -/
theorem tendsto_q_one_sum_choose_two_mul_odd_div (x : K) (n : ℕ) :
    Tendsto (fun q : K ↦ ∑ k ∈ range (n + 1), ((2 * n + 1).choose (2 * k) : K) /
        (((k + 1 : ℕ) : K) * ((2 * k + 1 : ℕ) : K)) * (qGenocchiPoly q (2 * k + 2)).eval x)
        (𝓝 (1 : K))
      (𝓝 (x ^ (2 * n + 2) / ((n + 1 : ℕ) : K) - (x - 1) ^ (2 * n + 2) / ((n + 1 : ℕ) : K))) := by
  rw [← aeval_genocchi_sum_choose_two_mul_odd_div x n]
  exact tendsto_finsetSum _ fun k _ ↦ (tendsto_eval_qGenocchiPoly_one x (2 * k + 2)).const_mul _

end LimitAtOne

/-! ### 5. Concrete non-vacuity and repaired-identity witnesses -/

section Witnesses

/-- Concrete rational sanity checks at $q = 2$ and $q = 1$ verifying the Appell, alternating,
even-index, and odd-index closed forms. -/
theorem identities_witness_rat :
    (qGenocchiPoly (2 : ℚ) 2).eval (1 + 1) = ∑ k ∈ range 3, ((2 : ℕ).choose k : ℚ) *
        (qGenocchiPoly (2 : ℚ) k).eval 1 * 1 ^ (2 - k) ∧
      ∑ k ∈ Icc 2 3, ((3 - 2 : ℕ).choose (k - 2) : ℚ) * (-1 : ℚ) ^ k /
          ((k : ℚ) * ((k - 1 : ℕ) : ℚ)) * (qGenocchiPoly (2 : ℚ) k).eval 0 *
          (1 : ℚ) ^ (3 - k) = -14 / 27 ∧
      ∑ k ∈ range 2, ((2 * 1 : ℕ).choose (2 * k) : ℚ) / (((k + 1 : ℕ) : ℚ) *
          ((2 * k + 1 : ℕ) : ℚ)) * (qGenocchiPoly (1 : ℚ) (2 * k + 2)).eval 0 = -5 / 6 ∧
      ∑ k ∈ range 1, ((2 * 0 + 1 : ℕ).choose (2 * k) : ℚ) / (((k + 1 : ℕ) : ℚ) *
          ((2 * k + 1 : ℕ) : ℚ)) * (qGenocchiPoly (2 : ℚ) (2 * k + 2)).eval 0 = -8 / 9 := by
  have h3 : qGenocchiNumber (2 : ℚ) 3 = 4 / 9 := by
    rw [qGenocchiNumber_succ]; simp only [Nat.reduceEqDiff, ↓reduceIte, sum_range_succ,
      sum_range_zero, zero_add]; norm_num [qGenocchiNumber_two]
  refine ⟨eval_qGenocchiPoly_add 2 1 1 2, ?_, ?_, ?_⟩
  · rw [show Icc 2 3 = {2, 3} by decide, sum_pair (by decide)]
    norm_num [eval_zero_qGenocchiPoly, qGenocchiNumber_two, h3]
  · have h := aeval_genocchi_sum_choose_two_mul_even_div (F := ℚ) 0 1
    simp only [← eval_qGenocchiPoly_one_left] at h ⊢
    rw [h]; norm_num [eval_zero_qGenocchiPoly, qGenocchiNumber_one_left_rat]
  · rw [eval_qGenocchiPoly_sum_choose_two_mul_add_one_div_eq (F := ℚ) (by norm_num) (by norm_num)
      0 0]; norm_num [eval_zero_qGenocchiPoly, h3]

end Witnesses

end Papers.arxiv_1210_0847
