module

/- Source paper attribution (adapted work):
Mehmet Acikgoz and Serkan Araci, "A new approach to modified q-Bernstein polynomials
for functions of two variables with their generating and interpolation functions",
arXiv:1205.4192 (2012-05-18), https://arxiv.org/abs/1205.4192v1 (also published in
Turkish Journal of Analysis and Number Theory, 2013, Vol. 1, No. 1, 36-42,
DOI: 10.12691/tjant-1-1-8). Original paper copyright (c) 2012 the authors, licensed
under Creative Commons Attribution 3.0 Unported (CC BY 3.0):
https://creativecommons.org/licenses/by/3.0/ (legalcode:
https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
(see CC BY 3.0 Sections 5-6). Modifications: AI-generated Lean 4 formalization adapted
from the source preprint; no endorsement by the authors or licensor is implied. -/

public import Papers.arxiv_1205_4192.Defs

/-!
# Recurrence, Symmetry, Degree Elevation, and Inversion Identities

This module formalizes Theorems 2, 3, 6, 7, 8, and 9 from Section 2 of Acikgoz and Araci
(`arXiv:1205.4192v1`):

1. **Four-term Pascal-type recurrence (Theorem 2)**:
   `modQBernstein2DInt_recurrence` (for all integer indices $(k, j) \in \mathbb{Z}^2$ and
   $n, m \ge 1$) and `modQBernstein2D_recurrence` (for positive natural-number indices
   $k, j, n, m \ge 1$).
2. **Symmetry, partition sums, and operator evaluations (Theorem 3, Eqs. (151), (160))**:
   reflection symmetry `modQBernstein2D_symm`, partition sums `sum_modQBernstein` and
   `sum_modQBernstein2D`, evaluation of the two-variable modified $q$-Bernstein operator on the
   constant function $1$ (`modQBernstein2DOp_one`), and evaluation on the bilinear coordinate
   function `coordProd2D` ($(x, y) \mapsto xy$, `modQBernstein2DOp_coordProd2D`).
3. **Degree elevation and index-step ratio (Theorems 6 and 7)**:
   four-term degree elevation `modQBernstein2D_degree_elevate` from degree $(n, m)$ to
   $(n + 1, m + 1)$, and adjacent-index ratio `modQBernstein2D_step_ratio`.
4. **Monomial power expansion and inversion formula (Theorems 8 and 9)**:
   expansion of $B_{k,j;n,m}(x, y; q)$ in powers $[x]_q^l [y]_q^r$
   (`modQBernstein2D_eq_sum_qBracket_pow`) together with a counterexample witness to the
   $\binom{m}{j}\binom{j}{r}$ source misprint, and the binomial inversion formula expressing
   $([x]_q [y]_q)^l$ as a linear combination of $B_{k,j;n,m}(x, y; q)$
   (`qBracket_mul_pow_eq_sum_modQBernstein2D` and
   `qBracket_mul_pow_eq_sum_modQBernstein2D_unitInterval`).

## Main declarations

- `modQBernstein2DInt_recurrence`, `modQBernstein2D_recurrence`
- `modQBernstein2D_symm`, `sum_modQBernstein`, `sum_modQBernstein2D`, `modQBernstein2DOp_one`,
  `coordProd2D`, `modQBernstein2DOp_coordProd2D`
- `modQBernstein2D_degree_elevate`, `modQBernstein2D_step_ratio`
- `modQBernstein2D_eq_sum_qBracket_pow`, `modQBernstein2D_ne_typo_binomial_witness`,
  `qBracket_mul_pow_eq_sum_modQBernstein2D`,
  `qBracket_mul_pow_eq_sum_modQBernstein2D_unitInterval`

## Source correspondence

- `main.tex` (`arXiv:1205.4192v1`), Section 2:
  - Lines 324–354: Theorem 2 (four-term recurrence for $B_{k,j;n,m}(x, y; q)$)
  - Lines 356–421: Theorem 3, Eq. (151) (symmetry), $\mathbf{B}_{n,m}(1; x, y, q)$, and Eq. (160)
    ($\mathbf{B}_{n,m}(f; x, y, q)$ on $f(x, y) = xy$)
  - Lines 532–554: Theorem 6 (degree-elevation linear combination)
  - Lines 556–583: Theorem 7 (index-step ratio formula)
  - Lines 585–618: Theorem 8 (expansion in powers $[x]_q^l [y]_q^r$)
  - Lines 620–664: Theorem 9 (inversion formula for $([x]_q [y]_q)^l$)

## Formalization Notes

In Theorem 8 (lines 593–596 and 612–615), the second binomial product is printed as
$\binom{m}{j}\binom{j}{r}$ instead of $\binom{m}{r}\binom{r}{j}$; see
`modQBernstein2D_eq_sum_qBracket_pow` and `modQBernstein2D_ne_typo_binomial_witness`.
-/

@[expose] public section

namespace Papers.arxiv_1205_4192

open scoped unitInterval

private lemma choose_succ_mul_succ (n k : ℕ) :
    (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hpas1 : (n + 1 + 1).choose (k + 1 + 1) =
          (n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1) := by
        simpa only [Nat.succ_eq_add_one] using Nat.choose_succ_succ (n + 1) (k + 1)
      have hpas2 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := by
        simpa only [Nat.succ_eq_add_one] using Nat.choose_succ_succ n k
      have h1 := ih k
      have h2 := ih (k + 1)
      calc
        (n + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1)
          = ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1)) * (k + 1 + 1) := by rw [hpas1]
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 1) +
              (n + 1).choose (k + 1 + 1) * (k + 1 + 1) := by ring
        _ = (n + 1) * n.choose k + (n + 1).choose (k + 1) + (n + 1) * n.choose (k + 1) := by
              rw [h1, h2]
        _ = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by rw [← hpas2]
        _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by ring

private lemma choose_succ_mul_sub (n k : ℕ) (hkn : k ≤ n) :
    (n + 1).choose k * (n - k + 1) = (n + 1) * n.choose k := by
  have h1 := Nat.choose_succ_right_eq (n + 1) k
  have h2 := choose_succ_mul_succ n k
  have hsub : n + 1 - k = n - k + 1 := by omega
  rw [hsub] at h1
  exact h1.symm.trans h2

/-! ### 1. Four-term Pascal recurrence (Theorem 2) -/

section Recurrence

private noncomputable def modQBernsteinInt (k : ℤ) (n : ℕ) (q x : ℝ) : ℝ :=
  if 0 ≤ k then modQBernstein k.toNat n q x else 0

private lemma modQBernsteinInt_recurrence (k : ℤ) {n : ℕ} (hn : 1 ≤ n) (q x : ℝ) :
    modQBernsteinInt k n q x =
      Real.qBracket q (1 - x) * modQBernsteinInt k (n - 1) q x +
        Real.qBracket q x * modQBernsteinInt (k - 1) (n - 1) q x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [Nat.succ_sub_one]
  by_cases hk0 : 0 ≤ k
  · by_cases hk1 : 0 ≤ k - 1
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, k.toNat = r + 1 :=
        Nat.exists_eq_succ_of_ne_zero (by omega)
      have hr' : (k - 1).toNat = r := by omega
      have hpas : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := by
        simpa only [Nat.succ_eq_add_one] using Nat.choose_succ_succ m r
      simp only [modQBernsteinInt, hk0, hk1, ↓reduceIte, hr, hr', modQBernstein_eq_prod, hpas,
        Nat.cast_add, Nat.succ_eq_add_one, Nat.add_sub_add_right]
      by_cases hrm : r < m
      · have hsub : m - r = (m - (r + 1)) + 1 := by omega
        rw [hsub, pow_succ (Real.qBracket q (1 - x)), pow_succ (Real.qBracket q x)]
        ring
      · have hlt : m < r + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, pow_succ (Real.qBracket q x)]
        simp
        ring
    · have hkz : k = 0 := by omega
      subst hkz
      simp only [modQBernsteinInt, hk0, hk1, ↓reduceIte, Int.toNat_zero, mul_zero, add_zero,
        modQBernstein_eq_prod, Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero,
        Nat.succ_eq_add_one, pow_succ]
      ring
  · have hk1 : ¬ 0 ≤ k - 1 := by omega
    simp only [modQBernsteinInt, hk0, hk1, ↓reduceIte, mul_zero, add_zero]

/-- Four-term recurrence for `modQBernstein2DInt` valid for all integer indices $(k, j) \in
\mathbb{Z}^2$ and all $n, m \ge 1$. -/
theorem modQBernstein2DInt_recurrence (k j : ℤ) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (q x y : ℝ) :
    modQBernstein2DInt k j n m q x y =
      Real.qBracket q (1 - x) * Real.qBracket q (1 - y) *
          modQBernstein2DInt k j (n - 1) (m - 1) q x y +
        Real.qBracket q (1 - x) * Real.qBracket q y *
          modQBernstein2DInt k (j - 1) (n - 1) (m - 1) q x y +
        Real.qBracket q x * Real.qBracket q (1 - y) *
          modQBernstein2DInt (k - 1) j (n - 1) (m - 1) q x y +
        Real.qBracket q x * Real.qBracket q y *
          modQBernstein2DInt (k - 1) (j - 1) (n - 1) (m - 1) q x y := by
  have hfact : ∀ a b : ℤ, ∀ u v : ℕ,
      modQBernstein2DInt a b u v q x y =
        modQBernsteinInt a u q x * modQBernsteinInt b v q y := by
    intro a b u v
    rw [modQBernstein2DInt_def, modQBernsteinInt, modQBernsteinInt]
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
    · simp [ha, hb, modQBernstein2D_eq_mul]
    all_goals simp [ha, hb]
  simp_rw [hfact]
  rw [modQBernsteinInt_recurrence k hn q x, modQBernsteinInt_recurrence j hm q y]
  ring

/-- Four-term recurrence for `modQBernstein2D` on positive natural-number indices
$k, j, n, m \ge 1$. -/
theorem modQBernstein2D_recurrence {k j n m : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hn : 1 ≤ n)
    (hm : 1 ≤ m) (q x y : ℝ) :
    modQBernstein2D k j n m q x y =
      Real.qBracket q (1 - x) * Real.qBracket q (1 - y) *
          modQBernstein2D k j (n - 1) (m - 1) q x y +
        Real.qBracket q (1 - x) * Real.qBracket q y *
          modQBernstein2D k (j - 1) (n - 1) (m - 1) q x y +
        Real.qBracket q x * Real.qBracket q (1 - y) *
          modQBernstein2D (k - 1) j (n - 1) (m - 1) q x y +
        Real.qBracket q x * Real.qBracket q y *
          modQBernstein2D (k - 1) (j - 1) (n - 1) (m - 1) q x y := by
  have h := modQBernstein2DInt_recurrence (k : ℤ) (j : ℤ) hn hm q x y
  have hkcast : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := (Int.ofNat_sub hk).symm
  have hjcast : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := (Int.ofNat_sub hj).symm
  simpa only [hkcast, hjcast, modQBernstein2DInt_natCast] using h

end Recurrence

/-! ### 2. Symmetry, partition sums, and operator evaluations (Theorem 3) -/

section SymmetryAndOperator

/-- Reflection symmetry $B_{n - k, m - j; n, m}(1 - x, 1 - y; q) = B_{k, j; n, m}(x, y; q)$
for $k \le n$ and $j \le m$. -/
theorem modQBernstein2D_symm {k j n m : ℕ} (hkn : k ≤ n) (hjm : j ≤ m) (q x y : ℝ) :
    modQBernstein2D (n - k) (m - j) n m q (1 - x) (1 - y) = modQBernstein2D k j n m q x y := by
  rw [modQBernstein2D_eq_prod, modQBernstein2D_eq_prod, Nat.choose_symm hkn, Nat.choose_symm hjm,
    Nat.sub_sub_self hkn, Nat.sub_sub_self hjm, sub_sub_cancel, sub_sub_cancel]
  ring

/-- Univariate binomial sum $\sum_{k=0}^n B_{k, n}(x; q) = ([x]_q + [1 - x]_q)^n$. -/
theorem sum_modQBernstein (n : ℕ) (q x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), modQBernstein k n q x =
      (Real.qBracket q x + Real.qBracket q (1 - x)) ^ n := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  simp only [modQBernstein_def, hkn, ↓reduceIte]
  ring

private lemma sum_modQBernstein_fin (n : ℕ) (q x : ℝ) :
    ∑ k : Fin (n + 1), modQBernstein k n q x =
      (Real.qBracket q x + Real.qBracket q (1 - x)) ^ n := by
  rw [← Finset.sum_range (fun k : ℕ ↦ modQBernstein k n q x), sum_modQBernstein]

/-- Bivariate sum $\sum_{k=0}^n \sum_{j=0}^m B_{k, j; n, m}(x, y; q) =
(1 + (1 - q)[x]_q [1 - x]_q)^n (1 + (1 - q)[y]_q [1 - y]_q)^m$ for $q > 0$. -/
theorem sum_modQBernstein2D (n m : ℕ) {q : ℝ} (hq : 0 < q) (x y : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), modQBernstein2D k j n m q x y =
      (1 + (1 - q) * Real.qBracket q x * Real.qBracket q (1 - x)) ^ n *
        (1 + (1 - q) * Real.qBracket q y * Real.qBracket q (1 - y)) ^ m := by
  simp_rw [modQBernstein2D_eq_mul, ← Finset.sum_mul_sum, sum_modQBernstein,
    qBracket_add_qBracket_one_sub hq]

/-- Evaluation of the two-variable modified $q$-Bernstein operator on the constant function $1$:
$\mathbf{B}_{n, m}(1; x, y, q) = (1 + (1 - q)[x]_q [1 - x]_q)^n (1 + (1 - q)[y]_q [1 - y]_q)^m$. -/
theorem modQBernstein2DOp_one (n m : ℕ) (hn : 0 < n) (hm : 0 < m) {q : ℝ} (hq : 0 < q)
    (p : unitInterval × unitInterval) :
    modQBernstein2DOp n m hn hm hq 1 p =
      (1 + (1 - q) * Real.qBracket q p.1 * Real.qBracket q (1 - p.1)) ^ n *
        (1 + (1 - q) * Real.qBracket q p.2 * Real.qBracket q (1 - p.2)) ^ m := by
  rw [modQBernstein2DOp_apply]
  have h1 : ∀ k : Fin (n + 1), ∀ j : Fin (m + 1),
      (1 : C(unitInterval × unitInterval, ℝ)) (bernstein.z k, bernstein.z j) *
        modQBernstein2D k j n m q p.1 p.2 =
        modQBernstein k n q p.1 * modQBernstein j m q p.2 := fun k j ↦ by
    rw [ContinuousMap.one_apply, one_mul, modQBernstein2D_eq_mul]
  simp_rw [h1, ← Finset.sum_mul_sum, sum_modQBernstein_fin, qBracket_add_qBracket_one_sub hq]

private lemma sum_nat_mul_modQBernstein {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ)) * modQBernstein k n q x) =
      Real.qBracket q x *
        (1 + (1 - q) * Real.qBracket q x * Real.qBracket q (1 - x)) ^ (n - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, Nat.succ_sub_one]
  have hr0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hterm :
      (∑ k ∈ Finset.range (r + 1),
        (((k + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) * modQBernstein (k + 1) (r + 1) q x) =
        Real.qBracket q x * ∑ k ∈ Finset.range (r + 1), modQBernstein k r q x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Finset.mem_range_succ_iff.mp hk
    have hkr' : k + 1 ≤ r + 1 := Nat.succ_le_succ hkr
    simp only [modQBernstein_def, hkr', hkr, ↓reduceIte, Nat.succ_sub_succ_eq_sub,
      pow_succ (Real.qBracket q x)]
    have hch : (((r + 1).choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((r + 1 : ℕ) : ℝ) * ((r.choose k : ℕ) : ℝ) := by
      exact_mod_cast choose_succ_mul_succ r k
    field_simp
    have hch' : ((k + 1 : ℕ) : ℝ) * ((r + 1).choose (k + 1) : ℝ) =
        ((r + 1 : ℕ) : ℝ) * (r.choose k : ℝ) := by
      rw [mul_comm]; exact hch
    push_cast at hch' ⊢
    linear_combination
      (Real.qBracket q x ^ k * Real.qBracket q x * Real.qBracket q (1 - x) ^ (r - k)) * hch'
  rw [hterm, sum_modQBernstein, qBracket_add_qBracket_one_sub hq]

private lemma sum_nat_mul_modQBernstein_fin {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    (∑ k : Fin (n + 1), ((k : ℝ) / (n : ℝ)) * modQBernstein k n q x) =
      Real.qBracket q x *
        (1 + (1 - q) * Real.qBracket q x * Real.qBracket q (1 - x)) ^ (n - 1) := by
  rw [← Finset.sum_range (fun k : ℕ ↦ ((k : ℝ) / (n : ℝ)) * modQBernstein k n q x),
    sum_nat_mul_modQBernstein hn hq x]

/-- Bilinear coordinate function $(x, y) \mapsto xy$ on $I \times I$. -/
noncomputable def coordProd2D : C(unitInterval × unitInterval, ℝ) where
  toFun p := (p.1 : ℝ) * (p.2 : ℝ)
  continuous_toFun := by fun_prop

/-- Pointwise evaluation of `coordProd2D`. -/
@[simp, grind =]
theorem coordProd2D_apply (p : unitInterval × unitInterval) :
    coordProd2D p = (p.1 : ℝ) * (p.2 : ℝ) := rfl

/-- Evaluation of the two-variable modified $q$-Bernstein operator on the bilinear test function
$f(x, y) = xy$:
$\mathbf{B}_{n, m}(f; x, y, q) = [x]_q [y]_q (1 + (1 - q)[x]_q [1 - x]_q)^{n - 1}
(1 + (1 - q)[y]_q [1 - y]_q)^{m - 1}$ for $n, m \ge 1$ and $q > 0$. -/
theorem modQBernstein2DOp_coordProd2D (n m : ℕ) (hn : 0 < n) (hm : 0 < m) {q : ℝ} (hq : 0 < q)
    (p : unitInterval × unitInterval) :
    modQBernstein2DOp n m hn hm hq coordProd2D p =
      Real.qBracket q p.1 * Real.qBracket q p.2 *
        (1 + (1 - q) * Real.qBracket q p.1 * Real.qBracket q (1 - p.1)) ^ (n - 1) *
        (1 + (1 - q) * Real.qBracket q p.2 * Real.qBracket q (1 - p.2)) ^ (m - 1) := by
  rw [modQBernstein2DOp_apply]
  have hterm : ∀ k : Fin (n + 1), ∀ j : Fin (m + 1),
      coordProd2D (bernstein.z k, bernstein.z j) * modQBernstein2D k j n m q p.1 p.2 =
        (((k : ℝ) / (n : ℝ)) * modQBernstein k n q p.1) *
          (((j : ℝ) / (m : ℝ)) * modQBernstein j m q p.2) := fun k j ↦ by
    rw [coordProd2D_apply, bernstein.z, bernstein.z, modQBernstein2D_eq_mul]
    ring
  simp_rw [hterm, ← Finset.sum_mul_sum, sum_nat_mul_modQBernstein_fin hn hq p.1,
    sum_nat_mul_modQBernstein_fin hm hq p.2]
  ring

end SymmetryAndOperator

/-! ### 3. Degree elevation and index-step ratio (Theorems 6 and 7) -/

section DegreeElevationAndRatio

private lemma modQBernstein1D_degree_elevate {k n : ℕ} (hkn : k ≤ n) {q : ℝ} (hq : 0 < q)
    (x : ℝ) :
    (1 + (1 - q) * Real.qBracket q x * Real.qBracket q (1 - x)) * modQBernstein k n q x =
      (((n - k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * modQBernstein k (n + 1) q x +
        (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * modQBernstein (k + 1) (n + 1) q x := by
  rw [← qBracket_add_qBracket_one_sub hq x]
  have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h1 :
      (((n - k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * modQBernstein k (n + 1) q x =
        Real.qBracket q (1 - x) * modQBernstein k n q x := by
    have hkn' : k ≤ n + 1 := Nat.le_succ_of_le hkn
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    simp only [modQBernstein_def, hkn', hkn, ↓reduceIte, hsub, pow_succ (Real.qBracket q (1 - x))]
    have hch : (((n - k + 1 : ℕ) : ℝ)) * (((n + 1).choose k : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℕ) : ℝ) := by
      rw [mul_comm]
      exact_mod_cast choose_succ_mul_sub n k hkn
    field_simp
    linear_combination
      (Real.qBracket q x ^ k * Real.qBracket q (1 - x) ^ (n - k) * Real.qBracket q (1 - x)) * hch
  have h2 :
      (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * modQBernstein (k + 1) (n + 1) q x =
        Real.qBracket q x * modQBernstein k n q x := by
    have hkn' : k + 1 ≤ n + 1 := Nat.succ_le_succ hkn
    simp only [modQBernstein_def, hkn', hkn, ↓reduceIte, Nat.succ_sub_succ_eq_sub,
      pow_succ (Real.qBracket q x)]
    have hch : ((k + 1 : ℕ) : ℝ) * (((n + 1).choose (k + 1) : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℕ) : ℝ) := by
      rw [mul_comm]
      exact_mod_cast choose_succ_mul_succ n k
    field_simp
    linear_combination
      (Real.qBracket q x ^ k * Real.qBracket q x * Real.qBracket q (1 - x) ^ (n - k)) * hch
  rw [h1, h2]
  ring

/-- Degree-elevation linear combination expressing
$(1 + (1 - q)[x]_q [1 - x]_q)(1 + (1 - q)[y]_q [1 - y]_q) B_{k, j; n, m}(x, y; q)$ in terms of
modified $q$-Bernstein polynomials of degree $(n + 1, m + 1)$ for $k \le n$, $j \le m$, and
$q > 0$. -/
theorem modQBernstein2D_degree_elevate {k j n m : ℕ} (hkn : k ≤ n) (hjm : j ≤ m)
    {q : ℝ} (hq : 0 < q) (x y : ℝ) :
    (1 + (1 - q) * Real.qBracket q x * Real.qBracket q (1 - x)) *
        (1 + (1 - q) * Real.qBracket q y * Real.qBracket q (1 - y)) *
        modQBernstein2D k j n m q x y =
      (((n - k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          (((m - j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          modQBernstein2D k j (n + 1) (m + 1) q x y +
        (((n - k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          (((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          modQBernstein2D k (j + 1) (n + 1) (m + 1) q x y +
        (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          (((m - j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          modQBernstein2D (k + 1) j (n + 1) (m + 1) q x y +
        (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          (((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          modQBernstein2D (k + 1) (j + 1) (n + 1) (m + 1) q x y := by
  have hx := modQBernstein1D_degree_elevate hkn hq x
  have hy := modQBernstein1D_degree_elevate hjm hq y
  calc
    (1 + (1 - q) * Real.qBracket q x * Real.qBracket q (1 - x)) *
        (1 + (1 - q) * Real.qBracket q y * Real.qBracket q (1 - y)) *
        modQBernstein2D k j n m q x y
      = ((1 + (1 - q) * Real.qBracket q x * Real.qBracket q (1 - x)) * modQBernstein k n q x) *
          ((1 + (1 - q) * Real.qBracket q y * Real.qBracket q (1 - y)) *
            modQBernstein j m q y) := by
        rw [modQBernstein2D_eq_mul]; ring
    _ = ((((n - k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * modQBernstein k (n + 1) q x +
            (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * modQBernstein (k + 1) (n + 1) q x) *
          ((((m - j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * modQBernstein j (m + 1) q y +
            (((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * modQBernstein (j + 1) (m + 1) q y) := by
        rw [hx, hy]
    _ = (((n - k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          (((m - j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          modQBernstein2D k j (n + 1) (m + 1) q x y +
        (((n - k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          (((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          modQBernstein2D k (j + 1) (n + 1) (m + 1) q x y +
        (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          (((m - j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          modQBernstein2D (k + 1) j (n + 1) (m + 1) q x y +
        (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          (((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          modQBernstein2D (k + 1) (j + 1) (n + 1) (m + 1) q x y := by
        simp_rw [modQBernstein2D_eq_mul]
        ring

/-- Index-step ratio identity relating $B_{k, j; n, m}(x, y; q)$ to
$B_{k - 1, j - 1; n, m}(x, y; q)$ for $1 \le k \le n$, $1 \le j \le m$, and nonvanishing
complementary $q$-brackets $[1 - x]_q \neq 0$, $[1 - y]_q \neq 0$. -/
theorem modQBernstein2D_step_ratio {k j n m : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hj : 1 ≤ j)
    (hjm : j ≤ m) {q x y : ℝ} (hx : Real.qBracket q (1 - x) ≠ 0)
    (hy : Real.qBracket q (1 - y) ≠ 0) :
    modQBernstein2D k j n m q x y =
      (((n - k + 1 : ℕ) : ℝ) / (k : ℝ)) * (((m - j + 1 : ℕ) : ℝ) / (j : ℝ)) *
        ((Real.qBracket q x * Real.qBracket q y) /
          (Real.qBracket q (1 - x) * Real.qBracket q (1 - y))) *
        modQBernstein2D (k - 1) (j - 1) n m q x y := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hj)
  have hch1 : ((n.choose k : ℕ) : ℝ) * (k : ℝ) =
      ((n.choose (k - 1) : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) := by
    have hnat : n.choose k * k = n.choose (k - 1) * (n - k + 1) := by
      have h0 := Nat.choose_succ_right_eq n (k - 1)
      rw [Nat.sub_add_cancel hk, show n - (k - 1) = n - k + 1 by omega] at h0
      exact h0
    exact_mod_cast hnat
  have hch2 : ((m.choose j : ℕ) : ℝ) * (j : ℝ) =
      ((m.choose (j - 1) : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) := by
    have hnat : m.choose j * j = m.choose (j - 1) * (m - j + 1) := by
      have h0 := Nat.choose_succ_right_eq m (j - 1)
      rw [Nat.sub_add_cancel hj, show m - (j - 1) = m - j + 1 by omega] at h0
      exact h0
    exact_mod_cast hnat
  have hpk : (Real.qBracket q x) ^ k = (Real.qBracket q x) ^ (k - 1) * Real.qBracket q x := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  have hpj : (Real.qBracket q y) ^ j = (Real.qBracket q y) ^ (j - 1) * Real.qBracket q y := by
    conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ]
  have hpnk : (Real.qBracket q (1 - x)) ^ (n - (k - 1)) =
      (Real.qBracket q (1 - x)) ^ (n - k) * Real.qBracket q (1 - x) := by
    rw [show n - (k - 1) = (n - k) + 1 by omega, pow_succ]
  have hpmj : (Real.qBracket q (1 - y)) ^ (m - (j - 1)) =
      (Real.qBracket q (1 - y)) ^ (m - j) * Real.qBracket q (1 - y) := by
    rw [show m - (j - 1) = (m - j) + 1 by omega, pow_succ]
  rw [modQBernstein2D_eq_prod, modQBernstein2D_eq_prod, hpk, hpj, hpnk, hpmj]
  field_simp
  have hprod :
      ((n.choose k : ℝ) * (k : ℝ)) * ((m.choose j : ℝ) * (j : ℝ)) =
        (((n - k + 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ)) *
          ((n.choose (k - 1) : ℝ) * (m.choose (j - 1) : ℝ)) := by
    rw [hch1, hch2]
    ring
  linear_combination
    (Real.qBracket q x * Real.qBracket q x ^ (k - 1) *
      Real.qBracket q y * Real.qBracket q y ^ (j - 1)) * hprod

end DegreeElevationAndRatio

/-! ### 4. Monomial power expansion and inversion formula (Theorems 8 and 9) -/

section PowerExpansionAndInversion

private lemma modQBernstein1D_eq_sum_qBracket_pow {k n : ℕ} (hkn : k ≤ n) {q : ℝ} (hq : 0 < q)
    (x : ℝ) :
    modQBernstein k n q x =
      ∑ l ∈ Finset.Icc k n,
        (n.choose l : ℝ) * (l.choose k : ℝ) * (-1 : ℝ) ^ (l - k) *
          q ^ (((l - k : ℕ) : ℝ) * (1 - x)) * (Real.qBracket q x) ^ l := by
  have hbij :
      (∑ l ∈ Finset.Icc k n,
        (n.choose l : ℝ) * (l.choose k : ℝ) * (-1 : ℝ) ^ (l - k) *
          q ^ (((l - k : ℕ) : ℝ) * (1 - x)) * (Real.qBracket q x) ^ l) =
        ∑ a ∈ Finset.range (n - k + 1),
          (n.choose (a + k) : ℝ) * ((a + k).choose k : ℝ) * (-1 : ℝ) ^ a *
            q ^ ((a : ℝ) * (1 - x)) * (Real.qBracket q x) ^ (a + k) := by
    refine Finset.sum_nbij (fun l ↦ l - k) ?_ ?_ ?_ ?_
    · intro l hl
      have := Finset.mem_Icc.mp hl
      exact Finset.mem_range.mpr (by omega)
    · intro l₁ hl₁ l₂ hl₂ heq
      have := (Finset.mem_Icc.mp hl₁).1
      have := (Finset.mem_Icc.mp hl₂).1
      dsimp only at heq
      omega
    · intro a ha
      have := Finset.mem_range.mp ha
      exact ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel a k⟩
    · intro l hl
      have hkl := (Finset.mem_Icc.mp hl).1
      rw [Nat.sub_add_cancel hkl]
  simp only [modQBernstein_def, hkn, ↓reduceIte]
  rw [qBracket_one_sub_eq_one_sub_mul hq x, sub_eq_add_neg, add_comm 1 _, add_pow, hbij,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hak : a + k ≤ n := by have := Finset.mem_range.mp ha; omega
  have hcmul : (n.choose (a + k) : ℝ) * ((a + k).choose k : ℝ) =
      (n.choose k : ℝ) * ((n - k).choose a : ℝ) := by
    exact_mod_cast
      (by simpa [Nat.add_sub_cancel] using Nat.choose_mul (n := n) (Nat.le_add_left k a))
  have hpowq : (q ^ (1 - x)) ^ a = q ^ ((a : ℝ) * (1 - x)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, mul_comm]
  rw [hcmul, ← hpowq, pow_add (Real.qBracket q x) a k, neg_pow, mul_pow]
  ring

/-- Expansion of $B_{k, j; n, m}(x, y; q)$ in powers $[x]_q^l [y]_q^r$ for $k \le n$, $j \le m$,
and $q > 0$. -/
theorem modQBernstein2D_eq_sum_qBracket_pow {k j n m : ℕ} (hkn : k ≤ n) (hjm : j ≤ m)
    {q : ℝ} (hq : 0 < q) (x y : ℝ) :
    modQBernstein2D k j n m q x y =
      ∑ l ∈ Finset.Icc k n, ∑ r ∈ Finset.Icc j m,
        (n.choose l : ℝ) * (l.choose k : ℝ) * (m.choose r : ℝ) * (r.choose j : ℝ) *
          (-1 : ℝ) ^ (l - k + (r - j)) *
          q ^ (((l - k : ℕ) : ℝ) * (1 - x) + ((r - j : ℕ) : ℝ) * (1 - y)) *
          (Real.qBracket q x) ^ l * (Real.qBracket q y) ^ r := by
  rw [modQBernstein2D_eq_mul, modQBernstein1D_eq_sum_qBracket_pow hkn hq x,
    modQBernstein1D_eq_sum_qBracket_pow hjm hq y, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [pow_add (-1 : ℝ), Real.rpow_add hq]
  ring

/-- Standing-domain counterexample ($n = m = 1$, $k = j = 0$, $q = 1 / 2 \in (0, 1)$,
$x = y = 1 / 2 \in [0, 1]$) refuting the replacement of $\binom{m}{r}\binom{r}{j}$ by
$\binom{m}{j}\binom{j}{r}$ in Theorem 8. -/
theorem modQBernstein2D_ne_typo_binomial_witness :
    modQBernstein2D 0 0 1 1 (1 / 2) (1 / 2) (1 / 2) ≠
      ∑ l ∈ Finset.Icc 0 1, ∑ r ∈ Finset.Icc 0 1,
        (Nat.choose 1 l : ℝ) * (l.choose 0 : ℝ) * (Nat.choose 1 0 : ℝ) * (Nat.choose 0 r : ℝ) *
          (-1 : ℝ) ^ (l - 0 + (r - 0)) *
          (1 / 2 : ℝ) ^ (((l - 0 : ℕ) : ℝ) * (1 - 1 / 2) + ((r - 0 : ℕ) : ℝ) * (1 - 1 / 2)) *
          (Real.qBracket (1 / 2) (1 / 2)) ^ l * (Real.qBracket (1 / 2) (1 / 2)) ^ r := by
  intro heq
  have hlhs :
      modQBernstein2D 0 0 1 1 (1 / 2) (1 / 2) (1 / 2) =
        (Real.qBracket (1 / 2) (1 / 2)) ^ 2 := by
    rw [modQBernstein2D_eq_prod]
    norm_num
    ring
  have hrhs :
      (∑ l ∈ Finset.Icc 0 1, ∑ r ∈ Finset.Icc 0 1,
        (Nat.choose 1 l : ℝ) * (l.choose 0 : ℝ) * (Nat.choose 1 0 : ℝ) * (Nat.choose 0 r : ℝ) *
          (-1 : ℝ) ^ (l - 0 + (r - 0)) *
          (1 / 2 : ℝ) ^ (((l - 0 : ℕ) : ℝ) * (1 - 1 / 2) + ((r - 0 : ℕ) : ℝ) * (1 - 1 / 2)) *
          (Real.qBracket (1 / 2) (1 / 2)) ^ l * (Real.qBracket (1 / 2) (1 / 2)) ^ r) =
        1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * Real.qBracket (1 / 2) (1 / 2) := by
    have hIcc : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := rfl
    rw [hIcc]
    simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    norm_num
    ring
  rw [hlhs, hrhs] at heq
  set u : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hbr : Real.qBracket (1 / 2) (1 / 2) = 2 - 2 * u := by
    rw [qBracket_eq_one_sub_pow_div (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    dsimp [u]
    ring
  have hu2 : u ^ 2 = 1 / 2 := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [hbr] at heq
  nlinarith [hu2]

private lemma sum_Icc_choose_div_mul_modQBernstein1D {l n : ℕ} (hln : l ≤ n) (q x : ℝ) :
    (∑ k ∈ Finset.Icc l n, ((k.choose l : ℝ) / (n.choose l : ℝ)) * modQBernstein k n q x) =
      (Real.qBracket q x) ^ l * (Real.qBracket q (1 - x) + Real.qBracket q x) ^ (n - l) := by
  have hchoose_pos : (n.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hln).ne'
  have hbij :
      (∑ k ∈ Finset.Icc l n, ((k.choose l : ℝ) / (n.choose l : ℝ)) * modQBernstein k n q x) =
        ∑ s ∈ Finset.range (n - l + 1),
          (((s + l).choose l : ℝ) / (n.choose l : ℝ)) * modQBernstein (s + l) n q x := by
    refine Finset.sum_nbij (fun k ↦ k - l) ?_ ?_ ?_ ?_
    · intro k hk
      have := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      have := (Finset.mem_Icc.mp hk₁).1
      have := (Finset.mem_Icc.mp hk₂).1
      dsimp only at heq
      omega
    · intro s hs
      have := Finset.mem_range.mp hs
      exact ⟨s + l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel s l⟩
    · intro k hk
      have hlk := (Finset.mem_Icc.mp hk).1
      rw [Nat.sub_add_cancel hlk]
  rw [hbij, add_comm (Real.qBracket q (1 - x)), add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsl : s + l ≤ n := by have := Finset.mem_range.mp hs; omega
  have hcmul : (n.choose (s + l) : ℝ) * ((s + l).choose l : ℝ) =
      (n.choose l : ℝ) * ((n - l).choose s : ℝ) := by
    exact_mod_cast
      (by simpa [Nat.add_sub_cancel] using Nat.choose_mul (n := n) (Nat.le_add_left l s))
  rw [modQBernstein_eq_prod, show n - (s + l) = n - l - s by omega, pow_add (Real.qBracket q x) s l]
  refine (div_mul_eq_mul_div _ _ _).trans ?_
  refine (div_eq_iff hchoose_pos).mpr ?_
  calc
    ((s + l).choose l : ℝ) * ((n.choose (s + l) : ℝ) *
        (Real.qBracket q x ^ s * Real.qBracket q x ^ l) * Real.qBracket q (1 - x) ^ (n - l - s))
      = ((n.choose (s + l) : ℝ) * ((s + l).choose l : ℝ)) *
          (Real.qBracket q x ^ l * Real.qBracket q x ^ s *
            Real.qBracket q (1 - x) ^ (n - l - s)) := by ring
    _ = Real.qBracket q x ^ l * (Real.qBracket q x ^ s * Real.qBracket q (1 - x) ^ (n - l - s) *
          ((n - l).choose s : ℝ)) * (n.choose l : ℝ) := by rw [hcmul]; ring

/-- Inversion formula expressing $([x]_q [y]_q)^l$ as a linear combination of two-variable
modified $q$-Bernstein polynomials $B_{k, j; n, m}(x, y; q)$ for $l \le n$, $l \le m$, and
nonvanishing normalizing factors $[1 - x]_q + [x]_q \neq 0$, $[1 - y]_q + [y]_q \neq 0$. -/
theorem qBracket_mul_pow_eq_sum_modQBernstein2D {l n m : ℕ} (hln : l ≤ n) (hlm : l ≤ m)
    {q x y : ℝ}
    (hx : Real.qBracket q (1 - x) + Real.qBracket q x ≠ 0)
    (hy : Real.qBracket q (1 - y) + Real.qBracket q y ≠ 0) :
    (Real.qBracket q x * Real.qBracket q y) ^ l =
      (1 / ((Real.qBracket q (1 - x) + Real.qBracket q x) ^ (n - l) *
            (Real.qBracket q (1 - y) + Real.qBracket q y) ^ (m - l))) *
        ∑ k ∈ Finset.Icc l n, ∑ j ∈ Finset.Icc l m,
          (((k.choose l : ℝ) * (j.choose l : ℝ)) /
            ((n.choose l : ℝ) * (m.choose l : ℝ))) *
            modQBernstein2D k j n m q x y := by
  have hdsum :
      (∑ k ∈ Finset.Icc l n, ∑ j ∈ Finset.Icc l m,
        (((k.choose l : ℝ) * (j.choose l : ℝ)) /
          ((n.choose l : ℝ) * (m.choose l : ℝ))) *
          modQBernstein2D k j n m q x y) =
        (∑ k ∈ Finset.Icc l n, ((k.choose l : ℝ) / (n.choose l : ℝ)) * modQBernstein k n q x) *
          ∑ j ∈ Finset.Icc l m, ((j.choose l : ℝ) / (m.choose l : ℝ)) * modQBernstein j m q y := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [modQBernstein2D_eq_mul, ← div_mul_div_comm]
    ring
  have hxpow : (Real.qBracket q (1 - x) + Real.qBracket q x) ^ (n - l) ≠ 0 := pow_ne_zero _ hx
  have hypow : (Real.qBracket q (1 - y) + Real.qBracket q y) ^ (m - l) ≠ 0 := pow_ne_zero _ hy
  rw [hdsum, sum_Icc_choose_div_mul_modQBernstein1D hln q x,
    sum_Icc_choose_div_mul_modQBernstein1D hlm q y, mul_pow]
  field_simp

/-- Standing-domain inversion formula expressing $([x]_q [y]_q)^l$ in terms of
$B_{k, j; n, m}(x, y; q)$ for $0 < q < 1$, $(x, y) \in [0, 1]^2$, $l \le n$, and $l \le m$. -/
theorem qBracket_mul_pow_eq_sum_modQBernstein2D_unitInterval {l n m : ℕ}
    (hln : l ≤ n) (hlm : l ≤ m) {q x y : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    (Real.qBracket q x * Real.qBracket q y) ^ l =
      (1 / ((Real.qBracket q (1 - x) + Real.qBracket q x) ^ (n - l) *
            (Real.qBracket q (1 - y) + Real.qBracket q y) ^ (m - l))) *
        ∑ k ∈ Finset.Icc l n, ∑ j ∈ Finset.Icc l m,
          (((k.choose l : ℝ) * (j.choose l : ℝ)) /
            ((n.choose l : ℝ) * (m.choose l : ℝ))) *
            modQBernstein2D k j n m q x y :=
  qBracket_mul_pow_eq_sum_modQBernstein2D hln hlm
    (by linarith [one_le_qBracket_add_qBracket_one_sub hq0 hq1 hx])
    (by linarith [one_le_qBracket_add_qBracket_one_sub hq0 hq1 hy])

end PowerExpansionAndInversion

end Papers.arxiv_1205_4192
