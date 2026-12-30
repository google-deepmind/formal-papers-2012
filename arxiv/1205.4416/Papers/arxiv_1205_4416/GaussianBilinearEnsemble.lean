/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianOrbitEnsemble
public import Papers.arxiv_1205_4416.GaussianPoissonSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Gasket Positive Cone & Gaussian-Windowed Bilinear Ensemble

Provides:
1. **Bounded-gasket positive-cone preservation & positive definiteness of `parabolicQuad`**:
   - `bounded_root_sum_pos`: any bounded Descartes root quadruple
     ($v_0(0) < 0 < v_0(1), v_0(2), v_0(3)$) lies in the positive cone
     $v_0(0) + v_0(1) + v_0(2) + v_0(3) > 0$.
   - `apollonianMonoid_preserves_sum_pos`: the Apollonian group preserves the positive cone.
   - `parabolicA_pos_of_pos_cone` & `parabolicC_pos_of_pos_cone`: for any positive-cone Descartes
     quadruple with $v(0) > 0$, both $A = v(0) + v(1) > 0$ and $C = v(0) + v(2) > 0$, so
     `parabolicQuad v` is strictly positive definite with $A C - B^2 = v(0)^2 > 0$.
   - `parabolicQuad_coord_bounds`: elliptic upper bounds $y^2 \le (A / a^2) f(x, y)$ and
     $x^2 \le (C / a^2) f(x, y)$.
2. **Gaussian-windowed bilinear representation count & exponential sum**:
   - `gaussWeight X x y`: $\exp(-\pi (x^2 + y^2) / X^2) > 0$.
   - `gaussQuadSum_nonzero_tail_le`: sharp bound
     $\sum_{(u, v) \neq (0, 0)} e^{-\pi d^2 (u^2 + v^2) / X^2} \le 16 X^2 / d^2$ for all
     $d \ge 1, X > 0$.
   - `gaussExpSumSlice`, `gaussExpSumMain`, `gaussExpSumFull`: Möbius-truncated and full
     Gaussian-windowed bilinear exponential sums, with `gaussExpSumSlice_poisson` lifting
     `gaussQuadSum_poisson` directly to the Apollonian ensemble.
   - `norm_gaussExpSumSlice_le`: unconditional Section 7 pointwise bound (`eq:hatRfuBnd`) via
     `gaussQuadSum_poisson`, `lemma_5_5_general`, `norm_gaussQuadIntegral_le`, and
     `tsum_exp_neg_sq_le`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real ArithmeticFunction

/-! ### 1. Bounded-Gasket Positive Cone & Positive Definiteness of `parabolicQuad` -/

/-- Any bounded Descartes root quadruple (`v₀ 0 < 0`, `0 < v₀ 1`, `0 < v₀ 2`, `0 < v₀ 3`)
has strictly positive coordinate sum `0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3`. -/
theorem bounded_root_sum_pos {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (h0 : v₀ 0 < 0) (h1 : 0 < v₀ 1) (h2 : 0 < v₀ 2) (h3 : 0 < v₀ 3) :
    0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3 := by
  have hQ : 2 * (v₀ 0 ^ 2 + v₀ 1 ^ 2 + v₀ 2 ^ 2 + v₀ 3 ^ 2) =
      (v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) ^ 2 := by
    unfold descartesForm at hdesc
    linarith
  by_contra hle
  push Not at hle
  have hS : v₀ 1 + v₀ 2 + v₀ 3 ≤ -v₀ 0 := by linarith
  have hpos_sum : 0 < v₀ 1 + v₀ 2 + v₀ 3 := by linarith
  have hsq1 : (v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) ^ 2 ≤ v₀ 0 ^ 2 := by nlinarith
  nlinarith [sq_nonneg (v₀ 1), sq_nonneg (v₀ 2), sq_nonneg (v₀ 3)]

/-- Each Apollonian generator `S1`, `S2`, `S3`, `S4` preserves the positive cone
`0 < v 0 + v 1 + v 2 + v 3` on the Descartes null cone `descartesForm v = 0`. -/
private lemma reflection_preserves_sum_pos {v : Fin 4 → ℤ} (hdesc : descartesForm v = 0)
    (hsum : 0 < v 0 + v 1 + v 2 + v 3) (i : Fin 4) :
    0 < 3 * (v 0 + v 1 + v 2 + v 3) - 4 * v i := by
  have hQ : 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) = (v 0 + v 1 + v 2 + v 3) ^ 2 := by
    unfold descartesForm at hdesc; linarith
  set S := v 0 + v 1 + v 2 + v 3
  -- (S - v i)² = (sum of other 3)² ≤ 3 * (sum of squares of other 3) = 3 * (S²/2 - (v i)²)
  have hcs : (S - v i) ^ 2 ≤ 3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v i ^ 2) := by
    fin_cases i <;> dsimp only [S]
    · change (v 0 + v 1 + v 2 + v 3 - v 0) ^ 2 ≤
        3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 0 ^ 2)
      nlinarith [sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 3), sq_nonneg (v 3 - v 1)]
    · change (v 0 + v 1 + v 2 + v 3 - v 1) ^ 2 ≤
        3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 1 ^ 2)
      nlinarith [sq_nonneg (v 0 - v 2), sq_nonneg (v 2 - v 3), sq_nonneg (v 3 - v 0)]
    · change (v 0 + v 1 + v 2 + v 3 - v 2) ^ 2 ≤
        3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 2 ^ 2)
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 3), sq_nonneg (v 3 - v 0)]
    · change (v 0 + v 1 + v 2 + v 3 - v 3) ^ 2 ≤
        3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 3 ^ 2)
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 0)]
  -- 2 * (S - v i)² ≤ 3 * (S² - 2 (v i)²)  ==>  8 (v i)² - 4 S (v i) - S² ≤ 0
  have hquad : 8 * v i ^ 2 - 4 * S * v i - S ^ 2 ≤ 0 := by nlinarith
  -- If 4 v i ≥ 3 S, then 8 (v i)² - 4 S (v i) - S² = (1/2) (4 v i)² - S (4 v i) - S²
  --   ≥ (9/2 - 3 - 1) S² = (1/2) S² > 0, contradiction!
  by_contra hle
  push Not at hle
  nlinarith

/-- The Apollonian monoid preserves the positive cone `0 < v 0 + v 1 + v 2 + v 3` on the
Descartes null cone. -/
theorem apollonianMonoid_preserves_sum_pos {g : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : g ∈ apollonianMonoid) :
    ∀ {v : Fin 4 → ℤ}, descartesForm v = 0 → 0 < v 0 + v 1 + v 2 + v 3 →
      0 < (g *ᵥ v) 0 + (g *ᵥ v) 1 + (g *ᵥ v) 2 + (g *ᵥ v) 3 := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    intro v hdesc hsum
    rcases hx with rfl | rfl | rfl | rfl
    · have h := reflection_preserves_sum_pos hdesc hsum 0
      have heq : (S1 *ᵥ v) 0 + (S1 *ᵥ v) 1 + (S1 *ᵥ v) 2 + (S1 *ᵥ v) 3 =
          3 * (v 0 + v 1 + v 2 + v 3) - 4 * v 0 := by
        simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      linarith
    · have h := reflection_preserves_sum_pos hdesc hsum 1
      have heq : (S2 *ᵥ v) 0 + (S2 *ᵥ v) 1 + (S2 *ᵥ v) 2 + (S2 *ᵥ v) 3 =
          3 * (v 0 + v 1 + v 2 + v 3) - 4 * v 1 := by
        simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      linarith
    · have h := reflection_preserves_sum_pos hdesc hsum 2
      have heq : (S3 *ᵥ v) 0 + (S3 *ᵥ v) 1 + (S3 *ᵥ v) 2 + (S3 *ᵥ v) 3 =
          3 * (v 0 + v 1 + v 2 + v 3) - 4 * v 2 := by
        simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      linarith
    · have h := reflection_preserves_sum_pos hdesc hsum 3
      have heq : (S4 *ᵥ v) 0 + (S4 *ᵥ v) 1 + (S4 *ᵥ v) 2 + (S4 *ᵥ v) 3 =
          3 * (v 0 + v 1 + v 2 + v 3) - 4 * v 3 := by
        simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      linarith
  | one =>
    intro v _ hsum
    simpa using hsum
  | mul x y hx hy ihx ihy =>
    intro v hdesc hsum
    rw [← Matrix.mulVec_mulVec]
    have hdesc_y : descartesForm (y *ᵥ v) = 0 := by
      have hp := apollonianMonoid_preserves hy
      rw [hp.2 v, hdesc]
    exact ihx hdesc_y (ihy hdesc hsum)

/-- For any positive-cone Descartes quadruple `v` with `0 < v 0`, `parabolicA v = v 0 + v 1 > 0`
and `parabolicC v = v 0 + v 2 > 0`. -/
theorem parabolicAC_pos_of_pos_cone {v : Fin 4 → ℤ} (hdesc : descartesForm v = 0)
    (hsum : 0 < v 0 + v 1 + v 2 + v 3) (h0 : 0 < v 0) :
    0 < parabolicA v ∧ 0 < parabolicC v := by
  have hdisc := parabolicQuad_disc hdesc
  have hAC : 0 < parabolicA v * parabolicC v := by nlinarith [sq_nonneg (parabolicB v)]
  have hA_ne : parabolicA v ≠ 0 := by intro h; rw [h, zero_mul] at hAC; omega
  have hC_ne : parabolicC v ≠ 0 := by intro h; rw [h, mul_zero] at hAC; omega
  by_contra hneg
  have hboth_neg : parabolicA v < 0 ∧ parabolicC v < 0 := by
    by_cases hA : 0 < parabolicA v
    · have hC : parabolicC v < 0 := by
        by_contra hC'; push Not at hC'
        have : 0 < parabolicC v := lt_of_le_of_ne hC' hC_ne.symm
        exact hneg ⟨hA, this⟩
      nlinarith
    · push Not at hA
      have hA' : parabolicA v < 0 := lt_of_le_of_ne hA hA_ne
      have hC' : parabolicC v < 0 := by nlinarith
      exact ⟨hA', hC'⟩
  -- Also v 0 + v 3 < 0 because 4 (v 0 + v 1)(v 0 + v 3) = 4 (v 0)² + (v 0 + v 1 + v 3 - v 2)² > 0
  have hD_prod : 4 * (v 0 + v 1) * (v 0 + v 3) =
      4 * v 0 ^ 2 + (v 0 + v 1 + v 3 - v 2) ^ 2 := by
    unfold descartesForm at hdesc; linarith
  have hD_neg : v 0 + v 3 < 0 := by
    have h1 : v 0 + v 1 < 0 := hboth_neg.1
    nlinarith [sq_nonneg (v 0 + v 1 + v 3 - v 2)]
  have h1 : v 0 + v 1 < 0 := hboth_neg.1
  have h2 : v 0 + v 2 < 0 := hboth_neg.2
  linarith

/-- Elliptic coordinate upper bounds for a positive-definite parabolic quadratic form
$f_v(x, y) = A x^2 + 2 B x y + C y^2$ with $A C - B^2 = a^2 > 0$:
$$a^2 y^2 \le A \cdot f_v(x, y) \qquad\text{and}\qquad a^2 x^2 \le C \cdot f_v(x, y).$$ -/
theorem parabolicQuad_coord_bounds {v : Fin 4 → ℤ} (hdesc : descartesForm v = 0) (x y : ℤ) :
    v 0 ^ 2 * y ^ 2 ≤ parabolicA v * parabolicQuad v x y ∧
      v 0 ^ 2 * x ^ 2 ≤ parabolicC v * parabolicQuad v x y := by
  have hdisc := parabolicQuad_disc hdesc
  constructor
  · have hid : parabolicA v * parabolicQuad v x y - v 0 ^ 2 * y ^ 2 =
        (parabolicA v * x + parabolicB v * y) ^ 2 := by
      unfold parabolicQuad
      have : parabolicA v * parabolicC v = parabolicB v ^ 2 + v 0 ^ 2 := by linarith
      nlinarith
    linarith [sq_nonneg (parabolicA v * x + parabolicB v * y)]
  · have hid : parabolicC v * parabolicQuad v x y - v 0 ^ 2 * x ^ 2 =
        (parabolicC v * y + parabolicB v * x) ^ 2 := by
      unfold parabolicQuad
      have : parabolicA v * parabolicC v = parabolicB v ^ 2 + v 0 ^ 2 := by linarith
      nlinarith
    linarith [sq_nonneg (parabolicC v * y + parabolicB v * x)]

/-! ### 2. Sharp Nonzero-Lattice Gaussian Tail Bound (All $d \ge 1, X > 0$) -/

/-- For every $c > 0$, the nonzero 1D Gaussian lattice sum satisfies
$\sum_{n \in \mathbb{Z} \setminus \{0\}} e^{-c n^2} \le \min(\sqrt{\pi / c}, 4 / c)$. -/
theorem tsum_exp_neg_sq_pos_le {c : ℝ} (hc : 0 < c) :
    2 * ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      min (Real.sqrt (Real.pi / c)) (4 / c) := by
  have hnat_sum : Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := by
    have h := (summable_int_iff_summable_nat_and_neg.mp (summable_exp_neg_sq hc)).1
    simpa using h
  have hshift : Summable (fun n : ℕ ↦ Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mpr hnat_sum
  apply le_min
  · have h1 := tsum_exp_neg_sq_le hc
    have hsplit : ∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2) =
        1 + 2 * ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2))
        (by simpa using hnat_sum)
        (by refine hshift.congr fun n ↦ ?_; push_cast; ring_nf)]
      have h0 : ∑' n : ℕ, Real.exp (-c * ((n : ℤ) : ℝ) ^ 2) =
          1 + ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        simp_rw [Int.cast_natCast]; rw [hnat_sum.tsum_eq_zero_add]; simp
      have hneg : ∑' n : ℕ, Real.exp (-c * ((-(↑n + 1) : ℤ) : ℝ) ^ 2) =
          ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        congr 1; ext n; push_cast; ring_nf
      rw [h0, hneg]; ring
    linarith
  · -- Geometric comparison: exp(-c (n+1)²) ≤ exp(-c (n+1)) = exp(-c) * (exp(-c))^n
    have hlt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : Summable (fun n : ℕ ↦ Real.exp (-c) * (Real.exp (-c)) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _) hlt1).mul_left _
    have hle : ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-c) / (1 - Real.exp (-c)) := by
      calc ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)
          ≤ ∑' n : ℕ, Real.exp (-c) * (Real.exp (-c)) ^ n := by
            refine Summable.tsum_le_tsum (fun n ↦ ?_) hshift hgeom
            rw [← Real.exp_natCast_mul, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
            have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
            push_cast at hsq ⊢
            nlinarith
        _ = Real.exp (-c) * ∑' n : ℕ, (Real.exp (-c)) ^ n := tsum_mul_left
        _ = Real.exp (-c) * (1 - Real.exp (-c))⁻¹ := by
            rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) hlt1]
        _ = Real.exp (-c) / (1 - Real.exp (-c)) := by rw [div_eq_mul_inv]
    -- Elementary bound: exp(-c) / (1 - exp(-c)) = 1 / (exp(c) - 1) ≤ 1 / c
    have hexp_ge : c + 1 ≤ Real.exp c := Real.add_one_le_exp c
    have hden_pos : 0 < 1 - Real.exp (-c) := sub_pos.mpr hlt1
    have hratio : Real.exp (-c) / (1 - Real.exp (-c)) ≤ 1 / c := by
      rw [div_le_div_iff₀ hden_pos hc, one_mul]
      have hmul : Real.exp c * Real.exp (-c) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h1 : (c + 1) * Real.exp (-c) ≤ 1 := by
        calc (c + 1) * Real.exp (-c) ≤ Real.exp c * Real.exp (-c) :=
              mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg _)
          _ = 1 := hmul
      linarith
    have h1c_pos : 0 < 1 / c := by positivity
    have h4c : 4 / c = 4 * (1 / c) := by ring
    linarith

/-- **Uniform Nonzero 2D Gaussian Lattice Tail Bound**:
for ALL $d \ge 1$ and $X > 0$,
$$\left(\sum_{u \in \mathbb{Z}} e^{-\pi d^2 u^2 / X^2}\right)^2 - 1 \le \frac{16 X^2}{d^2}.$$ -/
theorem gauss2D_nonzero_sum_le {d : ℕ} (hd : 1 ≤ d) {X : ℝ} (hX : 0 < X) :
    (∑' u : ℤ, Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (u : ℝ) ^ 2)) ^ 2 - 1 ≤
      16 * X ^ 2 / (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let c : ℝ := Real.pi * (d : ℝ) ^ 2 / X ^ 2
  have hc : 0 < c := by positivity
  have hnat_sum : Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := by
    have h := (summable_int_iff_summable_nat_and_neg.mp (summable_exp_neg_sq hc)).1
    simpa using h
  have hshift : Summable (fun n : ℕ ↦ Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mpr hnat_sum
  let S : ℝ := 2 * ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)
  have hS_nn : 0 ≤ S := by
    exact mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ Real.exp_nonneg _)
  have hsplit : ∑' u : ℤ, Real.exp (-c * (u : ℝ) ^ 2) = 1 + S := by
    rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2))
      (by simpa using hnat_sum)
      (by refine hshift.congr fun n ↦ ?_; push_cast; ring_nf)]
    have h0 : ∑' n : ℕ, Real.exp (-c * ((n : ℤ) : ℝ) ^ 2) =
        1 + ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      simp_rw [Int.cast_natCast]; rw [hnat_sum.tsum_eq_zero_add]; simp
    have hneg : ∑' n : ℕ, Real.exp (-c * ((-(↑n + 1) : ℤ) : ℝ) ^ 2) =
        ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      congr 1; ext n; push_cast; ring_nf
    rw [h0, hneg]; simp only [S]; ring
  rw [show (Real.pi * (d : ℝ) ^ 2 / X ^ 2) = c from rfl, hsplit]
  have hS_bd := tsum_exp_neg_sq_pos_le hc
  have hS_sqrt : S ≤ X / (d : ℝ) := by
    have h1 : S ≤ Real.sqrt (Real.pi / c) := le_trans hS_bd (min_le_left _ _)
    have h2 : Real.pi / c = (X / (d : ℝ)) ^ 2 := by
      simp only [c]; field_simp [Real.pi_ne_zero, hd_pos.ne', hX.ne']
    rw [h2, Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hS_inv : S ≤ 2 * X ^ 2 / (d : ℝ) ^ 2 := by
    have h1 : S ≤ 4 / c := le_trans hS_bd (min_le_right _ _)
    have h2 : 4 / c = (4 / Real.pi) * (X ^ 2 / (d : ℝ) ^ 2) := by
      simp only [c]; field_simp [Real.pi_ne_zero, hd_pos.ne', hX.ne']
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have h4pi : 4 / Real.pi ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    calc S ≤ (4 / Real.pi) * (X ^ 2 / (d : ℝ) ^ 2) := by rwa [← h2]
      _ ≤ 2 * (X ^ 2 / (d : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h4pi (by positivity)
      _ = 2 * X ^ 2 / (d : ℝ) ^ 2 := by ring
  have h16 : 16 * X ^ 2 / (d : ℝ) ^ 2 = 16 * (X ^ 2 / (d : ℝ) ^ 2) := by ring
  have h2_eq : 2 * X ^ 2 / (d : ℝ) ^ 2 = 2 * (X ^ 2 / (d : ℝ) ^ 2) := by ring
  have hexp_s : (1 + S) ^ 2 - 1 = 2 * S + S ^ 2 := by ring
  rw [h16, hexp_s]
  rw [h2_eq] at hS_inv
  by_cases hdx : (d : ℝ) ≤ X
  · have h1le : (1 : ℝ) ≤ X / (d : ℝ) := (one_le_div hd_pos).mpr hdx
    have hS_sq : S ^ 2 ≤ X ^ 2 / (d : ℝ) ^ 2 := by
      have : (X / (d : ℝ)) ^ 2 = X ^ 2 / (d : ℝ) ^ 2 := by ring
      rw [← this]; exact pow_le_pow_left₀ hS_nn hS_sqrt 2
    have hS_lin : S ≤ X ^ 2 / (d : ℝ) ^ 2 := by
      calc S ≤ X / (d : ℝ) := hS_sqrt
        _ ≤ (X / (d : ℝ)) * (X / (d : ℝ)) := le_mul_of_one_le_right (by positivity) h1le
        _ = X ^ 2 / (d : ℝ) ^ 2 := by ring
    linarith
  · push Not at hdx
    have hS_le1 : S ≤ 1 := le_trans hS_sqrt ((div_le_one hd_pos).mpr hdx.le)
    have hS_sq_le : S ^ 2 ≤ S := by nlinarith
    linarith

/-! ### 3. Pointwise Section 7 Bound for `gaussQuadSum` (`eq:hatRfuBnd`) -/

/-- **Unconditional Pointwise Section 7 Bound (`eq:hatRfuBnd`) on `gaussQuadSum`**:
for any positive-definite primitive quadratic form $f(x, y) = A x^2 + 2 B x y + C y^2$
with $A > 0$, $C > 0$, $A C - B^2 = a^2$ ($a \neq 0$), $\gcd(r u_0, q_0) = 1$, and
$\gcd(A, B, C, q_0) = 1$:
$$\|\mathrm{gaussQuadSum}\ A\ B\ C\ X\ d\ (r/q + \beta)\| \le
  \frac{2}{d^2 \sqrt{q_0} \sqrt{X^{-4} + 4 \beta^2 a^2}}
  \left(1 + \frac{d q_0 (A + C)^2 \sqrt{1 + 4 \beta^2 (A + C)^2 X^4}}{a^2 X}\right)^2.$$ -/
theorem norm_gaussQuadSum_le {A B C a : ℤ} (hA : 0 < A) (hC : 0 < C)
    (hdisc : A * C - B ^ 2 = a ^ 2) (ha : a ≠ 0)
    {X : ℝ} (hX : 0 < X) {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (r : ℤ) (β : ℝ)
    (hcop_r : Nat.Coprime (r * ((d ^ 2 / Nat.gcd (d ^ 2) q : ℕ) : ℤ)).natAbs
      (q / Nat.gcd (d ^ 2) q))
    (hcop_f : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs (q / Nat.gcd (d ^ 2) q))) = 1) :
    let qtilde := Nat.gcd (d ^ 2) q
    let q₀ := q / qtilde
    ‖gaussQuadSum A B C X d ((r : ℝ) / (q : ℝ) + β)‖ ≤
      (2 / ((d : ℝ) ^ 2 * Real.sqrt (q₀ : ℝ) *
        Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (a : ℝ) ^ 2))) *
      (1 + (d : ℝ) * (q₀ : ℝ) * ((A : ℝ) + (C : ℝ)) ^ 2 *
        Real.sqrt (1 + 4 * β ^ 2 * ((A : ℝ) + (C : ℝ)) ^ 2 * X ^ 4) /
          ((a : ℝ) ^ 2 * X)) ^ 2 := by
  intro qtilde q₀
  have hqt_pos : 0 < qtilde := Nat.gcd_pos_of_pos_right _ (by omega)
  have hq₀_pos : 1 ≤ q₀ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hqt_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
  have hA_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hC_r : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have ha_r : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hdisc_r : (A : ℝ) * (C : ℝ) - (B : ℝ) ^ 2 = (a : ℝ) ^ 2 := by exact_mod_cast hdisc
  rw [gaussQuadSum_poisson A B C hX hd hq r β, norm_mul]
  have hd2_norm : ‖(1 : ℂ) / (d : ℂ) ^ 2‖ = 1 / (d : ℝ) ^ 2 := by simp
  rw [hd2_norm]
  let u₀ : ℕ := d ^ 2 / qtilde
  -- Decay rate c_dec > 0 for the (n, m) Gaussian sum
  let c_dec : ℝ := Real.pi * ((a : ℝ) ^ 4 / ((A : ℝ) + (C : ℝ)) ^ 4) *
    (X ^ 2 / (1 + 4 * β ^ 2 * ((A : ℝ) + (C : ℝ)) ^ 2 * X ^ 4)) /
    ((d : ℝ) * (q₀ : ℝ)) ^ 2
  have hc_dec : 0 < c_dec := by
    have hAC_pos : 0 < (A : ℝ) + (C : ℝ) := by linarith
    have ha4_pos : 0 < (a : ℝ) ^ 4 := by positivity
    positivity
  let P : ℝ := 2 / (Real.sqrt (q₀ : ℝ) * Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (a : ℝ) ^ 2))
  have hP_nn : 0 ≤ P := by positivity
  -- Pointwise bound on each (n, m) summand
  have hpt : ∀ n m : ℤ,
      ‖gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
          ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) *
        expSumQuad A B C q₀ (r * (u₀ : ℤ)) n m‖ ≤
      P * (Real.exp (-c_dec * (n : ℝ) ^ 2) * Real.exp (-c_dec * (m : ℝ) ^ 2)) := by
    intro n m
    rw [norm_mul]
    have hS_bd : ‖expSumQuad A B C q₀ (r * (u₀ : ℤ)) n m‖ ≤ 2 * (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) :=
      lemma_5_5_general A B C hq₀_pos (r * (u₀ : ℤ)) n m hcop_r hcop_f
    have hS_bd' : ‖expSumQuad A B C q₀ (r * (u₀ : ℤ)) n m‖ ≤ 2 / Real.sqrt (q₀ : ℝ) := by
      have : (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (q₀ : ℝ) := by
        rw [Real.rpow_neg hq₀_rpos.le, Real.sqrt_eq_rpow, ← one_div]
      rw [this, mul_one_div] at hS_bd
      exact hS_bd
    have hJ_bd := norm_gaussQuadIntegral_le (β := β) hX hA_r hC_r hdisc_r
      ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
    have hexp_eq :
        -(Real.pi * ((a : ℝ) ^ 4 / ((A : ℝ) + (C : ℝ)) ^ 4) *
          (X ^ 2 * (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ^ 2 +
            ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ^ 2) /
            (1 + 4 * β ^ 2 * ((A : ℝ) + (C : ℝ)) ^ 2 * X ^ 4))) =
        -c_dec * (n : ℝ) ^ 2 + (-c_dec * (m : ℝ) ^ 2) := by
      simp only [c_dec]; ring
    rw [hexp_eq, Real.exp_add] at hJ_bd
    calc ‖gaussQuadIntegral _ _ _ _ _ _ _‖ * ‖expSumQuad _ _ _ _ _ _ _‖
        ≤ ((1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (a : ℝ) ^ 2)) *
            (Real.exp (-c_dec * (n : ℝ) ^ 2) * Real.exp (-c_dec * (m : ℝ) ^ 2))) *
            (2 / Real.sqrt (q₀ : ℝ)) :=
          mul_le_mul hJ_bd hS_bd' (norm_nonneg _) (by positivity)
      _ = P * (Real.exp (-c_dec * (n : ℝ) ^ 2) * Real.exp (-c_dec * (m : ℝ) ^ 2)) := by
          simp only [P]; ring
  -- Bound the double tsum by P * (∑' n, exp(-c_dec n²))²
  have hsum_m : ∀ n : ℤ, Summable (fun m : ℤ ↦
      gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
        ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) *
      expSumQuad A B C q₀ (r * (u₀ : ℤ)) n m) := by
    intro n
    exact Summable.of_norm_bounded
      (((summable_exp_neg_sq hc_dec).mul_left (Real.exp (-c_dec * (n : ℝ) ^ 2))).mul_left P)
      (fun m ↦ by simpa [mul_assoc] using hpt n m)
  have hsum_n_norm : Summable (fun n : ℤ ↦
      ‖∑' m : ℤ, gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
          ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) *
        expSumQuad A B C q₀ (r * (u₀ : ℤ)) n m‖) := by
    let S_m := ∑' m : ℤ, Real.exp (-c_dec * (m : ℝ) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_exp_neg_sq hc_dec).mul_left (P * S_m))
    calc ‖∑' m : ℤ, _‖
        ≤ ∑' m : ℤ, ‖gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
            ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) *
          expSumQuad A B C q₀ (r * (u₀ : ℤ)) n m‖ :=
          norm_tsum_le_tsum_norm (hsum_m n).norm
      _ ≤ ∑' m : ℤ, P * Real.exp (-c_dec * (n : ℝ) ^ 2) * Real.exp (-c_dec * (m : ℝ) ^ 2) := by
          refine Summable.tsum_le_tsum (fun m ↦ by simpa [mul_assoc] using hpt n m)
            (hsum_m n).norm ((summable_exp_neg_sq hc_dec).mul_left _)
      _ = P * S_m * Real.exp (-c_dec * (n : ℝ) ^ 2) := by
          rw [tsum_mul_left]; simp only [S_m]; ring
  have htsum_bd :
      ‖∑' n : ℤ, ∑' m : ℤ, gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
          ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) *
        expSumQuad A B C q₀ (r * (u₀ : ℤ)) n m‖ ≤
      P * (∑' n : ℤ, Real.exp (-c_dec * (n : ℝ) ^ 2)) ^ 2 := by
    let S_m := ∑' m : ℤ, Real.exp (-c_dec * (m : ℝ) ^ 2)
    calc ‖∑' n : ℤ, _‖
        ≤ ∑' n : ℤ, ‖∑' m : ℤ, gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
            ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) *
          expSumQuad A B C q₀ (r * (u₀ : ℤ)) n m‖ := norm_tsum_le_tsum_norm hsum_n_norm
      _ ≤ ∑' n : ℤ, P * S_m * Real.exp (-c_dec * (n : ℝ) ^ 2) := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_n_norm
            ((summable_exp_neg_sq hc_dec).mul_left (P * S_m))
          calc ‖∑' m : ℤ, _‖
              ≤ ∑' m : ℤ, ‖gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
                  ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) *
                expSumQuad A B C q₀ (r * (u₀ : ℤ)) n m‖ :=
                norm_tsum_le_tsum_norm (hsum_m n).norm
            _ ≤ ∑' m : ℤ, P * Real.exp (-c_dec * (n : ℝ) ^ 2) *
                Real.exp (-c_dec * (m : ℝ) ^ 2) :=
                Summable.tsum_le_tsum (fun m ↦ by simpa [mul_assoc] using hpt n m)
                  (hsum_m n).norm ((summable_exp_neg_sq hc_dec).mul_left _)
            _ = P * S_m * Real.exp (-c_dec * (n : ℝ) ^ 2) := by
                rw [tsum_mul_left]; simp only [S_m]; ring
      _ = P * S_m ^ 2 := by rw [tsum_mul_left]; simp only [S_m]; ring
  -- Evaluate √(π / c_dec) cleanly
  have hsqrt_eq : Real.sqrt (Real.pi / c_dec) =
      (d : ℝ) * (q₀ : ℝ) * ((A : ℝ) + (C : ℝ)) ^ 2 *
        Real.sqrt (1 + 4 * β ^ 2 * ((A : ℝ) + (C : ℝ)) ^ 2 * X ^ 4) / ((a : ℝ) ^ 2 * X) := by
    have hAC_pos : 0 < (A : ℝ) + (C : ℝ) := by linarith
    have hrad : Real.pi / c_dec =
        (((d : ℝ) * (q₀ : ℝ) * ((A : ℝ) + (C : ℝ)) ^ 2 / ((a : ℝ) ^ 2 * X)) ^ 2) *
          (1 + 4 * β ^ 2 * ((A : ℝ) + (C : ℝ)) ^ 2 * X ^ 4) := by
      simp only [c_dec]
      field_simp [Real.pi_ne_zero, hd_pos.ne', hq₀_rpos.ne', ha_r, hAC_pos.ne', hX.ne']
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  have h1D : ∑' n : ℤ, Real.exp (-c_dec * (n : ℝ) ^ 2) ≤
      1 + (d : ℝ) * (q₀ : ℝ) * ((A : ℝ) + (C : ℝ)) ^ 2 *
        Real.sqrt (1 + 4 * β ^ 2 * ((A : ℝ) + (C : ℝ)) ^ 2 * X ^ 4) / ((a : ℝ) ^ 2 * X) := by
    rw [← hsqrt_eq]; exact tsum_exp_neg_sq_le hc_dec
  have h2D : (∑' n : ℤ, Real.exp (-c_dec * (n : ℝ) ^ 2)) ^ 2 ≤
      (1 + (d : ℝ) * (q₀ : ℝ) * ((A : ℝ) + (C : ℝ)) ^ 2 *
        Real.sqrt (1 + 4 * β ^ 2 * ((A : ℝ) + (C : ℝ)) ^ 2 * X ^ 4) / ((a : ℝ) ^ 2 * X)) ^ 2 :=
    pow_le_pow_left₀ (tsum_nonneg fun _ ↦ Real.exp_nonneg _) h1D 2
  calc (1 / (d : ℝ) ^ 2) * ‖∑' n : ℤ, _‖
      ≤ (1 / (d : ℝ) ^ 2) * (P * (∑' n : ℤ, Real.exp (-c_dec * (n : ℝ) ^ 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left htsum_bd (by positivity)
    _ ≤ (1 / (d : ℝ) ^ 2) * (P * (1 + (d : ℝ) * (q₀ : ℝ) * ((A : ℝ) + (C : ℝ)) ^ 2 *
          Real.sqrt (1 + 4 * β ^ 2 * ((A : ℝ) + (C : ℝ)) ^ 2 * X ^ 4) /
            ((a : ℝ) ^ 2 * X)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2D hP_nn) (by positivity)
    _ = (2 / ((d : ℝ) ^ 2 * Real.sqrt (q₀ : ℝ) *
          Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (a : ℝ) ^ 2))) *
        (1 + (d : ℝ) * (q₀ : ℝ) * ((A : ℝ) + (C : ℝ)) ^ 2 *
          Real.sqrt (1 + 4 * β ^ 2 * ((A : ℝ) + (C : ℝ)) ^ 2 * X ^ 4) /
            ((a : ℝ) ^ 2 * X)) ^ 2 := by
        simp only [P]; ring

end Papers.arxiv_1205_4416
