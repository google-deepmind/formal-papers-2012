/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.BilinearMinorArcs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Phase Box Cancellation & Concrete Section 8 Dispersion Instantiation

Proves unconditionally:
- `norm_sum_Icc_cexp_le`: exact 1D geometric-series bound
  `‖∑ k ∈ Icc (-L) L, exp(2πi α k)‖ ≤ 1 / |sin(π α)|` whenever `sin(π α) ≠ 0`,
- `abs_sin_pi_ge_two_min`: Jordan's inequality `2 * min x (1 - x) ≤ |sin(π x)|` on `[0, 1]`,
- `norm_sum_Icc_addCharMod_le`: classic analytic number theory bound
  `‖∑ u ∈ Icc (-L) L, addCharMod q₀ (-n u)‖ ≤ min (2 L + 1) (q₀ / (2 * min n (q₀ - n)))`,
- `norm_sum_nonzeroBox_addCharMod_le`: 2D box linear-phase cancellation on `nonzeroBox L`, and
- `bilinearExpSumSlice_mode_dispersion`: concrete Section 8 medium-regime dispersion bound for
  each `(n, m)` discrete Fourier completion mode of the Apollonian bilinear ensemble `Ω`,
  instantiating `dispersion_dyadic_integral_bound`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory

/-! ### 1. 1D Geometric-Series Dirichlet Kernel Bound & Jordan's Inequality -/

/-- Exact 1D geometric-series bound: for any `L : ℕ` and `α : ℝ` with `Real.sin (Real.pi * α) ≠ 0`,
`‖∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), exp(2πi α k)‖ ≤ 1 / |Real.sin (Real.pi * α)|`. -/
theorem norm_sum_Icc_cexp_le (L : ℕ) {α : ℝ} (hsin : Real.sin (Real.pi * α) ≠ 0) :
    ‖∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (k : ℂ))‖ ≤
      1 / |Real.sin (Real.pi * α)| := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    have heq : 2 * ↑Real.pi * Complex.I * (α : ℂ) = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have h1z_norm : ‖1 - z‖ = 2 * |Real.sin (Real.pi * α)| := by
    let w : ℂ := Complex.exp (Real.pi * Complex.I * (α : ℂ))
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      have heq : ↑Real.pi * Complex.I * (α : ℂ) = ((Real.pi * α : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    have hwinv_mul : w * Complex.exp (-(Real.pi * Complex.I * (α : ℂ))) = 1 := by
      dsimp only [w]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hz_eq : z = w * w := by
      dsimp only [z, w]; rw [← Complex.exp_add]; congr 1; ring
    have hfac : 1 - z = w * (Complex.exp (-(Real.pi * Complex.I * (α : ℂ))) - w) := by
      rw [mul_sub, hwinv_mul, ← hz_eq]
    have hsin_eq : Complex.exp (-(Real.pi * Complex.I * (α : ℂ))) - w =
        -2 * Complex.I * ((Real.sin (Real.pi * α) : ℝ) : ℂ) := by
      dsimp only [w]
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : (-(Real.pi * Complex.I * (α : ℂ))) = -(((Real.pi * α : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      have h2 : Real.pi * Complex.I * (α : ℂ) = ((Real.pi * α : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, h2]
      have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [hI]
      rw [Complex.I_sq]
      ring
    rw [hfac, norm_mul, hw_norm, one_mul, hsin_eq, norm_mul, norm_mul, norm_neg,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h1z_ne : 1 - z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1z_norm
    have hpos : 0 < 2 * |Real.sin (Real.pi * α)| := by positivity
    linarith
  -- Shift index k ∈ [-L, L] to j = k + L ∈ [0, 2L + 1)
  have hshift : ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (k : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (-(L : ℤ) : ℂ)) *
        ∑ j ∈ Finset.range (2 * L + 1), z ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k + (L : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      have h1 := Finset.mem_Icc.mp hk
      rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := Finset.mem_Icc.mp hk₁
      have h2 := Finset.mem_Icc.mp hk₂
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      refine ⟨(j : ℤ) - (L : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have h1 := Finset.mem_Icc.mp hk
      dsimp only [z]
      rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1
      have htoNat : (((k + (L : ℤ)).toNat : ℕ) : ℂ) = (k : ℂ) + (L : ℂ) := by
        have : ((k + (L : ℤ)).toNat : ℤ) = k + (L : ℤ) := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [htoNat]; push_cast; ring
  rw [hshift, norm_mul]
  have hpre_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (-(L : ℤ) : ℂ))‖ = 1 := by
    have heq : 2 * ↑Real.pi * Complex.I * (α : ℂ) * (-(L : ℤ) : ℂ) =
        ((2 * Real.pi * α * (-(L : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hpre_norm, one_mul]
  have hgeom : (∑ j ∈ Finset.range (2 * L + 1), z ^ j) * (1 - z) = 1 - z ^ (2 * L + 1) := by
    have h := geom_sum_mul z (2 * L + 1)
    linear_combination -h
  have hnorm_mul : ‖∑ j ∈ Finset.range (2 * L + 1), z ^ j‖ * ‖1 - z‖ =
      ‖1 - z ^ (2 * L + 1)‖ := by
    rw [← norm_mul, hgeom]
  have hnum_le : ‖1 - z ^ (2 * L + 1)‖ ≤ 2 := by
    calc ‖1 - z ^ (2 * L + 1)‖
        ≤ ‖(1 : ℂ)‖ + ‖z ^ (2 * L + 1)‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ ^ (2 * L + 1) := by rw [norm_one, norm_pow]
      _ = 2 := by rw [hz_norm, one_pow]; norm_num
  have hsin_pos : 0 < |Real.sin (Real.pi * α)| := abs_pos.mpr hsin
  rw [le_div_iff₀ hsin_pos]
  rw [h1z_norm] at hnorm_mul
  linarith

/-- **Jordan's Inequality on `[0, 1]`**:
for every `x ∈ [0, 1]`, `2 * min x (1 - x) ≤ |Real.sin (Real.pi * x)|`. -/
theorem abs_sin_pi_ge_two_min {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * min x (1 - x) ≤ |Real.sin (Real.pi * x)| := by
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx0)
      (by nlinarith [Real.pi_pos])
  rw [abs_of_nonneg hsin_nn]
  by_cases hhalf : x ≤ 1 / 2
  · have hmin : min x (1 - x) = x := min_eq_left (by linarith)
    rw [hmin]
    have h1 := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hx0) (by nlinarith [Real.pi_pos])
    have hcancel : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp [Real.pi_pos.ne']
    linarith
  · have hmin : min x (1 - x) = 1 - x := min_eq_right (by linarith)
    rw [hmin]
    have hsym : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
      have : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
      rw [this, Real.sin_pi_sub]
    rw [hsym]
    have h1 := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (by linarith : 0 ≤ 1 - x))
      (by nlinarith [Real.pi_pos])
    have hcancel : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by
      field_simp [Real.pi_pos.ne']
    linarith

/-- **Classic 1D Linear-Phase Exponential Sum Bound**:
for `1 ≤ q₀`, `L : ℕ`, and `0 < n < q₀`,
$$\left\|\sum_{u = -L}^{L} e_{q_0}(-n u)\right\|
  \le \min\!\left(2 L + 1,\; \frac{q_0}{2 \min(n, q_0 - n)}\right).$$ -/
theorem norm_sum_Icc_addCharMod_le (L : ℕ) {q₀ n : ℕ} (hn0 : 0 < n) (hnq : n < q₀) :
    ‖∑ u ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), addCharMod q₀ (-((n : ℤ) * u))‖ ≤
      min (2 * (L : ℝ) + 1) ((q₀ : ℝ) / (2 * (min n (q₀ - n) : ℝ))) := by
  have htriv : ‖∑ u ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), addCharMod q₀ (-((n : ℤ) * u))‖ ≤
      2 * (L : ℝ) + 1 := by
    calc ‖∑ u ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), addCharMod q₀ (-((n : ℤ) * u))‖
        ≤ ∑ u ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖addCharMod q₀ (-((n : ℤ) * u))‖ :=
          norm_sum_le _ _
      _ = ((Finset.Icc (-(L : ℤ)) (L : ℤ)).card : ℝ) := by
          have h1 : ∀ u ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖addCharMod q₀ (-((n : ℤ) * u))‖ = 1 :=
            fun u _ ↦ by
              dsimp only [addCharMod]
              have heq : 2 * ↑Real.pi * Complex.I * ↑(-((n : ℤ) * u)) / (q₀ : ℂ) =
                  ((2 * Real.pi * ((-((n : ℤ) * u) : ℤ) : ℝ) / (q₀ : ℝ) : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [heq, Complex.norm_exp_ofReal_mul_I]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = 2 * (L : ℝ) + 1 := by
          have hcard : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
            rw [Int.card_Icc]; omega
          rw [hcard]; push_cast; ring
  refine le_min htriv ?_
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (show 0 < q₀ by omega)
  let α : ℝ := -((n : ℝ) / (q₀ : ℝ))
  have hrew : ∑ u ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), addCharMod q₀ (-((n : ℤ) * u)) =
      ∑ u ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ)) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [addCharMod, α]
    congr 1; push_cast; ring
  rw [hrew]
  have hx0 : 0 ≤ (n : ℝ) / (q₀ : ℝ) := by positivity
  have hx1 : (n : ℝ) / (q₀ : ℝ) ≤ 1 := by
    rw [div_le_one hq₀_pos]; exact_mod_cast hnq.le
  have hmin_eq : min ((n : ℝ) / (q₀ : ℝ)) (1 - (n : ℝ) / (q₀ : ℝ)) =
      (min (n : ℝ) ((q₀ : ℝ) - (n : ℝ))) / (q₀ : ℝ) := by
    have hsub : 1 - (n : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) - (n : ℝ)) / (q₀ : ℝ) := by
      rw [sub_div, div_self hq₀_pos.ne']
    rw [hsub, ← min_div_div_right hq₀_pos.le]
  have hmin_pos : (0 : ℝ) < min (n : ℝ) ((q₀ : ℝ) - (n : ℝ)) := by
    refine lt_min (by exact_mod_cast hn0) ?_
    have hlt : (n : ℝ) < (q₀ : ℝ) := by exact_mod_cast hnq
    linarith
  have hmin_cast : (min n (q₀ - n) : ℝ) = min (n : ℝ) ((q₀ : ℝ) - (n : ℝ)) := rfl
  have hsin_ge : 2 * ((min n (q₀ - n) : ℝ) / (q₀ : ℝ)) ≤ |Real.sin (Real.pi * α)| := by
    have hsin_neg : |Real.sin (Real.pi * α)| = |Real.sin (Real.pi * ((n : ℝ) / (q₀ : ℝ)))| := by
      dsimp only [α]
      rw [mul_neg, Real.sin_neg, abs_neg]
    rw [hsin_neg, hmin_cast, ← hmin_eq]
    exact abs_sin_pi_ge_two_min hx0 hx1
  have hsin_ne : Real.sin (Real.pi * α) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hsin_ge
    have hpos : 0 < 2 * ((min n (q₀ - n) : ℝ) / (q₀ : ℝ)) := by
      rw [hmin_cast]; positivity
    linarith
  have h1 := norm_sum_Icc_cexp_le L hsin_ne
  refine h1.trans ?_
  have hmin_ne : (min n (q₀ - n) : ℝ) ≠ 0 := by rw [hmin_cast]; exact hmin_pos.ne'
  have hrhs_eq : (q₀ : ℝ) / (2 * (min n (q₀ - n) : ℝ)) =
      1 / (2 * ((min n (q₀ - n) : ℝ) / (q₀ : ℝ))) := by
    field_simp [hq₀_pos.ne', hmin_ne]
  rw [hrhs_eq]
  exact one_div_le_one_div_of_le (by rw [hmin_cast]; positivity) hsin_ge

/-! ### 2. 2D Box Linear-Phase Cancellation on `nonzeroBox L` -/

/-- **2D Box Linear-Phase Cancellation**:
for `1 ≤ q₀`, `L : ℕ`, and `0 < n < q₀`, `0 < m < q₀`,
$$\left\|\sum_{(u, v) \in \mathrm{nonzeroBox}(L)} e_{q_0}(-n u - m v)\right\|
  \le 1 + \min\!\left(2 L + 1, \frac{q_0}{2 \min(n, q_0 - n)}\right)
        \cdot \min\!\left(2 L + 1, \frac{q_0}{2 \min(m, q_0 - m)}\right).$$ -/
theorem norm_sum_nonzeroBox_addCharMod_le (L : ℕ) {q₀ n m : ℕ}
    (hn0 : 0 < n) (hnq : n < q₀) (hm0 : 0 < m) (hmq : m < q₀) :
    ‖∑ uv ∈ nonzeroBox L, addCharMod q₀ (-((n : ℤ) * uv.1) - (m : ℤ) * uv.2)‖ ≤
      1 + min (2 * (L : ℝ) + 1) ((q₀ : ℝ) / (2 * (min n (q₀ - n) : ℝ))) *
          min (2 * (L : ℝ) + 1) ((q₀ : ℝ) / (2 * (min m (q₀ - m) : ℝ))) := by
  let I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have h00_mem : ((0 : ℤ), (0 : ℤ)) ∈ I ×ˢ I :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hsplit : ∑ uv ∈ nonzeroBox L, addCharMod q₀ (-((n : ℤ) * uv.1) - (m : ℤ) * uv.2) =
      (∑ uv ∈ I ×ˢ I, addCharMod q₀ (-((n : ℤ) * uv.1) - (m : ℤ) * uv.2)) - 1 := by
    dsimp only [nonzeroBox]
    have hadd := Finset.add_sum_erase (I ×ˢ I)
      (fun uv : ℤ × ℤ ↦ addCharMod q₀ (-((n : ℤ) * uv.1) - (m : ℤ) * uv.2)) h00_mem
    have h00_val : addCharMod q₀ (-((n : ℤ) * 0) - (m : ℤ) * 0) = 1 := by
      simp [addCharMod]
    rw [h00_val] at hadd
    linear_combination hadd
  have hprod : ∑ uv ∈ I ×ˢ I, addCharMod q₀ (-((n : ℤ) * uv.1) - (m : ℤ) * uv.2) =
      (∑ u ∈ I, addCharMod q₀ (-((n : ℤ) * u))) *
      (∑ v ∈ I, addCharMod q₀ (-((m : ℤ) * v))) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [addCharMod]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hsplit, hprod]
  calc ‖(∑ u ∈ I, addCharMod q₀ (-((n : ℤ) * u))) *
          (∑ v ∈ I, addCharMod q₀ (-((m : ℤ) * v))) - 1‖
      ≤ ‖(∑ u ∈ I, addCharMod q₀ (-((n : ℤ) * u))) *
          (∑ v ∈ I, addCharMod q₀ (-((m : ℤ) * v)))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + ‖∑ u ∈ I, addCharMod q₀ (-((n : ℤ) * u))‖ *
          ‖∑ v ∈ I, addCharMod q₀ (-((m : ℤ) * v))‖ := by
        rw [norm_mul, norm_one, add_comm]
    _ ≤ 1 + min (2 * (L : ℝ) + 1) ((q₀ : ℝ) / (2 * (min n (q₀ - n) : ℝ))) *
          min (2 * (L : ℝ) + 1) ((q₀ : ℝ) / (2 * (min m (q₀ - m) : ℝ))) := by
        have hn_bd := norm_sum_Icc_addCharMod_le L hn0 hnq
        have hm_bd := norm_sum_Icc_addCharMod_le L hm0 hmq
        have hmul_le := mul_le_mul hn_bd hm_bd (norm_nonneg _) (le_trans (norm_nonneg _) hn_bd)
        linarith

/-! ### 3. Concrete Section 8 Medium-Regime Dispersion Instantiation -/

/-- **Concrete Section 8 Medium-Regime Dispersion Bound for the Apollonian Bilinear Ensemble**:
for any fixed frequency mode `(n_f, m_f)` of the discrete Fourier completion of the Apollonian
bilinear ensemble `Ω`, instantiates `dispersion_dyadic_integral_bound` (`DispersionAssembly.lean`)
with `A = c * parabolicA`, `B = c * parabolicB`, `C = c * parabolicC`, and `a = (g *ᵥ v₀) 0`. -/
theorem bilinearExpSumSlice_mode_dispersion
    (v₀ : Fin 4 → ℤ) (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X d : ℕ)
    (Q_pairs : Finset (ℕ × ℕ))
    (n_f m_f : Matrix (Fin 4) (Fin 4) ℤ → ℤ)
    (B W_max : ℕ → ℕ → ℝ) (L M_a : ℕ)
    (hQ : ∀ p ∈ Q_pairs, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2 ∧ p.2 ∣ d ^ 2)
    (hB : ∀ p ∈ Q_pairs, 0 ≤ B p.1 p.2)
    (hW_nn : ∀ p ∈ Q_pairs, 0 ≤ W_max p.1 p.2)
    (hW : ∀ p ∈ Q_pairs, ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2), ∀ g ∈ Ω,
      ‖∑ uv ∈ nonzeroBox (X / d),
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
          (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 : ℤ) : ℂ)) *
        addCharMod p.1 (-(n_f g * uv.1) - m_f g * uv.2)‖ ≤ W_max p.1 p.2)
    (hdiff : ∀ g ∈ Ω, ∀ g' ∈ Ω, ((g' *ᵥ v₀) 0 - (g *ᵥ v₀) 0).natAbs ≤ L)
    (hmult : ∀ a₀ : ℤ, (Ω.filter (fun g ↦ (g *ᵥ v₀) 0 = a₀)).card ≤ M_a)
    (c_scale : ℕ → ℕ → ℤ) :
    ∑ p ∈ Q_pairs,
      ∫ β in (-B p.1 p.2)..(B p.1 p.2),
        ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖∑ g ∈ Ω,
            (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (-((g *ᵥ v₀) 0 : ℤ) : ℂ)) *
              ∑ uv ∈ nonzeroBox (X / d),
                Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
                  (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 : ℤ) : ℂ)) *
                addCharMod p.1 (-(n_f g * uv.1) - m_f g * uv.2)) *
            expSumQuad (c_scale p.1 p.2 * parabolicA (g *ᵥ v₀))
              (c_scale p.1 p.2 * parabolicB (g *ᵥ v₀))
              (c_scale p.1 p.2 * parabolicC (g *ᵥ v₀))
              p.1 ((r : ℤ) * (p.2 : ℤ)) (n_f g) (m_f g) *
            addCharMod (p.1 * p.2) (-(r : ℤ) * (g *ᵥ v₀) 0)‖ ^ 2 ≤
      ∑ p ∈ Q_pairs,
        2 * B p.1 p.2 * W_max p.1 p.2 ^ 2 * (Ω.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) *
          ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rcases hQ p hp with ⟨hq₀, hu₀, hcop, _⟩
  have hcont : Continuous (fun β : ℝ ↦
      ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
        ‖∑ g ∈ Ω,
          (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (-((g *ᵥ v₀) 0 : ℤ) : ℂ)) *
            ∑ uv ∈ nonzeroBox (X / d),
              Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
                (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 : ℤ) : ℂ)) *
              addCharMod p.1 (-(n_f g * uv.1) - m_f g * uv.2)) *
          expSumQuad (c_scale p.1 p.2 * parabolicA (g *ᵥ v₀))
            (c_scale p.1 p.2 * parabolicB (g *ᵥ v₀))
            (c_scale p.1 p.2 * parabolicC (g *ᵥ v₀))
            p.1 ((r : ℤ) * (p.2 : ℤ)) (n_f g) (m_f g) *
          addCharMod (p.1 * p.2) (-(r : ℤ) * (g *ᵥ v₀) 0)‖ ^ 2) := by
    fun_prop
  have hbd := dispersion_dyadic_integral_bound ({p} : Finset (ℕ × ℕ)) Ω
    (fun g ↦ c_scale p.1 p.2 * parabolicA (g *ᵥ v₀))
    (fun g ↦ c_scale p.1 p.2 * parabolicB (g *ᵥ v₀))
    (fun g ↦ c_scale p.1 p.2 * parabolicC (g *ᵥ v₀))
    (fun g ↦ (g *ᵥ v₀) 0) n_f m_f
    (fun q₀ _ g β ↦
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (-((g *ᵥ v₀) 0 : ℤ) : ℂ)) *
        ∑ uv ∈ nonzeroBox (X / d),
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
            (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 : ℤ) : ℂ)) *
          addCharMod q₀ (-(n_f g * uv.1) - m_f g * uv.2))
    B W_max L M_a
    (fun p' hp' ↦ by rw [Finset.mem_singleton.mp hp']; exact ⟨hq₀, hu₀, hcop⟩)
    (fun p' hp' ↦ by rw [Finset.mem_singleton.mp hp']; exact hB p hp)
    (fun p' hp' ↦ by rw [Finset.mem_singleton.mp hp']; exact hW_nn p hp)
    (fun p' hp' β hβ g hg ↦ by
      rw [Finset.mem_singleton.mp hp'] at hβ ⊢
      rw [norm_mul]
      have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
          (-((g *ᵥ v₀) 0 : ℤ) : ℂ))‖ = 1 := by
        have heq : 2 * ↑Real.pi * Complex.I * (β : ℂ) * (-((g *ᵥ v₀) 0 : ℤ) : ℂ) =
            ((2 * Real.pi * β * (-((g *ᵥ v₀) 0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
      exact hW p hp β hβ g hg)
    hdiff hmult
    (fun p' hp' ↦ by rw [Finset.mem_singleton.mp hp']; exact hcont.intervalIntegrable _ _)
  simp only [Finset.sum_singleton] at hbd
  exact hbd

end Papers.arxiv_1205_4416
