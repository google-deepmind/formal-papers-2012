/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.Section9MinorArcs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 9 Assembly: Theorem 9.1 (`thm:IQM`, `X_nat ≤ q ≤ M_nat`)

Assembles **Theorem 9.1 (`thm:IQM`, `Apoll19.tex:4868`)** (`section9_minorArc_I_QM_le`) from the
Section 9 building blocks:
- `minorArc_cauchy_in_d_le` (`Section8MinorArcs.lean`),
- `section9_slice_integral_le`, `section9_offdiag_pair_q_sum_le`, `section9_diag_pair_q_sum_le`
  (`Section9MinorArcs.lean`),
- `section9_diag_eq_collision_count_le` (`Section9EquivCount.lean`),
- `section9_diag_zero_q_sum_le` (`Section9QSumBounds.lean`),
- `section8_trivial_q_sum_le` (`Section8QSumBounds.lean`), and
- `lem_spec3_spinProd` (`Section8CongruenceCount.lean`).
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real ArithmeticFunction

/-! ### 1. Zero-Tuple Uniqueness & Linear `q`-Sum for Diagonal Collisions -/

/-- For a positive-definite parabolic quadratic form `f'` (from a positive-cone Descartes quadruple
with `v' 0 > 0`), the only `(n', m')` with `f'(m', -n') = 0` is `(0, 0)`. -/
private lemma section9_diag_eq_zero_card_le
    {v v' : Fin 4 → ℤ} (hdv' : descartesForm v' = 0)
    (hsv' : 0 < v' 0 + v' 1 + v' 2 + v' 3) (ha'_pos : 0 < v' 0) (L : ℕ) :
    let box2 := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
    (((box2 ×ˢ box2).filter (fun z ↦
      z.1 = (0, 0) ∧
      parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 + parabolicC v * z.1.1 ^ 2 =
      parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
        parabolicC v' * z.2.1 ^ 2)).card : ℝ) ≤ 1 := by
  intro box2
  have hsub : (box2 ×ˢ box2).filter (fun z ↦
      z.1 = (0, 0) ∧
      parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 + parabolicC v * z.1.1 ^ 2 =
      parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
        parabolicC v' * z.2.1 ^ 2) ⊆ {((0, 0), (0, 0))} := by
    intro z hz
    obtain ⟨hz1, heq⟩ := (Finset.mem_filter.mp hz).2
    have h11 : z.1.1 = 0 := by rw [hz1]
    have h12 : z.1.2 = 0 := by rw [hz1]
    rw [h11, h12] at heq
    have hq0 : parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
        parabolicC v' * z.2.1 ^ 2 = 0 := by linarith
    obtain ⟨hA', _⟩ := parabolicAC_pos_of_pos_cone hdv' hsv' ha'_pos
    have hdisc := parabolicQuad_disc hdv'
    have hsq : (parabolicA v' * z.2.2 - parabolicB v' * z.2.1) ^ 2 +
        (v' 0) ^ 2 * z.2.1 ^ 2 = 0 := by
      have hid : (parabolicA v' * z.2.2 - parabolicB v' * z.2.1) ^ 2 +
          (parabolicA v' * parabolicC v' - parabolicB v' ^ 2) * z.2.1 ^ 2 =
          parabolicA v' * (parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
            parabolicC v' * z.2.1 ^ 2) := by ring
      rw [hdisc, hq0, mul_zero] at hid
      exact hid
    have hz21 : z.2.1 = 0 := by
      have h1 : (v' 0) ^ 2 * z.2.1 ^ 2 = 0 := by
        nlinarith [sq_nonneg (parabolicA v' * z.2.2 - parabolicB v' * z.2.1),
          sq_nonneg (v' 0), sq_nonneg z.2.1]
      have hv0_ne : (v' 0) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
      have hz2 : z.2.1 ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hv0_ne
      exact sq_eq_zero_iff.mp hz2
    have hz22 : z.2.2 = 0 := by
      rw [hz21] at hsq
      have h1 : (parabolicA v' * z.2.2) ^ 2 = 0 := by linarith
      have h2 : parabolicA v' * z.2.2 = 0 := sq_eq_zero_iff.mp h1
      exact (mul_eq_zero.mp h2).resolve_left (by omega)
    rw [Finset.mem_singleton]
    exact Prod.ext hz1 (Prod.ext hz21 hz22)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hcard
  exact_mod_cast hcard

/-- Linear `q`-sum for the `(q / X)^2` collision term:
`∑ q ∈ Icc X_nat M_nat, (X / q) * (q / X)^2 * (4 * qt * (a^2, q₀) / q₀) ≤ 4 * d^4 * τ(a^2) * T`. -/
private lemma section9_diag_eq_q_sum_linear_le
    {d X_nat M_nat a : ℕ} {X T : ℝ}
    (hd : 1 ≤ d) (hX_nat : 1 ≤ X_nat) (ha : 1 ≤ a) (hX : 0 < X)
    (hM_le : (M_nat : ℝ) ≤ T * X) :
    ∑ q ∈ Finset.Icc X_nat M_nat,
      (X / (q : ℝ)) * ((q : ℝ) / X) ^ 2 *
        (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
          ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) ≤
      4 * (d : ℝ) ^ 4 * ((a ^ 2).divisors.card : ℝ) * T := by
  have hterm : ∀ q ∈ Finset.Icc X_nat M_nat,
      (X / (q : ℝ)) * ((q : ℝ) / X) ^ 2 *
        (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
          ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) ≤
      (4 * (d : ℝ) ^ 4 / X) * (Nat.gcd (a ^ 2) q : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := le_trans hX_nat (Finset.mem_Icc.mp hq).1
    set qt := Nat.gcd (d ^ 2) q
    have hqt_pos : 1 ≤ qt := Nat.pos_of_ne_zero fun h0 ↦ by
      have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
    set q₀ := q / qt
    have hq₀_pos : 1 ≤ q₀ :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hqt_pos
    have hq_eq : (q : ℝ) = (q₀ : ℝ) * (qt : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right (d ^ 2) q)).symm
    have hqt_le : (qt : ℝ) ≤ (d : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left (d ^ 2) q)
    have hgcd_le : (Nat.gcd (a ^ 2) q₀ : ℝ) ≤ (Nat.gcd (a ^ 2) q : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left q (by positivity))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))))
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hq₀R : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
    have hrew : (X / (q : ℝ)) * ((q : ℝ) / X) ^ 2 *
        (4 * (qt : ℝ) * (Nat.gcd (a ^ 2) q₀ : ℝ) / (q₀ : ℝ)) =
        (4 * (qt : ℝ) ^ 2 / X) * (Nat.gcd (a ^ 2) q₀ : ℝ) := by
      rw [hq_eq]; field_simp
    rw [hrew]
    have hqt2 : (qt : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := by
      calc (qt : ℝ) ^ 2 ≤ ((d : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqt_le 2
        _ = (d : ℝ) ^ 4 := by ring
    exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqt2 (by norm_num))
      hX.le) hgcd_le (Nat.cast_nonneg _) (by positivity)
  have hgcd_sum : ∑ q ∈ Finset.Icc X_nat M_nat, (Nat.gcd (a ^ 2) q : ℝ) ≤
      ((a ^ 2).divisors.card : ℝ) * (M_nat : ℝ) := by
    have hsub : ∑ q ∈ Finset.Icc X_nat M_nat, (Nat.gcd (a ^ 2) q : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 M_nat, (Nat.gcd (a ^ 2) q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hX_nat le_rfl)
        (fun _ _ _ ↦ Nat.cast_nonneg _)
    have hby_g : ∑ q ∈ Finset.Icc 1 M_nat, (Nat.gcd (a ^ 2) q : ℝ) ≤
        ∑ g ∈ (a ^ 2).divisors,
          (g : ℝ) * (((Finset.Icc 1 M_nat).filter (fun q ↦ g ∣ q)).card : ℝ) := by
      have h1 : ∀ q ∈ Finset.Icc 1 M_nat, (Nat.gcd (a ^ 2) q : ℝ) ≤
          ∑ g ∈ (a ^ 2).divisors, if g ∣ q then (g : ℝ) else 0 := fun q _ ↦ by
        have hg_mem : Nat.gcd (a ^ 2) q ∈ (a ^ 2).divisors :=
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by positivity⟩
        have hle := Finset.single_le_sum (f := fun g ↦ if g ∣ q then (g : ℝ) else 0)
          (fun g _ ↦ by split_ifs <;> positivity) hg_mem
        simpa [Nat.gcd_dvd_right] using hle
      calc ∑ q ∈ Finset.Icc 1 M_nat, (Nat.gcd (a ^ 2) q : ℝ)
          ≤ ∑ q ∈ Finset.Icc 1 M_nat, ∑ g ∈ (a ^ 2).divisors,
              if g ∣ q then (g : ℝ) else 0 := Finset.sum_le_sum h1
        _ = ∑ g ∈ (a ^ 2).divisors, ∑ q ∈ Finset.Icc 1 M_nat,
              if g ∣ q then (g : ℝ) else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hdiv_card : ∀ g ∈ (a ^ 2).divisors,
        (g : ℝ) * (((Finset.Icc 1 M_nat).filter (fun q ↦ g ∣ q)).card : ℝ) ≤ (M_nat : ℝ) := by
      intro g hg
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
      have hinj : ((Finset.Icc 1 M_nat).filter (fun q ↦ g ∣ q)).card ≤ M_nat / g := by
        have hmap : ((Finset.Icc 1 M_nat).filter (fun q ↦ g ∣ q)).card ≤
            (Finset.Icc 1 (M_nat / g)).card := by
          refine Finset.card_le_card_of_injOn (fun q ↦ q / g) ?_ ?_
          · intro q hq
            obtain ⟨hqI, hdvd⟩ := Finset.mem_filter.mp hq
            obtain ⟨hq1, hqM⟩ := Finset.mem_Icc.mp hqI
            refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hqM⟩
            exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hg_pos
          · intro q₁ hq₁ q₂ hq₂ heq
            dsimp only at heq
            have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hq₁).2
            have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hq₂).2
            calc q₁ = g * (q₁ / g) := h1.symm
              _ = g * (q₂ / g) := by rw [heq]
              _ = q₂ := h2
        simpa [Nat.card_Icc] using hmap
      have hmul_le : g * ((Finset.Icc 1 M_nat).filter (fun q ↦ g ∣ q)).card ≤ M_nat :=
        (Nat.mul_le_mul_left g hinj).trans (Nat.mul_div_le M_nat g)
      exact_mod_cast hmul_le
    exact (hsub.trans hby_g).trans ((Finset.sum_le_sum hdiv_card).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul]))
  calc ∑ q ∈ Finset.Icc X_nat M_nat, _
      ≤ ∑ q ∈ Finset.Icc X_nat M_nat, (4 * (d : ℝ) ^ 4 / X) * (Nat.gcd (a ^ 2) q : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (4 * (d : ℝ) ^ 4 / X) * ∑ q ∈ Finset.Icc X_nat M_nat, (Nat.gcd (a ^ 2) q : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (4 * (d : ℝ) ^ 4 / X) * (((a ^ 2).divisors.card : ℝ) * (M_nat : ℝ)) :=
        mul_le_mul_of_nonneg_left hgcd_sum (by positivity)
    _ ≤ (4 * (d : ℝ) ^ 4 / X) * (((a ^ 2).divisors.card : ℝ) * (T * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _))
          (by positivity)
    _ = 4 * (d : ℝ) ^ 4 * ((a ^ 2).divisors.card : ℝ) * T := by field_simp

/-! ### 2. Nonzero Diagonal Collision Sum Over `(p', q)` -/

/-- For a fixed `p ∈ Eact` and `d ≥ 1`, bounds the nonzero `(m, n) ≠ (0, 0)` diagonal collision sum
over all `p' ∈ Eact` with `v' 0 = v 0` and all `q ∈ Icc X_nat M_nat`. -/
private lemma section9_diag_eq_nonzero_sum_le
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hprim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) (hneg : ∃ i₀ : Fin 4, v₀ i₀ < 0)
    {cCurv R₁ R₂ X N C_v ε : ℝ} (hcCurv : 0 < cCurv) (hX : 1 ≤ X) (_hN : 1 ≤ N)
    (hCv : 1 ≤ C_v) (hε : 0 < ε)
    {d X_nat M_nat : ℕ} (hd : 1 ≤ d) (hX_nat : 1 ≤ X_nat) (hX_half : X / 2 ≤ (X_nat : ℝ))
    (hM_le : (M_nat : ℝ) ≤ Real.exp (R₁ + R₂) * X)
    {Eact : Finset ({x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂})}
    (hEact_sub : Eact ⊆ spinProdEnsemble R₁ R₂)
    (hact_lb : ∀ p' ∈ Eact, (1 / 2 : ℝ) * cCurv * Real.exp (R₁ + R₂) <
      ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0 : ℝ))
    (hcurv_ub : ∀ p' ∈ Eact, ∀ j : Fin 4,
      |((spinProdMat R₁ R₂ p' *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    {p : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}} (hp : p ∈ Eact) :
    let v := spinProdMat R₁ R₂ p *ᵥ v₀
    let a := (v 0).natAbs
    let T := Real.exp (R₁ + R₂)
    let C_J9 : ℝ := 1 + (8 * C_v / cCurv) ^ 2 * (1 + 16 * C_v)
    let logT : ℝ := 1 + Real.sqrt (Real.log (2 + N))
    let Lq : ℕ → ℕ := fun q ↦ Nat.ceil (4 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT)
    let K : ℕ := Nat.ceil ((4 * C_v / cCurv) * (1 + 16 * C_v ^ 2 / cCurv ^ 2))
    let C_τ : ℝ := Nat.divisorRpowBoundConst ε
    let L_max : ℝ := 6 * C_J9 * (d : ℝ) * T * logT
    (∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
      ∑ q ∈ Finset.Icc X_nat M_nat,
        let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
        let box2 := Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ) ×ˢ Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ)
        (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
          (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
            ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) *
          (((box2 ×ˢ box2).filter (fun z ↦
            z.1 ≠ (0, 0) ∧
            parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
              parabolicC v * z.1.1 ^ 2 =
            parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
              parabolicC v' * z.2.1 ^ 2)).card : ℝ)) ≤
      16 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 * ((apollonianSpinBall R₁).card : ℝ) *
        (C_τ * (8 * C_v * T * L_max ^ 2) ^ ε) ^ 2 *
        ((4 * a ^ 2).divisors.card : ℝ) * ((a ^ 2).divisors.card : ℝ) ^ 2 *
        (512 * C_J9 ^ 2 * (d : ℝ) ^ 2 * logT ^ 2 +
          192 * C_J9 * C_v * (d : ℝ) * logT * (1 + Real.log ((M_nat + 1 : ℕ) : ℝ))) * T := by
  classical
  intro v a T C_J9 logT Lq K C_τ L_max
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := Real.exp_pos _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hCJ1 : (1 : ℝ) ≤ C_J9 := by
    dsimp only [C_J9]; linarith [show 0 ≤ (8 * C_v / cCurv) ^ 2 * (1 + 16 * C_v) by positivity]
  have hlog_ge1 : 1 ≤ logT := by dsimp only [logT]; linarith [Real.sqrt_nonneg (Real.log (2 + N))]
  have ha_pos : 0 < v 0 := by
    exact_mod_cast (lt_trans (show (0 : ℝ) < (1 / 2 : ℝ) * cCurv * T by positivity) (hact_lb p hp))
  have ha_cast : (a : ℤ) = v 0 := Int.natAbs_of_nonneg ha_pos.le
  have ha1 : 1 ≤ a := by omega
  have ha_ub : (a : ℝ) ≤ C_v * T := by
    have h1 := hcurv_ub p hp 0
    have hcast : (a : ℝ) = |(v 0 : ℝ)| := by
      rw [← Int.cast_natCast, ha_cast, abs_of_pos (by exact_mod_cast ha_pos)]
    linarith
  -- Swap sums: ∑ p', ∑ q ↦ ∑ q, ∑ p'
  rw [Finset.sum_comm]
  -- Bound each q-slice using section9_diag_eq_collision_count_le
  set coeff_p : ℝ := 16 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 * ((apollonianSpinBall R₁).card : ℝ) *
    (C_τ * (8 * C_v * T * L_max ^ 2) ^ ε) ^ 2 * ((4 * a ^ 2).divisors.card : ℝ)
  have hcoeff_nn : 0 ≤ coeff_p := by
    have hCτ_nn : 0 ≤ C_τ := (Nat.divisorRpowBoundConst_pos hε).le
    positivity
  have hper_q : ∀ q ∈ Finset.Icc X_nat M_nat,
      (∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
        let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
        let box2 := Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ) ×ˢ Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ)
        (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
          (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
            ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) *
          (((box2 ×ˢ box2).filter (fun z ↦
            z.1 ≠ (0, 0) ∧
            parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
              parabolicC v * z.1.1 ^ 2 =
            parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
              parabolicC v' * z.2.1 ^ 2)).card : ℝ)) ≤
      coeff_p * (1 / (d : ℝ) ^ 4) *
        (128 * C_J9 ^ 2 * (d : ℝ) ^ 2 * logT ^ 2 *
          ((X / (q : ℝ)) * ((q : ℝ) / X) ^ 2 *
            (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
              ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ))) +
        48 * C_J9 * C_v * (d : ℝ) * logT * T *
          (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
            ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ))) := by
    intro q hq
    have hq1 : 1 ≤ q := le_trans hX_nat (Finset.mem_Icc.mp hq).1
    have hq_half : X / 2 ≤ (q : ℝ) := hX_half.trans (by exact_mod_cast (Finset.mem_Icc.mp hq).1)
    have hqX_ge : (1 / 2 : ℝ) ≤ (q : ℝ) / X := by rw [le_div_iff₀ hX_pos]; linarith
    have hqX_le : (q : ℝ) / X ≤ T := by
      rw [div_le_iff₀ hX_pos]
      exact (by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ M_nat).trans hM_le
    have hLq_pos : 1 ≤ Lq q := by
      dsimp only [Lq]; exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.ceil_eq_zero.mp h0
        have : 0 < 4 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT := by positivity
        linarith)
    have hLq_ub : (Lq q : ℝ) ≤ 6 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h1 : (1 : ℝ) ≤ C_J9 * (d : ℝ) := one_le_mul_of_one_le_of_one_le hCJ1 hd1
      have h2 : (1 : ℝ) ≤ (2 * ((q : ℝ) / X)) * (C_J9 * (d : ℝ)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) h1
      have h3 : (1 : ℝ) ≤ (2 * ((q : ℝ) / X) * (C_J9 * (d : ℝ))) * logT :=
        one_le_mul_of_one_le_of_one_le h2 hlog_ge1
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ 4 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT by
        positivity)
      linarith
    have hLq_le_max : (Lq q : ℝ) ≤ L_max := by
      refine hLq_ub.trans ?_
      dsimp only [L_max]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqX_le (by positivity))
        (by positivity)
    have hLq1_ub : ((Lq q + 1 : ℕ) : ℝ) ≤ 8 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT := by
      push_cast
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h1 : (1 : ℝ) ≤ C_J9 * (d : ℝ) := one_le_mul_of_one_le_of_one_le hCJ1 hd1
      have h2 : (1 : ℝ) ≤ (2 * ((q : ℝ) / X)) * (C_J9 * (d : ℝ)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) h1
      have h3 : (1 : ℝ) ≤ (2 * ((q : ℝ) / X) * (C_J9 * (d : ℝ))) * logT :=
        one_le_mul_of_one_le_of_one_le h2 hlog_ge1
      linarith
    rw [← Finset.mul_sum]
    set box1 := Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ)
    set box2 := box1 ×ˢ box1
    set S_eq := ((box1 ×ˢ box1).filter (fun mn ↦ mn ≠ (0, 0))) ×ˢ (Eact ×ˢ (box1 ×ˢ box1))
    -- Relate ∑ p' card to S_eq.filter card via coordinate swap (n, m) ↦ (m, n)
    have hcard_sum : ∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
          (((box2 ×ˢ box2).filter (fun z ↦
            z.1 ≠ (0, 0) ∧
            parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
              parabolicC v * z.1.1 ^ 2 =
            parabolicA (spinProdMat R₁ R₂ p' *ᵥ v₀) * z.2.2 ^ 2 -
              2 * parabolicB (spinProdMat R₁ R₂ p' *ᵥ v₀) * z.2.2 * z.2.1 +
              parabolicC (spinProdMat R₁ R₂ p' *ᵥ v₀) * z.2.1 ^ 2)).card : ℝ) ≤
        ((S_eq.filter (fun w ↦
          let v' := spinProdMat R₁ R₂ w.2.1 *ᵥ v₀
          v' 0 = v 0 ∧
          parabolicA v * w.1.1 ^ 2 - 2 * parabolicB v * w.1.1 * w.1.2 +
            parabolicC v * w.1.2 ^ 2 =
          parabolicA v' * w.2.2.1 ^ 2 - 2 * parabolicB v' * w.2.2.1 * w.2.2.2 +
            parabolicC v' * w.2.2.2 ^ 2)).card : ℝ) := by
      norm_cast
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn
        (fun x ↦ ((x.2.1.2, x.2.1.1), (x.1, (x.2.2.2, x.2.2.1)))) ?_ ?_
      · intro x hx
        obtain ⟨hp', hz⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hp'E, ha'⟩ := Finset.mem_filter.mp hp'
        obtain ⟨hz_box, hz1_ne, heq⟩ := Finset.mem_filter.mp hz
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz_box
        obtain ⟨h11, h12⟩ := Finset.mem_product.mp h1
        obtain ⟨h21, h22⟩ := Finset.mem_product.mp h2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨h12, h11⟩, fun h0 ↦ hz1_ne (by
            have hfst : x.2.1.2 = 0 := congrArg Prod.fst h0
            have hsnd : x.2.1.1 = 0 := congrArg Prod.snd h0
            exact Prod.ext hsnd hfst)⟩,
          Finset.mem_product.mpr ⟨hp'E, Finset.mem_product.mpr ⟨h22, h21⟩⟩⟩, ⟨ha', heq⟩⟩
      · intro x hx y hy hxy
        have hp_eq : x.1 = y.1 := congrArg (fun t ↦ t.2.1) hxy
        have h11 : x.2.1.1 = y.2.1.1 := congrArg (fun t ↦ t.1.2) hxy
        have h12 : x.2.1.2 = y.2.1.2 := congrArg (fun t ↦ t.1.1) hxy
        have h21 : x.2.2.1 = y.2.2.1 := congrArg (fun t ↦ t.2.2.2) hxy
        have h22 : x.2.2.2 = y.2.2.2 := congrArg (fun t ↦ t.2.2.1) hxy
        cases x; cases y; simp only at hp_eq h11 h12 h21 h22
        subst hp_eq
        congr 1; exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
    have hcoll := section9_diag_eq_collision_count_le hdesc hprim hsum hneg hcCurv hCv hε
      hEact_sub hact_lb hcurv_ub hp (Lq q) hLq_pos
    have hpow_le : (8 * C_v * T * (Lq q : ℝ) ^ 2) ^ ε ≤ (8 * C_v * T * L_max ^ 2) ^ ε :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hLq_le_max 2)
          (by positivity)) hε.le
    have hCτ_nn : 0 ≤ C_τ := (Nat.divisorRpowBoundConst_pos hε).le
    have hsq_le : (C_τ * (8 * C_v * T * (Lq q : ℝ) ^ 2) ^ ε) ^ 2 ≤
        (C_τ * (8 * C_v * T * L_max ^ 2) ^ ε) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hpow_le hCτ_nn) 2
    have hquad_le : 2 * ((Lq q + 1 : ℕ) : ℝ) ^ 2 + 6 * (a : ℝ) * ((Lq q + 1 : ℕ) : ℝ) ≤
        128 * C_J9 ^ 2 * (d : ℝ) ^ 2 * logT ^ 2 * ((q : ℝ) / X) ^ 2 +
        48 * C_J9 * C_v * (d : ℝ) * logT * T * ((q : ℝ) / X) := by
      have h1 : 2 * ((Lq q + 1 : ℕ) : ℝ) ^ 2 ≤
          128 * C_J9 ^ 2 * (d : ℝ) ^ 2 * logT ^ 2 * ((q : ℝ) / X) ^ 2 := by
        calc 2 * ((Lq q + 1 : ℕ) : ℝ) ^ 2
            ≤ 2 * (8 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hLq1_ub 2)
                (by norm_num)
          _ = _ := by ring
      have h2 : 6 * (a : ℝ) * ((Lq q + 1 : ℕ) : ℝ) ≤
          48 * C_J9 * C_v * (d : ℝ) * logT * T * ((q : ℝ) / X) := by
        calc 6 * (a : ℝ) * ((Lq q + 1 : ℕ) : ℝ)
            ≤ 6 * (C_v * T) * (8 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ha_ub (by norm_num)) hLq1_ub
                (Nat.cast_nonneg _) (by positivity)
          _ = _ := by ring
      linarith
    have hsum_ub : ∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
          (((box2 ×ˢ box2).filter (fun z ↦
            z.1 ≠ (0, 0) ∧
            parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
              parabolicC v * z.1.1 ^ 2 =
            parabolicA (spinProdMat R₁ R₂ p' *ᵥ v₀) * z.2.2 ^ 2 -
              2 * parabolicB (spinProdMat R₁ R₂ p' *ᵥ v₀) * z.2.2 * z.2.1 +
              parabolicC (spinProdMat R₁ R₂ p' *ᵥ v₀) * z.2.1 ^ 2)).card : ℝ) ≤
        coeff_p * (128 * C_J9 ^ 2 * (d : ℝ) ^ 2 * logT ^ 2 * ((q : ℝ) / X) ^ 2 +
          48 * C_J9 * C_v * (d : ℝ) * logT * T * ((q : ℝ) / X)) := by
      refine (hcard_sum.trans hcoll).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le
        (by positivity)) (Nat.cast_nonneg _)) hquad_le (by positivity) hcoeff_nn
    have hq_cancel : (X / (q : ℝ)) * ((q : ℝ) / X) = 1 := by
      have : (q : ℝ) ≠ 0 := by positivity
      field_simp
    calc _ ≤ ((1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
          (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
            ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ))) *
          (coeff_p * (128 * C_J9 ^ 2 * (d : ℝ) ^ 2 * logT ^ 2 * ((q : ℝ) / X) ^ 2 +
            48 * C_J9 * C_v * (d : ℝ) * logT * T * ((q : ℝ) / X))) :=
          mul_le_mul_of_nonneg_left hsum_ub (by positivity)
      _ = coeff_p * (1 / (d : ℝ) ^ 4) *
          (128 * C_J9 ^ 2 * (d : ℝ) ^ 2 * logT ^ 2 *
            ((X / (q : ℝ)) * ((q : ℝ) / X) ^ 2 *
              (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
                ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ))) +
          48 * C_J9 * C_v * (d : ℝ) * logT * T * ((X / (q : ℝ)) * ((q : ℝ) / X)) *
            (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
              ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ))) := by ring
      _ = _ := by rw [hq_cancel, mul_one]
  refine (Finset.sum_le_sum hper_q).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS1 := section9_diag_eq_q_sum_linear_le hd hX_nat ha1 hX_pos hM_le
  have hS2 : ∑ q ∈ Finset.Icc X_nat M_nat,
      4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
        ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ) ≤
      4 * (d : ℝ) ^ 4 * ((a ^ 2).divisors.card : ℝ) ^ 2 *
        (1 + Real.log ((M_nat + 1 : ℕ) : ℝ)) := by
    have htriv := section8_trivial_q_sum_le (Q₀ := X_nat) (X_nat := M_nat + 1) hd (by omega) ha1 ha1
    have hIcc : Finset.Icc X_nat M_nat = Finset.Ico X_nat (M_nat + 1) := rfl
    rw [hIcc]
    refine (Finset.sum_le_sum fun q _ ↦ ?_).trans (htriv.trans_eq (by ring))
    rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]
  have hdiv_ge1 : (1 : ℝ) ≤ ((a ^ 2).divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by positivity⟩⟩
  have hS1' : 4 * (d : ℝ) ^ 4 * ((a ^ 2).divisors.card : ℝ) * T ≤
      4 * (d : ℝ) ^ 4 * ((a ^ 2).divisors.card : ℝ) ^ 2 * T := by
    have hle : ((a ^ 2).divisors.card : ℝ) ≤ ((a ^ 2).divisors.card : ℝ) ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hT_pos.le
  calc coeff_p * (1 / (d : ℝ) ^ 4) *
        (128 * C_J9 ^ 2 * (d : ℝ) ^ 2 * logT ^ 2 * _ +
          48 * C_J9 * C_v * (d : ℝ) * logT * T * _)
      ≤ coeff_p * (1 / (d : ℝ) ^ 4) *
          (128 * C_J9 ^ 2 * (d : ℝ) ^ 2 * logT ^ 2 *
            (4 * (d : ℝ) ^ 4 * ((a ^ 2).divisors.card : ℝ) ^ 2 * T) +
          48 * C_J9 * C_v * (d : ℝ) * logT * T *
            (4 * (d : ℝ) ^ 4 * ((a ^ 2).divisors.card : ℝ) ^ 2 *
              (1 + Real.log ((M_nat + 1 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hS1.trans hS1') (by positivity))
          (mul_le_mul_of_nonneg_left hS2 (by positivity))) (by positivity)
    _ = _ := by field_simp; ring

/-- Generic cardinality split of `s.filter P` by a second predicate `Q`. -/
private lemma card_filter_split_and {α : Type*} (s : Finset α)
    (P Q : α → Prop) [DecidablePred P]
    [DecidablePred (fun x ↦ Q x ∧ P x)] [DecidablePred (fun x ↦ ¬ Q x ∧ P x)] :
    ((s.filter P).card : ℝ) =
      ((s.filter (fun x ↦ Q x ∧ P x)).card : ℝ) +
      ((s.filter (fun x ↦ ¬ Q x ∧ P x)).card : ℝ) := by
  classical
  norm_cast
  have h1 := Finset.sum_filter_add_sum_filter_not (s.filter P) Q (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_filter] at h1
  rw [← h1]
  congr 1 <;> (congr 1; ext x; simp [and_comm])

/-- Per-`(d, p)` bound over all `p' ∈ Eact` and `q ∈ [X_nat, M_nat]` for Section 9, combining
off-diagonal (`a ≠ a'`), diagonal non-collision (`Δ ≠ 0`), Gaussian tail, `(0, 0)` diagonal
(via `hspec_X`), and nonzero diagonal collision (via `section9_diag_eq_nonzero_sum_le`). -/
private lemma section9_per_p_bound
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hprim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) (hneg : ∃ i₀ : Fin 4, v₀ i₀ < 0)
    {ε η₀ C_spec cCurv R₁ R₂ X N C_v : ℝ}
    (hε : 0 < ε) (_hC_spec : 0 < C_spec) (hcCurv : 0 < cCurv)
    (hX : 1 ≤ X) (hN : 1 ≤ N) (hCv : 1 ≤ C_v)
    (hT_le_N : Real.exp (R₁ + R₂) ≤ N) (hX_le_N : X ≤ N)
    {d X_nat M_nat U : ℕ}
    (hd1 : 1 ≤ d) (hdU : (d : ℝ) ≤ (U : ℝ))
    (hX_nat : 1 ≤ X_nat) (hX_half : X / 2 ≤ (X_nat : ℝ))
    (hM_le : (M_nat : ℝ) ≤ Real.exp (R₁ + R₂) * X)
    (hsmall : 4 * (U : ℝ) ^ 2 * (C_v * Real.exp (R₁ + R₂)) ^ 2 ≤ X)
    (hB2_pos : 0 < (apollonianSpinBall R₂).card)
    (hspec_X : ∀ r : ℤ,
      (((spinProdEnsemble R₁ R₂).filter (fun p' ↦
        (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 ≡ r [ZMOD X_nat])).card : ℝ) ≤
      C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (X_nat : ℝ) ^ (-η₀))
    (hcurv_ub : ∀ p ∈ spinProdEnsemble R₁ R₂, ∀ j : Fin 4,
      |((spinProdMat R₁ R₂ p *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    {p : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}}
    (hp : p ∈ (spinProdEnsemble R₁ R₂).filter (fun p ↦ 0 < gaussProdWeight v₀ cCurv R₁ R₂ p)) :
    let Eact := (spinProdEnsemble R₁ R₂).filter (fun p ↦ 0 < gaussProdWeight v₀ cCurv R₁ R₂ p)
    let T := Real.exp (R₁ + R₂)
    let C_J9 : ℝ := 1 + (8 * C_v / cCurv) ^ 2 * (1 + 16 * C_v)
    let C_τ : ℝ := Nat.divisorRpowBoundConst ε
    let logT : ℝ := 1 + Real.sqrt (Real.log (2 + N))
    let K : ℕ := Nat.ceil ((4 * C_v / cCurv) * (1 + 16 * C_v ^ 2 / cCurv ^ 2))
    let L_max : ℝ := 6 * C_J9 * (U : ℝ) * T * logT
    ∑ p' ∈ Eact,
      ∑ q ∈ Finset.Icc X_nat M_nat,
        (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
        (∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
          let c₀ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
          let qt := Nat.gcd (d ^ 2) q
          let q₀ := q / qt
          let u₀ := d ^ 2 / qt
          let v := spinProdMat R₁ R₂ p *ᵥ v₀
          let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
          Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
          Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
          ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
            (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
            nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) ≤
      (81 * C_J9 ^ 4 * 512 * C_τ * (U : ℝ) ^ 7 * (T * X) ^ ε * (C_v * T) ^ (9 / 4 : ℝ) *
          T ^ (11 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) +
       81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512 * (U : ℝ) ^ 8 *
          logT ^ (1 / 2 : ℝ) * (C_τ * (C_v * T) ^ ε) * (C_v * T) ^ (9 / 4 : ℝ) *
          T ^ (13 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) +
       5000 * C_J9 ^ 4 * C_v ^ 2 * (U : ℝ) ^ 2 * (2 + N) ^ (-(10 : ℝ)) +
       32 * C_spec * (C_τ * (C_v * T) ^ (2 * ε)) * (X_nat : ℝ) ^ (-η₀) +
       16 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 *
          (C_τ * (8 * C_v * T * L_max ^ 2) ^ ε) ^ 2 *
          (C_τ * (4 * (C_v * T) ^ 2) ^ ε) * (C_τ * (C_v * T) ^ (2 * ε)) ^ 2 *
          (512 * C_J9 ^ 2 * (U : ℝ) ^ 2 * logT ^ 2 +
            192 * C_J9 * C_v * (U : ℝ) * logT * (1 + Real.log ((M_nat + 1 : ℕ) : ℝ))) *
          (T / ((apollonianSpinBall R₂).card : ℝ))) * ((spinProdEnsemble R₁ R₂).card : ℝ) := by
  classical
  intro Eact T C_J9 C_τ logT K L_max
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := Real.exp_pos _
  have hCτ_nn : 0 ≤ C_τ := (Nat.divisorRpowBoundConst_pos hε).le
  have hEact_sub : Eact ⊆ spinProdEnsemble R₁ R₂ := Finset.filter_subset _ _
  have hE_card : ((spinProdEnsemble R₁ R₂).card : ℝ) =
      ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by
    unfold spinProdEnsemble
    rw [Finset.card_product, Finset.card_attach, Finset.card_attach, Nat.cast_mul]
  have hEact_le : (Eact.card : ℝ) ≤ ((spinProdEnsemble R₁ R₂).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hEact_sub
  have hact_lb : ∀ p' ∈ Eact, (1 / 2 : ℝ) * cCurv * T < ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0 : ℝ) :=
    fun p' hp' ↦ sectorRamp_pos_imp hcCurv hT_pos (Finset.mem_filter.mp hp').2
  have hact_curv : ∀ p' ∈ Eact, ∀ j : Fin 4,
      |((spinProdMat R₁ R₂ p' *ᵥ v₀) j : ℝ)| ≤ C_v * T :=
    fun p' hp' ↦ hcurv_ub p' (hEact_sub hp')
  set v := spinProdMat R₁ R₂ p *ᵥ v₀
  set a := (v 0).natAbs
  have ha_pos : 0 < v 0 := by
    exact_mod_cast (lt_trans (show (0 : ℝ) < (1 / 2 : ℝ) * cCurv * T by positivity) (hact_lb p hp))
  have ha_cast : (a : ℤ) = v 0 := Int.natAbs_of_nonneg ha_pos.le
  have ha1 : 1 ≤ a := by omega
  have ha_ub : (a : ℝ) ≤ C_v * T := by
    have h1 := hact_curv p hp 0
    have hcast : (a : ℝ) = |(v 0 : ℝ)| := by
      rw [← Int.cast_natCast, ha_cast, abs_of_pos (by exact_mod_cast ha_pos)]
    linarith
  have hτ_a : (a.divisors.card : ℝ) ≤ C_τ * (C_v * T) ^ ε :=
    (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε a).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) ha_ub hε.le) hCτ_nn)
  have hτ_a2 : ((a ^ 2).divisors.card : ℝ) ≤ C_τ * (C_v * T) ^ (2 * ε) := by
    have h1 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε (a ^ 2)
    have ha2_ub : ((a ^ 2 : ℕ) : ℝ) ≤ (C_v * T) ^ (2 : ℕ) := by
      rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) ha_ub 2
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCτ_nn)
    calc ((a ^ 2 : ℕ) : ℝ) ^ ε ≤ ((C_v * T) ^ (2 : ℕ)) ^ ε :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) ha2_ub hε.le
      _ = (C_v * T) ^ (2 * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
  have hτ_4a2 : ((4 * a ^ 2).divisors.card : ℝ) ≤ C_τ * (4 * (C_v * T) ^ 2) ^ ε := by
    have h1 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε (4 * a ^ 2)
    have h4_ub : ((4 * a ^ 2 : ℕ) : ℝ) ≤ 4 * (C_v * T) ^ 2 := by
      push_cast; exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) ha_ub 2) (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) h4_ub hε.le) hCτ_nn)
  rw [← Finset.sum_filter_add_sum_filter_not Eact
    (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0)]
  -- Off-diagonal sum
  have hoff : ∑ p' ∈ Eact.filter (fun p' ↦ ¬ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
        ∑ q ∈ Finset.Icc X_nat M_nat,
          (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
          (∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
            let c₀ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
            let qt := Nat.gcd (d ^ 2) q
            let q₀ := q / qt
            let u₀ := d ^ 2 / qt
            let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
            Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
            Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
            ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
              (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
              nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) ≤
      (81 * C_J9 ^ 4 * 512 * C_τ * (U : ℝ) ^ 7 * (T * X) ^ ε * (C_v * T) ^ (9 / 4 : ℝ) *
        T ^ (11 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ))) * ((spinProdEnsemble R₁ R₂).card : ℝ) := by
    have hcard_le : ((Eact.filter (fun p' ↦ ¬ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0)).card : ℝ) ≤
        ((spinProdEnsemble R₁ R₂).card : ℝ) :=
      (by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ (Eact.card : ℝ)).trans hEact_le
    calc ∑ p' ∈ Eact.filter (fun p' ↦ ¬ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0), _
        ≤ ∑ _p' ∈ Eact.filter (fun p' ↦ ¬ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
            (81 * C_J9 ^ 4 * 512 * C_τ * (U : ℝ) ^ 7 * (T * X) ^ ε *
              (C_v * T) ^ (9 / 4 : ℝ) * T ^ (11 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ))) := by
          refine Finset.sum_le_sum fun p' hp' ↦ ?_
          obtain ⟨hp'E, hne'⟩ := Finset.mem_filter.mp hp'
          have h1 := section9_offdiag_pair_q_sum_le hdesc hprim hcCurv hX hCv hε hd1 hX_nat
            hX_half hM_le (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hp'E).2
            (hact_curv p hp) (hact_curv p' hp'E) (Ne.symm hne')
          refine h1.trans ?_
          have hd7 : (d : ℝ) ^ 7 ≤ (U : ℝ) ^ 7 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdU 7
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd7 (by positivity)) (by positivity))
              (by positivity)) (by positivity)) (by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard_le (by positivity)
  -- Diagonal sum via section9_diag_pair_q_sum_le
  set Lq : ℕ → ℕ := fun q ↦ Nat.ceil (4 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT)
  have hdiag_split : ∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
        ∑ q ∈ Finset.Icc X_nat M_nat,
          (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
          (∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
            let c₀ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
            let qt := Nat.gcd (d ^ 2) q
            let q₀ := q / qt
            let u₀ := d ^ 2 / qt
            let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
            Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
            Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
            ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
              (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
              nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) ≤
      (∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
        ∑ q ∈ Finset.Icc X_nat M_nat,
          let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
          let box2 := Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ) ×ˢ
            Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ)
          (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
          (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
            ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) *
          (((box2 ×ˢ box2).filter (fun z ↦
            parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
              parabolicC v * z.1.1 ^ 2 =
            parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
              parabolicC v' * z.2.1 ^ 2)).card : ℝ)) +
      (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512 * (U : ℝ) ^ 8 *
        logT ^ (1 / 2 : ℝ) * (C_τ * (C_v * T) ^ ε) * (C_v * T) ^ (9 / 4 : ℝ) *
        T ^ (13 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) +
      5000 * C_J9 ^ 4 * C_v ^ 2 * (U : ℝ) ^ 2 * (2 + N) ^ (-(10 : ℝ))) *
        ((spinProdEnsemble R₁ R₂).card : ℝ) := by
    have hcard_le : ((Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0)).card : ℝ) ≤
        ((spinProdEnsemble R₁ R₂).card : ℝ) :=
      (by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ (Eact.card : ℝ)).trans hEact_le
    calc ∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0), _
        ≤ ∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
            ((∑ q ∈ Finset.Icc X_nat M_nat,
              let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
              let box2 := Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ) ×ˢ
                Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ)
              (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
              (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
                ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) *
              (((box2 ×ˢ box2).filter (fun z ↦
                parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
                  parabolicC v * z.1.1 ^ 2 =
                parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
                  parabolicC v' * z.2.1 ^ 2)).card : ℝ)) +
            (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512 * (U : ℝ) ^ 8 *
              logT ^ (1 / 2 : ℝ) * (C_τ * (C_v * T) ^ ε) * (C_v * T) ^ (9 / 4 : ℝ) *
              T ^ (13 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) +
            5000 * C_J9 ^ 4 * C_v ^ 2 * (U : ℝ) ^ 2 * (2 + N) ^ (-(10 : ℝ)))) := by
          refine Finset.sum_le_sum fun p' hp' ↦ ?_
          obtain ⟨hp'E, heq'⟩ := Finset.mem_filter.mp hp'
          have hbase := section9_diag_pair_q_sum_le hdesc hprim hcCurv hX hN hCv hd1 hX_nat
            hX_half hM_le hT_le_N hX_le_N (Finset.mem_filter.mp hp).2
            (Finset.mem_filter.mp hp'E).2 (hact_curv p hp) (hact_curv p' hp'E) heq'.symm
          have hd8 : (d : ℝ) ^ 8 ≤ (U : ℝ) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdU 8
          have hd2 : (d : ℝ) ^ 2 ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdU 2
          have ht2 : (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512) *
              (d : ℝ) ^ 8 * logT ^ (1 / 2 : ℝ) * (a.divisors.card : ℝ) *
              (C_v * T) ^ (9 / 4 : ℝ) * T ^ (13 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) ≤
              81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512 * (U : ℝ) ^ 8 *
              logT ^ (1 / 2 : ℝ) * (C_τ * (C_v * T) ^ ε) * (C_v * T) ^ (9 / 4 : ℝ) *
              T ^ (13 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hd8 (by positivity)) (by positivity))
                hτ_a (Nat.cast_nonneg _) (by positivity)) (by positivity))
              (by positivity)) (by positivity)
          have ht3 : (5000 * C_J9 ^ 4 * C_v ^ 2) * (d : ℝ) ^ 2 * (2 + N) ^ (-(10 : ℝ)) ≤
              5000 * C_J9 ^ 4 * C_v ^ 2 * (U : ℝ) ^ 2 * (2 + N) ^ (-(10 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 (by positivity))
              (by positivity)
          linarith only [hbase, ht2, ht3]
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          refine add_le_add le_rfl ?_
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
  -- Bound z.1 = (0, 0) part
  have hzero : (∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
        ∑ q ∈ Finset.Icc X_nat M_nat,
          let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
          let box2 := Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ) ×ˢ
            Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ)
          (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
          (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
            ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) *
          (((box2 ×ˢ box2).filter (fun z ↦
            z.1 = (0, 0) ∧
            parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
              parabolicC v * z.1.1 ^ 2 =
            parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
              parabolicC v' * z.2.1 ^ 2)).card : ℝ)) ≤
      (32 * C_spec * (C_τ * (C_v * T) ^ (2 * ε)) * (X_nat : ℝ) ^ (-η₀)) *
        ((spinProdEnsemble R₁ R₂).card : ℝ) := by
    have hsmall_da : 4 * (d : ℝ) ^ 2 * (a : ℝ) ^ 2 ≤ X := by
      have h1 : (d : ℝ) ^ 2 ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdU 2
      have h2 : (a : ℝ) ^ 2 ≤ (C_v * T) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha_ub 2
      calc 4 * (d : ℝ) ^ 2 * (a : ℝ) ^ 2 ≤ 4 * (U : ℝ) ^ 2 * (C_v * T) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
              (by positivity) (by positivity)
        _ ≤ X := hsmall
    have hq0 := section9_diag_zero_q_sum_le (M_nat := M_nat) hd1 hX_nat ha1 hX_pos hX_half
      hsmall_da
    have hcard_eq : ((Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0)).card : ℝ) ≤
        C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (X_nat : ℝ) ^ (-η₀) := by
      have hsub : Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0) ⊆
          (spinProdEnsemble R₁ R₂).filter (fun p' ↦
            (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 ≡ v 0 [ZMOD X_nat]) := by
        intro p' hp'
        obtain ⟨hp'E, heq'⟩ := Finset.mem_filter.mp hp'
        exact Finset.mem_filter.mpr ⟨hEact_sub hp'E, by rw [heq']⟩
      exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (hspec_X (v 0))
    calc ∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0), _
        ≤ ∑ _p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
            (32 * (C_τ * (C_v * T) ^ (2 * ε))) := by
          refine Finset.sum_le_sum fun p' hp' ↦ ?_
          obtain ⟨_, heq'⟩ := Finset.mem_filter.mp hp'
          have hmon' := spinProdMat_mem_apollonianMonoid R₁ R₂ p'
          have hdv' := apollonianMonoid_preserves_descartesForm_s9 hmon' hdesc
          have hsv' := apollonianMonoid_preserves_pos_cone_s9 hmon' hdesc hsum
          have ha'_pos : 0 < (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 := by rw [heq']; exact ha_pos
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
          calc ∑ q ∈ Finset.Icc X_nat M_nat, _
              ≤ (1 / (d : ℝ) ^ 4) * ∑ q ∈ Finset.Icc X_nat M_nat,
                  (X / (q : ℝ)) *
                    (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
                      ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun q _ ↦ ?_
                have hc1 := section9_diag_eq_zero_card_le (v := v) hdv' hsv' ha'_pos (Lq q)
                calc _ ≤ ((1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
                      (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
                        ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ))) * 1 :=
                      mul_le_mul_of_nonneg_left hc1 (by positivity)
                  _ = _ := by ring
            _ ≤ (1 / (d : ℝ) ^ 4) * (32 * (d : ℝ) ^ 4 * ((a ^ 2).divisors.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hq0 (by positivity)
            _ = 32 * ((a ^ 2).divisors.card : ℝ) := by field_simp
            _ ≤ 32 * (C_τ * (C_v * T) ^ (2 * ε)) := mul_le_mul_of_nonneg_left hτ_a2 (by norm_num)
      _ = ((Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0)).card : ℝ) *
            (32 * (C_τ * (C_v * T) ^ (2 * ε))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (X_nat : ℝ) ^ (-η₀)) *
            (32 * (C_τ * (C_v * T) ^ (2 * ε))) :=
            mul_le_mul_of_nonneg_right hcard_eq (by positivity)
      _ = _ := by ring
  -- Bound z.1 ≠ (0, 0) part via section9_diag_eq_nonzero_sum_le
  have hnz_raw := section9_diag_eq_nonzero_sum_le hdesc hprim hsum hneg hcCurv hX hN hCv hε
    hd1 hX_nat hX_half hM_le hEact_sub hact_lb hact_curv hp
  have hnz : (∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
        ∑ q ∈ Finset.Icc X_nat M_nat,
          let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
          let box2 := Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ) ×ˢ
            Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ)
          (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
          (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
            ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) *
          (((box2 ×ˢ box2).filter (fun z ↦
            z.1 ≠ (0, 0) ∧
            parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
              parabolicC v * z.1.1 ^ 2 =
            parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
              parabolicC v' * z.2.1 ^ 2)).card : ℝ)) ≤
      (16 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 *
        (C_τ * (8 * C_v * T * L_max ^ 2) ^ ε) ^ 2 *
        (C_τ * (4 * (C_v * T) ^ 2) ^ ε) * (C_τ * (C_v * T) ^ (2 * ε)) ^ 2 *
        (512 * C_J9 ^ 2 * (U : ℝ) ^ 2 * logT ^ 2 +
          192 * C_J9 * C_v * (U : ℝ) * logT * (1 + Real.log ((M_nat + 1 : ℕ) : ℝ))) *
        (T / ((apollonianSpinBall R₂).card : ℝ))) * ((spinProdEnsemble R₁ R₂).card : ℝ) := by
    refine hnz_raw.trans ?_
    have hL_le : 6 * C_J9 * (d : ℝ) * T * logT ≤ L_max := by
      dsimp only [L_max]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdU (by positivity)) hT_pos.le) (by positivity)
    have hLε : (C_τ * (8 * C_v * T * (6 * C_J9 * (d : ℝ) * T * logT) ^ 2) ^ ε) ^ 2 ≤
        (C_τ * (8 * C_v * T * L_max ^ 2) ^ ε) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hL_le 2) (by positivity)) hε.le) hCτ_nn) 2
    have hτ2_sq : ((a ^ 2).divisors.card : ℝ) ^ 2 ≤ (C_τ * (C_v * T) ^ (2 * ε)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_a2 2
    have hd2 : (d : ℝ) ^ 2 ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdU 2
    have hlogM_nn : 0 ≤ 1 + Real.log ((M_nat + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((M_nat + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M_nat + 1 by omega)
      linarith [Real.log_nonneg this]
    have hbr_le : 512 * C_J9 ^ 2 * (d : ℝ) ^ 2 * logT ^ 2 +
          192 * C_J9 * C_v * (d : ℝ) * logT * (1 + Real.log ((M_nat + 1 : ℕ) : ℝ)) ≤
        512 * C_J9 ^ 2 * (U : ℝ) ^ 2 * logT ^ 2 +
          192 * C_J9 * C_v * (U : ℝ) * logT * (1 + Real.log ((M_nat + 1 : ℕ) : ℝ)) :=
      add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 (by positivity))
          (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdU (by positivity)) (by positivity)) hlogM_nn)
    have hB1_eq : ((apollonianSpinBall R₁).card : ℝ) * T =
        (T / ((apollonianSpinBall R₂).card : ℝ)) * ((spinProdEnsemble R₁ R₂).card : ℝ) := by
      rw [hE_card]
      have hB2R : ((apollonianSpinBall R₂).card : ℝ) ≠ 0 := by exact_mod_cast hB2_pos.ne'
      field_simp
    calc 16 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 * ((apollonianSpinBall R₁).card : ℝ) *
          (C_τ * (8 * C_v * T * (6 * C_J9 * (d : ℝ) * T * logT) ^ 2) ^ ε) ^ 2 *
          ((4 * a ^ 2).divisors.card : ℝ) * ((a ^ 2).divisors.card : ℝ) ^ 2 *
          (512 * C_J9 ^ 2 * (d : ℝ) ^ 2 * logT ^ 2 +
            192 * C_J9 * C_v * (d : ℝ) * logT * (1 + Real.log ((M_nat + 1 : ℕ) : ℝ))) * T
        = 16 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 *
          (C_τ * (8 * C_v * T * (6 * C_J9 * (d : ℝ) * T * logT) ^ 2) ^ ε) ^ 2 *
          ((4 * a ^ 2).divisors.card : ℝ) * ((a ^ 2).divisors.card : ℝ) ^ 2 *
          (512 * C_J9 ^ 2 * (d : ℝ) ^ 2 * logT ^ 2 +
            192 * C_J9 * C_v * (d : ℝ) * logT * (1 + Real.log ((M_nat + 1 : ℕ) : ℝ))) *
          (((apollonianSpinBall R₁).card : ℝ) * T) := by ring
      _ ≤ 16 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 *
          (C_τ * (8 * C_v * T * L_max ^ 2) ^ ε) ^ 2 *
          (C_τ * (4 * (C_v * T) ^ 2) ^ ε) * (C_τ * (C_v * T) ^ (2 * ε)) ^ 2 *
          (512 * C_J9 ^ 2 * (U : ℝ) ^ 2 * logT ^ 2 +
            192 * C_J9 * C_v * (U : ℝ) * logT * (1 + Real.log ((M_nat + 1 : ℕ) : ℝ))) *
          (((apollonianSpinBall R₁).card : ℝ) * T) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul
            (mul_le_mul_of_nonneg_left hLε (by positivity)) hτ_4a2 (Nat.cast_nonneg _)
            (by positivity)) hτ2_sq (by positivity) (by positivity)) hbr_le
            (by positivity) (by positivity)) (by positivity)
      _ = _ := by rw [hB1_eq]; ring
  have hbox_eq : (∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
        ∑ q ∈ Finset.Icc X_nat M_nat,
          let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
          let box2 := Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ) ×ˢ
            Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ)
          (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
          (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
            ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) *
          (((box2 ×ˢ box2).filter (fun z ↦
            parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
              parabolicC v * z.1.1 ^ 2 =
            parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
              parabolicC v' * z.2.1 ^ 2)).card : ℝ)) =
      (∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
        ∑ q ∈ Finset.Icc X_nat M_nat,
          let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
          let box2 := Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ) ×ˢ
            Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ)
          (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
          (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
            ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) *
          (((box2 ×ˢ box2).filter (fun z ↦
            z.1 = (0, 0) ∧
            parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
              parabolicC v * z.1.1 ^ 2 =
            parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
              parabolicC v' * z.2.1 ^ 2)).card : ℝ)) +
      (∑ p' ∈ Eact.filter (fun p' ↦ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 = v 0),
        ∑ q ∈ Finset.Icc X_nat M_nat,
          let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
          let box2 := Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ) ×ˢ
            Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ)
          (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
          (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
            ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) *
          (((box2 ×ˢ box2).filter (fun z ↦
            z.1 ≠ (0, 0) ∧
            parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
              parabolicC v * z.1.1 ^ 2 =
            parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
              parabolicC v' * z.2.1 ^ 2)).card : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p' hp' ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    dsimp only; rw [card_filter_split_and _ _ (fun z ↦ z.1 = (0, 0)), mul_add]
  have hdiag_tot := hdiag_split.trans (add_le_add (hbox_eq.trans_le (add_le_add hzero hnz)) le_rfl)
  exact (add_le_add hdiag_tot hoff).trans_eq (by ring)

/-! ### 3. Main Theorem 9.1 (`thm:IQM`, `Apoll19.tex:4868`) -/

/-- **Theorem 9.1 (`thm:IQM`, `Apoll19.tex:4868`)**:
large-modulus minor-arc $L^2$ bound over `q ∈ [X_nat, M_nat]` for the Gaussian-windowed
two-scale Apollonian exponential sum `gaussProdExpSumMain`, combining the off-diagonal Weil
sum (`I_Q^{(≠)}`), the diagonal non-collision Weil sum (`I_Q^{(=, ≠)}`), the Gaussian tail,
the `(m, n) = (0, 0)` diagonal term (via `hspec`), and the `(m, n) ≠ (0, 0)` diagonal collision
term (via `section9_diag_eq_collision_count_le` and `|B(R₂)|` cancellation). -/
theorem section9_minorArc_I_QM_le
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hprim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) (hneg : ∃ i₀ : Fin 4, v₀ i₀ < 0)
    {ε η₀ C_spec cCurv R₁ R₂ X N K₀ C_v : ℝ}
    (hε : 0 < ε) (hC_spec : 0 < C_spec) (hcCurv : 0 < cCurv)
    (hX : 1 ≤ X) (hN : 1 ≤ N) (hK₀ : 0 < K₀) (hCv : 1 ≤ C_v)
    (hTX : Real.exp (R₁ + R₂) * X ^ 2 = N)
    (hT_le_N : Real.exp (R₁ + R₂) ≤ N) (hX_le_N : X ≤ N)
    (hcurv_ub : ∀ p ∈ spinProdEnsemble R₁ R₂, ∀ j : Fin 4,
      |((spinProdMat R₁ R₂ p *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    {Q₀ X_nat M_nat U : ℕ}
    (hQ₀ : 2 ≤ Q₀) (hX_nat : 1 ≤ X_nat) (hX_half : X / 2 ≤ (X_nat : ℝ))
    (hM_le : (M_nat : ℝ) ≤ Real.exp (R₁ + R₂) * X)
    (hU : 1 ≤ U) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hsmall : 4 * (U : ℝ) ^ 2 * (C_v * Real.exp (R₁ + R₂)) ^ 2 ≤ X)
    (hB2_pos : 0 < (apollonianSpinBall R₂).card)
    (hspec_X : ∀ r : ℤ,
      (((spinProdEnsemble R₁ R₂).filter (fun p' ↦
        (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 ≡ r [ZMOD X_nat])).card : ℝ) ≤
      C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (X_nat : ℝ) ^ (-η₀)) :
    let T := Real.exp (R₁ + R₂)
    let C_J9 : ℝ := 1 + (8 * C_v / cCurv) ^ 2 * (1 + 16 * C_v)
    let C_τ : ℝ := Nat.divisorRpowBoundConst ε
    let logT : ℝ := 1 + Real.sqrt (Real.log (2 + N))
    let K : ℕ := Nat.ceil ((4 * C_v / cCurv) * (1 + 16 * C_v ^ 2 / cCurv ^ 2))
    let L_max : ℝ := 6 * C_J9 * (U : ℝ) * T * logT
    let Tdelta1 : ℝ :=
      ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) / T
    ∑ q ∈ Finset.Ico X_nat (M_nat + 1),
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-(1 / ((q : ℝ) * (N / X))))..(1 / ((q : ℝ) * (N / X))),
          ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 *
            ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      (2 * (U : ℝ) ^ 2 *
        (81 * C_J9 ^ 4 * 512 * C_τ * (U : ℝ) ^ 7 * (T * X) ^ ε * (C_v * T) ^ (9 / 4 : ℝ) *
            T ^ (11 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) +
         81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512 * (U : ℝ) ^ 8 *
            logT ^ (1 / 2 : ℝ) * (C_τ * (C_v * T) ^ ε) * (C_v * T) ^ (9 / 4 : ℝ) *
            T ^ (13 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) +
         5000 * C_J9 ^ 4 * C_v ^ 2 * (U : ℝ) ^ 2 * (2 + N) ^ (-(10 : ℝ)) +
         32 * C_spec * (C_τ * (C_v * T) ^ (2 * ε)) * (X_nat : ℝ) ^ (-η₀) +
         16 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 *
            (C_τ * (8 * C_v * T * L_max ^ 2) ^ ε) ^ 2 *
            (C_τ * (4 * (C_v * T) ^ 2) ^ ε) * (C_τ * (C_v * T) ^ (2 * ε)) ^ 2 *
            (512 * C_J9 ^ 2 * (U : ℝ) ^ 2 * logT ^ 2 +
              192 * C_J9 * C_v * (U : ℝ) * logT * (1 + Real.log ((M_nat + 1 : ℕ) : ℝ))) *
            (T / ((apollonianSpinBall R₂).card : ℝ)))) * N * Tdelta1 ^ 2 := by
  classical
  intro T C_J9 C_τ logT K L_max Tdelta1
  have hX_pos : 0 < X := by linarith
  have hN_pos : 0 < N := by linarith
  have hT_pos : 0 < T := Real.exp_pos _
  have hCτ_nn : 0 ≤ C_τ := (Nat.divisorRpowBoundConst_pos hε).le
  set Eact := (spinProdEnsemble R₁ R₂).filter (fun p ↦ 0 < gaussProdWeight v₀ cCurv R₁ R₂ p)
  have hE_card : ((spinProdEnsemble R₁ R₂).card : ℝ) =
      ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by
    unfold spinProdEnsemble
    rw [Finset.card_product, Finset.card_attach, Finset.card_attach, Nat.cast_mul]
  have hEact_le : (Eact.card : ℝ) ≤ ((spinProdEnsemble R₁ R₂).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hstep1 := minorArc_cauchy_in_d_le v₀ hX_pos hN_pos hK₀ hQ₀ hX_nat hdisj
    (cCurv := cCurv) (R₁ := R₁) (R₂ := R₂) (Q₂ := M_nat + 1) (U := U)
  set B_tot : ℝ :=
    81 * C_J9 ^ 4 * 512 * C_τ * (U : ℝ) ^ 7 * (T * X) ^ ε * (C_v * T) ^ (9 / 4 : ℝ) *
      T ^ (11 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) +
    81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512 * (U : ℝ) ^ 8 *
      logT ^ (1 / 2 : ℝ) * (C_τ * (C_v * T) ^ ε) * (C_v * T) ^ (9 / 4 : ℝ) *
      T ^ (13 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) +
    5000 * C_J9 ^ 4 * C_v ^ 2 * (U : ℝ) ^ 2 * (2 + N) ^ (-(10 : ℝ)) +
    32 * C_spec * (C_τ * (C_v * T) ^ (2 * ε)) * (X_nat : ℝ) ^ (-η₀) +
    16 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 *
      (C_τ * (8 * C_v * T * L_max ^ 2) ^ ε) ^ 2 *
      (C_τ * (4 * (C_v * T) ^ 2) ^ ε) * (C_τ * (C_v * T) ^ (2 * ε)) ^ 2 *
      (512 * C_J9 ^ 2 * (U : ℝ) ^ 2 * logT ^ 2 +
        192 * C_J9 * C_v * (U : ℝ) * logT * (1 + Real.log ((M_nat + 1 : ℕ) : ℝ))) *
      (T / ((apollonianSpinBall R₂).card : ℝ))
  have hB_nn : 0 ≤ B_tot := by
    have hlogM_nn : 0 ≤ 1 + Real.log ((M_nat + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((M_nat + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M_nat + 1 by omega)
      linarith [Real.log_nonneg this]
    have ht1 : 0 ≤ 81 * C_J9 ^ 4 * 512 * C_τ * (U : ℝ) ^ 7 * (T * X) ^ ε *
        (C_v * T) ^ (9 / 4 : ℝ) * T ^ (11 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) := by positivity
    have ht2 : 0 ≤ 81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512 * (U : ℝ) ^ 8 *
        logT ^ (1 / 2 : ℝ) * (C_τ * (C_v * T) ^ ε) * (C_v * T) ^ (9 / 4 : ℝ) *
        T ^ (13 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) := by positivity
    have ht3 : 0 ≤ 5000 * C_J9 ^ 4 * C_v ^ 2 * (U : ℝ) ^ 2 * (2 + N) ^ (-(10 : ℝ)) := by positivity
    have ht4 : 0 ≤ 32 * C_spec * (C_τ * (C_v * T) ^ (2 * ε)) * (X_nat : ℝ) ^ (-η₀) := by positivity
    have ht5 : 0 ≤ 16 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 * (C_τ * (8 * C_v * T * L_max ^ 2) ^ ε) ^ 2 *
        (C_τ * (4 * (C_v * T) ^ 2) ^ ε) * (C_τ * (C_v * T) ^ (2 * ε)) ^ 2 *
        (512 * C_J9 ^ 2 * (U : ℝ) ^ 2 * logT ^ 2 +
          192 * C_J9 * C_v * (U : ℝ) * logT * (1 + Real.log ((M_nat + 1 : ℕ) : ℝ))) *
        (T / ((apollonianSpinBall R₂).card : ℝ)) := by positivity
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg ht1 ht2) ht3) ht4) ht5
  have hper_d : ∀ d ∈ Finset.Icc 1 U,
      ∑ q ∈ Finset.Ico X_nat (M_nat + 1),
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (N / X))))..(1 / ((q : ℝ) * (N / X))),
            ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      2 * B_tot * N * Tdelta1 ^ 2 := by
    intro d hd_mem
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_mem).1
    have hdU : (d : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd_mem).2
    have hIco_eq : Finset.Ico X_nat (M_nat + 1) = Finset.Icc X_nat M_nat := rfl
    rw [hIco_eq]
    have hslice : ∑ q ∈ Finset.Icc X_nat M_nat,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ∫ β in (-(1 / ((q : ℝ) * (N / X))))..(1 / ((q : ℝ) * (N / X))),
              ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
        2 * (N / T ^ 2) * ∑ p ∈ Eact, ∑ p' ∈ Eact,
          ∑ q ∈ Finset.Icc X_nat M_nat,
            (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
            (∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
              let c₀ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
              let qt := Nat.gcd (d ^ 2) q
              let q₀ := q / qt
              let u₀ := d ^ 2 / qt
              let v := spinProdMat R₁ R₂ p *ᵥ v₀
              let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
              Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
              Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
              ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
                (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
                nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) := by
      calc ∑ q ∈ Finset.Icc X_nat M_nat, _
          ≤ ∑ q ∈ Finset.Icc X_nat M_nat,
              2 * (N / T ^ 2) * (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
                ∑ p ∈ Eact, ∑ p' ∈ Eact,
                  let c₀ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
                  let qt := Nat.gcd (d ^ 2) q
                  let q₀ := q / qt
                  let u₀ := d ^ 2 / qt
                  let v := spinProdMat R₁ R₂ p *ᵥ v₀
                  let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
                  ∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
                    Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
                    Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
                    ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
                      (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
                      nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ :=
            Finset.sum_le_sum fun q hq ↦
              section9_slice_integral_le hdesc hsum hcCurv hX hN_pos hCv hTX hcurv_ub hd1
                (le_trans hX_nat (Finset.mem_Icc.mp hq).1)
                (hX_half.trans (by exact_mod_cast (Finset.mem_Icc.mp hq).1))
        _ = 2 * (N / T ^ 2) * ∑ q ∈ Finset.Icc X_nat M_nat,
              ∑ p ∈ Eact, ∑ p' ∈ Eact,
                (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
                (∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
                  let c₀ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
                  let qt := Nat.gcd (d ^ 2) q
                  let q₀ := q / qt
                  let u₀ := d ^ 2 / qt
                  let v := spinProdMat R₁ R₂ p *ᵥ v₀
                  let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
                  Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
                  Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
                  ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
                    (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
                    nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [mul_assoc (2 * (N / T ^ 2)), mul_assoc (2 * (N / T ^ 2))]
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.mul_sum]
        _ = _ := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
    have hinner : ∑ p ∈ Eact, ∑ p' ∈ Eact,
          ∑ q ∈ Finset.Icc X_nat M_nat,
            (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
            (∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
              let c₀ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
              let qt := Nat.gcd (d ^ 2) q
              let q₀ := q / qt
              let u₀ := d ^ 2 / qt
              let v := spinProdMat R₁ R₂ p *ᵥ v₀
              let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
              Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
              Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
              ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
                (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
                nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) ≤
        B_tot * ((spinProdEnsemble R₁ R₂).card : ℝ) ^ 2 := by
      calc ∑ p ∈ Eact, _
          ≤ ∑ _p ∈ Eact, (B_tot * ((spinProdEnsemble R₁ R₂).card : ℝ)) :=
            Finset.sum_le_sum fun p hp ↦
              section9_per_p_bound hdesc hprim hsum hneg hε hC_spec hcCurv hX hN hCv hT_le_N
                hX_le_N hd1 hdU hX_nat hX_half hM_le hsmall hB2_pos hspec_X hcurv_ub hp
        _ = (Eact.card : ℝ) * (B_tot * ((spinProdEnsemble R₁ R₂).card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((spinProdEnsemble R₁ R₂).card : ℝ) * (B_tot * ((spinProdEnsemble R₁ R₂).card : ℝ)) :=
            mul_le_mul_of_nonneg_right hEact_le (mul_nonneg hB_nn (Nat.cast_nonneg _))
        _ = B_tot * ((spinProdEnsemble R₁ R₂).card : ℝ) ^ 2 := by ring
    calc _ ≤ 2 * (N / T ^ 2) * (B_tot * ((spinProdEnsemble R₁ R₂).card : ℝ) ^ 2) :=
          hslice.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
      _ = 2 * B_tot * N * Tdelta1 ^ 2 := by
          dsimp only [Tdelta1]; rw [hE_card]; field_simp
  refine hstep1.trans ?_
  calc (U : ℝ) * ∑ d ∈ Finset.Icc 1 U, _
      ≤ (U : ℝ) * ∑ _d ∈ Finset.Icc 1 U, (2 * B_tot * N * Tdelta1 ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_d) (Nat.cast_nonneg _)
    _ = (U : ℝ) * ((U : ℝ) * (2 * B_tot * N * Tdelta1 ^ 2)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = 2 * (U : ℝ) ^ 2 * B_tot * N * Tdelta1 ^ 2 := by ring

end Papers.arxiv_1205_4416
