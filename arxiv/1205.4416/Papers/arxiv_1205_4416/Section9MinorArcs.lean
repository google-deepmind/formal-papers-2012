/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.Section8MinorArcs
public import Papers.arxiv_1205_4416.Section9EquivCount
public import Papers.arxiv_1205_4416.Section9QSumBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 9 Minor-Arc Integral Bound (`thm:IQM`, `X_nat ≤ q ≤ M_nat`)

Proves **Theorem 9.1 (`thm:IQM`, `Apoll19.tex:4868`)** (`section9_minorArc_I_QM_le`):
bounding the large-modulus minor-arc integral over `q ∈ [X_nat, M_nat]` by combining:
1. `minorArc_cauchy_in_d_le` (removing `1 - fareySpike` and Cauchy–Schwarz in `d ∈ [1, U]`),
2. `section9_slice_integral_le` (uniform pointwise Gaussian decay `c₀ = (C_J9 * d * (q / X))⁻²`
   and `β`-integration on `|β| ≤ 1 / (q * (N / X))`),
3. Off-diagonal (`a ≠ a'`): `pairExpSum_general_offdiag_le` + `section9_offdiag_q_sum_le`,
4. Diagonal `Δ ≠ 0`: `tsum_gauss_4d_tail_le` + `pairExpSum_general_diag_le` +
   `section9_diag_neq_q_sum_le`,
5. Diagonal `Δ = 0, (m, n) = (0, 0)`: `lem_spec3_spinProd` + `section9_diag_zero_q_sum_le`,
6. Diagonal `Δ = 0, (m, n) ≠ (0, 0)`: `section9_diag_eq_collision_count_le` +
   `section8_trivial_q_sum_le`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real

/-! ### 1. Pointwise-in-`β` Gaussian Lower Bound and `β`-Integration on `q ≥ X / 2` -/

/-- Uniform Gaussian decay lower bound on `|β| ≤ 1 / (q * (N / X))` when `X / 2 ≤ q` and
`T * X^2 = N`. -/
private lemma section9_norm_gaussQuadIntegral_le
    {v : Fin 4 → ℤ} (hv_desc : descartesForm v = 0) (hv_sum : 0 < v 0 + v 1 + v 2 + v 3)
    {cCurv T X N C_v : ℝ} (hcCurv : 0 < cCurv) (hT_pos : 0 < T) (hX : 1 ≤ X) (hN : 0 < N)
    (hCv : 1 ≤ C_v) (hTX : T * X ^ 2 = N)
    (ha_lb : (1 / 2 : ℝ) * cCurv * T < (v 0 : ℝ))
    (hcurv_ub : ∀ j : Fin 4, |(v j : ℝ)| ≤ C_v * T)
    {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hq_half : X / 2 ≤ (q : ℝ))
    {β : ℝ} (hβ_le : |β| ≤ 1 / ((q : ℝ) * (N / X))) (n m : ℤ) :
    let q₀ := q / Nat.gcd (d ^ 2) q
    let C_J9 : ℝ := 1 + (8 * C_v / cCurv) ^ 2 * (1 + 16 * C_v)
    let c₀ : ℝ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
    ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
        ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ ≤
      X ^ 2 * Real.exp (-(Real.pi * c₀ * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2))) := by
  intro q₀ C_J9 c₀
  have hX_pos : 0 < X := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqt_pos : 1 ≤ Nat.gcd (d ^ 2) q := Nat.pos_of_ne_zero (by
    intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
  have hq₀_pos : 1 ≤ q₀ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right (d ^ 2) q)) hqt_pos
  have hq₀_posR : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
  have hq₀_le_q : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q _
  have ha_pos : 0 < v 0 := by
    exact_mod_cast (lt_trans (show (0 : ℝ) < (1 / 2 : ℝ) * cCurv * T by positivity) ha_lb)
  have haR : (0 : ℝ) < (v 0 : ℝ) := by exact_mod_cast ha_pos
  obtain ⟨hA, hC⟩ := parabolicAC_pos_of_pos_cone hv_desc hv_sum ha_pos
  have hdisc_v : (parabolicA v : ℝ) * (parabolicC v : ℝ) - (parabolicB v : ℝ) ^ 2 =
      (v 0 : ℝ) ^ 2 := by exact_mod_cast parabolicQuad_disc hv_desc
  have hAC_pos : 0 < (parabolicA v : ℝ) + (parabolicC v : ℝ) := by
    have h1 : (0 : ℝ) < (parabolicA v : ℝ) := by exact_mod_cast hA
    have h2 : (0 : ℝ) < (parabolicC v : ℝ) := by exact_mod_cast hC
    linarith
  have hAC_ub : (parabolicA v : ℝ) + (parabolicC v : ℝ) ≤ 4 * C_v * T := by
    have h0 := (abs_le.mp (hcurv_ub 0)).2
    have h1 := (abs_le.mp (hcurv_ub 1)).2
    have h2 := (abs_le.mp (hcurv_ub 2)).2
    have hAeq : (parabolicA v : ℝ) = (v 0 : ℝ) + (v 1 : ℝ) := by unfold parabolicA; push_cast; rfl
    have hCeq : (parabolicC v : ℝ) = (v 0 : ℝ) + (v 2 : ℝ) := by unfold parabolicC; push_cast; rfl
    rw [hAeq, hCeq]; linarith
  refine (norm_gaussQuadIntegral_le hX_pos (by exact_mod_cast hA) (by exact_mod_cast hC)
    hdisc_v _ _).trans ?_
  have hdet_le : 1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2) ≤ X ^ 2 := by
    have h1 : 1 / X ^ 2 ≤ Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2) := by
      have hsq : (1 / X ^ 2) ^ 2 ≤ 1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2 := by
        have : (1 / X ^ 2) ^ 2 = 1 / X ^ 4 := by ring
        linarith [show 0 ≤ 4 * β ^ 2 * (v 0 : ℝ) ^ 2 by positivity]
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    calc 1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2)
        ≤ 1 / (1 / X ^ 2) := one_div_le_one_div_of_le (by positivity) h1
      _ = X ^ 2 := by field_simp
  -- Compare exponent: c₀ ≤ c_g
  set c_g : ℝ := ((v 0 : ℝ) ^ 4 / ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 4) *
    (X ^ 2 / ((1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) *
      ((d : ℝ) * (q₀ : ℝ)) ^ 2))
  have hc_g_ge : c₀ ≤ c_g := by
    have hβ_sq : β ^ 2 ≤ (X / ((q : ℝ) * N)) ^ 2 := by
      have h1 : |β| ≤ X / ((q : ℝ) * N) := by
        refine hβ_le.trans_eq ?_; field_simp
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4β : 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4 ≤
        (16 * C_v) ^ 2 := by
      have hAC2 : ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 ≤ (4 * C_v * T) ^ 2 :=
        pow_le_pow_left₀ hAC_pos.le hAC_ub 2
      have hXq : X / (q : ℝ) ≤ 2 := by rw [div_le_iff₀ hq_pos]; linarith
      have hXq2 : (X / (q : ℝ)) ^ 2 ≤ 4 := by
        calc (X / (q : ℝ)) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hXq 2
          _ = 4 := by norm_num
      calc 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4
          ≤ 4 * (X / ((q : ℝ) * N)) ^ 2 * (4 * C_v * T) ^ 2 * X ^ 4 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hβ_sq (by norm_num)) hAC2
              (by positivity) (by positivity)
        _ = 64 * C_v ^ 2 * (X / (q : ℝ)) ^ 2 * (T * X ^ 2 / N) ^ 2 := by field_simp; ring
        _ = 64 * C_v ^ 2 * (X / (q : ℝ)) ^ 2 := by rw [hTX, div_self hN.ne', one_pow, mul_one]
        _ ≤ 64 * C_v ^ 2 * 4 := mul_le_mul_of_nonneg_left hXq2 (by positivity)
        _ = (16 * C_v) ^ 2 := by ring
    have h1β : 1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4 ≤
        (1 + 16 * C_v) ^ 2 := by nlinarith
    have hratio : ((parabolicA v : ℝ) + (parabolicC v : ℝ)) / (v 0 : ℝ) ≤ 8 * C_v / cCurv := by
      rw [div_le_div_iff₀ haR hcCurv]
      have h1 : ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * cCurv ≤ (4 * C_v * T) * cCurv :=
        mul_le_mul_of_nonneg_right hAC_ub hcCurv.le
      have h2 : (8 * C_v) * ((1 / 2 : ℝ) * cCurv * T) ≤ (8 * C_v) * (v 0 : ℝ) :=
        mul_le_mul_of_nonneg_left ha_lb.le (by positivity)
      linarith
    have hratio4 : ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 4 / (v 0 : ℝ) ^ 4 ≤
        (8 * C_v / cCurv) ^ 4 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hratio 4
    have hCJ9_ge : (8 * C_v / cCurv) ^ 2 * (1 + 16 * C_v) ≤ C_J9 := by dsimp only [C_J9]; linarith
    have hden : ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 4 / (v 0 : ℝ) ^ 4 *
        (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) *
        ((d : ℝ) * (q₀ : ℝ) / X) ^ 2 ≤
        (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2 := by
      have hdq : ((d : ℝ) * (q₀ : ℝ) / X) ^ 2 ≤ ((d : ℝ) * ((q : ℝ) / X)) ^ 2 := by
        have : (d : ℝ) * (q₀ : ℝ) / X ≤ (d : ℝ) * ((q : ℝ) / X) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hq₀_le_q hX_pos.le) hd_pos.le
        exact pow_le_pow_left₀ (by positivity) this 2
      calc ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 4 / (v 0 : ℝ) ^ 4 *
            (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) *
            ((d : ℝ) * (q₀ : ℝ) / X) ^ 2
          ≤ (8 * C_v / cCurv) ^ 4 * (1 + 16 * C_v) ^ 2 * ((d : ℝ) * ((q : ℝ) / X)) ^ 2 :=
            mul_le_mul (mul_le_mul hratio4 h1β (by positivity) (by positivity)) hdq
              (by positivity) (by positivity)
        _ = ((8 * C_v / cCurv) ^ 2 * (1 + 16 * C_v)) ^ 2 * ((d : ℝ) * ((q : ℝ) / X)) ^ 2 := by
            ring
        _ ≤ C_J9 ^ 2 * ((d : ℝ) * ((q : ℝ) / X)) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hCJ9_ge 2) (by positivity)
        _ = (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2 := by ring
    have hc_g_inv : c_g = 1 / (((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 4 / (v 0 : ℝ) ^ 4 *
        (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) *
        ((d : ℝ) * (q₀ : ℝ) / X) ^ 2) := by
      dsimp only [c_g]; field_simp
    rw [hc_g_inv]
    exact one_div_le_one_div_of_le (by positivity) hden
  have hexp_le : Real.exp (-(Real.pi * ((v 0 : ℝ) ^ 4 /
        ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 4) *
      (X ^ 2 * (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ^ 2 +
        ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ^ 2) /
      (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4)))) ≤
      Real.exp (-(Real.pi * c₀ * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2))) := by
    apply Real.exp_le_exp.mpr
    have heq : Real.pi * ((v 0 : ℝ) ^ 4 / ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 4) *
        (X ^ 2 * (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ^ 2 +
          ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ^ 2) /
        (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4)) =
        Real.pi * c_g * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
      dsimp only [c_g]; field_simp
    rw [heq]
    have hmul : Real.pi * c₀ * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) ≤
        Real.pi * c_g * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_g_ge Real.pi_pos.le) (by positivity)
    linarith
  exact mul_le_mul hdet_le hexp_le (Real.exp_pos _).le (by positivity)

/-- Per-`(d, q)` integrated slice bound for Section 9 (`X / 2 ≤ q`), factoring out the `β`-integral
of length `2 X / (q N)` times `X^4 = (N / T)^2`. -/
lemma section9_slice_integral_le
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3)
    {cCurv R₁ R₂ X N C_v : ℝ} (hcCurv : 0 < cCurv) (hX : 1 ≤ X) (hN : 0 < N) (hCv : 1 ≤ C_v)
    (hTX : Real.exp (R₁ + R₂) * X ^ 2 = N)
    (hcurv_ub : ∀ p ∈ spinProdEnsemble R₁ R₂, ∀ j : Fin 4,
      |((spinProdMat R₁ R₂ p *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hq_half : X / 2 ≤ (q : ℝ)) :
    let qt := Nat.gcd (d ^ 2) q
    let q₀ := q / qt
    let u₀ := d ^ 2 / qt
    let Eact := (spinProdEnsemble R₁ R₂).filter (fun p ↦ 0 < gaussProdWeight v₀ cCurv R₁ R₂ p)
    let C_J9 : ℝ := 1 + (8 * C_v / cCurv) ^ 2 * (1 + 16 * C_v)
    let c₀ : ℝ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
    ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-(1 / ((q : ℝ) * (N / X))))..(1 / ((q : ℝ) * (N / X))),
          ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      2 * (N / Real.exp (R₁ + R₂) ^ 2) * (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
        ∑ p ∈ Eact, ∑ p' ∈ Eact,
          let v := spinProdMat R₁ R₂ p *ᵥ v₀
          let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
          ∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
            Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
            Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
            ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
              (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
              nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ := by
  intro qt q₀ u₀ Eact C_J9 c₀
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < Real.exp (R₁ + R₂) := Real.exp_pos _
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hc₀_pos : 0 < c₀ := by positivity
  set Lβ : ℝ := 1 / ((q : ℝ) * (N / X))
  have hLβ_nn : 0 ≤ Lβ := by positivity
  set S_inner : ℝ := ∑ p ∈ Eact, ∑ p' ∈ Eact,
    let v := spinProdMat R₁ R₂ p *ᵥ v₀
    let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
    ∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
      Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
      Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
      ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
        (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
        nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖
  -- Interchange finite r-sum with β-integral
  have hcont_r : ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      Continuous (fun β : ℝ ↦
        ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2) := fun r _ ↦
    (((gaussProdExpSumSlice_continuous v₀ cCurv R₁ R₂ hX_pos hd).comp
      (continuous_const.add continuous_id)).norm).pow 2
  have hcont_finset : ∀ s : Finset ℕ,
      (∀ r ∈ s, Continuous (fun β : ℝ ↦
        ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2)) →
      Continuous (fun β : ℝ ↦ ∑ r ∈ s,
        ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simpa using continuous_const
    | @insert a t ha ih =>
      intro hc; simp_rw [Finset.sum_insert ha]
      exact (hc a (Finset.mem_insert_self a t)).add
        (ih fun r hr ↦ hc r (Finset.mem_insert_of_mem hr))
  have hint_sum : ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-Lβ)..Lβ,
          ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 =
      ∫ β in (-Lβ)..Lβ,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
    have hgen : ∀ s : Finset ℕ,
        (∀ r ∈ s, Continuous (fun β : ℝ ↦
          ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2)) →
        ∑ r ∈ s, ∫ β in (-Lβ)..Lβ,
            ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 =
          ∫ β in (-Lβ)..Lβ, ∑ r ∈ s,
            ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hc
        have hcs := fun r hr ↦ hc r (Finset.mem_insert_of_mem hr)
        rw [Finset.sum_insert ha, ih hcs]; simp_rw [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add
          ((hc a (Finset.mem_insert_self a s)).intervalIntegrable _ _)
          ((hcont_finset s hcs).intervalIntegrable _ _)]
    exact hgen _ hcont_r
  rw [hint_sum]
  have hpt_β : ∀ β ∈ Set.Icc (-Lβ) Lβ,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      (1 / (d : ℝ) ^ 4) * X ^ 4 * S_inner := by
    intro β hβ
    have hβ_abs : |β| ≤ Lβ := abs_le.mpr hβ
    refine (sum_coprime_norm_gaussProdExpSumSlice_sq_le hdesc hsum hcCurv hX_pos hd hq β).trans ?_
    dsimp only [S_inner]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ 1 / (d : ℝ) ^ 4 by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p' hp' ↦ ?_
    set v := spinProdMat R₁ R₂ p *ᵥ v₀
    set v' := spinProdMat R₁ R₂ p' *ᵥ v₀
    have hmon := spinProdMat_mem_apollonianMonoid R₁ R₂ p
    have hmon' := spinProdMat_mem_apollonianMonoid R₁ R₂ p'
    have hdv := apollonianMonoid_preserves_descartesForm_s9 hmon hdesc
    have hdv' := apollonianMonoid_preserves_descartesForm_s9 hmon' hdesc
    have hsv := apollonianMonoid_preserves_pos_cone_s9 hmon hdesc hsum
    have hsv' := apollonianMonoid_preserves_pos_cone_s9 hmon' hdesc hsum
    have ha_lb := sectorRamp_pos_imp hcCurv hT_pos (Finset.mem_filter.mp hp).2
    have ha'_lb := sectorRamp_pos_imp hcCurv hT_pos (Finset.mem_filter.mp hp').2
    have hcu := hcurv_ub p (Finset.mem_filter.mp hp).1
    have hcu' := hcurv_ub p' (Finset.mem_filter.mp hp').1
    have hpair_ub : ∀ nm nm' : ℤ × ℤ,
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ ≤ (q : ℝ) ^ 4 := by
      intro nm nm'
      have hq₀_pos : 0 < q₀ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _))
        (Nat.pos_of_ne_zero fun h0 ↦ by have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
      have hnorm_ac : ∀ m : ℕ, ∀ z : ℤ, ‖addCharMod m z‖ = 1 := fun m z ↦ by
        unfold addCharMod; rw [Complex.norm_exp]; simp
      have hexp_le1 : ∀ A B C x n m : ℤ, ‖expSumQuad A B C q₀ x n m‖ ≤ 1 := fun A B C x n m ↦ by
        unfold expSumQuad
        rw [norm_mul, Complex.norm_div, norm_one, norm_pow, Complex.norm_natCast]
        have hsum : ‖∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀,
            addCharMod q₀ (x * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) + C * (ℓ : ℤ) ^ 2) +
              n * (k : ℤ) + m * (ℓ : ℤ))‖ ≤ (q₀ : ℝ) ^ 2 := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ k ∈ Finset.range q₀, ‖∑ ℓ ∈ Finset.range q₀, _‖
              ≤ ∑ _k ∈ Finset.range q₀, (q₀ : ℝ) := Finset.sum_le_sum fun k _ ↦
                (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ℓ _ ↦
                  (hnorm_ac _ _).le).trans_eq (by simp))
            _ = (q₀ : ℝ) ^ 2 := by simp [sq]
        have hq₀R : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
        calc 1 / (q₀ : ℝ) ^ 2 * ‖∑ k ∈ _, _‖ ≤ 1 / (q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 := by field_simp
      unfold pairExpSum
      refine (norm_sum_le _ _).trans ?_
      have hcard_r : ((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card ≤ q :=
        (Finset.card_filter_le _ _).trans (by simp)
      calc ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), _
          ≤ ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), (1 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ by
              rw [norm_mul, norm_mul, Complex.norm_conj, hnorm_ac, mul_one]
              exact (mul_le_mul (hexp_le1 _ _ _ _ _ _) (hexp_le1 _ _ _ _ _ _)
                (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) := by simp
        _ ≤ (q : ℝ) := by exact_mod_cast hcard_r
        _ ≤ (q : ℝ) ^ 4 := le_self_pow₀ (by exact_mod_cast hq) (by norm_num)
    -- Summability of the Gaussian RHS and LHS
    have hsb_1d : Summable (fun n : ℤ ↦ Real.exp (-(Real.pi * c₀ * (n : ℝ) ^ 2))) := by
      have h := summable_exp_neg_sq (mul_pos Real.pi_pos hc₀_pos)
      convert h using 1; ext n; congr 1; ring
    have hsb_2d : Summable (fun nm : ℤ × ℤ ↦
        Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2)))) := by
      have h := hsb_1d.mul_of_nonneg hsb_1d (fun _ ↦ (Real.exp_pos _).le)
        (fun _ ↦ (Real.exp_pos _).le)
      convert h using 1; ext nm; rw [← Real.exp_add]; congr 1; ring
    have hpt_nm : ∀ nm nm' : ℤ × ℤ,
        ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
          ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
        ‖gaussQuadIntegral (parabolicA v' : ℝ) (parabolicB v' : ℝ) (parabolicC v' : ℝ) X β
          ((nm'.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm'.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ ≤
        X ^ 4 * (Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
          Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
          ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
            (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
            nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) := by
      intro nm nm'
      have h1 := section9_norm_gaussQuadIntegral_le hdv hsv hcCurv hT_pos hX hN hCv hTX
        ha_lb hcu hd hq hq_half hβ_abs nm.1 nm.2
      have h2 := section9_norm_gaussQuadIntegral_le hdv' hsv' hcCurv hT_pos hX hN hCv hTX
        ha'_lb hcu' hd hq hq_half hβ_abs nm'.1 nm'.2
      have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      calc _ ≤ (X ^ 2 * Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
            (X ^ 2 * Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))))) *
            ‖pairExpSum q q₀ _ _ _ _ _ _ _ _ nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ :=
            mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
        _ = _ := by ring
    have hsb_rhs_in : ∀ nm : ℤ × ℤ, Summable (fun nm' : ℤ × ℤ ↦
        Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) := fun nm ↦
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun nm' ↦ mul_le_mul_of_nonneg_left (hpair_ub nm nm') (by positivity))
        ((hsb_2d.mul_left _).mul_right _)
    have hsb_lhs_in : ∀ nm : ℤ × ℤ, Summable (fun nm' : ℤ × ℤ ↦
        ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
          ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
        ‖gaussQuadIntegral (parabolicA v' : ℝ) (parabolicB v' : ℝ) (parabolicC v' : ℝ) X β
          ((nm'.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm'.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) := fun nm ↦
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun nm' ↦ hpt_nm nm nm')
        ((hsb_rhs_in nm).mul_left _)
    have hsb_rhs_out : Summable (fun nm : ℤ × ℤ ↦ ∑' nm' : ℤ × ℤ,
        Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) := by
      refine Summable.of_nonneg_of_le (fun nm ↦ tsum_nonneg fun _ ↦ by positivity) (fun nm ↦ ?_)
        ((hsb_2d.mul_right (∑' nm' : ℤ × ℤ,
          Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))))).mul_right
          ((q : ℝ) ^ 4))
      calc ∑' nm' : ℤ × ℤ, _
          ≤ ∑' nm' : ℤ × ℤ,
              (Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
              Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) * (q : ℝ) ^ 4) :=
            Summable.tsum_le_tsum (fun nm' ↦ mul_le_mul_of_nonneg_left (hpair_ub nm nm')
              (by positivity)) (hsb_rhs_in nm) ((hsb_2d.mul_left _).mul_right _)
        _ = _ := by rw [tsum_mul_right, tsum_mul_left]
    have hsb_lhs_out : Summable (fun nm : ℤ × ℤ ↦ ∑' nm' : ℤ × ℤ,
        ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
          ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
        ‖gaussQuadIntegral (parabolicA v' : ℝ) (parabolicB v' : ℝ) (parabolicC v' : ℝ) X β
          ((nm'.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm'.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity)
        (fun nm ↦ (Summable.tsum_le_tsum (fun nm' ↦ hpt_nm nm nm')
          (hsb_lhs_in nm) ((hsb_rhs_in nm).mul_left _)).trans_eq (tsum_mul_left))
        (hsb_rhs_out.mul_left _)
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun nm ↦ ?_) hsb_lhs_out (hsb_rhs_out.mul_left _)
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun nm' ↦ hpt_nm nm nm') (hsb_lhs_in nm)
      ((hsb_rhs_in nm).mul_left _)
  have hcont_sum := hcont_finset _ hcont_r
  have hint_le := intervalIntegral.integral_mono_on (by linarith : -Lβ ≤ Lβ)
    (hcont_sum.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const) hpt_β
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  refine hint_le.trans_eq ?_
  have hcoeff : (Lβ - -Lβ) * ((1 / (d : ℝ) ^ 4) * X ^ 4) =
      2 * (N / Real.exp (R₁ + R₂) ^ 2) * (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) := by
    have hX4 : X ^ 4 / N = N / Real.exp (R₁ + R₂) ^ 2 := by
      have h1 : Real.exp (R₁ + R₂) ^ 2 * X ^ 4 = N ^ 2 := by
        calc Real.exp (R₁ + R₂) ^ 2 * X ^ 4 = (Real.exp (R₁ + R₂) * X ^ 2) ^ 2 := by ring
          _ = N ^ 2 := by rw [hTX]
      rw [div_eq_div_iff hN.ne' (by positivity)]
      linarith
    dsimp only [Lβ]
    calc (1 / ((q : ℝ) * (N / X)) - -(1 / ((q : ℝ) * (N / X)))) * ((1 / (d : ℝ) ^ 4) * X ^ 4)
        = 2 * (X ^ 4 / N) * (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) := by field_simp; ring
      _ = 2 * (N / Real.exp (R₁ + R₂) ^ 2) * (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) := by rw [hX4]
  rw [← mul_assoc, hcoeff]

/-! ### 2. Per-Pair Diagonal and Off-Diagonal Bounds -/

/-- Off-diagonal (`a ≠ a'`) per-`(p, p')` bound summed over `q ∈ [X_nat, M_nat]`. -/
lemma section9_offdiag_pair_q_sum_le
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hprim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j)
    {cCurv R₁ R₂ X C_v ε : ℝ} (hcCurv : 0 < cCurv) (hX : 1 ≤ X) (hCv : 1 ≤ C_v) (hε : 0 < ε)
    {d X_nat M_nat : ℕ} (hd : 1 ≤ d) (hX_nat : 1 ≤ X_nat) (hX_half : X / 2 ≤ (X_nat : ℝ))
    (hM_le : (M_nat : ℝ) ≤ Real.exp (R₁ + R₂) * X)
    {p p' : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}}
    (hw : 0 < gaussProdWeight v₀ cCurv R₁ R₂ p) (hw' : 0 < gaussProdWeight v₀ cCurv R₁ R₂ p')
    (hcurv_p : ∀ j : Fin 4, |((spinProdMat R₁ R₂ p *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    (hcurv_p' : ∀ j : Fin 4, |((spinProdMat R₁ R₂ p' *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    (hne : (spinProdMat R₁ R₂ p *ᵥ v₀) 0 ≠ (spinProdMat R₁ R₂ p' *ᵥ v₀) 0) :
    let v := spinProdMat R₁ R₂ p *ᵥ v₀
    let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
    let C_J9 : ℝ := 1 + (8 * C_v / cCurv) ^ 2 * (1 + 16 * C_v)
    let C_τ : ℝ := Nat.divisorRpowBoundConst ε
    let T := Real.exp (R₁ + R₂)
    ∑ q ∈ Finset.Icc X_nat M_nat,
      (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
      (∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
        let c₀ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
        let qt := Nat.gcd (d ^ 2) q
        let q₀ := q / qt
        let u₀ := d ^ 2 / qt
        Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) ≤
      81 * C_J9 ^ 4 * 512 * C_τ * (d : ℝ) ^ 7 * (T * X) ^ ε * (C_v * T) ^ (9 / 4 : ℝ) *
        T ^ (11 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) := by
  intro v v' C_J9 C_τ T
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := Real.exp_pos _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ha_pos : 0 < v 0 := by
    have h1 := sectorRamp_pos_imp hcCurv hT_pos hw
    exact_mod_cast (lt_trans (show (0 : ℝ) < (1 / 2 : ℝ) * cCurv * T by positivity) h1)
  have ha'_pos : 0 < v' 0 := by
    have h1 := sectorRamp_pos_imp hcCurv hT_pos hw'
    exact_mod_cast (lt_trans (show (0 : ℝ) < (1 / 2 : ℝ) * cCurv * T by positivity) h1)
  set a := (v 0).natAbs
  set a' := (v' 0).natAbs
  have ha_cast : (a : ℤ) = v 0 := Int.natAbs_of_nonneg ha_pos.le
  have ha'_cast : (a' : ℤ) = v' 0 := Int.natAbs_of_nonneg ha'_pos.le
  have ha1 : 1 ≤ a := by omega
  have ha'1 : 1 ≤ a' := by omega
  have hne_nat : a ≠ a' := by
    intro h; apply hne
    change v 0 = v' 0
    rw [← ha_cast, ← ha'_cast, h]
  have ha_ub : (a : ℝ) ≤ C_v * T := by
    have h1 := hcurv_p 0
    have hcast : (a : ℝ) = |(v 0 : ℝ)| := by
      rw [← Int.cast_natCast, ha_cast, abs_of_pos (by exact_mod_cast ha_pos)]
    linarith
  have ha'_ub : (a' : ℝ) ≤ C_v * T := by
    have h1 := hcurv_p' 0
    have hcast : (a' : ℝ) = |(v' 0 : ℝ)| := by
      rw [← Int.cast_natCast, ha'_cast, abs_of_pos (by exact_mod_cast ha'_pos)]
    linarith
  have hmon := spinProdMat_mem_apollonianMonoid R₁ R₂ p
  have hmon' := spinProdMat_mem_apollonianMonoid R₁ R₂ p'
  have hdv := apollonianMonoid_preserves_descartesForm_s9 hmon hdesc
  have hdv' := apollonianMonoid_preserves_descartesForm_s9 hmon' hdesc
  have hdisc_v := parabolicQuad_disc hdv
  have hdisc_v' := parabolicQuad_disc hdv'
  have hv_prim := apollonianMonoid_preserves_prim hmon hprim
  have hv'_prim := apollonianMonoid_preserves_prim hmon' hprim
  have hper_q : ∀ q ∈ Finset.Icc X_nat M_nat,
      (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
      (∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
        let c₀ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
        let qt := Nat.gcd (d ^ 2) q
        let q₀ := q / qt
        let u₀ := d ^ 2 / qt
        Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) ≤
      81 * C_J9 ^ 4 * (((q : ℝ) / X) ^ 3 *
      (if hq₀ : 1 ≤ q / Nat.gcd (d ^ 2) q then
        let qt := Nat.gcd (d ^ 2) q
        let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
        let q_sf := sp.choose
        let q_sq := sp.choose_spec.choose
        let q_d := sp.choose_spec.choose_spec.choose
        16 * (2 : ℝ) ^ q_sf.primeFactors.card * (qt : ℝ) *
          Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
          ((Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
          (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) *
          (Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) *
            (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) / ((q_sq * q_d : ℕ) : ℝ))
       else 0)) := by
    intro q hq
    have hq1 : 1 ≤ q := le_trans hX_nat (Finset.mem_Icc.mp hq).1
    have hq_half : X / 2 ≤ (q : ℝ) := hX_half.trans (by exact_mod_cast (Finset.mem_Icc.mp hq).1)
    set qt := Nat.gcd (d ^ 2) q
    have hqt_pos : 1 ≤ qt := Nat.pos_of_ne_zero (by
      intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
    set q₀ := q / qt
    set u₀ := d ^ 2 / qt
    have hq₀_pos : 1 ≤ q₀ :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hqt_pos
    set sp := exists_q0_qtilde_split (qtilde := qt) hq₀_pos
    set q_sf := sp.choose
    set q_sq := sp.choose_spec.choose
    set q_d := sp.choose_spec.choose_spec.choose
    obtain ⟨hsf_pos, hsq_pos, hd_pos', hq₀_eq, hsf_odd, hsf_sqf, hcop_sf_rest, _, _, _⟩ :=
      sp.choose_spec.choose_spec.choose_spec
    set B : ℝ := 16 * (2 : ℝ) ^ q_sf.primeFactors.card * (qt : ℝ) *
      Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
      ((Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
      (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) *
      (Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) *
        (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) / ((q_sq * q_d : ℕ) : ℝ))
    have hpair_le : ∀ nm nm' : ℤ × ℤ,
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ ≤ B := by
      intro nm nm'
      have : NeZero q_sf := ⟨by omega⟩
      have : NeZero (q_sq * q_d) := ⟨by positivity⟩
      have : NeZero qt := ⟨by omega⟩
      have hq_eq : q = q₀ * qt := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
      have hq_rew : q = q_sf * (q_sq * q_d * qt) := by
        calc q = q₀ * qt := hq_eq
          _ = (q_sf * (q_sq * q_d)) * qt := by rw [hq₀_eq]
          _ = q_sf * (q_sq * q_d * qt) := by ring
      have hcrt := pairExpSum_q_q0_mul_coprime (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
        (parabolicA v') (parabolicB v') (parabolicC v') (v' 0) nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)
        (q₁ := q_sf) (q₂ := q_sq * q_d) (qtilde := qt) hcop_sf_rest
      rw [← hq_rew, ← hq₀_eq] at hcrt
      rw [hcrt, norm_mul]
      have hcop_u0 : Nat.Coprime u₀ q₀ := Nat.coprime_div_gcd_div_gcd hqt_pos
      have hcop_u1 : Nat.Coprime ((((q_sq * q_d : ℕ) : ℤ) ^ 2 * (qt : ℤ) * (u₀ : ℤ)).natAbs)
          (q_sf * 1) := by
        rw [mul_one, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
          Int.natAbs_natCast, Int.natAbs_natCast]
        have h1 : Nat.Coprime (q_sq * q_d) q_sf :=
          (Nat.coprime_mul_iff_right.mp hcop_sf_rest).1.symm
        have h2 : Nat.Coprime qt q_sf := (Nat.coprime_mul_iff_right.mp hcop_sf_rest).2.symm
        have h3 : Nat.Coprime u₀ q_sf :=
          hcop_u0.coprime_dvd_right (by rw [hq₀_eq]; exact dvd_mul_right _ _)
        exact ((h1.pow_left 2).mul_left h2).mul_left h3
      have hf1 := pairExpSum_general_offdiag_le hdisc_v hdisc_v' hsf_pos hsf_odd hsf_sqf
        (q_rest := 1) le_rfl (Nat.coprime_one_right q_sf) nm.1 nm.2 nm'.1 nm'.2
        (((q_sq * q_d : ℕ) : ℤ) ^ 2 * (qt : ℤ) * (u₀ : ℤ)) hcop_u1
        (parabolic_gcd_eq_one_of_prim hdv hv_prim (q_sf * 1))
        (parabolic_gcd_eq_one_of_prim hdv' hv'_prim (q_sf * 1))
      simp only [mul_one, Nat.cast_one, div_one, Int.natAbs_pow] at hf1
      have hdiff_cast : (v' 0 - v 0).natAbs = ((a' : ℤ) - (a : ℤ)).natAbs := by
        rw [ha_cast, ha'_cast]
      rw [hdiff_cast] at hf1
      have hcop_u2 : Nat.Coprime (((q_sf : ℤ) ^ 2 * (u₀ : ℤ)).natAbs) (q_sq * q_d) := by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
        have h1 : Nat.Coprime q_sf (q_sq * q_d) := (Nat.coprime_mul_iff_right.mp hcop_sf_rest).1
        have h2 : Nat.Coprime u₀ (q_sq * q_d) :=
          hcop_u0.coprime_dvd_right (by rw [hq₀_eq]; exact dvd_mul_left _ _)
        exact (h1.pow_left 2).mul_left h2
      have hf2 := pairExpSum_q_q0_trivial_le hdisc_v hdisc_v' (Nat.mul_pos hsq_pos hd_pos')
        hqt_pos nm.1 nm.2 nm'.1 nm'.2 ((q_sf : ℤ) ^ 2 * (u₀ : ℤ)) hcop_u2
        (parabolic_gcd_eq_one_of_prim hdv hv_prim (q_sq * q_d))
        (parabolic_gcd_eq_one_of_prim hdv' hv'_prim (q_sq * q_d))
      rw [Int.natAbs_pow, Int.natAbs_pow] at hf2
      exact (mul_le_mul hf1 hf2 (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp only [B, a, a', v, v', q_sf, q_sq, q_d]; ring)
    set c₀ : ℝ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
    have hc₀_pos : 0 < c₀ := by positivity
    have hsb_1d : Summable (fun n : ℤ ↦ Real.exp (-(Real.pi * c₀ * (n : ℝ) ^ 2))) := by
      have h := summable_exp_neg_sq (mul_pos Real.pi_pos hc₀_pos)
      convert h using 1; ext n; congr 1; ring
    have hsb_2d : Summable (fun nm : ℤ × ℤ ↦
        Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2)))) := by
      have h := hsb_1d.mul_of_nonneg hsb_1d (fun _ ↦ (Real.exp_pos _).le)
        (fun _ ↦ (Real.exp_pos _).le)
      convert h using 1; ext nm; rw [← Real.exp_add]; congr 1; ring
    have h2d_eq : ∑' nm : ℤ × ℤ,
        Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) =
        (∑' n : ℤ, Real.exp (-(Real.pi * c₀ * (n : ℝ) ^ 2))) ^ 2 := by
      have h := hsb_1d.mul_of_nonneg hsb_1d (fun _ ↦ (Real.exp_pos _).le)
        (fun _ ↦ (Real.exp_pos _).le)
      calc ∑' nm : ℤ × ℤ, _ = ∑' nm : ℤ × ℤ,
            Real.exp (-(Real.pi * c₀ * (nm.1 : ℝ) ^ 2)) *
              Real.exp (-(Real.pi * c₀ * (nm.2 : ℝ) ^ 2)) := by
            congr 1; ext nm; rw [← Real.exp_add]; congr 1; ring
        _ = ∑' n : ℤ, ∑' m : ℤ, _ := h.tsum_prod
        _ = _ := by simp_rw [tsum_mul_left, tsum_mul_right, sq]
    have h4d_le : ∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
          Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
          Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
          ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
            (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
            nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ ≤
        (1 + 1 / Real.sqrt c₀) ^ 4 * B := by
      have hsb_in : ∀ nm : ℤ × ℤ, Summable (fun nm' : ℤ × ℤ ↦
          Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
          Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
          ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
            (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
            nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) := fun nm ↦
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun nm' ↦ mul_le_mul_of_nonneg_left (hpair_le nm nm') (by positivity))
          ((hsb_2d.mul_left _).mul_right _)
      have hstep : ∀ nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
          Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
          Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
          ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
            (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
            nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ ≤
          Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
            (∑' nm' : ℤ × ℤ, Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2)))) *
            B := fun nm ↦ by
        calc ∑' nm' : ℤ × ℤ, _
            ≤ ∑' nm' : ℤ × ℤ,
                (Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
                Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) * B) :=
              Summable.tsum_le_tsum (fun nm' ↦ mul_le_mul_of_nonneg_left (hpair_le nm nm')
                (by positivity)) (hsb_in nm) ((hsb_2d.mul_left _).mul_right _)
          _ = _ := by rw [tsum_mul_right, tsum_mul_left]
      have hsb_out : Summable (fun nm : ℤ × ℤ ↦ ∑' nm' : ℤ × ℤ,
          Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
          Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
          ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
            (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
            nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) hstep
          ((hsb_2d.mul_right _).mul_right _)
      calc ∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ, _
          ≤ ∑' nm : ℤ × ℤ, (Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
              (∑' nm' : ℤ × ℤ, Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2)))) *
              B) := Summable.tsum_le_tsum hstep hsb_out ((hsb_2d.mul_right _).mul_right _)
        _ = (∑' n : ℤ, Real.exp (-(Real.pi * c₀ * (n : ℝ) ^ 2))) ^ 4 * B := by
            rw [tsum_mul_right, tsum_mul_right, h2d_eq]; ring
        _ ≤ (1 + 1 / Real.sqrt c₀) ^ 4 * B :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
                (tsum_exp_neg_pi_mul_sq_le_s9 hc₀_pos) 4) (by positivity)
    have hsqrt_c0 : 1 + 1 / Real.sqrt c₀ ≤ 3 * C_J9 * (d : ℝ) * ((q : ℝ) / X) := by
      have hsq : Real.sqrt c₀ = 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) := by
        dsimp only [c₀]
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
      rw [hsq, one_div_one_div]
      have hqX : (1 / 2 : ℝ) ≤ (q : ℝ) / X := by rw [le_div_iff₀ hX_pos]; linarith
      have hCJ1 : (1 : ℝ) ≤ C_J9 := by
        dsimp only [C_J9]
        linarith [show 0 ≤ (8 * C_v / cCurv) ^ 2 * (1 + 16 * C_v) by positivity]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hprod : (1 / 2 : ℝ) ≤ C_J9 * (d : ℝ) * ((q : ℝ) / X) := by
        have h1 : (1 : ℝ) ≤ C_J9 * (d : ℝ) := one_le_mul_of_one_le_of_one_le hCJ1 hd1
        have h2 : (1 : ℝ) ≤ (C_J9 * (d : ℝ)) * (2 * ((q : ℝ) / X)) :=
          one_le_mul_of_one_le_of_one_le h1 (by linarith only [hqX])
        linarith only [h2]
      linarith only [hprod]
    simp only [hq₀_pos, ↓reduceDIte]
    calc (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) * _
        ≤ (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) * ((1 + 1 / Real.sqrt c₀) ^ 4 * B) :=
          mul_le_mul_of_nonneg_left h4d_le (by positivity)
      _ ≤ (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) * ((3 * C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 4 * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hsqrt_c0 4) (by positivity)) (by positivity)
      _ = 81 * C_J9 ^ 4 * (((q : ℝ) / X) ^ 3 * B) := by
          have hq_ne : (q : ℝ) ≠ 0 := by positivity
          field_simp; ring
  refine (Finset.sum_le_sum hper_q).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (section9_offdiag_q_sum_le hd hX_nat hX_pos hT_pos hCv hε hM_le ha1 ha'1 hne_nat ha_ub ha'_ub)
    (by positivity)).trans_eq (by ring)

/-- Pointwise bound on `‖pairExpSum‖` for diagonal pairs (`v 0 = v' 0`) when the two quadratic
values differ (`Δ ≠ 0`), combining the CRT split with `pairExpSum_general_diag_le`. -/
private lemma section9_diag_neq_pt_le
    {v v' : Fin 4 → ℤ} (hdv : descartesForm v = 0) (hdv' : descartesForm v' = 0)
    (hv_prim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v j)
    (hv'_prim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v' j)
    (heq_a : v 0 = v' 0)
    {C_v T L_ub : ℝ} (hCv : 1 ≤ C_v) (hT_pos : 0 < T) (hL_ub_nn : 0 ≤ L_ub)
    (hAv : |(parabolicA v : ℝ)| ≤ 2 * C_v * T) (hBv : |(parabolicB v : ℝ)| ≤ 2 * C_v * T)
    (hCv_ub : |(parabolicC v : ℝ)| ≤ 2 * C_v * T)
    (hAv' : |(parabolicA v' : ℝ)| ≤ 2 * C_v * T) (hBv' : |(parabolicB v' : ℝ)| ≤ 2 * C_v * T)
    (hCv'_ub : |(parabolicC v' : ℝ)| ≤ 2 * C_v * T)
    {q q₀ qt u₀ q₁ q₂ Lq : ℕ}
    (hq_eq : q = q₀ * qt) (hq₀_rew : q₀ = q₁ * q₂)
    (hq₁_pos : 1 ≤ q₁) (hq₂_pos : 1 ≤ q₂) (hqt_pos : 1 ≤ qt)
    (hq1_odd : Odd q₁) (hq1_sqf : Squarefree q₁)
    (hcop_q1_a : Nat.Coprime (v 0).natAbs q₁)
    (hcop_q1_rest : Nat.Coprime q₁ (q₂ * qt))
    (hcop_u0 : Nat.Coprime u₀ q₀)
    (hLq_le : (Lq : ℝ) ≤ L_ub)
    {z : (ℤ × ℤ) × (ℤ × ℤ)}
    (h11 : |(z.1.1 : ℝ)| ≤ (Lq : ℝ)) (h12 : |(z.1.2 : ℝ)| ≤ (Lq : ℝ))
    (h21 : |(z.2.1 : ℝ)| ≤ (Lq : ℝ)) (h22 : |(z.2.2 : ℝ)| ≤ (Lq : ℝ))
    (hneq_z : parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
        parabolicC v * z.1.1 ^ 2 ≠
      parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
        parabolicC v' * z.2.1 ^ 2) :
    let a := (v 0).natAbs
    ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
      (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
      z.1.1 z.1.2 z.2.1 z.2.2 (u₀ : ℤ)‖ ≤
    (2 * (C_v * T) ^ (1 / 4 : ℝ) * L_ub ^ (1 / 2 : ℝ)) *
    (16 * (qt : ℝ) * (Nat.gcd (a ^ 2) q₂ : ℝ) *
      (q₁ : ℝ) ^ (-(5 / 4 : ℝ)) / (q₂ : ℝ)) := by
  intro a
  have hdisc_v := parabolicQuad_disc hdv
  have hdisc_v'_raw := parabolicQuad_disc hdv'
  have hdisc_v' : parabolicA v' * parabolicC v' - parabolicB v' ^ 2 = v 0 ^ 2 := by
    rw [heq_a]; exact hdisc_v'_raw
  have : NeZero q₁ := ⟨by omega⟩
  have : NeZero q₂ := ⟨by omega⟩
  have : NeZero qt := ⟨by omega⟩
  have hq_rew : q = q₁ * (q₂ * qt) := by rw [hq_eq, hq₀_rew]; ring
  have hcrt := pairExpSum_q_q0_mul_coprime (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
    (parabolicA v') (parabolicB v') (parabolicC v') (v' 0) z.1.1 z.1.2 z.2.1 z.2.2 (u₀ : ℤ)
    (q₁ := q₁) (q₂ := q₂) (qtilde := qt) hcop_q1_rest
  rw [← hq_rew, ← hq₀_rew] at hcrt
  rw [hcrt, norm_mul]
  have hcop_u1 : Nat.Coprime ((((q₂ : ℕ) : ℤ) ^ 2 * (qt : ℤ) * (u₀ : ℤ)).natAbs) (q₁ * 1) := by
    rw [mul_one, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
      Int.natAbs_natCast, Int.natAbs_natCast]
    have h1 : Nat.Coprime q₂ q₁ := (Nat.coprime_mul_iff_right.mp hcop_q1_rest).1.symm
    have h2 : Nat.Coprime qt q₁ := (Nat.coprime_mul_iff_right.mp hcop_q1_rest).2.symm
    have h3 : Nat.Coprime u₀ q₁ :=
      hcop_u0.coprime_dvd_right (by rw [hq₀_rew]; exact dvd_mul_right _ _)
    exact ((h1.pow_left 2).mul_left h2).mul_left h3
  have hf1 := pairExpSum_general_diag_le hdisc_v hdisc_v' hq₁_pos hq1_odd hq1_sqf hcop_q1_a
    (q_rest := 1) le_rfl (Nat.coprime_one_right q₁) z.1.1 z.1.2 z.2.1 z.2.2
    ((q₂ : ℤ) ^ 2 * (qt : ℤ) * (u₀ : ℤ)) hcop_u1
    (parabolic_gcd_eq_one_of_prim hdv hv_prim (q₁ * 1))
    (parabolic_gcd_eq_one_of_prim hdv' hv'_prim (q₁ * 1))
  simp only [mul_one, Nat.cast_one, div_one, Nat.gcd_one_right] at hf1
  have hcop_u2 : Nat.Coprime (((q₁ : ℤ) ^ 2 * (u₀ : ℤ)).natAbs) q₂ := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
    have h1 : Nat.Coprime q₁ q₂ := (Nat.coprime_mul_iff_right.mp hcop_q1_rest).1
    have h2 : Nat.Coprime u₀ q₂ :=
      hcop_u0.coprime_dvd_right (by rw [hq₀_rew]; exact dvd_mul_left _ _)
    exact (h1.pow_left 2).mul_left h2
  have hf2 := pairExpSum_q_q0_trivial_le hdisc_v hdisc_v'_raw hq₂_pos hqt_pos
    z.1.1 z.1.2 z.2.1 z.2.2 ((q₁ : ℤ) ^ 2 * (u₀ : ℤ)) hcop_u2
    (parabolic_gcd_eq_one_of_prim hdv hv_prim q₂)
    (parabolic_gcd_eq_one_of_prim hdv' hv'_prim q₂)
  have ha'_eq : (v' 0 ^ 2).natAbs = a ^ 2 := by rw [← heq_a, Int.natAbs_pow]
  have ha_eq : (v 0 ^ 2).natAbs = a ^ 2 := Int.natAbs_pow _ _
  rw [ha_eq, ha'_eq, Real.sqrt_mul_self (Nat.cast_nonneg _)] at hf2
  set Δ : ℤ := (parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
      parabolicC v * z.1.1 ^ 2) -
    (parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
      parabolicC v' * z.2.1 ^ 2)
  have hΔ_ne : Δ ≠ 0 := by intro h0; apply hneq_z; omega
  have hΔ_le : (Nat.gcd Δ.natAbs q₁ : ℝ) ^ (1 / 4 : ℝ) ≤
      2 * (C_v * T) ^ (1 / 4 : ℝ) * L_ub ^ (1 / 2 : ℝ) := by
    have hquad_ub : ∀ (A B C x y : ℝ), |A| ≤ 2 * C_v * T → |B| ≤ 2 * C_v * T →
        |C| ≤ 2 * C_v * T → |x| ≤ (Lq : ℝ) → |y| ≤ (Lq : ℝ) →
        |A * y ^ 2 - 2 * B * y * x + C * x ^ 2| ≤ 8 * C_v * T * (Lq : ℝ) ^ 2 := by
      intro A B C x y hA hB hC hx hy
      have h1 : |A * y ^ 2| ≤ 2 * C_v * T * (Lq : ℝ) ^ 2 := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul hA (pow_le_pow_left₀ (abs_nonneg _) hy 2) (by positivity) (by positivity)
      have h2 : |2 * B * y * x| ≤ 4 * C_v * T * (Lq : ℝ) ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2)) hy
          (abs_nonneg _) (by positivity)) hx (abs_nonneg _) (by positivity)
        linarith
      have h3 : |C * x ^ 2| ≤ 2 * C_v * T * (Lq : ℝ) ^ 2 := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul hC (pow_le_pow_left₀ (abs_nonneg _) hx 2) (by positivity) (by positivity)
      have htri := (abs_add_le (A * y ^ 2 - 2 * B * y * x) (C * x ^ 2)).trans
        (add_le_add (abs_sub (A * y ^ 2) (2 * B * y * x)) le_rfl)
      linarith
    have hΔ_abs : (Δ.natAbs : ℝ) ≤ 16 * C_v * T * (Lq : ℝ) ^ 2 := by
      have hcast : (Δ.natAbs : ℝ) = |(Δ : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hcast]
      have hq1 := hquad_ub (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ)
        (z.1.1 : ℝ) (z.1.2 : ℝ) hAv hBv hCv_ub h11 h12
      have hq2 := hquad_ub (parabolicA v' : ℝ) (parabolicB v' : ℝ) (parabolicC v' : ℝ)
        (z.2.1 : ℝ) (z.2.2 : ℝ) hAv' hBv' hCv'_ub h21 h22
      have hΔR : (Δ : ℝ) =
          ((parabolicA v : ℝ) * (z.1.2 : ℝ) ^ 2 -
            2 * (parabolicB v : ℝ) * (z.1.2 : ℝ) * (z.1.1 : ℝ) +
            (parabolicC v : ℝ) * (z.1.1 : ℝ) ^ 2) -
          ((parabolicA v' : ℝ) * (z.2.2 : ℝ) ^ 2 -
            2 * (parabolicB v' : ℝ) * (z.2.2 : ℝ) * (z.2.1 : ℝ) +
            (parabolicC v' : ℝ) * (z.2.1 : ℝ) ^ 2) := by
        dsimp only [Δ]; push_cast; ring
      rw [hΔR]
      exact (abs_sub _ _).trans (by linarith)
    have hgcd_le : (Nat.gcd Δ.natAbs q₁ : ℝ) ≤ 16 * (C_v * T) * L_ub ^ 2 := by
      have hnat : Nat.gcd Δ.natAbs q₁ ≤ Δ.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ_ne) (Nat.gcd_dvd_left _ _)
      have h1 : (Nat.gcd Δ.natAbs q₁ : ℝ) ≤ (Δ.natAbs : ℝ) := by exact_mod_cast hnat
      have hL2 : (Lq : ℝ) ^ 2 ≤ L_ub ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLq_le 2
      calc (Nat.gcd Δ.natAbs q₁ : ℝ) ≤ 16 * C_v * T * (Lq : ℝ) ^ 2 := h1.trans hΔ_abs
        _ = 16 * (C_v * T) * (Lq : ℝ) ^ 2 := by ring
        _ ≤ 16 * (C_v * T) * L_ub ^ 2 := mul_le_mul_of_nonneg_left hL2 (by positivity)
    calc (Nat.gcd Δ.natAbs q₁ : ℝ) ^ (1 / 4 : ℝ)
        ≤ (16 * (C_v * T) * L_ub ^ 2) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hgcd_le (by norm_num)
      _ = (16 : ℝ) ^ (1 / 4 : ℝ) * (C_v * T) ^ (1 / 4 : ℝ) * (L_ub ^ 2) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) (by positivity)]
      _ = 2 * (C_v * T) ^ (1 / 4 : ℝ) * L_ub ^ (1 / 2 : ℝ) := by
          have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
          have hsq : (L_ub ^ 2) ^ (1 / 4 : ℝ) = L_ub ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast L_ub 2, ← Real.rpow_mul hL_ub_nn]; norm_num
          rw [h16, hsq]
  have hf1' : ‖pairExpSum q₁ q₁ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
      (parabolicA v') (parabolicB v') (parabolicC v') (v' 0) z.1.1 z.1.2 z.2.1 z.2.2
      ((q₂ : ℤ) ^ 2 * (qt : ℤ) * (u₀ : ℤ))‖ ≤
      4 * (Nat.gcd Δ.natAbs q₁ : ℝ) ^ (1 / 4 : ℝ) * (q₁ : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [← heq_a]; exact hf1
  calc ‖pairExpSum q₁ q₁ _ _ _ _ _ _ _ _ _ _ _ _ _‖ *
        ‖pairExpSum (q₂ * qt) q₂ _ _ _ _ _ _ _ _ _ _ _ _ _‖
      ≤ (4 * (Nat.gcd Δ.natAbs q₁ : ℝ) ^ (1 / 4 : ℝ) * (q₁ : ℝ) ^ (-(5 / 4 : ℝ))) *
        (4 * (qt : ℝ) * (Nat.gcd (a ^ 2) q₂ : ℝ) / (q₂ : ℝ)) :=
        mul_le_mul hf1' hf2 (norm_nonneg _) (by positivity)
    _ ≤ (4 * (2 * (C_v * T) ^ (1 / 4 : ℝ) * L_ub ^ (1 / 2 : ℝ)) * (q₁ : ℝ) ^ (-(5 / 4 : ℝ))) *
        (4 * (qt : ℝ) * (Nat.gcd (a ^ 2) q₂ : ℝ) / (q₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_le (by norm_num))
            (by positivity)) (by positivity)
    _ = _ := by ring

/-- Factoring a 4D Gaussian sum over a symmetric box `(Icc (-L) L ×ˢ Icc (-L) L)^2` into the
4th power of the 1D sum. -/
private lemma section9_gauss_box4_sum_eq (c₀ : ℝ) (L : ℕ) :
    let box1 := Finset.Icc (-(L : ℤ)) (L : ℤ)
    let box2 := box1 ×ˢ box1
    ∑ z ∈ box2 ×ˢ box2,
        Real.exp (-(Real.pi * c₀ * ((z.1.1 : ℝ) ^ 2 + (z.1.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2))) =
      (∑ n ∈ box1, Real.exp (-(Real.pi * c₀ * (n : ℝ) ^ 2))) ^ 4 := by
  intro box1 box2
  have h2d : ∑ nm ∈ box2, Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) =
      (∑ n ∈ box1, Real.exp (-(Real.pi * c₀ * (n : ℝ) ^ 2))) ^ 2 := by
    dsimp only [box2]
    rw [Finset.sum_product]
    have hfac : ∀ a b : ℤ,
        Real.exp (-(Real.pi * c₀ * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2))) =
          Real.exp (-(Real.pi * c₀ * (a : ℝ) ^ 2)) *
            Real.exp (-(Real.pi * c₀ * (b : ℝ) ^ 2)) := fun a b ↦ by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [Finset.sum_product (s := box2) (t := box2)]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h2d]
  ring

/-- Exponentially small Gaussian-tail bound for the Section 9 diagonal truncation at `Lq`. -/
private lemma section9_diag_tail_le
    {X N C_v T C_J9 : ℝ} (hX : 1 ≤ X) (hN : 1 ≤ N) (hCv : 1 ≤ C_v) (hT_pos : 0 < T)
    (hCJ1 : 1 ≤ C_J9) {d q : ℕ} (hd : 1 ≤ d) (hq_half : X / 2 ≤ (q : ℝ))
    (hq_le_TX : (q : ℝ) ≤ T * X) :
    let logT : ℝ := 1 + Real.sqrt (Real.log (2 + N))
    let Lq : ℕ := Nat.ceil (4 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT)
    let c₀ : ℝ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
    (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
      (4 * (d : ℝ) ^ 2 * (C_v * T) ^ 2 * (1 + 1 / Real.sqrt (c₀ / 2)) ^ 4 *
        Real.exp (-(Real.pi / 2 * c₀ * (Lq : ℝ) ^ 2))) ≤
      (2500 * C_J9 ^ 4 * C_v ^ 2) * (d : ℝ) ^ 2 * T ^ 6 * (2 + N) ^ (-(24 : ℝ)) := by
  intro logT Lq c₀
  have hX_pos : 0 < X := by linarith
  have hqX_ge : (1 / 2 : ℝ) ≤ (q : ℝ) / X := by rw [le_div_iff₀ hX_pos]; linarith
  have hqX_le : (q : ℝ) / X ≤ T := by rw [div_le_iff₀ hX_pos]; exact hq_le_TX
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hc₀_pos : 0 < c₀ := by positivity
  have hsqrt2 : 1 + 1 / Real.sqrt (c₀ / 2) ≤ 4 * C_J9 * (d : ℝ) * ((q : ℝ) / X) := by
    have hsq : Real.sqrt (c₀ / 2) = 1 / (Real.sqrt 2 * (C_J9 * (d : ℝ) * ((q : ℝ) / X))) := by
      dsimp only [c₀]
      rw [div_div, Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_comm]
    rw [hsq, one_div_one_div]
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hprod : (1 / 2 : ℝ) ≤ C_J9 * (d : ℝ) * ((q : ℝ) / X) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hcd : (1 : ℝ) ≤ C_J9 * (d : ℝ) := one_le_mul_of_one_le_of_one_le hCJ1 hd1
      have h2q : (1 : ℝ) ≤ 2 * ((q : ℝ) / X) := by linarith
      have h3 : (1 : ℝ) ≤ (C_J9 * (d : ℝ)) * (2 * ((q : ℝ) / X)) :=
        one_le_mul_of_one_le_of_one_le hcd h2q
      linarith
    nlinarith
  have hLq_ge : 4 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT ≤ (Lq : ℝ) := Nat.le_ceil _
  have hexp_tail : Real.exp (-(Real.pi / 2 * c₀ * (Lq : ℝ) ^ 2)) ≤ (2 + N) ^ (-(24 : ℝ)) := by
    have hlog_pos : 0 ≤ Real.log (2 + N) := Real.log_nonneg (by linarith)
    have hlog2 : Real.log (2 + N) ≤ logT ^ 2 := by
      have h1 : Real.sqrt (Real.log (2 + N)) ≤ logT := by dsimp only [logT]; linarith
      calc Real.log (2 + N) = Real.sqrt (Real.log (2 + N)) ^ 2 :=
            (Real.sq_sqrt hlog_pos).symm
        _ ≤ logT ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hcL : 16 * Real.log (2 + N) ≤ c₀ * (Lq : ℝ) ^ 2 := by
      have hsq : (4 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT) ^ 2 ≤ (Lq : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hLq_ge 2
      calc 16 * Real.log (2 + N) ≤ 16 * logT ^ 2 := by linarith
        _ = c₀ * (4 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT) ^ 2 := by
            dsimp only [c₀]; field_simp; ring
        _ ≤ c₀ * (Lq : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hc₀_pos.le
    have hpi : 24 * Real.log (2 + N) ≤ Real.pi / 2 * c₀ * (Lq : ℝ) ^ 2 := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have : (3 / 2 : ℝ) * (16 * Real.log (2 + N)) ≤ (Real.pi / 2) * (c₀ * (Lq : ℝ) ^ 2) :=
        mul_le_mul (by linarith) hcL (by positivity) (by positivity)
      linarith
    rw [Real.rpow_def_of_pos (by linarith : 0 < 2 + N)]
    apply Real.exp_le_exp.mpr; linarith
  have hXq2 : X / (q : ℝ) ≤ 2 := by rw [div_le_iff₀ hq_pos]; linarith
  have hqXT : ((q : ℝ) / X) ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (by positivity) hqX_le 4
  calc (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
        (4 * (d : ℝ) ^ 2 * (C_v * T) ^ 2 * (1 + 1 / Real.sqrt (c₀ / 2)) ^ 4 *
          Real.exp (-(Real.pi / 2 * c₀ * (Lq : ℝ) ^ 2)))
      ≤ (1 / (d : ℝ) ^ 4) * 2 *
          (4 * (d : ℝ) ^ 2 * (C_v * T) ^ 2 * (4 * C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 4 *
            (2 + N) ^ (-(24 : ℝ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hXq2 (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hsqrt2 4) (by positivity))
            hexp_tail (Real.exp_pos _).le (by positivity))
          (by positivity) (by positivity)
    _ = 2048 * C_J9 ^ 4 * C_v ^ 2 * (d : ℝ) ^ 2 * T ^ 2 * ((q : ℝ) / X) ^ 4 *
          (2 + N) ^ (-(24 : ℝ)) := by field_simp; ring
    _ ≤ 2048 * C_J9 ^ 4 * C_v ^ 2 * (d : ℝ) ^ 2 * T ^ 2 * T ^ 4 * (2 + N) ^ (-(24 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqXT (by positivity)) (by positivity)
    _ ≤ (2500 * C_J9 ^ 4 * C_v ^ 2) * (d : ℝ) ^ 2 * T ^ 6 * (2 + N) ^ (-(24 : ℝ)) := by
        have : 0 ≤ C_J9 ^ 4 * C_v ^ 2 * (d : ℝ) ^ 2 * T ^ 6 * (2 + N) ^ (-(24 : ℝ)) := by
          positivity
        linarith

/-- Per-`q` diagonal (`a = a'`) bound splitting the 4D Gaussian sum into the `Δ = 0` collision box,
the `Δ ≠ 0` Weil-bound sum, and the exponentially small tail. -/
private lemma section9_diag_pair_per_q_le
    {v v' : Fin 4 → ℤ} (hdv : descartesForm v = 0) (hdv' : descartesForm v' = 0)
    (hv_prim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v j)
    (hv'_prim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v' j)
    (heq_a : v 0 = v' 0) (ha_pos : 0 < v 0)
    {X N C_v T C_J9 : ℝ} (hX : 1 ≤ X) (hN : 1 ≤ N) (hCv : 1 ≤ C_v) (hT_pos : 0 < T)
    (hCJ1 : 1 ≤ C_J9)
    (hAv : |(parabolicA v : ℝ)| ≤ 2 * C_v * T) (hBv : |(parabolicB v : ℝ)| ≤ 2 * C_v * T)
    (hCv_ub : |(parabolicC v : ℝ)| ≤ 2 * C_v * T)
    (hAv' : |(parabolicA v' : ℝ)| ≤ 2 * C_v * T) (hBv' : |(parabolicB v' : ℝ)| ≤ 2 * C_v * T)
    (hCv'_ub : |(parabolicC v' : ℝ)| ≤ 2 * C_v * T)
    (ha_ub : ((v 0).natAbs : ℝ) ≤ C_v * T)
    {d q : ℕ} (hd : 1 ≤ d) (hq1 : 1 ≤ q) (hq_half : X / 2 ≤ (q : ℝ))
    (hq_le_TX : (q : ℝ) ≤ T * X) :
    let a := (v 0).natAbs
    let logT : ℝ := 1 + Real.sqrt (Real.log (2 + N))
    let Lq : ℕ := Nat.ceil (4 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT)
    (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
      (∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
        let c₀ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
        let qt := Nat.gcd (d ^ 2) q
        let q₀ := q / qt
        let u₀ := d ^ 2 / qt
        Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) ≤
      (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
        (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
          ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) *
        ((((Finset.Icc (-(Lq : ℤ)) (Lq : ℤ) ×ˢ Finset.Icc (-(Lq : ℤ)) (Lq : ℤ)) ×ˢ
          (Finset.Icc (-(Lq : ℤ)) (Lq : ℤ) ×ˢ Finset.Icc (-(Lq : ℤ)) (Lq : ℤ))).filter
          (fun z ↦
            parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
              parabolicC v * z.1.1 ^ 2 =
            parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
              parabolicC v' * z.2.1 ^ 2)).card : ℝ) +
      (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * (d : ℝ) * logT ^ (1 / 2 : ℝ) *
        (C_v * T) ^ (1 / 4 : ℝ)) *
        (((q : ℝ) / X) ^ (7 / 2 : ℝ) *
        (if hq₀ : 1 ≤ q / Nat.gcd (d ^ 2) q then
          let qt := Nat.gcd (d ^ 2) q
          let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
          let q_sf := sp.choose
          let q_sq := sp.choose_spec.choose
          let q_d := sp.choose_spec.choose_spec.choose
          let g := Nat.gcd q_sf a
          let q₁ := q_sf / g
          16 * (qt : ℝ) * (Nat.gcd (a ^ 2) (g * q_sq * q_d) : ℝ) *
            (q₁ : ℝ) ^ (-(5 / 4 : ℝ)) / ((g * q_sq * q_d : ℕ) : ℝ)
         else 0)) +
      (2500 * C_J9 ^ 4 * C_v ^ 2) * (d : ℝ) ^ 2 * T ^ 6 * (2 + N) ^ (-(24 : ℝ)) := by
  classical
  intro a logT Lq
  have hX_pos : 0 < X := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hlog_ge1 : 1 ≤ logT := by dsimp only [logT]; linarith [Real.sqrt_nonneg (Real.log (2 + N))]
  have ha_cast : (a : ℤ) = v 0 := Int.natAbs_of_nonneg ha_pos.le
  have ha1 : 1 ≤ a := by omega
  have hdisc_v := parabolicQuad_disc hdv
  have hdisc_v'_raw := parabolicQuad_disc hdv'
  have hdisc_v' : parabolicA v' * parabolicC v' - parabolicB v' ^ 2 = v 0 ^ 2 := by
    rw [heq_a]; exact hdisc_v'_raw
  have hqX_ge : (1 / 2 : ℝ) ≤ (q : ℝ) / X := by rw [le_div_iff₀ hX_pos]; linarith
  have hqX_le : (q : ℝ) / X ≤ T := by rw [div_le_iff₀ hX_pos]; exact hq_le_TX
  set qt := Nat.gcd (d ^ 2) q
  have hqt_pos : 1 ≤ qt := Nat.pos_of_ne_zero (by
    intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
  set q₀ := q / qt
  set u₀ := d ^ 2 / qt
  have hq₀_pos : 1 ≤ q₀ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hqt_pos
  have hq_eq : q = q₀ * qt := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have hcop_u0 : Nat.Coprime u₀ q₀ := Nat.coprime_div_gcd_div_gcd hqt_pos
  set c₀ : ℝ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  have htriv_bound : ∀ nm nm' : ℤ × ℤ,
      ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
        (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
        nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ ≤
      4 * (qt : ℝ) * (Nat.gcd (a ^ 2) q₀ : ℝ) / (q₀ : ℝ) := by
    intro nm nm'
    have h1 := pairExpSum_q_q0_trivial_le hdisc_v hdisc_v'_raw hq₀_pos hqt_pos nm.1 nm.2 nm'.1 nm'.2
      (u₀ : ℤ) (by simpa using hcop_u0)
      (parabolic_gcd_eq_one_of_prim hdv hv_prim q₀)
      (parabolic_gcd_eq_one_of_prim hdv' hv'_prim q₀)
    have ha'_eq : (v' 0 ^ 2).natAbs = a ^ 2 := by rw [← heq_a, Int.natAbs_pow]
    have ha_eq : (v 0 ^ 2).natAbs = a ^ 2 := Int.natAbs_pow _ _
    rw [← hq_eq, ha_eq, ha'_eq, Real.sqrt_mul_self (Nat.cast_nonneg _)] at h1
    exact h1
  have hB_tail : ∀ nm nm' : ℤ × ℤ,
      ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
        (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
        nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ ≤ 4 * (d : ℝ) ^ 2 * (C_v * T) ^ 2 := by
    intro nm nm'
    refine (htriv_bound nm nm').trans ?_
    have hqt_le : (qt : ℝ) ≤ (d : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left _ _)
    have hgcd_le : (Nat.gcd (a ^ 2) q₀ : ℝ) ≤ (C_v * T) ^ 2 :=
      (by exact_mod_cast Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left _ _) :
        (Nat.gcd (a ^ 2) q₀ : ℝ) ≤ (a : ℝ) ^ 2).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ha_ub 2)
    have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pos
    calc 4 * (qt : ℝ) * (Nat.gcd (a ^ 2) q₀ : ℝ) / (q₀ : ℝ)
        ≤ 4 * (qt : ℝ) * (Nat.gcd (a ^ 2) q₀ : ℝ) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hq₀_ge1
      _ = 4 * (qt : ℝ) * (Nat.gcd (a ^ 2) q₀ : ℝ) := div_one _
      _ ≤ 4 * (d : ℝ) ^ 2 * (C_v * T) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqt_le (by norm_num)) hgcd_le
            (by positivity) (by positivity)
  -- Apply 4D Gaussian tail truncation at Lq
  have htrunc := tsum_gauss_4d_tail_le (L := Lq) hc₀_pos
    (show 0 ≤ 4 * (d : ℝ) ^ 2 * (C_v * T) ^ 2 by positivity)
    (fun nm nm' ↦ ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
      (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
      nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖)
    (fun _ _ ↦ norm_nonneg _) hB_tail
  set box2 := Finset.Icc (-(Lq : ℤ)) (Lq : ℤ) ×ˢ Finset.Icc (-(Lq : ℤ)) (Lq : ℤ)
  -- Bound tail term
  have htail_le := section9_diag_tail_le hX hN hCv hT_pos hCJ1 hd hq_half hq_le_TX
  -- Split the finite box sum into Δ = 0 vs Δ ≠ 0
  let isEq : (ℤ × ℤ) × (ℤ × ℤ) → Prop := fun z ↦
    parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 + parabolicC v * z.1.1 ^ 2 =
    parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 + parabolicC v' * z.2.1 ^ 2
  have hbox_split : ∑ nm ∈ box2, ∑ nm' ∈ box2,
        Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ =
      (∑ z ∈ (box2 ×ˢ box2).filter isEq,
        Real.exp (-(Real.pi * c₀ * ((z.1.1 : ℝ) ^ 2 + (z.1.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2))) *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          z.1.1 z.1.2 z.2.1 z.2.2 (u₀ : ℤ)‖) +
      (∑ z ∈ (box2 ×ˢ box2).filter (fun z ↦ ¬ isEq z),
        Real.exp (-(Real.pi * c₀ * ((z.1.1 : ℝ) ^ 2 + (z.1.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2))) *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          z.1.1 z.1.2 z.2.1 z.2.2 (u₀ : ℤ)‖) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_product (s := box2) (t := box2)]
  -- Bound Δ = 0 part by trivial pairExpSum * card
  have hEq_le : ∑ z ∈ (box2 ×ˢ box2).filter isEq,
        Real.exp (-(Real.pi * c₀ * ((z.1.1 : ℝ) ^ 2 + (z.1.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2))) *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          z.1.1 z.1.2 z.2.1 z.2.2 (u₀ : ℤ)‖ ≤
      (4 * (qt : ℝ) * (Nat.gcd (a ^ 2) q₀ : ℝ) / (q₀ : ℝ)) *
        (((box2 ×ˢ box2).filter isEq).card : ℝ) := by
    calc ∑ z ∈ (box2 ×ˢ box2).filter isEq, _
        ≤ ∑ _z ∈ (box2 ×ˢ box2).filter isEq,
            (4 * (qt : ℝ) * (Nat.gcd (a ^ 2) q₀ : ℝ) / (q₀ : ℝ)) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have he1 : Real.exp (-(Real.pi * c₀ * ((z.1.1 : ℝ) ^ 2 + (z.1.2 : ℝ) ^ 2))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
              (mul_nonneg Real.pi_pos.le hc₀_pos.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
          have he2 : Real.exp (-(Real.pi * c₀ * ((z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
              (mul_nonneg Real.pi_pos.le hc₀_pos.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
          calc _ ≤ (1 * 1) * (4 * (qt : ℝ) * (Nat.gcd (a ^ 2) q₀ : ℝ) / (q₀ : ℝ)) :=
                mul_le_mul (mul_le_mul he1 he2 (Real.exp_pos _).le zero_le_one)
                  (htriv_bound z.1 z.2) (norm_nonneg _) (by norm_num)
            _ = _ := by ring
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Bound Δ ≠ 0 part by pairExpSum_general_diag_le
  set sp := exists_q0_qtilde_split (qtilde := qt) hq₀_pos
  set q_sf := sp.choose
  set q_sq := sp.choose_spec.choose
  set q_d := sp.choose_spec.choose_spec.choose
  obtain ⟨hsf_pos, hsq_pos, hd_pos', hq₀_eq, hsf_odd, hsf_sqf, hcop_sf_rest, _, _, _⟩ :=
    sp.choose_spec.choose_spec.choose_spec
  set g := Nat.gcd q_sf a
  set q₁ := q_sf / g
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
    intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
  have hq₁_pos : 1 ≤ q₁ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hg_pos
  have hqsf_eq : q_sf = q₁ * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have hcop_q1_g : Nat.Coprime q₁ g := by
    refine Nat.coprime_of_dvd' fun p hp hp1 hpg ↦ ?_
    have hp2 : p * p ∣ q_sf := by rw [hqsf_eq]; exact mul_dvd_mul hp1 hpg
    exact (hp.not_isUnit (hsf_sqf p hp2)).elim
  have hcop_q1_a : Nat.Coprime a q₁ := by
    refine Nat.coprime_of_dvd' fun p hp hpa hp1 ↦ ?_
    have hp_sf : p ∣ q_sf := dvd_trans hp1 (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    have hp_g : p ∣ g := Nat.dvd_gcd hp_sf hpa
    have hp2 : p * p ∣ q_sf := by rw [hqsf_eq]; exact mul_dvd_mul hp1 hp_g
    exact (hp.not_isUnit (hsf_sqf p hp2)).elim
  have hq1_odd : Odd q₁ := by
    rcases hsf_odd with ⟨k, hk⟩
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    have h2 : 2 ∣ q_sf := dvd_trans (even_iff_two_dvd.mp hev)
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    omega
  have hq1_sqf : Squarefree q₁ :=
    hsf_sqf.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have hcop_q1_rest : Nat.Coprime q₁ (g * q_sq * q_d * qt) := by
    have h1 : Nat.Coprime q₁ (q_sq * q_d * qt) :=
      hcop_sf_rest.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    have h2 : g * q_sq * q_d * qt = g * (q_sq * q_d * qt) := by ring
    rw [h2]; exact hcop_q1_g.mul_right h1
  have hLq_le : (Lq : ℝ) ≤ 6 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hval_ge1 : (1 : ℝ) ≤ 2 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT := by
      have h1 : (1 : ℝ) ≤ C_J9 * (d : ℝ) := one_le_mul_of_one_le_of_one_le hCJ1 hd1
      have h2 : (1 : ℝ) ≤ 2 * ((q : ℝ) / X) := by linarith
      have h3 : (1 : ℝ) ≤ (2 * ((q : ℝ) / X)) * (C_J9 * (d : ℝ)) :=
        one_le_mul_of_one_le_of_one_le h2 h1
      have h4 : (1 : ℝ) ≤ (2 * ((q : ℝ) / X) * (C_J9 * (d : ℝ))) * logT :=
        one_le_mul_of_one_le_of_one_le h3 hlog_ge1
      linarith
    have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ 4 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT by
      positivity)
    linarith
  have hNeq_pt : ∀ z ∈ (box2 ×ˢ box2).filter (fun z ↦ ¬ isEq z),
      ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
        (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
        z.1.1 z.1.2 z.2.1 z.2.2 (u₀ : ℤ)‖ ≤
      (2 * (C_v * T) ^ (1 / 4 : ℝ) * (6 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT) ^ (1 / 2 : ℝ)) *
      (16 * (qt : ℝ) * (Nat.gcd (a ^ 2) (g * q_sq * q_d) : ℝ) *
        (q₁ : ℝ) ^ (-(5 / 4 : ℝ)) / ((g * q_sq * q_d : ℕ) : ℝ)) := by
    intro z hz
    have hbox := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    have hbox1 := Finset.mem_product.mp hbox.1
    have hbox2 := Finset.mem_product.mp hbox.2
    have habs_L : ∀ u : ℤ, u ∈ Finset.Icc (-(Lq : ℤ)) (Lq : ℤ) → |(u : ℝ)| ≤ (Lq : ℝ) :=
      fun u hu ↦ abs_le.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp hu).1,
        by exact_mod_cast (Finset.mem_Icc.mp hu).2⟩
    have hq₀_rew : q₀ = q₁ * (g * q_sq * q_d) := by
      calc q₀ = q_sf * (q_sq * q_d) := hq₀_eq
        _ = (q₁ * g) * (q_sq * q_d) := by rw [hqsf_eq]
        _ = q₁ * (g * q_sq * q_d) := by ring
    exact section9_diag_neq_pt_le hdv hdv' hv_prim hv'_prim heq_a hCv hT_pos (by positivity)
      hAv hBv hCv_ub hAv' hBv' hCv'_ub hq_eq hq₀_rew hq₁_pos
      (Nat.mul_pos (Nat.mul_pos hg_pos hsq_pos) hd_pos') hqt_pos
      hq1_odd hq1_sqf hcop_q1_a hcop_q1_rest hcop_u0 hLq_le
      (habs_L z.1.1 hbox1.1) (habs_L z.1.2 hbox1.2) (habs_L z.2.1 hbox2.1) (habs_L z.2.2 hbox2.2)
      (Finset.mem_filter.mp hz).2
  -- Bound Gaussian sum over (box2 ×ˢ box2).filter (¬ isEq) by (3 * C_J9 * d * q / X)^4
  have hNeq_sum : (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
      (∑ z ∈ (box2 ×ˢ box2).filter (fun z ↦ ¬ isEq z),
        Real.exp (-(Real.pi * c₀ * ((z.1.1 : ℝ) ^ 2 + (z.1.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2))) *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          z.1.1 z.1.2 z.2.1 z.2.2 (u₀ : ℤ)‖) ≤
      (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * (d : ℝ) * logT ^ (1 / 2 : ℝ) *
        (C_v * T) ^ (1 / 4 : ℝ)) *
      (((q : ℝ) / X) ^ (7 / 2 : ℝ) *
        (16 * (qt : ℝ) * (Nat.gcd (a ^ 2) (g * q_sq * q_d) : ℝ) *
          (q₁ : ℝ) ^ (-(5 / 4 : ℝ)) / ((g * q_sq * q_d : ℕ) : ℝ))) := by
    have hsb_1d : Summable (fun n : ℤ ↦ Real.exp (-(Real.pi * c₀ * (n : ℝ) ^ 2))) := by
      have h := summable_exp_neg_sq (mul_pos Real.pi_pos hc₀_pos)
      convert h using 1; ext n; congr 1; ring
    have hgauss_fin : ∑ z ∈ (box2 ×ˢ box2).filter (fun z ↦ ¬ isEq z),
          Real.exp (-(Real.pi * c₀ * ((z.1.1 : ℝ) ^ 2 + (z.1.2 : ℝ) ^ 2))) *
          Real.exp (-(Real.pi * c₀ * ((z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2))) ≤
        (3 * C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 4 := by
      have hsub : ∑ z ∈ (box2 ×ˢ box2).filter (fun z ↦ ¬ isEq z),
            Real.exp (-(Real.pi * c₀ * ((z.1.1 : ℝ) ^ 2 + (z.1.2 : ℝ) ^ 2))) *
            Real.exp (-(Real.pi * c₀ * ((z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2))) ≤
          (∑ n ∈ Finset.Icc (-(Lq : ℤ)) (Lq : ℤ),
            Real.exp (-(Real.pi * c₀ * (n : ℝ) ^ 2))) ^ 4 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ by positivity)).trans_eq (section9_gauss_box4_sum_eq c₀ Lq)
      have h1d_le : ∑ n ∈ Finset.Icc (-(Lq : ℤ)) (Lq : ℤ),
            Real.exp (-(Real.pi * c₀ * (n : ℝ) ^ 2)) ≤
          3 * C_J9 * (d : ℝ) * ((q : ℝ) / X) := by
        have h1 := Summable.sum_le_tsum (Finset.Icc (-(Lq : ℤ)) (Lq : ℤ))
          (fun _ _ ↦ (Real.exp_pos _).le) hsb_1d
        have h2 := tsum_exp_neg_pi_mul_sq_le_s9 hc₀_pos
        have hsq : Real.sqrt c₀ = 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) := by
          dsimp only [c₀]
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
        rw [hsq, one_div_one_div] at h2
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hprod : (1 / 2 : ℝ) ≤ C_J9 * (d : ℝ) * ((q : ℝ) / X) := by
          have hcd : (1 : ℝ) ≤ C_J9 * (d : ℝ) := one_le_mul_of_one_le_of_one_le hCJ1 hd1
          have h2q : (1 : ℝ) ≤ 2 * ((q : ℝ) / X) := by linarith only [hqX_ge]
          have h3 : (1 : ℝ) ≤ (C_J9 * (d : ℝ)) * (2 * ((q : ℝ) / X)) :=
            one_le_mul_of_one_le_of_one_le hcd h2q
          linarith only [h3]
        linarith only [h1, h2, hprod]
      exact hsub.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) h1d_le 4)
    have hrpow_split : (6 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT) ^ (1 / 2 : ℝ) ≤
        (6 * C_J9) ^ (1 / 2 : ℝ) * (d : ℝ) * ((q : ℝ) / X) ^ (1 / 2 : ℝ) * logT ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      have hd_half : (d : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) := by
        calc (d : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
          _ = (d : ℝ) := Real.rpow_one _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd_half (by positivity)) (by positivity)) (by positivity)
    have hq_pow : (X / (q : ℝ)) * ((q : ℝ) / X) ^ 4 * ((q : ℝ) / X) ^ (1 / 2 : ℝ) =
        ((q : ℝ) / X) ^ (7 / 2 : ℝ) := by
      have h1 : (X / (q : ℝ)) * ((q : ℝ) / X) ^ 4 = ((q : ℝ) / X) ^ 3 := by
        have : (q : ℝ) ≠ 0 := by positivity
        field_simp
      rw [h1, ← Real.rpow_natCast ((q : ℝ) / X) 3, ← Real.rpow_add (by positivity)]; norm_num
    calc (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) * ∑ z ∈ (box2 ×ˢ box2).filter (fun z ↦ ¬ isEq z), _
        ≤ (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
            ((∑ z ∈ (box2 ×ˢ box2).filter (fun z ↦ ¬ isEq z),
              Real.exp (-(Real.pi * c₀ * ((z.1.1 : ℝ) ^ 2 + (z.1.2 : ℝ) ^ 2))) *
              Real.exp (-(Real.pi * c₀ * ((z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2)))) *
            ((2 * (C_v * T) ^ (1 / 4 : ℝ) *
              (6 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT) ^ (1 / 2 : ℝ)) *
            (16 * (qt : ℝ) * (Nat.gcd (a ^ 2) (g * q_sq * q_d) : ℝ) *
              (q₁ : ℝ) ^ (-(5 / 4 : ℝ)) / ((g * q_sq * q_d : ℕ) : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun z hz ↦
            mul_le_mul_of_nonneg_left (hNeq_pt z hz) (by positivity)
      _ ≤ (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
            ((3 * C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 4 *
            ((2 * (C_v * T) ^ (1 / 4 : ℝ) *
              ((6 * C_J9) ^ (1 / 2 : ℝ) * (d : ℝ) * ((q : ℝ) / X) ^ (1 / 2 : ℝ) *
                logT ^ (1 / 2 : ℝ))) *
            (16 * (qt : ℝ) * (Nat.gcd (a ^ 2) (g * q_sq * q_d) : ℝ) *
              (q₁ : ℝ) ^ (-(5 / 4 : ℝ)) / ((g * q_sq * q_d : ℕ) : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hgauss_fin
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_split (by positivity))
              (by positivity)) (by positivity) (by positivity)) (by positivity)
      _ = (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * (d : ℝ) * logT ^ (1 / 2 : ℝ) *
            (C_v * T) ^ (1 / 4 : ℝ)) *
          (((X / (q : ℝ)) * ((q : ℝ) / X) ^ 4 * ((q : ℝ) / X) ^ (1 / 2 : ℝ)) *
            (16 * (qt : ℝ) * (Nat.gcd (a ^ 2) (g * q_sq * q_d) : ℝ) *
              (q₁ : ℝ) ^ (-(5 / 4 : ℝ)) / ((g * q_sq * q_d : ℕ) : ℝ))) := by
          field_simp; ring
      _ = _ := by rw [hq_pow]
  simp only [hq₀_pos, ↓reduceDIte]
  have hmul_trunc := mul_le_mul_of_nonneg_left htrunc
    (show 0 ≤ (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) by positivity)
  rw [mul_add, hbox_split, mul_add] at hmul_trunc
  have hEq_mul := mul_le_mul_of_nonneg_left hEq_le
    (show 0 ≤ (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) by positivity)
  linarith only [hmul_trunc, htail_le, hEq_mul, hNeq_sum]

/-- Diagonal (`a = a'`) per-`(p, p')` bound on the `Δ ≠ 0` + Gaussian tail part summed over
`q ∈ [X_nat, M_nat]`. -/
lemma section9_diag_pair_q_sum_le
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hprim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j)
    {cCurv R₁ R₂ X N C_v : ℝ} (hcCurv : 0 < cCurv) (hX : 1 ≤ X) (hN : 1 ≤ N) (hCv : 1 ≤ C_v)
    {d X_nat M_nat : ℕ} (hd : 1 ≤ d) (hX_nat : 1 ≤ X_nat) (hX_half : X / 2 ≤ (X_nat : ℝ))
    (hM_le : (M_nat : ℝ) ≤ Real.exp (R₁ + R₂) * X)
    (hTX_le_N : Real.exp (R₁ + R₂) ≤ N) (hX_le_N : X ≤ N)
    {p p' : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}}
    (hw : 0 < gaussProdWeight v₀ cCurv R₁ R₂ p) (_hw' : 0 < gaussProdWeight v₀ cCurv R₁ R₂ p')
    (hcurv_p : ∀ j : Fin 4, |((spinProdMat R₁ R₂ p *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    (hcurv_p' : ∀ j : Fin 4, |((spinProdMat R₁ R₂ p' *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    (heq_a : (spinProdMat R₁ R₂ p *ᵥ v₀) 0 = (spinProdMat R₁ R₂ p' *ᵥ v₀) 0) :
    let v := spinProdMat R₁ R₂ p *ᵥ v₀
    let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
    let a := (v 0).natAbs
    let C_J9 : ℝ := 1 + (8 * C_v / cCurv) ^ 2 * (1 + 16 * C_v)
    let T := Real.exp (R₁ + R₂)
    let logT : ℝ := 1 + Real.sqrt (Real.log (2 + N))
    let Lq : ℕ → ℕ := fun q ↦ Nat.ceil (4 * C_J9 * (d : ℝ) * ((q : ℝ) / X) * logT)
    ∑ q ∈ Finset.Icc X_nat M_nat,
      (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
      (∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
        let c₀ := 1 / (C_J9 * (d : ℝ) * ((q : ℝ) / X)) ^ 2
        let qt := Nat.gcd (d ^ 2) q
        let q₀ := q / qt
        let u₀ := d ^ 2 / qt
        Real.exp (-(Real.pi * c₀ * ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((nm'.1 : ℝ) ^ 2 + (nm'.2 : ℝ) ^ 2))) *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) ≤
      ∑ q ∈ Finset.Icc X_nat M_nat,
        (1 / (d : ℝ) ^ 4) * (X / (q : ℝ)) *
        (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
          ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) *
        ((((Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ) ×ˢ Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ)) ×ˢ
          (Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ) ×ˢ Finset.Icc (-(Lq q : ℤ)) (Lq q : ℤ))).filter
          (fun z ↦
            parabolicA v * z.1.2 ^ 2 - 2 * parabolicB v * z.1.2 * z.1.1 +
              parabolicC v * z.1.1 ^ 2 =
            parabolicA v' * z.2.2 ^ 2 - 2 * parabolicB v' * z.2.2 * z.2.1 +
              parabolicC v' * z.2.1 ^ 2)).card : ℝ) +
      (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512) *
        (d : ℝ) ^ 8 * logT ^ (1 / 2 : ℝ) * (a.divisors.card : ℝ) *
        (C_v * T) ^ (9 / 4 : ℝ) * T ^ (13 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) +
      (5000 * C_J9 ^ 4 * C_v ^ 2) * (d : ℝ) ^ 2 * (2 + N) ^ (-(10 : ℝ)) := by
  classical
  intro v v' a C_J9 T logT Lq
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := Real.exp_pos _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hCJ1 : (1 : ℝ) ≤ C_J9 := by
    dsimp only [C_J9]; linarith [show 0 ≤ (8 * C_v / cCurv) ^ 2 * (1 + 16 * C_v) by positivity]
  have ha_pos : 0 < v 0 := by
    have h1 := sectorRamp_pos_imp hcCurv hT_pos hw
    exact_mod_cast (lt_trans (show (0 : ℝ) < (1 / 2 : ℝ) * cCurv * T by positivity) h1)
  have ha_cast : (a : ℤ) = v 0 := Int.natAbs_of_nonneg ha_pos.le
  have ha1 : 1 ≤ a := by omega
  have ha_ub : (a : ℝ) ≤ C_v * T := by
    have h1 := hcurv_p 0
    have hcast : (a : ℝ) = |(v 0 : ℝ)| := by
      rw [← Int.cast_natCast, ha_cast, abs_of_pos (by exact_mod_cast ha_pos)]
    linarith
  have hmon := spinProdMat_mem_apollonianMonoid R₁ R₂ p
  have hmon' := spinProdMat_mem_apollonianMonoid R₁ R₂ p'
  have hdv := apollonianMonoid_preserves_descartesForm_s9 hmon hdesc
  have hdv' := apollonianMonoid_preserves_descartesForm_s9 hmon' hdesc
  have hv_prim := apollonianMonoid_preserves_prim hmon hprim
  have hv'_prim := apollonianMonoid_preserves_prim hmon' hprim
  have hABC_ub : ∀ u : Fin 4 → ℤ, descartesForm u = 0 →
      (∀ j : Fin 4, |(u j : ℝ)| ≤ C_v * T) →
      |(parabolicA u : ℝ)| ≤ 2 * C_v * T ∧ |(parabolicB u : ℝ)| ≤ 2 * C_v * T ∧
      |(parabolicC u : ℝ)| ≤ 2 * C_v * T := by
    intro u hdu hcu
    have h0 := hcu 0; have h1 := hcu 1; have h2 := hcu 2
    have hA : |(parabolicA u : ℝ)| ≤ 2 * C_v * T := by
      unfold parabolicA; push_cast
      exact (abs_add_le _ _).trans (by linarith)
    have hC : |(parabolicC u : ℝ)| ≤ 2 * C_v * T := by
      unfold parabolicC; push_cast
      exact (abs_add_le _ _).trans (by linarith)
    have hB : |(parabolicB u : ℝ)| ≤ 2 * C_v * T := by
      have hd1 : (parabolicA u : ℝ) * (parabolicC u : ℝ) - (parabolicB u : ℝ) ^ 2 =
          (u 0 : ℝ) ^ 2 := by exact_mod_cast parabolicQuad_disc hdu
      have hAC : (parabolicA u : ℝ) * (parabolicC u : ℝ) ≤ (2 * C_v * T) ^ 2 := by
        have h1' : |(parabolicA u : ℝ) * (parabolicC u : ℝ)| ≤ (2 * C_v * T) ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul hA hC (abs_nonneg _) (by positivity)
        exact (le_abs_self _).trans h1'
      have hsq : (parabolicB u : ℝ) ^ 2 ≤ (2 * C_v * T) ^ 2 := by
        linarith [sq_nonneg (u 0 : ℝ), hd1, hAC]
      exact abs_le_of_sq_le_sq hsq (by positivity)
    exact ⟨hA, hB, hC⟩
  obtain ⟨hAv, hBv, hCv_ub⟩ := hABC_ub v hdv hcurv_p
  obtain ⟨hAv', hBv', hCv'_ub⟩ := hABC_ub v' hdv' hcurv_p'
  -- Sum over q ∈ Icc X_nat M_nat
  refine (Finset.sum_le_sum fun q hq ↦ section9_diag_pair_per_q_le hdv hdv' hv_prim hv'_prim heq_a
    ha_pos hX hN hCv hT_pos hCJ1 hAv hBv hCv_ub hAv' hBv' hCv'_ub ha_ub hd
    (le_trans hX_nat (Finset.mem_Icc.mp hq).1)
    (hX_half.trans (by exact_mod_cast (Finset.mem_Icc.mp hq).1))
    ((by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ M_nat).trans hM_le)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hS2 : ∑ q ∈ Finset.Icc X_nat M_nat,
      (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * (d : ℝ) * logT ^ (1 / 2 : ℝ) *
        (C_v * T) ^ (1 / 4 : ℝ)) *
      (((q : ℝ) / X) ^ (7 / 2 : ℝ) *
      (if hq₀ : 1 ≤ q / Nat.gcd (d ^ 2) q then
        let qt := Nat.gcd (d ^ 2) q
        let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
        let q_sf := sp.choose
        let q_sq := sp.choose_spec.choose
        let q_d := sp.choose_spec.choose_spec.choose
        let g := Nat.gcd q_sf a
        let q₁ := q_sf / g
        16 * (qt : ℝ) * (Nat.gcd (a ^ 2) (g * q_sq * q_d) : ℝ) *
          (q₁ : ℝ) ^ (-(5 / 4 : ℝ)) / ((g * q_sq * q_d : ℕ) : ℝ)
       else 0)) ≤
      (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512) *
        (d : ℝ) ^ 8 * logT ^ (1 / 2 : ℝ) * (a.divisors.card : ℝ) *
        (C_v * T) ^ (9 / 4 : ℝ) * T ^ (13 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) := by
    rw [← Finset.mul_sum]
    have hqsum := section9_diag_neq_q_sum_le hd hX_nat hX_pos hT_pos hCv hM_le ha1 ha_ub
    refine (mul_le_mul_of_nonneg_left hqsum (by positivity)).trans_eq ?_
    have hCv_pow : (C_v * T) ^ (1 / 4 : ℝ) * (C_v * T) ^ 2 = (C_v * T) ^ (9 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (C_v * T) 2, ← Real.rpow_add (by positivity)]; norm_num
    calc _ = (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512) *
          (d : ℝ) ^ 8 * logT ^ (1 / 2 : ℝ) * (a.divisors.card : ℝ) *
          ((C_v * T) ^ (1 / 4 : ℝ) * (C_v * T) ^ 2) * T ^ (13 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) := by
          ring
      _ = _ := by rw [hCv_pow]
  have hS3 : ∑ _q ∈ Finset.Icc X_nat M_nat,
      ((2500 * C_J9 ^ 4 * C_v ^ 2) * (d : ℝ) ^ 2 * T ^ 6 * (2 + N) ^ (-(24 : ℝ))) ≤
      (5000 * C_J9 ^ 4 * C_v ^ 2) * (d : ℝ) ^ 2 * (2 + N) ^ (-(10 : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc X_nat M_nat).card : ℝ) ≤ T * X := by
      have h1 : (Finset.Icc X_nat M_nat).card ≤ M_nat := by
        rw [Nat.card_Icc]; omega
      exact (by exact_mod_cast h1 : ((Finset.Icc X_nat M_nat).card : ℝ) ≤ (M_nat : ℝ)).trans hM_le
    have hT7X : T * X * T ^ 6 * (2 + N) ^ (-(24 : ℝ)) ≤ 2 * (2 + N) ^ (-(10 : ℝ)) := by
      have h2N : (1 : ℝ) ≤ 2 + N := by linarith
      have hpow : T * X * T ^ 6 ≤ (2 + N) ^ (8 : ℕ) := by
        have hTle : T ≤ 2 + N := by linarith
        have hXle : X ≤ 2 + N := by linarith
        calc T * X * T ^ 6 = T ^ 7 * X := by ring
          _ ≤ (2 + N) ^ 7 * (2 + N) := mul_le_mul (pow_le_pow_left₀ hT_pos.le hTle 7) hXle
              hX_pos.le (by positivity)
          _ = (2 + N) ^ (8 : ℕ) := by ring
      calc T * X * T ^ 6 * (2 + N) ^ (-(24 : ℝ))
          ≤ (2 + N) ^ (8 : ℕ) * (2 + N) ^ (-(24 : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (2 + N) ^ (-(16 : ℝ)) := by
            rw [← Real.rpow_natCast (2 + N) 8, ← Real.rpow_add (by linarith)]; norm_num
        _ ≤ (2 + N) ^ (-(10 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le h2N (by norm_num)
        _ ≤ 2 * (2 + N) ^ (-(10 : ℝ)) := by
            linarith [Real.rpow_pos_of_pos (by linarith : 0 < 2 + N) (-(10 : ℝ))]
    calc ((Finset.Icc X_nat M_nat).card : ℝ) *
          ((2500 * C_J9 ^ 4 * C_v ^ 2) * (d : ℝ) ^ 2 * T ^ 6 * (2 + N) ^ (-(24 : ℝ)))
        ≤ (T * X) * ((2500 * C_J9 ^ 4 * C_v ^ 2) * (d : ℝ) ^ 2 * T ^ 6 * (2 + N) ^ (-(24 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2500 * C_J9 ^ 4 * C_v ^ 2) * (d : ℝ) ^ 2 * (T * X * T ^ 6 * (2 + N) ^ (-(24 : ℝ))) := by
          ring
      _ ≤ (2500 * C_J9 ^ 4 * C_v ^ 2) * (d : ℝ) ^ 2 * (2 * (2 + N) ^ (-(10 : ℝ))) :=
          mul_le_mul_of_nonneg_left hT7X (by positivity)
      _ = _ := by ring
  linarith

end Papers.arxiv_1205_4416
