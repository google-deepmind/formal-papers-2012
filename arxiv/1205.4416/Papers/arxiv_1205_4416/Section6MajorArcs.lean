/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.Section6Lipschitz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 Major-Arc Equidistribution for the Gaussian Product Ensemble

Applies `hKO.hcoset_equidist_lipschitz` at modulus `4 * q` on `apollonianSpinBall R₂` to prove:
- `section6_per_xy_equidist`: per-`(x, y, q, γ₁)` congruence-coset equidistribution bound on
  `apollonianSpinBall R₂` (valid for all `(x, y) ∈ ℤ × ℤ`), and
- `section6_majorArc_cop_approx`: pointwise-in-`n` Section 6 approximation of
  `majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumCop v₀ cCurv R₁ R₂ X) n` by the three
  parity-class truncated singular series weighted by `gaussProdArchWeight`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real ArithmeticFunction

/-! ### 3. Section 6 Coset Equidistribution on `apollonianSpinBall R₂` -/

private lemma parabolicQuad_sub_lipschitz (x y : ℤ) {v v' : Fin 4 → ℤ}
    (hv : descartesForm v = 0) (hv' : descartesForm v' = 0) {D : ℝ}
    (hD : ∀ k : Fin 4, |(v k : ℝ) - (v' k : ℝ)| ≤ D) :
    |((parabolicQuad v x y - v 0 : ℤ) : ℝ) - ((parabolicQuad v' x y - v' 0 : ℤ) : ℝ)| ≤
      (4 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1) * D := by
  have hD_nn : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hxy : 2 * |(x : ℝ)| * |(y : ℝ)| ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    have := sq_nonneg (|(x : ℝ)| - |(y : ℝ)|)
    nlinarith [sq_abs (x : ℝ), sq_abs (y : ℝ)]
  have h2B : (2 * parabolicB v : ℝ) = (v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ) - (v 3 : ℝ) := by
    exact_mod_cast two_mul_parabolicB hv
  have h2B' : (2 * parabolicB v' : ℝ) = (v' 0 : ℝ) + (v' 1 : ℝ) + (v' 2 : ℝ) - (v' 3 : ℝ) := by
    exact_mod_cast two_mul_parabolicB hv'
  have hdecomp : ((parabolicQuad v x y - v 0 : ℤ) : ℝ) -
      ((parabolicQuad v' x y - v' 0 : ℤ) : ℝ) =
      (((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ))) * (x : ℝ) ^ 2 +
      (((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ)) +
        ((v 2 : ℝ) - (v' 2 : ℝ)) - ((v 3 : ℝ) - (v' 3 : ℝ))) * ((x : ℝ) * (y : ℝ)) +
      (((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 2 : ℝ) - (v' 2 : ℝ))) * (y : ℝ) ^ 2 -
      ((v 0 : ℝ) - (v' 0 : ℝ)) := by
    simp only [parabolicQuad, parabolicA, parabolicC]; push_cast
    linear_combination (x : ℝ) * (y : ℝ) * h2B - (x : ℝ) * (y : ℝ) * h2B'
  rw [hdecomp]
  have h1 : |((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ))| ≤ 2 * D :=
    (abs_add_le _ _).trans (by linarith [hD 0, hD 1])
  have h2 : |((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ)) +
      ((v 2 : ℝ) - (v' 2 : ℝ)) - ((v 3 : ℝ) - (v' 3 : ℝ))| ≤ 4 * D := by
    have ha := abs_add_le (((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ)))
      ((v 2 : ℝ) - (v' 2 : ℝ))
    have hb := abs_sub_le (((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ)) +
      ((v 2 : ℝ) - (v' 2 : ℝ))) 0 ((v 3 : ℝ) - (v' 3 : ℝ))
    simp only [sub_zero, zero_sub, abs_neg] at hb
    linarith [hD 2, hD 3]
  have h3 : |((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 2 : ℝ) - (v' 2 : ℝ))| ≤ 2 * D :=
    (abs_add_le _ _).trans (by linarith [hD 0, hD 2])
  have htri1 := abs_sub_le
    ((((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ))) * (x : ℝ) ^ 2 +
      (((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ)) +
        ((v 2 : ℝ) - (v' 2 : ℝ)) - ((v 3 : ℝ) - (v' 3 : ℝ))) * ((x : ℝ) * (y : ℝ)) +
      (((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 2 : ℝ) - (v' 2 : ℝ))) * (y : ℝ) ^ 2)
    0 ((v 0 : ℝ) - (v' 0 : ℝ))
  simp only [sub_zero, zero_sub, abs_neg] at htri1
  have htri2 := abs_add_le
    ((((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ))) * (x : ℝ) ^ 2 +
      (((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ)) +
        ((v 2 : ℝ) - (v' 2 : ℝ)) - ((v 3 : ℝ) - (v' 3 : ℝ))) * ((x : ℝ) * (y : ℝ)))
    ((((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 2 : ℝ) - (v' 2 : ℝ))) * (y : ℝ) ^ 2)
  have htri3 := abs_add_le
    ((((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ))) * (x : ℝ) ^ 2)
    ((((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ)) +
      ((v 2 : ℝ) - (v' 2 : ℝ)) - ((v 3 : ℝ) - (v' 3 : ℝ))) * ((x : ℝ) * (y : ℝ)))
  have ht1 : |(((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ))) * (x : ℝ) ^ 2| ≤
      2 * D * (x : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (x : ℝ))]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have ht2 : |(((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ)) +
      ((v 2 : ℝ) - (v' 2 : ℝ)) - ((v 3 : ℝ) - (v' 3 : ℝ))) * ((x : ℝ) * (y : ℝ))| ≤
      2 * D * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) := by
    rw [abs_mul, abs_mul]
    calc |((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 1 : ℝ) - (v' 1 : ℝ)) +
            ((v 2 : ℝ) - (v' 2 : ℝ)) - ((v 3 : ℝ) - (v' 3 : ℝ))| * (|(x : ℝ)| * |(y : ℝ)|)
        ≤ (4 * D) * (|(x : ℝ)| * |(y : ℝ)|) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * D * (2 * |(x : ℝ)| * |(y : ℝ)|) := by ring
      _ ≤ 2 * D * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hxy (by positivity)
  have ht3 : |(((v 0 : ℝ) - (v' 0 : ℝ)) + ((v 2 : ℝ) - (v' 2 : ℝ))) * (y : ℝ) ^ 2| ≤
      2 * D * (y : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (y : ℝ))]
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  linarith [hD 0]

/-- Per-`(x, y, q, γ₁)` congruence-coset equidistribution bound on `apollonianSpinBall R₂`
via `hKO.hcoset_equidist_lipschitz` at modulus `4 * q`. Works for **every** `(x, y) ∈ ℤ × ℤ`. -/
theorem section6_per_xy_equidist (hKO : KontorovichOhBisectorCounting)
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0) {cCurv R₁ R₂ X N K₀ : ℝ}
    (hcCurv : 0 < cCurv) (hR₂ : 0 ≤ R₂) (hX : 0 < X) (hN : 0 < N) (hK₀ : 0 < K₀)
    (hTX : Real.exp (R₁ + R₂) * X ^ 2 = N)
    {q : ℕ} (hq : 1 ≤ q) [Fintype (varjuGammaBar (4 * q))]
    (rep : varjuGammaBar (4 * q) → apollonianSpinGroup)
    (hrep : ∀ γ : varjuGammaBar (4 * q), apollonianSpinMod (4 * q) (rep γ) = γ)
    (γ₁ : apollonianSpinBall R₁) (x y n : ℤ) :
    let C_v : ℝ := 12582912 * ∑ j : Fin 4, |(v₀ j : ℝ)|
    let L_xy : ℝ := C_v * (2 / cCurv + 2 * Real.pi * K₀ *
      (4 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1) / X ^ 2)
    ‖(∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
        ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) x y -
          (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) *
        ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
          hatFuncFT (K₀ / N *
            ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) x y -
              (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)) -
      (((1 / (Fintype.card (varjuGammaBar (4 * q)) : ℝ) : ℝ) : ℂ) *
        ∑ γ₀ : varjuGammaBar (4 * q),
          ramanujanSum q (parabolicQuad (apollonianSpinToSO (rep γ₀) *ᵥ v₀) x y -
            (apollonianSpinToSO (rep γ₀) *ᵥ v₀) 0 - n)) *
      (∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
        ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
          hatFuncFT (K₀ / N *
            ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) x y -
              (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ))‖ ≤
      ((4 * q : ℝ) ^ 8) * (q : ℝ) * hKO.cMix * (1 + L_xy) * Real.exp (hKO.Θ₀ * R₂) := by
  classical
  intro C_v L_xy
  have : NeZero (4 * q) := ⟨by omega⟩
  have hC_v_nn : 0 ≤ C_v := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hL_nn : 0 ≤ L_xy := mul_nonneg hC_v_nn (by positivity)
  let obs : {g // g ∈ apollonianSpinBall R₂} → ℂ := fun γ₂ ↦
    ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
      hatFuncFT (K₀ / N *
        ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) x y -
          (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
  let φ : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℂ := fun M ↦
    if h : ∃ γ₂ : apollonianSpinBall R₂, sl2GaussianToComplex γ₂.val = M then obs h.choose else 0
  have hφ_eq : ∀ γ₂ : apollonianSpinBall R₂, φ (sl2GaussianToComplex γ₂.val) = obs γ₂ := by
    intro γ₂
    have hex : ∃ γ₂' : apollonianSpinBall R₂, sl2GaussianToComplex γ₂'.val =
        sl2GaussianToComplex γ₂.val := ⟨γ₂, rfl⟩
    dsimp only [φ]
    simp only [hex, ↓reduceDIte]
    congr 1
    exact Subtype.ext (sl2GaussianToComplex_injective hex.choose_spec)
  have hφ_norm : ∀ γ ∈ apollonianSpinBall R₂, ‖φ (sl2GaussianToComplex γ)‖ ≤ 1 := by
    intro γ hγ
    rw [hφ_eq ⟨γ, hγ⟩]
    dsimp only [obs, gaussProdWeight]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (sectorRamp_nonneg _ _ _) (hatFuncFT_nonneg _))]
    calc sectorRamp cCurv (Real.exp (R₁ + R₂)) _ * hatFuncFT _
        ≤ 1 * 1 := mul_le_mul (sectorRamp_le_one _ _ _) (hatFuncFT_le_one _)
          (hatFuncFT_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hφ_lip : ∀ γ₂ ∈ apollonianSpinBall R₂, ∀ γ₂' ∈ apollonianSpinBall R₂,
      ‖φ (sl2GaussianToComplex γ₂) - φ (sl2GaussianToComplex γ₂')‖ ≤
        L_xy * Real.exp (-R₂ / 2) *
          ∑ a : Fin 2, ∑ b : Fin 2,
            ‖(sl2GaussianToComplex γ₂).val a b - (sl2GaussianToComplex γ₂').val a b‖ := by
    intro γ₂ hγ₂ γ₂' hγ₂'
    rw [hφ_eq ⟨γ₂, hγ₂⟩, hφ_eq ⟨γ₂', hγ₂'⟩]
    dsimp only [obs]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    set w₁ := gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, ⟨γ₂, hγ₂⟩)
    set w₂ := gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, ⟨γ₂', hγ₂'⟩)
    set v₁ := spinProdMat R₁ R₂ (γ₁, ⟨γ₂, hγ₂⟩) *ᵥ v₀
    set v₂ := spinProdMat R₁ R₂ (γ₁, ⟨γ₂', hγ₂'⟩) *ᵥ v₀
    set h₁ := hatFuncFT (K₀ / N * ((parabolicQuad v₁ x y - v₁ 0 - n : ℤ) : ℝ))
    set h₂ := hatFuncFT (K₀ / N * ((parabolicQuad v₂ x y - v₂ 0 - n : ℤ) : ℝ))
    set Δ := ∑ a : Fin 2, ∑ b : Fin 2,
      ‖(sl2GaussianToComplex γ₂).val a b - (sl2GaussianToComplex γ₂').val a b‖
    have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hD : ∀ k : Fin 4, |(v₁ k : ℝ) - (v₂ k : ℝ)| ≤
        C_v * Real.exp R₁ * Real.exp (R₂ / 2) * Δ := fun k ↦
      spinProdMat_curv_lipschitz v₀ γ₁ hγ₂ hγ₂' k
    have hw_diff : |w₁ - w₂| ≤ (2 * C_v / cCurv) * Real.exp (-R₂ / 2) * Δ := by
      have h1 : |w₁ - w₂| ≤ 2 / (cCurv * Real.exp (R₁ + R₂)) * |(v₁ 0 : ℝ) - (v₂ 0 : ℝ)| :=
        sectorRamp_lipschitz hcCurv (Real.exp_pos (R₁ + R₂)) (v₁ 0 : ℝ) (v₂ 0 : ℝ)
      have h2 := hD 0
      have hexp_id : 2 / (cCurv * Real.exp (R₁ + R₂)) *
          (C_v * Real.exp R₁ * Real.exp (R₂ / 2) * Δ) =
          (2 * C_v / cCurv) * Real.exp (-R₂ / 2) * Δ := by
        rw [Real.exp_add, show Real.exp R₂ = Real.exp (R₂ / 2) * Real.exp (R₂ / 2) by
          rw [← Real.exp_add]; congr 1; ring,
          show -R₂ / 2 = -(R₂ / 2) by ring, Real.exp_neg]
        field_simp
      calc |w₁ - w₂|
          ≤ 2 / (cCurv * Real.exp (R₁ + R₂)) * |(v₁ 0 : ℝ) - (v₂ 0 : ℝ)| := h1
        _ ≤ 2 / (cCurv * Real.exp (R₁ + R₂)) * (C_v * Real.exp R₁ * Real.exp (R₂ / 2) * Δ) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 * C_v / cCurv) * Real.exp (-R₂ / 2) * Δ := hexp_id
    have hh_diff : |h₁ - h₂| ≤
        (C_v * (2 * Real.pi * K₀ * (4 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1) / X ^ 2)) *
          Real.exp (-R₂ / 2) * Δ := by
      have hlip := hatFuncFT_lipschitz
        (K₀ / N * ((parabolicQuad v₁ x y - v₁ 0 - n : ℤ) : ℝ))
        (K₀ / N * ((parabolicQuad v₂ x y - v₂ 0 - n : ℤ) : ℝ))
      have harg : |K₀ / N * ((parabolicQuad v₁ x y - v₁ 0 - n : ℤ) : ℝ) -
          K₀ / N * ((parabolicQuad v₂ x y - v₂ 0 - n : ℤ) : ℝ)| =
          (K₀ / N) * |((parabolicQuad v₁ x y - v₁ 0 : ℤ) : ℝ) -
            ((parabolicQuad v₂ x y - v₂ 0 : ℤ) : ℝ)| := by
        rw [← mul_sub, abs_mul, abs_of_pos (div_pos hK₀ hN)]
        congr 1; push_cast; ring_nf
      have hv₁_desc : descartesForm v₁ = 0 := by
        rw [(apollonianMonoid_preserves (spinProdMat_mem_apollonianMonoid R₁ R₂ _)).2 v₀, hdesc]
      have hv₂_desc : descartesForm v₂ = 0 := by
        rw [(apollonianMonoid_preserves (spinProdMat_mem_apollonianMonoid R₁ R₂ _)).2 v₀, hdesc]
      have hq_diff := parabolicQuad_sub_lipschitz x y hv₁_desc hv₂_desc hD
      have hexp_id : 2 * Real.pi * (K₀ / N * ((4 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1) *
          (C_v * Real.exp R₁ * Real.exp (R₂ / 2) * Δ))) =
          C_v * (2 * Real.pi * K₀ * (4 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1) / X ^ 2) *
            Real.exp (-R₂ / 2) * Δ := by
        rw [← hTX, Real.exp_add, show Real.exp R₂ = Real.exp (R₂ / 2) * Real.exp (R₂ / 2) by
          rw [← Real.exp_add]; congr 1; ring,
          show -R₂ / 2 = -(R₂ / 2) by ring, Real.exp_neg]
        field_simp
      calc |h₁ - h₂|
          ≤ 2 * Real.pi * |K₀ / N * ((parabolicQuad v₁ x y - v₁ 0 - n : ℤ) : ℝ) -
              K₀ / N * ((parabolicQuad v₂ x y - v₂ 0 - n : ℤ) : ℝ)| := hlip
        _ = 2 * Real.pi * ((K₀ / N) * |((parabolicQuad v₁ x y - v₁ 0 : ℤ) : ℝ) -
              ((parabolicQuad v₂ x y - v₂ 0 : ℤ) : ℝ)|) := by rw [harg]
        _ ≤ 2 * Real.pi * ((K₀ / N) * ((4 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1) *
              (C_v * Real.exp R₁ * Real.exp (R₂ / 2) * Δ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_diff (by positivity))
              (by positivity)
        _ = C_v * (2 * Real.pi * K₀ * (4 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1) / X ^ 2) *
              Real.exp (-R₂ / 2) * Δ := hexp_id
    calc |w₁ * h₁ - w₂ * h₂|
        = |(w₁ - w₂) * h₁ + w₂ * (h₁ - h₂)| := by congr 1; ring
      _ ≤ |(w₁ - w₂) * h₁| + |w₂ * (h₁ - h₂)| := abs_add_le _ _
      _ = |w₁ - w₂| * |h₁| + |w₂| * |h₁ - h₂| := by rw [abs_mul, abs_mul]
      _ ≤ |w₁ - w₂| * 1 + 1 * |h₁ - h₂| := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left
              (by rw [abs_of_nonneg (hatFuncFT_nonneg _)]; exact hatFuncFT_le_one _)
              (abs_nonneg _))
            (mul_le_mul_of_nonneg_right
              (by dsimp only [w₂, gaussProdWeight]
                  rw [abs_of_nonneg (sectorRamp_nonneg _ _ _)]; exact sectorRamp_le_one _ _ _)
              (abs_nonneg _))
      _ ≤ L_xy * Real.exp (-R₂ / 2) * Δ := by
          have : L_xy * Real.exp (-R₂ / 2) * Δ =
              (2 * C_v / cCurv) * Real.exp (-R₂ / 2) * Δ +
              C_v * (2 * Real.pi * K₀ * (4 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1) / X ^ 2) *
                Real.exp (-R₂ / 2) * Δ := by dsimp only [L_xy]; ring
          linarith
  -- Partition `γ₂ ∈ (apollonianSpinBall R₂).attach` by `apollonianSpinMod (4 * q) γ₂ = γ₀`
  let g₁ : apollonianSpinGroup := ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩
  let γ₁bar : varjuGammaBar (4 * q) := apollonianSpinMod (4 * q) g₁
  let cval : varjuGammaBar (4 * q) → ℂ := fun γ₀ ↦
    ramanujanSum q (parabolicQuad (apollonianSpinToSO (rep γ₀) *ᵥ v₀) x y -
      (apollonianSpinToSO (rep γ₀) *ᵥ v₀) 0 - n)
  have hcval_eq : ∀ γ₂ : apollonianSpinBall R₂,
      ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) x y -
        (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) =
        cval (γ₁bar * apollonianSpinMod (4 * q)
          ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩) := by
    intro γ₂
    set g₂ : apollonianSpinGroup := ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩
    have hmod_eq : apollonianSpinMod (4 * q) (g₁ * g₂) =
        apollonianSpinMod (4 * q) (rep (γ₁bar * apollonianSpinMod (4 * q) g₂)) := by
      rw [hrep, map_mul]
    have hso_mod := apollonianSpinToSO_modEq_four q (g₁ * g₂)
      (rep (γ₁bar * apollonianSpinMod (4 * q) g₂))
      (congrArg Subtype.val hmod_eq)
    have hvec_mod : ∀ k : Fin 4,
        (apollonianSpinToSO (g₁ * g₂) *ᵥ v₀) k ≡
          (apollonianSpinToSO (rep (γ₁bar * apollonianSpinMod (4 * q) g₂)) *ᵥ v₀) k [ZMOD q] := by
      intro k
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      exact ((((hso_mod k 0).mul_right (v₀ 0)).add ((hso_mod k 1).mul_right (v₀ 1))).add
        ((hso_mod k 2).mul_right (v₀ 2))).add ((hso_mod k 3).mul_right (v₀ 3))
    have hquad_mod :
        parabolicQuad (apollonianSpinToSO (g₁ * g₂) *ᵥ v₀) x y -
          (apollonianSpinToSO (g₁ * g₂) *ᵥ v₀) 0 - n ≡
        parabolicQuad (apollonianSpinToSO (rep (γ₁bar * apollonianSpinMod (4 * q) g₂)) *ᵥ v₀) x y -
          (apollonianSpinToSO (rep (γ₁bar * apollonianSpinMod (4 * q) g₂)) *ᵥ v₀) 0 - n
          [ZMOD q] := by
      set u₁ := apollonianSpinToSO (g₁ * g₂) *ᵥ v₀
      set u₂ := apollonianSpinToSO (rep (γ₁bar * apollonianSpinMod (4 * q) g₂)) *ᵥ v₀
      have hu₁_desc : descartesForm u₁ = 0 := by
        rw [(apollonianMonoid_preserves (apollonianSOMonoid_le_apollonianMonoid
          (apollonianSpinToSO_mem_apollonianSOMonoid _))).2 v₀, hdesc]
      have hu₂_desc : descartesForm u₂ = 0 := by
        rw [(apollonianMonoid_preserves (apollonianSOMonoid_le_apollonianMonoid
          (apollonianSpinToSO_mem_apollonianSOMonoid _))).2 v₀, hdesc]
      have h2B₁ : 2 * parabolicB u₁ = u₁ 0 + u₁ 1 + u₁ 2 - u₁ 3 := two_mul_parabolicB hu₁_desc
      have h2B₂ : 2 * parabolicB u₂ = u₂ 0 + u₂ 1 + u₂ 2 - u₂ 3 := two_mul_parabolicB hu₂_desc
      unfold parabolicQuad parabolicA parabolicC
      rw [show 2 * parabolicB u₁ * x * y = (2 * parabolicB u₁) * (x * y) by ring,
        show 2 * parabolicB u₂ * x * y = (2 * parabolicB u₂) * (x * y) by ring, h2B₁, h2B₂]
      have h0 := hvec_mod 0; have h1 := hvec_mod 1; have h2 := hvec_mod 2; have h3 := hvec_mod 3
      have hA : (u₁ 0 + u₁ 1) * x ^ 2 ≡ (u₂ 0 + u₂ 1) * x ^ 2 [ZMOD q] :=
        (h0.add h1).mul_right _
      have hB : (u₁ 0 + u₁ 1 + u₁ 2 - u₁ 3) * (x * y) ≡
          (u₂ 0 + u₂ 1 + u₂ 2 - u₂ 3) * (x * y) [ZMOD q] :=
        (((h0.add h1).add h2).sub h3).mul_right _
      have hC : (u₁ 0 + u₁ 2) * y ^ 2 ≡ (u₂ 0 + u₂ 2) * y ^ 2 [ZMOD q] :=
        (h0.add h2).mul_right _
      exact (((hA.add hB).add hC).sub h0).sub_right n
    exact ramanujanSum_modEq hq hquad_mod
  have hpart : (∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
      ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) x y -
        (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) * obs γ₂) =
      ∑ γ₀ : varjuGammaBar (4 * q), cval (γ₁bar * γ₀) *
        ∑ γ₂ ∈ (apollonianSpinBall R₂).attach.filter (fun γ₂ ↦
          apollonianSpinMod (4 * q)
            ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩ = γ₀),
          φ (sl2GaussianToComplex γ₂.val) := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (s := (apollonianSpinBall R₂).attach)
      (t := (Finset.univ : Finset (varjuGammaBar (4 * q))))
      (g := fun γ₂ : apollonianSpinBall R₂ ↦
        apollonianSpinMod (4 * q) ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩)
      (f := fun γ₂ : apollonianSpinBall R₂ ↦
        ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) x y -
          (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) * obs γ₂)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [← h1]
    refine Finset.sum_congr rfl fun γ₀ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ₂ hγ₂ ↦ ?_
    rw [hcval_eq γ₂, (Finset.mem_filter.mp hγ₂).2, hφ_eq γ₂]
  have hsum_obs : ∑ γ₂ ∈ (apollonianSpinBall R₂).attach, obs γ₂ =
      ∑ γ ∈ apollonianSpinBall R₂, φ (sl2GaussianToComplex γ) := by
    have h1 : ∑ γ₂ ∈ (apollonianSpinBall R₂).attach, obs γ₂ =
        ∑ γ₂ ∈ (apollonianSpinBall R₂).attach, φ (sl2GaussianToComplex γ₂.val) :=
      Finset.sum_congr rfl fun γ₂ _ ↦ (hφ_eq γ₂).symm
    rw [h1, Finset.sum_attach (apollonianSpinBall R₂) (fun γ ↦ φ (sl2GaussianToComplex γ))]
  have hshift : ∑ γ₀ : varjuGammaBar (4 * q), cval γ₀ =
      ∑ γ₀ : varjuGammaBar (4 * q), cval (γ₁bar * γ₀) :=
    (Fintype.sum_equiv (Equiv.mulLeft γ₁bar) _ _ (fun _ ↦ rfl)).symm
  rw [hpart, hsum_obs, hshift]
  have hdiff : (∑ γ₀ : varjuGammaBar (4 * q), cval (γ₁bar * γ₀) *
        ∑ γ₂ ∈ (apollonianSpinBall R₂).attach.filter (fun γ₂ ↦
          apollonianSpinMod (4 * q)
            ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩ = γ₀),
          φ (sl2GaussianToComplex γ₂.val)) -
      (((1 / (Fintype.card (varjuGammaBar (4 * q)) : ℝ) : ℝ) : ℂ) *
        ∑ γ₀ : varjuGammaBar (4 * q), cval (γ₁bar * γ₀)) *
      (∑ γ ∈ apollonianSpinBall R₂, φ (sl2GaussianToComplex γ)) =
      ∑ γ₀ : varjuGammaBar (4 * q), cval (γ₁bar * γ₀) *
        ((∑ γ₂ ∈ (apollonianSpinBall R₂).attach.filter (fun γ₂ ↦
            apollonianSpinMod (4 * q)
              ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩ = γ₀),
            φ (sl2GaussianToComplex γ₂.val)) -
          ((1 / (Fintype.card (varjuGammaBar (4 * q)) : ℝ) : ℝ) : ℂ) *
            (∑ γ ∈ apollonianSpinBall R₂, φ (sl2GaussianToComplex γ))) := by
    set S := ∑ γ ∈ apollonianSpinBall R₂, φ (sl2GaussianToComplex γ)
    have h2 : (((1 / (Fintype.card (varjuGammaBar (4 * q)) : ℝ) : ℝ) : ℂ) *
        ∑ γ₀ : varjuGammaBar (4 * q), cval (γ₁bar * γ₀)) * S =
        ∑ γ₀ : varjuGammaBar (4 * q), cval (γ₁bar * γ₀) *
          (((1 / (Fintype.card (varjuGammaBar (4 * q)) : ℝ) : ℝ) : ℂ) * S) := by
      rw [show (((1 / (Fintype.card (varjuGammaBar (4 * q)) : ℝ) : ℝ) : ℂ) *
          ∑ γ₀ : varjuGammaBar (4 * q), cval (γ₁bar * γ₀)) * S =
          (((1 / (Fintype.card (varjuGammaBar (4 * q)) : ℝ) : ℝ) : ℂ) * S) *
            ∑ γ₀ : varjuGammaBar (4 * q), cval (γ₁bar * γ₀) by ring, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ₀ _ ↦ by ring
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ₀ _ ↦ by ring
  rw [hdiff]
  calc ‖∑ γ₀ : varjuGammaBar (4 * q), cval (γ₁bar * γ₀) * _‖
      ≤ ∑ γ₀ : varjuGammaBar (4 * q), ‖cval (γ₁bar * γ₀) * _‖ := norm_sum_le _ _
    _ ≤ ∑ _γ₀ : varjuGammaBar (4 * q),
          (q : ℝ) * (hKO.cMix * (1 + L_xy) * Real.exp (hKO.Θ₀ * R₂)) := by
        refine Finset.sum_le_sum fun γ₀ _ ↦ ?_
        rw [norm_mul]
        have hram : ‖cval (γ₁bar * γ₀)‖ ≤ (q : ℝ) := by
          dsimp only [cval]
          exact (ramanujanSum_norm_le q _).trans (by exact_mod_cast Nat.totient_le q)
        have heq := hKO.hcoset_equidist_lipschitz (4 * q) γ₀ R₂ L_xy hR₂ hL_nn φ hφ_norm hφ_lip
        exact mul_le_mul hram heq (norm_nonneg _) (by positivity)
    _ = (Fintype.card (varjuGammaBar (4 * q)) : ℝ) *
          ((q : ℝ) * (hKO.cMix * (1 + L_xy) * Real.exp (hKO.Θ₀ * R₂))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((4 * q : ℝ) ^ 8) * (q : ℝ) * hKO.cMix * (1 + L_xy) * Real.exp (hKO.Θ₀ * R₂) := by
        have hcard := varjuGammaBar_card_le (4 * q)
        have h4q : ((4 * q : ℕ) : ℝ) ^ 8 = (4 * (q : ℝ)) ^ 8 := by push_cast; rfl
        rw [h4q] at hcard
        have hnn : 0 ≤ (q : ℝ) * (hKO.cMix * (1 + L_xy) * Real.exp (hKO.Θ₀ * R₂)) :=
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hKO.hcMix (by linarith))
            (Real.exp_pos _).le)
        calc (Fintype.card (varjuGammaBar (4 * q)) : ℝ) *
              ((q : ℝ) * (hKO.cMix * (1 + L_xy) * Real.exp (hKO.Θ₀ * R₂)))
            ≤ ((4 * (q : ℝ)) ^ 8) *
                ((q : ℝ) * (hKO.cMix * (1 + L_xy) * Real.exp (hKO.Θ₀ * R₂))) :=
              mul_le_mul_of_nonneg_right hcard hnn
          _ = ((4 * q : ℝ) ^ 8) * (q : ℝ) * hKO.cMix * (1 + L_xy) * Real.exp (hKO.Θ₀ * R₂) := by
              ring

private lemma gauss2D_weighted_tsum_le {X : ℝ} (hX : 1 ≤ X) :
    ∑' xy : ℤ × ℤ,
      Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
        (1 + ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2) ≤ 64 * X ^ 2 := by
  have hX_pos : 0 < X := by linarith
  set c2 : ℝ := Real.pi / (2 * X ^ 2)
  have hc2 : 0 < c2 := by positivity
  have hsum1 : Summable (fun m : ℤ ↦ Real.exp (-c2 * (m : ℝ) ^ 2)) := summable_exp_neg_sq hc2
  have hprod2 : Summable (fun xy : ℤ × ℤ ↦
      Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) := by
    have hmul : (fun xy : ℤ × ℤ ↦ Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) =
        fun xy ↦ Real.exp (-c2 * (xy.1 : ℝ) ^ 2) * Real.exp (-c2 * (xy.2 : ℝ) ^ 2) := by
      ext xy; rw [← Real.exp_add]; congr 1; ring
    rw [hmul]
    exact hsum1.mul_of_nonneg hsum1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hpt : ∀ xy : ℤ × ℤ,
      Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
        (1 + ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2) ≤
      2 * Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by
    intro xy
    set r : ℝ := ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2
    have hr : 0 ≤ r := by positivity
    have h1 : 1 + r ≤ 2 * Real.exp (Real.pi / 2 * r) := by
      have hexp := Real.add_one_le_exp (Real.pi / 2 * r)
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      nlinarith
    have hsplit : Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) =
        Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * Real.exp (-(Real.pi / 2 * r)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c2, r]; ring
    rw [hsplit, mul_assoc]
    have hcancel : Real.exp (-(Real.pi / 2 * r)) * (1 + r) ≤ 2 := by
      calc Real.exp (-(Real.pi / 2 * r)) * (1 + r)
          ≤ Real.exp (-(Real.pi / 2 * r)) * (2 * Real.exp (Real.pi / 2 * r)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 2 * (Real.exp (-(Real.pi / 2 * r)) * Real.exp (Real.pi / 2 * r)) := by ring
        _ = 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    calc Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
          (Real.exp (-(Real.pi / 2 * r)) * (1 + r))
        ≤ Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * 2 :=
          mul_le_mul_of_nonneg_left hcancel (Real.exp_pos _).le
      _ = 2 * Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := mul_comm _ _
  have hsum_lhs : Summable (fun xy : ℤ × ℤ ↦
      Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
        (1 + ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt (hprod2.mul_left 2)
  have h1d : ∑' m : ℤ, Real.exp (-c2 * (m : ℝ) ^ 2) ≤ 4 * X := by
    have hb := tsum_exp_neg_sq_le hc2
    have hsq : Real.sqrt (Real.pi / c2) = Real.sqrt 2 * X := by
      have hval : Real.pi / c2 = 2 * X ^ 2 := by dsimp only [c2]; field_simp
      rw [hval, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hX_pos.le]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [hsq] at hb
    nlinarith
  calc ∑' xy : ℤ × ℤ,
        Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
          (1 + ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)
      ≤ ∑' xy : ℤ × ℤ, 2 * Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) :=
        hsum_lhs.tsum_le_tsum hpt (hprod2.mul_left 2)
    _ = 2 * (∑' m : ℤ, Real.exp (-c2 * (m : ℝ) ^ 2)) *
          (∑' m : ℤ, Real.exp (-c2 * (m : ℝ) ^ 2)) := by
        rw [tsum_mul_left, mul_assoc]
        congr 1
        have hmul : (fun xy : ℤ × ℤ ↦ Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) =
            fun xy ↦ Real.exp (-c2 * (xy.1 : ℝ) ^ 2) * Real.exp (-c2 * (xy.2 : ℝ) ^ 2) := by
          ext xy; rw [← Real.exp_add]; congr 1; ring
        rw [hmul, tsum_mul_tsum_of_summable_norm (hsum1.norm) (hsum1.norm)]
    _ ≤ 2 * (4 * X) * (4 * X) := by
        have hnn : 0 ≤ ∑' m : ℤ, Real.exp (-c2 * (m : ℝ) ^ 2) :=
          tsum_nonneg fun _ ↦ (Real.exp_pos _).le
        nlinarith
    _ ≤ 64 * X ^ 2 := by nlinarith

private lemma section6_majorArc_cop_lhs_swap
    (v₀ : Fin 4 → ℤ) {cCurv R₁ R₂ X N K₀ : ℝ}
    (hX : 0 < X) (hN : 0 < N) (hK₀ : 0 < K₀) {Q₀ : ℕ} (n : ℤ) :
    let c0 : ℝ := Real.pi / X ^ 2
    (∑ p ∈ spinProdEnsemble R₁ R₂,
      ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
        ∑' xy : ℤ × ℤ,
          if Int.gcd xy.1 xy.2 = 1 then
            ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
              ∑ q ∈ Finset.Ico 1 Q₀,
                ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n) *
                ((K₀ / N * hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
          else 0) =
      ∑' xy : ℤ × ℤ,
        if Int.gcd xy.1 xy.2 = 1 then
          ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
            ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
              ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) *
                ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                  hatFuncFT (K₀ / N *
                    ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
        else 0 := by
  classical
  intro c0
  have hc0 : 0 < c0 := by positivity
  have hsum1 : Summable (fun m : ℤ ↦ Real.exp (-c0 * (m : ℝ) ^ 2)) := summable_exp_neg_sq hc0
  have hprod0 : Summable (fun xy : ℤ × ℤ ↦ Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) := by
    have hmul : (fun xy : ℤ × ℤ ↦ Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) =
        fun xy ↦ Real.exp (-c0 * (xy.1 : ℝ) ^ 2) * Real.exp (-c0 * (xy.2 : ℝ) ^ 2) := by
      ext xy; rw [← Real.exp_add]; congr 1; ring
    rw [hmul]
    exact hsum1.mul_of_nonneg hsum1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hsum_p : ∀ p ∈ spinProdEnsemble R₁ R₂,
      Summable (fun xy : ℤ × ℤ ↦
        ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
          if Int.gcd xy.1 xy.2 = 1 then
            ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
              ∑ q ∈ Finset.Ico 1 Q₀,
                ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n) *
                ((K₀ / N * hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
          else 0) := by
    intro p _
    refine Summable.of_norm_bounded (hprod0.mul_left ((Q₀ : ℝ) ^ 2 * (K₀ / N))) fun xy ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hw_nn : 0 ≤ gaussProdWeight v₀ cCurv R₁ R₂ p := sectorRamp_nonneg _ _ _
    rw [abs_of_nonneg hw_nn]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hq_ub : ‖∑ q ∈ Finset.Ico 1 Q₀,
          ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
            (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n) *
          ((K₀ / N * hatFuncFT (K₀ / N *
            ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)‖ ≤
          (Q₀ : ℝ) ^ 2 * (K₀ / N) := by
        calc ‖∑ q ∈ Finset.Ico 1 Q₀, _‖
            ≤ ∑ q ∈ Finset.Ico 1 Q₀, ‖ramanujanSum q _ * _‖ := norm_sum_le _ _
          _ ≤ ∑ _q ∈ Finset.Ico 1 Q₀, (Q₀ : ℝ) * (K₀ / N) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              set m : ℤ := parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
                (mul_nonneg (div_pos hK₀ hN).le (hatFuncFT_nonneg _))]
              have h1 : ‖ramanujanSum q m‖ ≤ (Q₀ : ℝ) :=
                (ramanujanSum_norm_le q m).trans
                  (by exact_mod_cast (Nat.totient_le q).trans (Finset.mem_Ico.mp hq).2.le)
              have h2 : K₀ / N * hatFuncFT (K₀ / N * (m : ℝ)) ≤ K₀ / N := by
                calc K₀ / N * hatFuncFT (K₀ / N * (m : ℝ)) ≤ K₀ / N * 1 :=
                      mul_le_mul_of_nonneg_left (hatFuncFT_le_one _) (by positivity)
                  _ = K₀ / N := mul_one _
              exact mul_le_mul h1 h2
                (mul_nonneg (div_pos hK₀ hN).le (hatFuncFT_nonneg _)) (by positivity)
          _ ≤ (Q₀ : ℝ) ^ 2 * (K₀ / N) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : ((Finset.Ico 1 Q₀).card : ℝ) ≤ (Q₀ : ℝ) := by
                have : (Finset.Ico 1 Q₀).card ≤ Q₀ := by simp
                exact_mod_cast this
              have hnn : 0 ≤ (Q₀ : ℝ) * (K₀ / N) := by positivity
              nlinarith
      calc gaussProdWeight v₀ cCurv R₁ R₂ p *
            (Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * ‖∑ q ∈ Finset.Ico 1 Q₀, _‖)
          ≤ 1 * (Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
              ((Q₀ : ℝ) ^ 2 * (K₀ / N))) := by
            refine mul_le_mul (sectorRamp_le_one _ _ _)
              (mul_le_mul_of_nonneg_left hq_ub (Real.exp_pos _).le)
              (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) zero_le_one
        _ = (Q₀ : ℝ) ^ 2 * (K₀ / N) * Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by
            ring
    · rw [norm_zero, mul_zero]; positivity
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hsum_p]
  congr 1; ext xy
  split_ifs with hcop
  · unfold spinProdEnsemble
    rw [Finset.sum_product]
    simp_rw [Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    push_cast; ring
  · simp

private lemma section6_majorArc_cop_rhs_swap
    (v₀ : Fin 4 → ℤ) {cCurv R₁ R₂ X N K₀ : ℝ}
    (hX : 0 < X) (hN : 0 < N) (hK₀ : 0 < K₀) {Q₀ : ℕ} (n : ℤ) :
    let c0 : ℝ := Real.pi / X ^ 2
    (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
      (∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q) *
        ((gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i n : ℝ) : ℂ)) =
      ∑' xy : ℤ × ℤ,
        if Int.gcd xy.1 xy.2 = 1 then
          ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
            ∑ q ∈ Finset.Ico 1 Q₀,
              apollonianLocalDensityFull0 v₀ (parityCoord xy.1 xy.2) n q *
                ∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                  ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                    hatFuncFT (K₀ / N *
                      ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                        (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
        else 0 := by
  classical
  intro c0
  have hc0 : 0 < c0 := by positivity
  have hsum1 : Summable (fun m : ℤ ↦ Real.exp (-c0 * (m : ℝ) ^ 2)) := summable_exp_neg_sq hc0
  have hprod0 : Summable (fun xy : ℤ × ℤ ↦ Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) := by
    have hmul : (fun xy : ℤ × ℤ ↦ Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) =
        fun xy ↦ Real.exp (-c0 * (xy.1 : ℝ) ^ 2) * Real.exp (-c0 * (xy.2 : ℝ) ^ 2) := by
      ext xy; rw [← Real.exp_add]; congr 1; ring
    rw [hmul]
    exact hsum1.mul_of_nonneg hsum1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hsum_arch : ∀ i : Fin 4, ∀ p ∈ spinProdEnsemble R₁ R₂,
      Summable (fun xy : ℤ × ℤ ↦
        if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) *
            hatFuncFT (K₀ / N *
              ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n : ℤ) : ℝ))
        else 0) := by
    intro i p _
    refine Summable.of_nonneg_of_le (fun xy ↦ by
      split_ifs
      · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (hatFuncFT_nonneg _)
      · exact le_rfl) (fun xy ↦ ?_) (hprod0.mul_left (K₀ / N))
    split_ifs
    · calc Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) * hatFuncFT _
          ≤ Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) * 1 :=
            mul_le_mul_of_nonneg_left (hatFuncFT_le_one _) (by positivity)
        _ = K₀ / N * Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by ring
    · positivity
  have hsum_i : ∀ i ∈ ({1, 2, 3} : Finset (Fin 4)),
      (∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q) *
        ((gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i n : ℝ) : ℂ) =
      ∑' xy : ℤ × ℤ,
        if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
          ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
            ∑ q ∈ Finset.Ico 1 Q₀,
              apollonianLocalDensityFull0 v₀ i n q *
                ∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                  ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                    hatFuncFT (K₀ / N *
                      ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                        (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
        else 0 := by
    intro i _
    unfold gaussProdArchWeight
    rw [Complex.ofReal_sum, Finset.mul_sum]
    have hterm : ∀ p ∈ spinProdEnsemble R₁ R₂,
        (∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q) *
          ((gaussProdWeight v₀ cCurv R₁ R₂ p *
            ∑' xy : ℤ × ℤ,
              if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
                Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) *
                  hatFuncFT (K₀ / N *
                    ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n : ℤ) : ℝ))
              else 0 : ℝ) : ℂ) =
        ∑' xy : ℤ × ℤ,
          if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
            ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
              (∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q) *
              ((gaussProdWeight v₀ cCurv R₁ R₂ p *
                hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
          else 0 := by
      intro p hp
      rw [Complex.ofReal_mul, Complex.ofReal_tsum, ← mul_assoc, ← tsum_mul_left]
      congr 1; ext xy
      split_ifs
      · push_cast; ring
      · simp
    rw [Finset.sum_congr rfl hterm]
    have hsum_p2 : ∀ p ∈ spinProdEnsemble R₁ R₂,
        Summable (fun xy : ℤ × ℤ ↦
          if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
            ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
              (∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q) *
              ((gaussProdWeight v₀ cCurv R₁ R₂ p *
                hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
          else 0) := by
      intro p hp
      have h1 := (Complex.summable_ofReal.mpr (hsum_arch i p hp)).mul_left
        ((∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q) *
          ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ))
      refine h1.congr fun xy ↦ ?_
      split_ifs
      · push_cast; ring
      · simp
    rw [← Summable.tsum_finsetSum hsum_p2]
    congr 1; ext xy
    split_ifs
    · unfold spinProdEnsemble
      rw [Finset.sum_product]
      have hpull : (∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
          ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
            ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
              (∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q) *
              ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)) =
          ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
            (∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q) *
            ∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
              ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ) := by
        simp_rw [← Finset.mul_sum]
      rw [hpull, mul_assoc, Finset.sum_mul]
    · simp
  rw [Finset.sum_congr rfl hsum_i]
  have hsum_3 : ∀ i ∈ ({1, 2, 3} : Finset (Fin 4)),
      Summable (fun xy : ℤ × ℤ ↦
        if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
          ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
            ∑ q ∈ Finset.Ico 1 Q₀,
              apollonianLocalDensityFull0 v₀ i n q *
                ∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                  ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                    hatFuncFT (K₀ / N *
                      ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                        (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
        else 0) := by
    intro i _
    set B : ℝ := (K₀ / N) * ‖∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q‖ *
      (((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ))
    refine Summable.of_norm_bounded (hprod0.mul_left B) fun xy ↦ ?_
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hinner : ‖∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q *
          ∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
            ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
              hatFuncFT (K₀ / N *
                ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)‖ ≤
          ‖∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q‖ *
            (((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ)) := by
        rw [← Finset.sum_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ γ₂ ∈ (apollonianSpinBall R₂).attach, _‖
            ≤ ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
                ∑ γ₂ ∈ (apollonianSpinBall R₂).attach, (1 : ℝ) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ₁ _ ↦
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ₂ _ ↦ ?_))
              have hw_nn : 0 ≤ gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) :=
                sectorRamp_nonneg _ _ _
              rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hw_nn (hatFuncFT_nonneg _))]
              calc gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) * hatFuncFT _
                  ≤ 1 * 1 := mul_le_mul (sectorRamp_le_one _ _ _) (hatFuncFT_le_one _)
                    (hatFuncFT_nonneg _) zero_le_one
                _ = 1 := one_mul 1
          _ = ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by
              simp
      calc Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) * ‖_‖
          ≤ Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) *
            (‖∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q‖ *
              (((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ))) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = B * Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by dsimp only [B]; ring
    · rw [norm_zero]; positivity
  rw [← Summable.tsum_finsetSum hsum_3]
  congr 1; ext xy
  by_cases hcop : Int.gcd xy.1 xy.2 = 1
  · rcases parityCoord_of_coprime_ne_zero hcop with h | h | h <;>
      simp [hcop, h]
  · simp [hcop]

/-- **Section 6 Coprime Major-Arc Approximation**:
approximates `majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumCop v₀ cCurv R₁ R₂ X) n`
pointwise in `n` by the three parity-class truncated singular series weighted by
`gaussProdArchWeight`. -/
theorem section6_majorArc_cop_approx (hKO : KontorovichOhBisectorCounting)
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    {cCurv R₁ R₂ X N K₀ : ℝ}
    (hcCurv : 0 < cCurv) (hR₂ : 0 ≤ R₂) (hX : 1 ≤ X) (hN : 0 < N) (hK₀ : 1 ≤ K₀)
    (hTX : Real.exp (R₁ + R₂) * X ^ 2 = N)
    {Q₀ : ℕ} (hQ₀ : 2 ≤ Q₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) (n : ℤ) :
    let C_v : ℝ := 12582912 * ∑ j : Fin 4, |(v₀ j : ℝ)|
    ‖majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumCop v₀ cCurv R₁ R₂ X) n -
      ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
        (∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q) *
          ((gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i n : ℝ) : ℂ)‖ ≤
      (4 ^ 8 * 64 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
        (Q₀ : ℝ) ^ 10 * K₀ ^ 2 * ((apollonianSpinBall R₁).card : ℝ) *
        Real.exp (hKO.Θ₀ * R₂) / Real.exp (R₁ + R₂) := by
  classical
  intro C_v
  have hX_pos : 0 < X := by linarith
  have hK₀_pos : 0 < K₀ := by linarith
  have hC_v_nn : 0 ≤ C_v := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  set c0 : ℝ := Real.pi / X ^ 2
  have hc0 : 0 < c0 := by positivity
  have hsum1 : Summable (fun m : ℤ ↦ Real.exp (-c0 * (m : ℝ) ^ 2)) := summable_exp_neg_sq hc0
  have hprod0 : Summable (fun xy : ℤ × ℤ ↦ Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) := by
    have hmul : (fun xy : ℤ × ℤ ↦ Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) =
        fun xy ↦ Real.exp (-c0 * (xy.1 : ℝ) ^ 2) * Real.exp (-c0 * (xy.2 : ℝ) ^ 2) := by
      ext xy; rw [← Real.exp_add]; congr 1; ring
    rw [hmul]
    exact hsum1.mul_of_nonneg hsum1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hmaj_eq := majorArcTerm_fareySpike_gaussProdExpSumCop_eq v₀ cCurv R₁ R₂ X hX_pos n
    Q₀ N K₀ hQ₀ hN hK₀_pos hdisj
  rw [hmaj_eq, section6_majorArc_cop_lhs_swap v₀ hX_pos hN hK₀_pos n,
    section6_majorArc_cop_rhs_swap v₀ hX_pos hN hK₀_pos n]
  -- Apply `section6_per_xy_equidist` term-by-term in `xy` and sum!
  let err_xy : ℤ × ℤ → ℝ := fun xy ↦
    Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
      (1 + ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2) *
      ((4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
        (Q₀ : ℝ) ^ 10 * K₀ ^ 2 * ((apollonianSpinBall R₁).card : ℝ) *
        Real.exp (hKO.Θ₀ * R₂) / N)
  have hper_xy : ∀ xy : ℤ × ℤ,
      ‖(if Int.gcd xy.1 xy.2 = 1 then
          ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
            ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
              ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) *
                ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                  hatFuncFT (K₀ / N *
                    ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
        else 0) -
        (if Int.gcd xy.1 xy.2 = 1 then
          ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
            ∑ q ∈ Finset.Ico 1 Q₀,
              apollonianLocalDensityFull0 v₀ (parityCoord xy.1 xy.2) n q *
                ∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                  ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                    hatFuncFT (K₀ / N *
                      ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                        (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
        else 0)‖ ≤ err_xy xy := by
    intro xy
    split_ifs with hcop
    · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [← Finset.sum_sub_distrib]
      have hq_bound : ‖∑ q ∈ Finset.Ico 1 Q₀,
          ((∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
              ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) *
                ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                  hatFuncFT (K₀ / N *
                    ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)) -
            apollonianLocalDensityFull0 v₀ (parityCoord xy.1 xy.2) n q *
              ∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                  hatFuncFT (K₀ / N *
                    ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ))‖ ≤
          (1 + ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2) *
            ((4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
              (Q₀ : ℝ) ^ 10 * K₀ * ((apollonianSpinBall R₁).card : ℝ) *
              Real.exp (hKO.Θ₀ * R₂)) := by
        set L_xy : ℝ := C_v * (2 / cCurv + 2 * Real.pi * K₀ *
          (4 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) + 1) / X ^ 2)
        have hL_le : 1 + L_xy ≤ (1 + C_v * (2 / cCurv + 30)) * K₀ *
            (1 + ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2) := by
          set r : ℝ := ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2
          have hr_nn : 0 ≤ r := by positivity
          have h1r : 1 ≤ 1 + r := by linarith
          have hK1r : 1 ≤ K₀ * (1 + r) := by nlinarith
          have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX
          have h1X2 : 1 / X ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hX2
          have hterm : 2 * Real.pi * K₀ * (4 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) + 1) / X ^ 2 ≤
              30 * K₀ * (1 + r) := by
            have hdecomp : 2 * Real.pi * K₀ * (4 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) + 1) / X ^ 2 =
                (8 * Real.pi) * K₀ * r + (2 * Real.pi) * K₀ * (1 / X ^ 2) := by
              dsimp only [r]; ring
            rw [hdecomp]
            have h8pi : 8 * Real.pi ≤ 30 := by linarith [Real.pi_lt_d2]
            have h2pi : 2 * Real.pi ≤ 30 := by linarith [Real.pi_lt_d2]
            have h1 : (8 * Real.pi) * K₀ * r ≤ 30 * K₀ * r := by
              have : 0 ≤ K₀ * r := by positivity
              nlinarith
            have h2 : (2 * Real.pi) * K₀ * (1 / X ^ 2) ≤ 30 * K₀ := by
              have h2a : (2 * Real.pi) * K₀ * (1 / X ^ 2) ≤ (2 * Real.pi) * K₀ * 1 :=
                mul_le_mul_of_nonneg_left h1X2 (by positivity)
              nlinarith
            linarith
          have h2c_le : 2 / cCurv ≤ (2 / cCurv) * K₀ * (1 + r) := by
            have h2c_nn : 0 ≤ 2 / cCurv := by positivity
            calc 2 / cCurv = (2 / cCurv) * 1 := (mul_one _).symm
              _ ≤ (2 / cCurv) * (K₀ * (1 + r)) := mul_le_mul_of_nonneg_left hK1r h2c_nn
              _ = (2 / cCurv) * K₀ * (1 + r) := by ring
          have hC_step : L_xy ≤ C_v * (2 / cCurv + 30) * K₀ * (1 + r) := by
            dsimp only [L_xy]
            calc C_v * (2 / cCurv + 2 * Real.pi * K₀ *
                    (4 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) + 1) / X ^ 2)
                ≤ C_v * ((2 / cCurv) * K₀ * (1 + r) + 30 * K₀ * (1 + r)) :=
                  mul_le_mul_of_nonneg_left (add_le_add h2c_le hterm) hC_v_nn
              _ = C_v * (2 / cCurv + 30) * K₀ * (1 + r) := by ring
          linarith
        calc ‖∑ q ∈ Finset.Ico 1 Q₀, _‖
            ≤ ∑ q ∈ Finset.Ico 1 Q₀, ‖_‖ := norm_sum_le _ _
          _ ≤ ∑ q ∈ Finset.Ico 1 Q₀,
                ((apollonianSpinBall R₁).card : ℝ) *
                  (((4 * q : ℝ) ^ 8) * (q : ℝ) * hKO.cMix * (1 + L_xy) *
                    Real.exp (hKO.Θ₀ * R₂)) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
              have : NeZero (4 * q) := ⟨by omega⟩
              have : Finite (varjuGammaBar (4 * q)) :=
                Finite.of_injective
                  (fun g : varjuGammaBar (4 * q) ↦
                    fun i : Fin 2 ↦ fun j : Fin 2 ↦ ((g.val.val i j).re, (g.val.val i j).im))
                  (fun g₁ g₂ h ↦ by
                    apply Subtype.ext; apply Subtype.ext; apply Matrix.ext; intro i j
                    have hij := congr_fun (congr_fun h i) j
                    simp only [Prod.mk.injEq] at hij
                    exact ZiMod.ext hij.1 hij.2)
              let : Fintype (varjuGammaBar (4 * q)) := Fintype.ofFinite _
              have hrep_ex : ∀ γ : varjuGammaBar (4 * q),
                  ∃ g : apollonianSpinGroup, apollonianSpinMod (4 * q) g = γ := fun γ ↦
                apollonianSpinMod_surjective (4 * q) γ
              let rep : varjuGammaBar (4 * q) → apollonianSpinGroup := fun γ ↦
                (hrep_ex γ).choose
              have hrep : ∀ γ, apollonianSpinMod (4 * q) (rep γ) = γ := fun γ ↦
                (hrep_ex γ).choose_spec
              have hdens := apollonianLocalDensityFull_parabolic_eq hdesc hq1 n xy.1 xy.2 hcop
                rep hrep
              rw [← hdens, Finset.mul_sum, ← Finset.sum_sub_distrib]
              calc ‖∑ γ₁ ∈ (apollonianSpinBall R₁).attach, _‖
                  ≤ ∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ‖_‖ := norm_sum_le _ _
                _ ≤ ∑ _γ₁ ∈ (apollonianSpinBall R₁).attach,
                      ((4 * q : ℝ) ^ 8) * (q : ℝ) * hKO.cMix * (1 + L_xy) *
                        Real.exp (hKO.Θ₀ * R₂) :=
                    Finset.sum_le_sum fun γ₁ _ ↦
                      section6_per_xy_equidist hKO hdesc hcCurv hR₂ hX_pos hN hK₀_pos hTX hq1
                        rep hrep γ₁ xy.1 xy.2 n
                _ = ((apollonianSpinBall R₁).card : ℝ) *
                      (((4 * q : ℝ) ^ 8) * (q : ℝ) * hKO.cMix * (1 + L_xy) *
                        Real.exp (hKO.Θ₀ * R₂)) := by simp
          _ ≤ ∑ _q ∈ Finset.Ico 1 Q₀,
                ((apollonianSpinBall R₁).card : ℝ) *
                  ((4 ^ 8 * (Q₀ : ℝ) ^ 9) * hKO.cMix *
                    ((1 + C_v * (2 / cCurv + 30)) * K₀ *
                      (1 + ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)) *
                    Real.exp (hKO.Θ₀ * R₂)) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              have hq_le : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hq).2.le
              have hpow : ((4 * q : ℝ) ^ 8) * (q : ℝ) ≤ 4 ^ 8 * (Q₀ : ℝ) ^ 9 := by
                have h1 : (q : ℝ) ^ 9 ≤ (Q₀ : ℝ) ^ 9 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le 9
                linarith [show ((4 * q : ℝ) ^ 8) * (q : ℝ) = 4 ^ 8 * (q : ℝ) ^ 9 by ring]
              have hL_nn : 0 ≤ 1 + L_xy := by dsimp only [L_xy]; positivity
              have hcMix_nn : 0 ≤ hKO.cMix := hKO.hcMix
              gcongr
          _ ≤ (1 + ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2) *
                ((4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
                  (Q₀ : ℝ) ^ 10 * K₀ * ((apollonianSpinBall R₁).card : ℝ) *
                  Real.exp (hKO.Θ₀ * R₂)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : ((Finset.Ico 1 Q₀).card : ℝ) ≤ (Q₀ : ℝ) := by
                have : (Finset.Ico 1 Q₀).card ≤ Q₀ := by simp
                exact_mod_cast this
              have hnn : 0 ≤ ((apollonianSpinBall R₁).card : ℝ) *
                  ((4 ^ 8 * (Q₀ : ℝ) ^ 9) * hKO.cMix *
                    ((1 + C_v * (2 / cCurv + 30)) * K₀ *
                      (1 + ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)) *
                    Real.exp (hKO.Θ₀ * R₂)) := by
                have := hKO.hcMix; positivity
              calc ((Finset.Ico 1 Q₀).card : ℝ) * _
                  ≤ (Q₀ : ℝ) * _ := mul_le_mul_of_nonneg_right hcard hnn
                _ = _ := by ring
      calc Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) * ‖_‖
          ≤ Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) *
              ((1 + ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2) *
                ((4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
                  (Q₀ : ℝ) ^ 10 * K₀ * ((apollonianSpinBall R₁).card : ℝ) *
                  Real.exp (hKO.Θ₀ * R₂))) :=
            mul_le_mul_of_nonneg_left hq_bound (by positivity)
        _ = err_xy xy := by dsimp only [err_xy]; ring
    · simp only [sub_self, norm_zero]
      dsimp only [err_xy]
      have := hKO.hcMix; positivity
  -- Combine with `gauss2D_weighted_tsum_le` and `X ^ 2 / N = 1 / exp (R₁ + R₂)`
  set c2 : ℝ := Real.pi / (2 * X ^ 2)
  have hc2 : 0 < c2 := by positivity
  have hsum_w : Summable (fun xy : ℤ × ℤ ↦
      Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
        (1 + ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)) := by
    have hs1 : Summable (fun m : ℤ ↦ Real.exp (-c2 * (m : ℝ) ^ 2)) := summable_exp_neg_sq hc2
    have hp2 : Summable (fun xy : ℤ × ℤ ↦
        Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) := by
      have hmul : (fun xy : ℤ × ℤ ↦ Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) =
          fun xy ↦ Real.exp (-c2 * (xy.1 : ℝ) ^ 2) * Real.exp (-c2 * (xy.2 : ℝ) ^ 2) := by
        ext xy; rw [← Real.exp_add]; congr 1; ring
      rw [hmul]
      exact hs1.mul_of_nonneg hs1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun xy ↦ ?_) (hp2.mul_left 2)
    set r : ℝ := ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2
    have hr : 0 ≤ r := by positivity
    have h1 : 1 + r ≤ 2 * Real.exp (Real.pi / 2 * r) := by
      have := Real.add_one_le_exp (Real.pi / 2 * r); have := Real.two_le_pi; nlinarith
    have hsp : Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) =
        Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * Real.exp (-(Real.pi / 2 * r)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c0, c2, r]; ring
    rw [hsp, mul_assoc]
    have hcan : Real.exp (-(Real.pi / 2 * r)) * (1 + r) ≤ 2 := by
      calc Real.exp (-(Real.pi / 2 * r)) * (1 + r)
          ≤ Real.exp (-(Real.pi / 2 * r)) * (2 * Real.exp (Real.pi / 2 * r)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 2 * (Real.exp (-(Real.pi / 2 * r)) * Real.exp (Real.pi / 2 * r)) := by ring
        _ = 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    calc Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
          (Real.exp (-(Real.pi / 2 * r)) * (1 + r))
        ≤ Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * 2 :=
          mul_le_mul_of_nonneg_left hcan (Real.exp_pos _).le
      _ = 2 * Real.exp (-c2 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := mul_comm _ _
  have hsum_err : Summable err_xy := hsum_w.mul_right _
  set termA : ℤ × ℤ → ℂ := fun xy ↦
    if Int.gcd xy.1 xy.2 = 1 then
      ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
        ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
          ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
            ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) *
            ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
              hatFuncFT (K₀ / N *
                ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
    else 0
  set termB : ℤ × ℤ → ℂ := fun xy ↦
    if Int.gcd xy.1 xy.2 = 1 then
      ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
        ∑ q ∈ Finset.Ico 1 Q₀,
          apollonianLocalDensityFull0 v₀ (parityCoord xy.1 xy.2) n q *
            ∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
              ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
    else 0
  have hdiff_sum : Summable (fun xy : ℤ × ℤ ↦ termA xy - termB xy) :=
    Summable.of_norm_bounded hsum_err hper_xy
  have hsum_A : Summable termA := by
    set B : ℝ := (K₀ / N) * (Q₀ : ℝ) ^ 2 *
      (((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ))
    refine Summable.of_norm_bounded (hprod0.mul_left B) fun xy ↦ ?_
    dsimp only [termA]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hinner : ‖∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
          ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
            ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) *
            ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
              hatFuncFT (K₀ / N *
                ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)‖ ≤
          (Q₀ : ℝ) ^ 2 * (((apollonianSpinBall R₁).card : ℝ) *
            ((apollonianSpinBall R₂).card : ℝ)) := by
        calc ‖∑ q ∈ Finset.Ico 1 Q₀, _‖
            ≤ ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
                ∑ γ₂ ∈ (apollonianSpinBall R₂).attach, (Q₀ : ℝ) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq ↦
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ₁ _ ↦
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ₂ _ ↦ ?_)))
              set m : ℤ := parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n
              have hw_nn : 0 ≤ gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) :=
                sectorRamp_nonneg _ _ _
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
                (mul_nonneg hw_nn (hatFuncFT_nonneg _))]
              have h1 : ‖ramanujanSum q m‖ ≤ (Q₀ : ℝ) :=
                (ramanujanSum_norm_le q m).trans
                  (by exact_mod_cast (Nat.totient_le q).trans (Finset.mem_Ico.mp hq).2.le)
              have h2 : gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                  hatFuncFT (K₀ / N * (m : ℝ)) ≤ 1 := by
                calc gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) * hatFuncFT (K₀ / N * (m : ℝ))
                    ≤ 1 * 1 := mul_le_mul (sectorRamp_le_one _ _ _) (hatFuncFT_le_one _)
                      (hatFuncFT_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              calc ‖ramanujanSum q m‖ * _ ≤ (Q₀ : ℝ) * 1 :=
                    mul_le_mul h1 h2 (mul_nonneg hw_nn (hatFuncFT_nonneg _)) (by positivity)
                _ = (Q₀ : ℝ) := mul_one _
          _ ≤ (Q₀ : ℝ) ^ 2 * (((apollonianSpinBall R₁).card : ℝ) *
                ((apollonianSpinBall R₂).card : ℝ)) := by
              simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
              have hcard : ((Finset.Ico 1 Q₀).card : ℝ) ≤ (Q₀ : ℝ) := by
                have : (Finset.Ico 1 Q₀).card ≤ Q₀ := by simp
                exact_mod_cast this
              have hnn : 0 ≤ ((apollonianSpinBall R₁).card : ℝ) *
                  (((apollonianSpinBall R₂).card : ℝ) * (Q₀ : ℝ)) := by positivity
              calc ((Finset.Ico 1 Q₀).card : ℝ) * _ ≤ (Q₀ : ℝ) * _ :=
                    mul_le_mul_of_nonneg_right hcard hnn
                _ = _ := by ring
      calc Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) * ‖_‖
          ≤ Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) * _ :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = B * Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by dsimp only [B]; ring
    · rw [norm_zero]; positivity
  have hsum_B : Summable termB := (hsum_A.sub hdiff_sum).congr fun xy ↦ by ring
  change ‖(∑' xy : ℤ × ℤ, termA xy) - (∑' xy : ℤ × ℤ, termB xy)‖ ≤ _
  rw [← hsum_A.tsum_sub hsum_B]
  calc ‖∑' xy : ℤ × ℤ, (termA xy - termB xy)‖
      ≤ ∑' xy : ℤ × ℤ, ‖termA xy - termB xy‖ := norm_tsum_le_tsum_norm hdiff_sum.norm
    _ ≤ ∑' xy : ℤ × ℤ, err_xy xy := hdiff_sum.norm.tsum_le_tsum hper_xy hsum_err
    _ = (∑' xy : ℤ × ℤ,
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
            (1 + ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)) *
          ((4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
            (Q₀ : ℝ) ^ 10 * K₀ ^ 2 * ((apollonianSpinBall R₁).card : ℝ) *
            Real.exp (hKO.Θ₀ * R₂) / N) := tsum_mul_right
    _ ≤ (64 * X ^ 2) *
          ((4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
            (Q₀ : ℝ) ^ 10 * K₀ ^ 2 * ((apollonianSpinBall R₁).card : ℝ) *
            Real.exp (hKO.Θ₀ * R₂) / N) := by
        have hnn : 0 ≤ (4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
            (Q₀ : ℝ) ^ 10 * K₀ ^ 2 * ((apollonianSpinBall R₁).card : ℝ) *
            Real.exp (hKO.Θ₀ * R₂) / N := by
          have := hKO.hcMix; positivity
        exact mul_le_mul_of_nonneg_right (gauss2D_weighted_tsum_le hX) hnn
    _ = (4 ^ 8 * 64 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
          (Q₀ : ℝ) ^ 10 * K₀ ^ 2 * ((apollonianSpinBall R₁).card : ℝ) *
          Real.exp (hKO.Θ₀ * R₂) / Real.exp (R₁ + R₂) := by
        set K : ℝ := (4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
          (Q₀ : ℝ) ^ 10 * K₀ ^ 2 * ((apollonianSpinBall R₁).card : ℝ) *
          Real.exp (hKO.Θ₀ * R₂)
        have hstep : ∀ k : ℝ, (64 * X ^ 2) * (k / N) = 64 * k / Real.exp (R₁ + R₂) := by
          intro k
          have hX2_ne : X ^ 2 ≠ 0 := (pow_pos hX_pos 2).ne'
          rw [← hTX]
          calc (64 * X ^ 2) * (k / (Real.exp (R₁ + R₂) * X ^ 2))
              = (64 * k / Real.exp (R₁ + R₂)) * (X ^ 2 / X ^ 2) := by ring
            _ = 64 * k / Real.exp (R₁ + R₂) := by rw [div_self hX2_ne, mul_one]
        rw [hstep K]; dsimp only [K]; ring

end Papers.arxiv_1205_4416
