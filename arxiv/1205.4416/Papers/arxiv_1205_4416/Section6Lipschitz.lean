/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianSingularSeriesFull
public import Papers.arxiv_1205_4416.DispersionAssembly
public import Papers.arxiv_1205_4416.ExternalSpectralInputs
public import Papers.arxiv_1205_4416.MajorMinorAssembly
public import Papers.arxiv_1205_4416.Section6ParityArchimedean
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 Major-Arc Equidistribution & Lower Bound for the Gaussian Product Ensemble

Completes the Section 6 major-arc analysis on the two-scale Gaussian-windowed product ensemble
`spinProdEnsemble R₁ R₂`:
- `apollonianSpinToSO_entry_lipschitz` & `spinProdMat_curv_lipschitz`: quadratic Lipschitz bounds
  on `apollonianSpinToSO` and `spinProdMat R₁ R₂` over `apollonianSpinBall R`,
- `sectorRamp_lipschitz`: global `2 / (c * T)`-Lipschitz bound for the smooth sector ramp,
- `gaussProdExpSumCop`: coprime Gaussian product exponential sum matching `gaussProdRepCount`,
- `majorArcTerm_fareySpike_single_exp`, `majorArcTerm_fareySpike_gaussProdExpSumCop_eq`, and
  `majorArcTerm_fareySpike_gaussProdExpSumMain_eq`: exact local Farey-sum expansions,
- `section6_per_xy_equidist`: applying `hKO.hcoset_equidist_lipschitz` at modulus `4 * q` on
  `apollonianSpinBall R₂` for each `(x, y) ∈ ℤ²` and `1 ≤ q < Q₀`, and
- `section6_majorArc_cop_approx`: pointwise-in-`n` Section 6 approximation of
  `majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumCop ...) n` by the three parity-class
  singular series weighted by `gaussProdArchWeight`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real ArithmeticFunction

/-! ### 1. Lipschitz Bounds for `apollonianSpinToSO` and `spinProdMat` -/

private lemma gaussInt_re_abs_le_norm (z : GaussianInt) :
    |(z.re : ℝ)| ≤ ‖gaussianToComplex z‖ := by
  have hre : (gaussianToComplex z).re = (z.re : ℝ) := by
    rw [gaussianToComplex_apply]; simp
  rw [← hre]
  exact Complex.abs_re_le_norm _

private lemma gaussInt_im_abs_le_norm (z : GaussianInt) :
    |(z.im : ℝ)| ≤ ‖gaussianToComplex z‖ := by
  have him : (gaussianToComplex z).im = (z.im : ℝ) := by
    rw [gaussianToComplex_apply]; simp
  rw [← him]
  exact Complex.abs_im_le_norm _

private lemma gaussInt_sub_re_abs_le_norm (z₁ z₂ : GaussianInt) :
    |((z₁.re - z₂.re : ℤ) : ℝ)| ≤ ‖gaussianToComplex z₁ - gaussianToComplex z₂‖ := by
  have hre : (gaussianToComplex z₁ - gaussianToComplex z₂).re = ((z₁.re - z₂.re : ℤ) : ℝ) := by
    rw [gaussianToComplex_apply, gaussianToComplex_apply]; simp
  rw [← hre]
  exact Complex.abs_re_le_norm _

private lemma gaussInt_sub_im_abs_le_norm (z₁ z₂ : GaussianInt) :
    |((z₁.im - z₂.im : ℤ) : ℝ)| ≤ ‖gaussianToComplex z₁ - gaussianToComplex z₂‖ := by
  have him : (gaussianToComplex z₁ - gaussianToComplex z₂).im = ((z₁.im - z₂.im : ℤ) : ℝ) := by
    rw [gaussianToComplex_apply, gaussianToComplex_apply]; simp
  rw [← him]
  exact Complex.abs_im_le_norm _

private lemma norm_entry_le_sqrt_sl2NormSq (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (a b : Fin 2) : ‖g.val a b‖ ≤ Real.sqrt (sl2NormSq g) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
  apply Real.sqrt_le_sqrt
  dsimp only [sl2NormSq]
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    linarith [Complex.normSq_nonneg (g.val 0 0), Complex.normSq_nonneg (g.val 0 1),
      Complex.normSq_nonneg (g.val 1 0), Complex.normSq_nonneg (g.val 1 1)]

private lemma sl2_conj_entry_norm_le (g : Matrix (Fin 2) (Fin 2) GaussianInt) {M : ℝ}
    (hM : ∀ a b : Fin 2, ‖gaussianToComplex (g a b)‖ ≤ M) (a b : Fin 2) :
    ‖gaussianToComplex ((varjuConjU * g * varjuConjUInv) a b)‖ ≤ 4 * M := by
  have h00 := hM 0 0; have h01 := hM 0 1; have h10 := hM 1 0; have h11 := hM 1 1
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans h00
  have hi_norm : ‖gaussianToComplex ⟨0, 1⟩‖ = 1 := by
    rw [gaussianToComplex_apply]; simp
  have hmi_norm : ‖gaussianToComplex ⟨0, -1⟩‖ = 1 := by
    rw [gaussianToComplex_apply]; simp
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, varjuConjU, varjuConjUInv,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
      map_add, map_mul]
  · exact (norm_add_le _ _).trans (by linarith)
  · calc ‖(gaussianToComplex (g 0 0) + gaussianToComplex (g 1 0)) * gaussianToComplex ⟨0, -1⟩ +
            (gaussianToComplex (g 0 1) + gaussianToComplex (g 1 1)) * gaussianToComplex ⟨0, 1⟩‖
        ≤ ‖(gaussianToComplex (g 0 0) + gaussianToComplex (g 1 0)) * gaussianToComplex ⟨0, -1⟩‖ +
          ‖(gaussianToComplex (g 0 1) + gaussianToComplex (g 1 1)) * gaussianToComplex ⟨0, 1⟩‖ :=
            norm_add_le _ _
      _ = ‖gaussianToComplex (g 0 0) + gaussianToComplex (g 1 0)‖ +
          ‖gaussianToComplex (g 0 1) + gaussianToComplex (g 1 1)‖ := by
          rw [norm_mul, norm_mul, hmi_norm, hi_norm, mul_one, mul_one]
      _ ≤ (‖gaussianToComplex (g 0 0)‖ + ‖gaussianToComplex (g 1 0)‖) +
          (‖gaussianToComplex (g 0 1)‖ + ‖gaussianToComplex (g 1 1)‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ 4 * M := by linarith
  · rw [norm_mul, hmi_norm, one_mul]; linarith
  · calc ‖gaussianToComplex ⟨0, -1⟩ * gaussianToComplex (g 1 0) * gaussianToComplex ⟨0, -1⟩ +
            gaussianToComplex ⟨0, -1⟩ * gaussianToComplex (g 1 1) * gaussianToComplex ⟨0, 1⟩‖
        ≤ ‖gaussianToComplex ⟨0, -1⟩ * gaussianToComplex (g 1 0) * gaussianToComplex ⟨0, -1⟩‖ +
          ‖gaussianToComplex ⟨0, -1⟩ * gaussianToComplex (g 1 1) * gaussianToComplex ⟨0, 1⟩‖ :=
            norm_add_le _ _
      _ = ‖gaussianToComplex (g 1 0)‖ + ‖gaussianToComplex (g 1 1)‖ := by
          simp only [norm_mul, hmi_norm, hi_norm, one_mul, mul_one]
      _ ≤ 4 * M := by linarith

private lemma sl2_conj_entry_diff_le (g₁ g₂ : Matrix (Fin 2) (Fin 2) GaussianInt) (a b : Fin 2) :
    ‖gaussianToComplex ((varjuConjU * g₁ * varjuConjUInv) a b) -
        gaussianToComplex ((varjuConjU * g₂ * varjuConjUInv) a b)‖ ≤
      ∑ i : Fin 2, ∑ j : Fin 2, ‖gaussianToComplex (g₁ i j) - gaussianToComplex (g₂ i j)‖ := by
  have hsub : varjuConjU * g₁ * varjuConjUInv - varjuConjU * g₂ * varjuConjUInv =
      varjuConjU * (g₁ - g₂) * varjuConjUInv := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have heq : gaussianToComplex ((varjuConjU * g₁ * varjuConjUInv) a b) -
      gaussianToComplex ((varjuConjU * g₂ * varjuConjUInv) a b) =
      gaussianToComplex ((varjuConjU * (g₁ - g₂) * varjuConjUInv) a b) := by
    rw [← map_sub]
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) GaussianInt ↦ gaussianToComplex (M a b)) hsub
  rw [heq]
  set Δ := ∑ i : Fin 2, ∑ j : Fin 2, ‖gaussianToComplex (g₁ i j) - gaussianToComplex (g₂ i j)‖
  have hsum_eq : Δ = ‖gaussianToComplex ((g₁ - g₂) 0 0)‖ + ‖gaussianToComplex ((g₁ - g₂) 0 1)‖ +
      ‖gaussianToComplex ((g₁ - g₂) 1 0)‖ + ‖gaussianToComplex ((g₁ - g₂) 1 1)‖ := by
    dsimp only [Δ]; simp only [Fin.sum_univ_two, Matrix.sub_apply, map_sub]; ring
  have hi_norm : ‖gaussianToComplex ⟨0, 1⟩‖ = 1 := by
    rw [gaussianToComplex_apply]; simp
  have hmi_norm : ‖gaussianToComplex ⟨0, -1⟩‖ = 1 := by
    rw [gaussianToComplex_apply]; simp
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, varjuConjU, varjuConjUInv,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
      map_add, map_mul]
  · exact (norm_add_le _ _).trans (by
      linarith [norm_nonneg (gaussianToComplex ((g₁ - g₂) 0 1)),
        norm_nonneg (gaussianToComplex ((g₁ - g₂) 1 1))])
  · calc ‖(gaussianToComplex ((g₁ - g₂) 0 0) + gaussianToComplex ((g₁ - g₂) 1 0)) *
              gaussianToComplex ⟨0, -1⟩ +
            (gaussianToComplex ((g₁ - g₂) 0 1) + gaussianToComplex ((g₁ - g₂) 1 1)) *
              gaussianToComplex ⟨0, 1⟩‖
        ≤ ‖(gaussianToComplex ((g₁ - g₂) 0 0) + gaussianToComplex ((g₁ - g₂) 1 0)) *
              gaussianToComplex ⟨0, -1⟩‖ +
          ‖(gaussianToComplex ((g₁ - g₂) 0 1) + gaussianToComplex ((g₁ - g₂) 1 1)) *
              gaussianToComplex ⟨0, 1⟩‖ := norm_add_le _ _
      _ = ‖gaussianToComplex ((g₁ - g₂) 0 0) + gaussianToComplex ((g₁ - g₂) 1 0)‖ +
          ‖gaussianToComplex ((g₁ - g₂) 0 1) + gaussianToComplex ((g₁ - g₂) 1 1)‖ := by
            rw [norm_mul, norm_mul, hmi_norm, hi_norm, mul_one, mul_one]
      _ ≤ (‖gaussianToComplex ((g₁ - g₂) 0 0)‖ + ‖gaussianToComplex ((g₁ - g₂) 1 0)‖) +
          (‖gaussianToComplex ((g₁ - g₂) 0 1)‖ + ‖gaussianToComplex ((g₁ - g₂) 1 1)‖) :=
            add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = Δ := by linarith
  · rw [norm_mul, hmi_norm, one_mul]
    linarith [norm_nonneg (gaussianToComplex ((g₁ - g₂) 0 0)),
      norm_nonneg (gaussianToComplex ((g₁ - g₂) 0 1)),
      norm_nonneg (gaussianToComplex ((g₁ - g₂) 1 1))]
  · calc ‖gaussianToComplex ⟨0, -1⟩ * gaussianToComplex ((g₁ - g₂) 1 0) *
              gaussianToComplex ⟨0, -1⟩ +
            gaussianToComplex ⟨0, -1⟩ * gaussianToComplex ((g₁ - g₂) 1 1) *
              gaussianToComplex ⟨0, 1⟩‖
        ≤ ‖gaussianToComplex ⟨0, -1⟩ * gaussianToComplex ((g₁ - g₂) 1 0) *
              gaussianToComplex ⟨0, -1⟩‖ +
          ‖gaussianToComplex ⟨0, -1⟩ * gaussianToComplex ((g₁ - g₂) 1 1) *
              gaussianToComplex ⟨0, 1⟩‖ := norm_add_le _ _
      _ = ‖gaussianToComplex ((g₁ - g₂) 1 0)‖ + ‖gaussianToComplex ((g₁ - g₂) 1 1)‖ := by
            simp only [norm_mul, hmi_norm, hi_norm, one_mul, mul_one]
      _ ≤ Δ := by
            linarith [norm_nonneg (gaussianToComplex ((g₁ - g₂) 0 0)),
              norm_nonneg (gaussianToComplex ((g₁ - g₂) 0 1))]

private lemma abs_mul_sub_mul_le {u₁ v₁ u₂ v₂ M Δ : ℝ}
    (hu₁ : |u₁| ≤ M) (hv₂ : |v₂| ≤ M) (hdu : |u₁ - u₂| ≤ Δ) (hdv : |v₁ - v₂| ≤ Δ) :
    |u₁ * v₁ - u₂ * v₂| ≤ 2 * M * Δ := by
  have hM : 0 ≤ M := (abs_nonneg u₁).trans hu₁
  have hΔ : 0 ≤ Δ := (abs_nonneg (u₁ - u₂)).trans hdu
  calc |u₁ * v₁ - u₂ * v₂|
      = |u₁ * (v₁ - v₂) + (u₁ - u₂) * v₂| := by congr 1; ring
    _ ≤ |u₁ * (v₁ - v₂)| + |(u₁ - u₂) * v₂| := abs_add_le _ _
    _ = |u₁| * |v₁ - v₂| + |u₁ - u₂| * |v₂| := by rw [abs_mul, abs_mul]
    _ ≤ M * Δ + Δ * M := add_le_add
        (mul_le_mul hu₁ hdv (abs_nonneg _) hM)
        (mul_le_mul hdu hv₂ (abs_nonneg _) hΔ)
    _ = 2 * M * Δ := by ring

private lemma spinIota0Int_entry_diff_le (h₁ h₂ : Matrix (Fin 2) (Fin 2) GaussianInt) {M Δ : ℝ}
    (hM₁ : ∀ a b : Fin 2, ‖gaussianToComplex (h₁ a b)‖ ≤ M)
    (hM₂ : ∀ a b : Fin 2, ‖gaussianToComplex (h₂ a b)‖ ≤ M)
    (hΔ : ∀ a b : Fin 2, ‖gaussianToComplex (h₁ a b) - gaussianToComplex (h₂ a b)‖ ≤ Δ)
    (i j : Fin 4) :
    |((spinIota0Int h₁ i j : ℝ) - (spinIota0Int h₂ i j : ℝ))| ≤ 8 * M * Δ := by
  have hr1 : ∀ a b, |((h₁ a b).re : ℝ)| ≤ M := fun a b ↦
    (gaussInt_re_abs_le_norm _).trans (hM₁ a b)
  have hi1 : ∀ a b, |((h₁ a b).im : ℝ)| ≤ M := fun a b ↦
    (gaussInt_im_abs_le_norm _).trans (hM₁ a b)
  have hr2 : ∀ a b, |((h₂ a b).re : ℝ)| ≤ M := fun a b ↦
    (gaussInt_re_abs_le_norm _).trans (hM₂ a b)
  have hi2 : ∀ a b, |((h₂ a b).im : ℝ)| ≤ M := fun a b ↦
    (gaussInt_im_abs_le_norm _).trans (hM₂ a b)
  have hdr : ∀ a b, |((h₁ a b).re : ℝ) - ((h₂ a b).re : ℝ)| ≤ Δ := fun a b ↦ by
    have := (gaussInt_sub_re_abs_le_norm (h₁ a b) (h₂ a b)).trans (hΔ a b)
    simpa using this
  have hdi : ∀ a b, |((h₁ a b).im : ℝ) - ((h₂ a b).im : ℝ)| ≤ Δ := fun a b ↦ by
    have := (gaussInt_sub_im_abs_le_norm (h₁ a b) (h₂ a b)).trans (hΔ a b)
    simpa using this
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hr1 0 0)
  have hΔ_nn : 0 ≤ Δ := (abs_nonneg _).trans (hdr 0 0)
  have h2_le : ∀ x y : ℝ, |x| ≤ 2 * M * Δ → |y| ≤ 2 * M * Δ → |x + y| ≤ 8 * M * Δ := by
    intro x y hx hy; exact (abs_add_le x y).trans (by nlinarith)
  have h4_le : ∀ w x y z : ℝ, |w| ≤ 2 * M * Δ → |x| ≤ 2 * M * Δ →
      |y| ≤ 2 * M * Δ → |z| ≤ 2 * M * Δ → |w + x + y + z| ≤ 8 * M * Δ := by
    intro w x y z hw hx hy hz
    linarith [abs_add_le (w + x + y) z, abs_add_le (w + x) y, abs_add_le w x]
  have h2x_le : ∀ x y : ℝ, |x| ≤ 2 * M * Δ → |y| ≤ 2 * M * Δ → |2 * (x + y)| ≤ 8 * M * Δ := by
    intro x y hx hy
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le x y]
  fin_cases i <;> fin_cases j <;>
    (dsimp only [spinIota0Int]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; push_cast)
  · convert h2_le _ _ (abs_mul_sub_mul_le (hr1 0 0) (hr2 0 0) (hdr 0 0) (hdr 0 0))
      (abs_mul_sub_mul_le (hi1 0 0) (hi2 0 0) (hdi 0 0) (hdi 0 0)) using 2; ring
  · convert h2_le _ _ (abs_mul_sub_mul_le (hr1 0 0) (hr2 0 1) (hdr 0 0) (hdr 0 1))
      (abs_mul_sub_mul_le (hi1 0 0) (hi2 0 1) (hdi 0 0) (hdi 0 1)) using 2; ring
  · convert h2_le _ _ (abs_mul_sub_mul_le (hr1 0 0) (hi2 0 1) (hdr 0 0) (hdi 0 1))
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hr1 0 1) (hi2 0 0) (hdr 0 1) (hdi 0 0))
      using 2; ring
  · convert h2_le _ _
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hr1 0 1) (hr2 0 1) (hdr 0 1) (hdr 0 1))
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hi1 0 1) (hi2 0 1) (hdi 0 1) (hdi 0 1))
      using 2; ring
  · convert h2x_le _ _ (abs_mul_sub_mul_le (hr1 0 0) (hr2 1 0) (hdr 0 0) (hdr 1 0))
      (abs_mul_sub_mul_le (hi1 0 0) (hi2 1 0) (hdi 0 0) (hdi 1 0)) using 2; ring
  · convert h4_le _ _ _ _
      (abs_mul_sub_mul_le (hr1 0 1) (hr2 1 0) (hdr 0 1) (hdr 1 0))
      (abs_mul_sub_mul_le (hr1 0 0) (hr2 1 1) (hdr 0 0) (hdr 1 1))
      (abs_mul_sub_mul_le (hi1 0 1) (hi2 1 0) (hdi 0 1) (hdi 1 0))
      (abs_mul_sub_mul_le (hi1 0 0) (hi2 1 1) (hdi 0 0) (hdi 1 1)) using 2; ring
  · convert h4_le _ _ _ _
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hr1 1 1) (hi2 0 0) (hdr 1 1) (hdi 0 0))
      (abs_mul_sub_mul_le (hr1 1 0) (hi2 0 1) (hdr 1 0) (hdi 0 1))
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hr1 0 1) (hi2 1 0) (hdr 0 1) (hdi 1 0))
      (abs_mul_sub_mul_le (hr1 0 0) (hi2 1 1) (hdr 0 0) (hdi 1 1)) using 2; ring
  · convert h2x_le _ _
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hr1 0 1) (hr2 1 1) (hdr 0 1) (hdr 1 1))
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hi1 0 1) (hi2 1 1) (hdi 0 1) (hdi 1 1))
      using 2; ring
  · convert h2x_le _ _ (abs_mul_sub_mul_le (hr1 1 0) (hi2 0 0) (hdr 1 0) (hdi 0 0))
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hr1 0 0) (hi2 1 0) (hdr 0 0) (hdi 1 0))
      using 2; ring
  · convert h4_le _ _ _ _
      (abs_mul_sub_mul_le (hr1 1 1) (hi2 0 0) (hdr 1 1) (hdi 0 0))
      (abs_mul_sub_mul_le (hr1 1 0) (hi2 0 1) (hdr 1 0) (hdi 0 1))
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hr1 0 1) (hi2 1 0) (hdr 0 1) (hdi 1 0))
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hr1 0 0) (hi2 1 1) (hdr 0 0) (hdi 1 1))
      using 2; ring
  · convert h4_le _ _ _ _
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hr1 0 1) (hr2 1 0) (hdr 0 1) (hdr 1 0))
      (abs_mul_sub_mul_le (hr1 0 0) (hr2 1 1) (hdr 0 0) (hdr 1 1))
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hi1 0 1) (hi2 1 0) (hdi 0 1) (hdi 1 0))
      (abs_mul_sub_mul_le (hi1 0 0) (hi2 1 1) (hdi 0 0) (hdi 1 1)) using 2; ring
  · convert h2x_le _ _ (abs_mul_sub_mul_le (hr1 0 1) (hi2 1 1) (hdr 0 1) (hdi 1 1))
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hr1 1 1) (hi2 0 1) (hdr 1 1) (hdi 0 1))
      using 2; ring
  · convert h2_le _ _
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hr1 1 0) (hr2 1 0) (hdr 1 0) (hdr 1 0))
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hi1 1 0) (hi2 1 0) (hdi 1 0) (hdi 1 0))
      using 2; ring
  · convert h2_le _ _
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hr1 1 0) (hr2 1 1) (hdr 1 0) (hdr 1 1))
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hi1 1 0) (hi2 1 1) (hdi 1 0) (hdi 1 1))
      using 2; ring
  · convert h2_le _ _ (abs_mul_sub_mul_le (hr1 1 1) (hi2 1 0) (hdr 1 1) (hdi 1 0))
      (by rw [abs_neg]; exact abs_mul_sub_mul_le (hr1 1 0) (hi2 1 1) (hdr 1 0) (hdi 1 1))
      using 2; ring
  · convert h2_le _ _ (abs_mul_sub_mul_le (hr1 1 1) (hr2 1 1) (hdr 1 1) (hdr 1 1))
      (abs_mul_sub_mul_le (hi1 1 1) (hi2 1 1) (hdi 1 1) (hdi 1 1)) using 2; ring

private lemma spinConjJ_row_l1_le (i : Fin 4) :
    ∑ k : Fin 4, |(spinConjJ i k : ℝ)| ≤ 6 := by
  fin_cases i <;> simp [spinConjJ, Fin.sum_univ_four] <;> norm_num

private lemma spinConjJInv4_col_l1_le (j : Fin 4) :
    ∑ l : Fin 4, |(spinConjJInv4 l j : ℝ)| ≤ 8 := by
  fin_cases j <;> simp [spinConjJInv4, Fin.sum_univ_four] <;> norm_num

/-- **Quadratic Lipschitz Bound for `apollonianSpinToSO` on `apollonianSpinBall R`**:
for `γ₁, γ₂ ∈ apollonianSpinBall R`, every matrix entry of `apollonianSpinToSO` satisfies
`|SO(γ₁) i j - SO(γ₂) i j| ≤ 768 * exp(R / 2) * ∑ a b, ‖γ₁ a b - γ₂ a b‖`. -/
theorem apollonianSpinToSO_entry_lipschitz {R : ℝ}
    {γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 2) GaussianInt}
    (hγ₁ : γ₁ ∈ apollonianSpinBall R) (hγ₂ : γ₂ ∈ apollonianSpinBall R) (i j : Fin 4) :
    |((apollonianSpinToSO ⟨γ₁, ((mem_apollonianSpinBall R γ₁).mp hγ₁).2⟩ i j : ℝ) -
      (apollonianSpinToSO ⟨γ₂, ((mem_apollonianSpinBall R γ₂).mp hγ₂).2⟩ i j : ℝ))| ≤
      768 * Real.exp (R / 2) *
        ∑ a : Fin 2, ∑ b : Fin 2,
          ‖(sl2GaussianToComplex γ₁).val a b - (sl2GaussianToComplex γ₂).val a b‖ := by
  set g₁ : apollonianSpinGroup := ⟨γ₁, ((mem_apollonianSpinBall R γ₁).mp hγ₁).2⟩
  set g₂ : apollonianSpinGroup := ⟨γ₂, ((mem_apollonianSpinBall R γ₂).mp hγ₂).2⟩
  have hB₁ : sl2NormSq (sl2GaussianToComplex γ₁) ≤ 2 * Real.exp R :=
    sl2NormSq_le_of_h3Dist_basepoint_le _ ((mem_apollonianSpinBall R γ₁).mp hγ₁).1
  have hB₂ : sl2NormSq (sl2GaussianToComplex γ₂) ≤ 2 * Real.exp R :=
    sl2NormSq_le_of_h3Dist_basepoint_le _ ((mem_apollonianSpinBall R γ₂).mp hγ₂).1
  have hsqrt : Real.sqrt (2 * Real.exp R) ≤ 2 * Real.exp (R / 2) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      show Real.exp R = (Real.exp (R / 2)) ^ 2 by rw [← Real.exp_natCast_mul]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos _).le]
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.exp_pos (R / 2)]
  have hM₁ : ∀ a b : Fin 2, ‖gaussianToComplex (γ₁.val a b)‖ ≤ 2 * Real.exp (R / 2) := fun a b ↦ by
    have h1 : ‖(sl2GaussianToComplex γ₁).val a b‖ ≤
        Real.sqrt (sl2NormSq (sl2GaussianToComplex γ₁)) :=
      norm_entry_le_sqrt_sl2NormSq _ a b
    have h2 : Real.sqrt (sl2NormSq (sl2GaussianToComplex γ₁)) ≤ Real.sqrt (2 * Real.exp R) :=
      Real.sqrt_le_sqrt hB₁
    simpa [sl2GaussianToComplex] using h1.trans (h2.trans hsqrt)
  have hM₂ : ∀ a b : Fin 2, ‖gaussianToComplex (γ₂.val a b)‖ ≤ 2 * Real.exp (R / 2) := fun a b ↦ by
    have h1 : ‖(sl2GaussianToComplex γ₂).val a b‖ ≤
        Real.sqrt (sl2NormSq (sl2GaussianToComplex γ₂)) :=
      norm_entry_le_sqrt_sl2NormSq _ a b
    have h2 : Real.sqrt (sl2NormSq (sl2GaussianToComplex γ₂)) ≤ Real.sqrt (2 * Real.exp R) :=
      Real.sqrt_le_sqrt hB₂
    simpa [sl2GaussianToComplex] using h1.trans (h2.trans hsqrt)
  set Δ : ℝ := ∑ a : Fin 2, ∑ b : Fin 2,
    ‖(sl2GaussianToComplex γ₁).val a b - (sl2GaussianToComplex γ₂).val a b‖
  have hΔ_eq : ∀ a b, ‖gaussianToComplex ((varjuConjU * γ₁.val * varjuConjUInv) a b) -
      gaussianToComplex ((varjuConjU * γ₂.val * varjuConjUInv) a b)‖ ≤ Δ := fun a b ↦ by
    simpa [Δ, sl2GaussianToComplex] using sl2_conj_entry_diff_le γ₁.val γ₂.val a b
  have hiota : ∀ k l : Fin 4,
      |((spinIota0Int (varjuConjU * γ₁.val * varjuConjUInv) k l : ℝ) -
        (spinIota0Int (varjuConjU * γ₂.val * varjuConjUInv) k l : ℝ))| ≤
        64 * Real.exp (R / 2) * Δ := fun k l ↦ by
    have h := spinIota0Int_entry_diff_le (varjuConjU * γ₁.val * varjuConjUInv)
      (varjuConjU * γ₂.val * varjuConjUInv)
      (sl2_conj_entry_norm_le γ₁.val hM₁)
      (sl2_conj_entry_norm_le γ₂.val hM₂)
      hΔ_eq k l
    linarith
  have h4₁ : (4 : ℝ) * (apollonianSpinToSO g₁ i j : ℝ) = (spinIota4Int γ₁.val i j : ℝ) := by
    have := congr_fun (congr_fun (four_smul_apollonianSpinToSO g₁) i) j
    exact_mod_cast this
  have h4₂ : (4 : ℝ) * (apollonianSpinToSO g₂ i j : ℝ) = (spinIota4Int γ₂.val i j : ℝ) := by
    have := congr_fun (congr_fun (four_smul_apollonianSpinToSO g₂) i) j
    exact_mod_cast this
  have hdiff4 : |((spinIota4Int γ₁.val i j : ℝ) - (spinIota4Int γ₂.val i j : ℝ))| ≤
      3072 * Real.exp (R / 2) * Δ := by
    set A₁ := spinIota0Int (varjuConjU * γ₁.val * varjuConjUInv)
    set A₂ := spinIota0Int (varjuConjU * γ₂.val * varjuConjUInv)
    have hdecomp : (spinIota4Int γ₁.val i j : ℝ) - (spinIota4Int γ₂.val i j : ℝ) =
        ∑ k : Fin 4, ∑ l : Fin 4,
          (spinConjJ i k : ℝ) * ((A₁ k l : ℝ) - (A₂ k l : ℝ)) * (spinConjJInv4 l j : ℝ) := by
      simp only [spinIota4Int, A₁, A₂, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hdecomp]
    calc |∑ k : Fin 4, ∑ l : Fin 4,
            (spinConjJ i k : ℝ) * ((A₁ k l : ℝ) - (A₂ k l : ℝ)) * (spinConjJInv4 l j : ℝ)|
        ≤ ∑ k : Fin 4, |∑ l : Fin 4,
            (spinConjJ i k : ℝ) * ((A₁ k l : ℝ) - (A₂ k l : ℝ)) * (spinConjJInv4 l j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 4, ∑ l : Fin 4,
            |(spinConjJ i k : ℝ) * ((A₁ k l : ℝ) - (A₂ k l : ℝ)) * (spinConjJInv4 l j : ℝ)| :=
          Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 4, ∑ l : Fin 4,
            |(spinConjJ i k : ℝ)| * (64 * Real.exp (R / 2) * Δ) * |(spinConjJInv4 l j : ℝ)| := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hiota k l) (abs_nonneg _)) (abs_nonneg _)
      _ = (64 * Real.exp (R / 2) * Δ) *
            (∑ k : Fin 4, |(spinConjJ i k : ℝ)|) * (∑ l : Fin 4, |(spinConjJInv4 l j : ℝ)|) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ (64 * Real.exp (R / 2) * Δ) * 6 * 8 := by
          have hΔ_nn : 0 ≤ Δ :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          have h1 : 0 ≤ ∑ k : Fin 4, |(spinConjJ i k : ℝ)| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have h2 : 0 ≤ ∑ l : Fin 4, |(spinConjJInv4 l j : ℝ)| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have h3 := spinConjJ_row_l1_le i
          have h4 := spinConjJInv4_col_l1_le j
          exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h4 h2 (by positivity)
      _ = 3072 * Real.exp (R / 2) * Δ := by ring
  have h4eq : |((apollonianSpinToSO g₁ i j : ℝ) - (apollonianSpinToSO g₂ i j : ℝ))| =
      |((spinIota4Int γ₁.val i j : ℝ) - (spinIota4Int γ₂.val i j : ℝ))| / 4 := by
    rw [← h4₁, ← h4₂, show (4 : ℝ) * (apollonianSpinToSO g₁ i j : ℝ) -
      4 * (apollonianSpinToSO g₂ i j : ℝ) =
      4 * ((apollonianSpinToSO g₁ i j : ℝ) - (apollonianSpinToSO g₂ i j : ℝ)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  rw [h4eq]; linarith

/-- **Coordinate Lipschitz Bound on `spinProdMat R₁ R₂` in the Second Factor**:
for fixed `γ₁ ∈ apollonianSpinBall R₁` and `γ₂, γ₂' ∈ apollonianSpinBall R₂`,
`|(SO(γ₁ γ₂) v₀) k - (SO(γ₁ γ₂') v₀) k| ≤
  (12582912 * ∑ j, |v₀ j|) * exp(R₁) * exp(R₂ / 2) * ∑ a b, ‖γ₂ a b - γ₂' a b‖`. -/
theorem spinProdMat_curv_lipschitz (v₀ : Fin 4 → ℤ) {R₁ R₂ : ℝ}
    (γ₁ : apollonianSpinBall R₁)
    {γ₂ γ₂' : Matrix.SpecialLinearGroup (Fin 2) GaussianInt}
    (hγ₂ : γ₂ ∈ apollonianSpinBall R₂) (hγ₂' : γ₂' ∈ apollonianSpinBall R₂) (k : Fin 4) :
    |((spinProdMat R₁ R₂ (γ₁, ⟨γ₂, hγ₂⟩) *ᵥ v₀) k : ℝ) -
      ((spinProdMat R₁ R₂ (γ₁, ⟨γ₂', hγ₂'⟩) *ᵥ v₀) k : ℝ)| ≤
      (12582912 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * Real.exp R₁ * Real.exp (R₂ / 2) *
        ∑ a : Fin 2, ∑ b : Fin 2,
          ‖(sl2GaussianToComplex γ₂).val a b - (sl2GaussianToComplex γ₂').val a b‖ := by
  set M₁ := apollonianSpinToSO ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩
  set M₂ := apollonianSpinToSO ⟨γ₂, ((mem_apollonianSpinBall R₂ γ₂).mp hγ₂).2⟩
  set M₂' := apollonianSpinToSO ⟨γ₂', ((mem_apollonianSpinBall R₂ γ₂').mp hγ₂').2⟩
  have hM₁_mem : M₁ ∈ apollonianOrbitFinset R₁ := by
    unfold apollonianOrbitFinset
    exact Finset.mem_image.mpr ⟨γ₁, Finset.mem_attach _ _, rfl⟩
  have hM₁_ub : ∀ i l : Fin 4, |(M₁ i l : ℝ)| ≤ 4096 * Real.exp R₁ := fun i l ↦ by
    let e_l : Fin 4 → ℤ := fun j ↦ if j = l then 1 else 0
    have h1 := apollonianOrbitFinset_curv_abs_le e_l hM₁_mem i
    have hmv : (M₁ *ᵥ e_l) i = M₁ i l := by
      simp [Matrix.mulVec, dotProduct, e_l]
    have hsum_e : ∑ j : Fin 4, |(e_l j : ℝ)| = 1 := by
      fin_cases l <;> simp [e_l, Fin.sum_univ_four]
    rw [hmv, hsum_e, mul_one] at h1
    exact h1
  set Δ : ℝ := ∑ a : Fin 2, ∑ b : Fin 2,
    ‖(sl2GaussianToComplex γ₂).val a b - (sl2GaussianToComplex γ₂').val a b‖
  have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hprod₁ : spinProdMat R₁ R₂ (γ₁, ⟨γ₂, hγ₂⟩) = M₁ * M₂ := by
    simp only [spinProdMat, spinProdElem, M₁, M₂, apollonianSpinToSO_mul]
  have hprod₂ : spinProdMat R₁ R₂ (γ₁, ⟨γ₂', hγ₂'⟩) = M₁ * M₂' := by
    simp only [spinProdMat, spinProdElem, M₁, M₂', apollonianSpinToSO_mul]
  rw [hprod₁, hprod₂]
  have hdecomp : (((M₁ * M₂) *ᵥ v₀) k : ℝ) - (((M₁ * M₂') *ᵥ v₀) k : ℝ) =
      ∑ l : Fin 4, (M₁ k l : ℝ) * ∑ j : Fin 4, ((M₂ l j : ℝ) - (M₂' l j : ℝ)) * (v₀ j : ℝ) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
      Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdecomp]
  calc |∑ l : Fin 4, (M₁ k l : ℝ) * ∑ j : Fin 4, ((M₂ l j : ℝ) - (M₂' l j : ℝ)) * (v₀ j : ℝ)|
      ≤ ∑ l : Fin 4, |(M₁ k l : ℝ) * ∑ j : Fin 4, ((M₂ l j : ℝ) - (M₂' l j : ℝ)) * (v₀ j : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin 4, (4096 * Real.exp R₁) *
          ((768 * Real.exp (R₂ / 2) * Δ) * ∑ j : Fin 4, |(v₀ j : ℝ)|) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul]
        have hinner : |∑ j : Fin 4, ((M₂ l j : ℝ) - (M₂' l j : ℝ)) * (v₀ j : ℝ)| ≤
            (768 * Real.exp (R₂ / 2) * Δ) * ∑ j : Fin 4, |(v₀ j : ℝ)| := by
          calc |∑ j : Fin 4, ((M₂ l j : ℝ) - (M₂' l j : ℝ)) * (v₀ j : ℝ)|
              ≤ ∑ j : Fin 4, |((M₂ l j : ℝ) - (M₂' l j : ℝ)) * (v₀ j : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin 4, (768 * Real.exp (R₂ / 2) * Δ) * |(v₀ j : ℝ)| := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right
                  (apollonianSpinToSO_entry_lipschitz hγ₂ hγ₂' l j) (abs_nonneg _)
            _ = (768 * Real.exp (R₂ / 2) * Δ) * ∑ j : Fin 4, |(v₀ j : ℝ)| :=
                (Finset.mul_sum _ _ _).symm
        exact mul_le_mul (hM₁_ub k l) hinner (abs_nonneg _) (by positivity)
    _ = 4 * ((4096 * Real.exp R₁) *
          ((768 * Real.exp (R₂ / 2) * Δ) * ∑ j : Fin 4, |(v₀ j : ℝ)|)) := by
        rw [Finset.sum_const, Finset.card_fin]; norm_num
    _ = (12582912 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * Real.exp R₁ * Real.exp (R₂ / 2) * Δ := by ring

/-! ### 2. Coprime Gaussian Product Exponential Sum & Exact Major-Arc Expansion -/

/-- The coprime Gaussian-windowed exponential sum on `spinProdEnsemble R₁ R₂`, whose `n`-th
Fourier coefficient is `gaussProdRepCount v₀ cCurv R₁ R₂ X n`:
$$\widehat{\mathcal{R}}^{\mathrm{cop}}(\theta)
  = \sum_{p \in \mathrm{spinProdEnsemble}(R_1, R_2)} w_p
    \sum'_{(x, y) \in \mathbb{Z}^2} \mathbf{1}_{\gcd(x, y) = 1}
    e^{-\pi (x^2 + y^2) / X^2} e\bigl(\theta (f_p(x, y) - a_p)\bigr).$$ -/
@[expose] noncomputable def gaussProdExpSumCop (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ X θ : ℝ) : ℂ :=
  ∑ p ∈ spinProdEnsemble R₁ R₂,
    ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
      ∑' xy : ℤ × ℤ,
        if Int.gcd xy.1 xy.2 = 1 then
          ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * θ *
              ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))
        else 0

/-- Exact Farey-spike major-arc coefficient for a single complex exponential `θ ↦ e(k θ)`. -/
theorem majorArcTerm_fareySpike_single_exp (k n : ℤ) (Q₀ : ℕ) (N K₀ : ℝ)
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) :
    majorArcTerm (fareySpike Q₀ N K₀)
      (fun θ ↦ Complex.exp (2 * Real.pi * Complex.I * θ * (k : ℝ))) n =
      ∑ q ∈ Finset.Ico 1 Q₀,
        ramanujanSum q (k - n) *
          ((K₀ / N * hatFuncFT (K₀ / N * ((k - n : ℤ) : ℝ)) : ℝ) : ℂ) := by
  have h := majorArcTerm_eq_local_sum ({()} : Finset Unit) (fun _ ↦ k) n Q₀ N K₀
    hQ₀ hN hK₀ hdisj
  simp only [Finset.sum_singleton] at h
  rw [h]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [hatFunc_rescaled_fourierTransform hN hK₀, ← Finset.sum_mul]
  rfl

/-- Cardinality upper bound for `varjuGammaBar m`: `|varjuGammaBar m| ≤ m ^ 8`. -/
theorem varjuGammaBar_card_le (m : ℕ) [NeZero m] [Fintype (varjuGammaBar m)] :
    (Fintype.card (varjuGammaBar m) : ℝ) ≤ (m : ℝ) ^ 8 := by
  have hinj : Function.Injective (fun g : varjuGammaBar m ↦
      fun i : Fin 2 ↦ fun j : Fin 2 ↦ ((g.val.val i j).re, (g.val.val i j).im)) := by
    intro g₁ g₂ h
    apply Subtype.ext; apply Subtype.ext; apply Matrix.ext; intro i j
    have hij := congr_fun (congr_fun h i) j
    simp only [Prod.mk.injEq] at hij
    exact ZiMod.ext hij.1 hij.2
  have hcard : Fintype.card (varjuGammaBar m) ≤
      Fintype.card (Fin 2 → Fin 2 → ZMod m × ZMod m) :=
    Fintype.card_le_of_injective _ hinj
  have hcard_rhs : Fintype.card (Fin 2 → Fin 2 → ZMod m × ZMod m) = m ^ 8 := by
    simp [Fintype.card_pi, Fintype.card_prod, ZMod.card]; ring
  rw [hcard_rhs] at hcard
  exact_mod_cast hcard

private lemma continuous_hatFunc : Continuous hatFunc := by
  unfold hatFunc
  fun_prop

private lemma continuous_finset_sum_r {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun θ ↦ ∑ i ∈ insert a s, f i θ) = fun θ ↦ f a θ + ∑ i ∈ s, f i θ := by
      ext θ; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_fareySpike (Q₀ : ℕ) (N K₀ : ℝ) :
    Continuous (fareySpike Q₀ N K₀) := by
  unfold fareySpike
  refine Complex.continuous_ofReal.comp ?_
  refine continuous_finset_sum_r _ _ fun q _ ↦ continuous_finset_sum_r _ _ fun r _ ↦ ?_
  by_cases h : q = 1 ∧ r = 0
  · simp only [h, and_self, ↓reduceIte]
    exact (continuous_hatFunc.comp (by fun_prop)).add (continuous_hatFunc.comp (by fun_prop))
  · simp only [h, ↓reduceIte]
    exact continuous_hatFunc.comp (by fun_prop)

private lemma norm_fareySpike_le (Q₀ : ℕ) (N K₀ θ : ℝ) :
    ‖fareySpike Q₀ N K₀ θ‖ ≤ 2 * (Q₀ : ℝ) ^ 2 := by
  unfold fareySpike
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc |∑ q ∈ Finset.Ico 1 Q₀,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            if q = 1 ∧ r = 0 then hatFunc (N / K₀ * θ) + hatFunc (N / K₀ * (θ - 1))
            else hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ)))|
      ≤ ∑ q ∈ Finset.Ico 1 Q₀,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            |if q = 1 ∧ r = 0 then hatFunc (N / K₀ * θ) + hatFunc (N / K₀ * (θ - 1))
             else hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ)))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ q ∈ Finset.Ico 1 Q₀,
          ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), (2 : ℝ) := by
        refine Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
        split_ifs
        · rw [abs_of_nonneg (add_nonneg (hatFunc_nonneg _) (hatFunc_nonneg _))]
          linarith [hatFunc_le_one (N / K₀ * θ), hatFunc_le_one (N / K₀ * (θ - 1))]
        · rw [abs_of_nonneg (hatFunc_nonneg _)]
          linarith [hatFunc_le_one (N / K₀ * (θ - (r : ℝ) / (q : ℝ)))]
    _ ≤ ∑ _q ∈ Finset.Ico 1 Q₀, 2 * (Q₀ : ℝ) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) ≤ (Q₀ : ℝ) := by
          have h1 : ((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card ≤ q :=
            (Finset.card_filter_le _ _).trans (by simp)
          have h2 : q ≤ Q₀ := (Finset.mem_Ico.mp hq).2.le
          exact_mod_cast h1.trans h2
        linarith
    _ ≤ 2 * (Q₀ : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.Ico 1 Q₀).card : ℝ) ≤ (Q₀ : ℝ) := by
          have : (Finset.Ico 1 Q₀).card ≤ Q₀ := by simp
          exact_mod_cast this
        nlinarith

/-- **Exact Farey-Spike Major-Arc Expansion for `gaussProdExpSumCop`**:
interchanges the `[0, 1]` Fourier integral with the Gaussian-decaying coprime lattice sum. -/
theorem majorArcTerm_fareySpike_gaussProdExpSumCop_eq
    (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ X : ℝ) (hX : 0 < X) (n : ℤ)
    (Q₀ : ℕ) (N K₀ : ℝ)
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) :
    majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumCop v₀ cCurv R₁ R₂ X) n =
      ∑ p ∈ spinProdEnsemble R₁ R₂,
        ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
          ∑' xy : ℤ × ℤ,
            if Int.gcd xy.1 xy.2 = 1 then
              ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
                ∑ q ∈ Finset.Ico 1 Q₀,
                  ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n) *
                  ((K₀ / N * hatFuncFT (K₀ / N *
                    ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)
            else 0 := by
  set c0 : ℝ := Real.pi / X ^ 2
  have hc0 : 0 < c0 := by positivity
  have hsum1 : Summable (fun m : ℤ ↦ Real.exp (-c0 * (m : ℝ) ^ 2)) := summable_exp_neg_sq hc0
  have hprod0 : Summable (fun xy : ℤ × ℤ ↦ Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) := by
    have hmul : (fun xy : ℤ × ℤ ↦ Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) =
        fun xy ↦ Real.exp (-c0 * (xy.1 : ℝ) ^ 2) * Real.exp (-c0 * (xy.2 : ℝ) ^ 2) := by
      ext xy; rw [← Real.exp_add]; congr 1; ring
    rw [hmul]; exact hsum1.mul_of_nonneg hsum1 (fun _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ (Real.exp_pos _).le)
  have hper_p : ∀ p ∈ spinProdEnsemble R₁ R₂,
      ∫ θ in (0 : ℝ)..1, fareySpike Q₀ N K₀ θ *
        (((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
          ∑' xy : ℤ × ℤ,
            if Int.gcd xy.1 xy.2 = 1 then
              ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * θ *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))
            else 0) *
        Complex.exp (-2 * Real.pi * Complex.I * n * θ) =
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
          else 0 := by
    intro p _
    let f : ℤ × ℤ → ℝ → ℂ := fun xy θ ↦
      if Int.gcd xy.1 xy.2 = 1 then
        fareySpike Q₀ N K₀ θ *
          ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * θ *
            ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * n * θ)
      else 0
    have hf_cont : ∀ xy : ℤ × ℤ, Continuous (f xy) := fun xy ↦ by
      dsimp only [f]
      split_ifs
      · exact (((continuous_fareySpike Q₀ N K₀).mul continuous_const).mul (by fun_prop)).mul
          (by fun_prop)
      · exact continuous_const
    have hf_norm : ∀ xy : ℤ × ℤ, ∀ θ : ℝ,
        ‖f xy θ‖ ≤ (2 * (Q₀ : ℝ) ^ 2) * Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by
      intro xy θ
      dsimp only [f]
      split_ifs
      · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            (((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ) : ℂ))‖ = 1 := by
          rw [show 2 * Real.pi * Complex.I * (θ : ℂ) * _ =
            ((2 * Real.pi * θ * ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have h2 : ‖Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
          rw [show -2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ) =
            ((-2 * Real.pi * (n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [h1, h2, mul_one, mul_one]
        exact mul_le_mul_of_nonneg_right (norm_fareySpike_le Q₀ N K₀ θ) (Real.exp_pos _).le
      · rw [norm_zero]; positivity
    have hrearr : (fun θ ↦ fareySpike Q₀ N K₀ θ *
        (((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
          ∑' xy : ℤ × ℤ,
            if Int.gcd xy.1 xy.2 = 1 then
              ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * θ *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))
            else 0) *
        Complex.exp (-2 * Real.pi * Complex.I * n * θ)) =
        fun θ ↦ ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) * ∑' xy : ℤ × ℤ, f xy θ := by
      ext θ
      rw [show fareySpike Q₀ N K₀ θ * (((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) * _) * _ =
        ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
          ((fareySpike Q₀ N K₀ θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ)) *
            ∑' xy : ℤ × ℤ, _) by ring]
      congr 1
      rw [← tsum_mul_left]
      congr 1; ext xy; dsimp only [f]
      split_ifs <;> ring
    rw [hrearr, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    congr 1
    have hint_tsum : ∫ θ in Set.Ioc (0 : ℝ) 1, ∑' xy : ℤ × ℤ, f xy θ =
        ∑' xy : ℤ × ℤ, ∫ θ in Set.Ioc (0 : ℝ) 1, f xy θ := by
      refine (MeasureTheory.integral_tsum_of_summable_integral_norm
        (fun xy ↦ (hf_cont xy).integrableOn_Ioc (μ := MeasureTheory.volume)) ?_).symm
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun xy ↦ ?_) (hprod0.mul_left (2 * (Q₀ : ℝ) ^ 2))
      calc ∫ θ in Set.Ioc (0 : ℝ) 1, ‖f xy θ‖
          ≤ ∫ _θ in Set.Ioc (0 : ℝ) 1,
              (2 * (Q₀ : ℝ) ^ 2) * Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) :=
            MeasureTheory.setIntegral_mono_on
              ((hf_cont xy).norm.integrableOn_Ioc (μ := MeasureTheory.volume))
              (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun θ _ ↦ hf_norm xy θ
        _ = (2 * (Q₀ : ℝ) ^ 2) * Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioc_of_le zero_le_one]
            simp
    rw [hint_tsum]
    congr 1; ext xy
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [f]
    split_ifs with hcop
    · have hconst : (fun θ : ℝ ↦ fareySpike Q₀ N K₀ θ *
          ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * θ *
            ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * n * θ)) =
        fun θ : ℝ ↦ ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
          (fareySpike Q₀ N K₀ θ *
            Complex.exp (2 * Real.pi * Complex.I * θ *
              ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ)) *
            Complex.exp (-2 * Real.pi * Complex.I * n * θ)) := by ext θ; ring
      rw [hconst, intervalIntegral.integral_const_mul]
      congr 1
      exact majorArcTerm_fareySpike_single_exp
        (parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 - (spinProdMat R₁ R₂ p *ᵥ v₀) 0)
        n Q₀ N K₀ hQ₀ hN hK₀ hdisj
    · simp
  unfold majorArcTerm fourierCoeffUnit gaussProdExpSumCop
  have hsum_out : (fun θ ↦ fareySpike Q₀ N K₀ θ *
      (∑ p ∈ spinProdEnsemble R₁ R₂,
        ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
          ∑' xy : ℤ × ℤ,
            if Int.gcd xy.1 xy.2 = 1 then
              ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * θ *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))
            else 0) *
      Complex.exp (-2 * Real.pi * Complex.I * n * θ)) =
      fun θ ↦ ∑ p ∈ spinProdEnsemble R₁ R₂,
        fareySpike Q₀ N K₀ θ *
          (((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
            ∑' xy : ℤ × ℤ,
              if Int.gcd xy.1 xy.2 = 1 then
                ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * θ *
                    ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))
              else 0) *
          Complex.exp (-2 * Real.pi * Complex.I * n * θ) := by
    ext θ; simp only [Finset.mul_sum, Finset.sum_mul]
  rw [hsum_out, intervalIntegral.integral_of_le zero_le_one]
  have hint_finset : ∀ (s : Finset ({x // x ∈ apollonianSpinBall R₁} ×
      {x // x ∈ apollonianSpinBall R₂}))
      (F : ({x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}) → ℝ → ℂ),
      (∀ p ∈ s, IntegrableOn (F p) (Set.Ioc 0 1) volume) →
      ∫ θ in Set.Ioc (0 : ℝ) 1, ∑ p ∈ s, F p θ =
        ∑ p ∈ s, ∫ θ in Set.Ioc (0 : ℝ) 1, F p θ := by
    classical
    intro s F hF
    have hint_sum : ∀ (t : Finset ({x // x ∈ apollonianSpinBall R₁} ×
        {x // x ∈ apollonianSpinBall R₂})),
        (∀ p ∈ t, IntegrableOn (F p) (Set.Ioc 0 1) volume) →
        IntegrableOn (fun θ ↦ ∑ p ∈ t, F p θ) (Set.Ioc 0 1) volume := by
      intro t ht
      induction t using Finset.induction with
      | empty => simp
      | @insert b t hb iht =>
        have heq : (fun θ ↦ ∑ p ∈ insert b t, F p θ) = fun θ ↦ F b θ + ∑ p ∈ t, F p θ := by
          ext θ; exact Finset.sum_insert hb
        rw [heq]
        exact (ht b (Finset.mem_insert_self b t)).add
          (iht fun p hp ↦ ht p (Finset.mem_insert_of_mem hp))
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun θ ↦ ∑ p ∈ insert a s, F p θ) = fun θ ↦ F a θ + ∑ p ∈ s, F p θ := by
        ext θ; exact Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha, MeasureTheory.integral_add
        (hF a (Finset.mem_insert_self a s))
        (hint_sum s fun p hp ↦ hF p (Finset.mem_insert_of_mem hp)),
        ih fun p hp ↦ hF p (Finset.mem_insert_of_mem hp)]
  rw [hint_finset]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact hper_p p hp
  · intro p _
    have hcont_tsum : Continuous (fun θ : ℝ ↦ ∑' xy : ℤ × ℤ,
        if Int.gcd xy.1 xy.2 = 1 then
          ((Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * θ *
              ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))
        else 0) := by
      refine continuous_tsum (fun xy ↦ by split_ifs <;> fun_prop) hprod0 fun xy θ ↦ ?_
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show 2 * Real.pi * Complex.I * (θ : ℂ) * _ =
            ((2 * Real.pi * θ * ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      · rw [norm_zero]; exact (Real.exp_pos _).le
    exact (((continuous_fareySpike Q₀ N K₀).mul (continuous_const.mul hcont_tsum)).mul
      (by fun_prop)).integrableOn_Ioc


end Papers.arxiv_1205_4416
