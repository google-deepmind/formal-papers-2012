module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, Artur Sahakian, "On the
   convergence of multiple Fourier series of functions of bounded partial generalized
   variation", arXiv:1210.4440v1, https://arxiv.org/abs/1210.4440v1. Original paper copyright (c)
   2012 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MultipleFourier.LambdaConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1210_4440.CounterexampleKernel
public import Papers.arxiv_1210_4440.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# 2D Half-Period Pairing and Symmetry Folding for $\gamma_n = n / \log^2(n + 20)$

This module develops the 2D half-period pairing estimate and $[0, \pi]^2$ symmetry-folding
machinery under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for the
counterexample weight $\gamma_n := n / \log^2(n + 20)$:

* Rectangular second differences (`rectDiff`) and 2D $\Gamma$-variation on $[0, \pi]^2$
  (`BoundedVarOnPi2D`).
* The 2D half-period pairing estimate (`abs_doubleIntegral_paired_le`).
* The $[0, \pi]^2$ symmetry-folded function (`vec2`, `foldedFunction`), its vanishing at the
  origin (`foldedFunction_zero`), continuity (`continuous_foldedFunction`), representation of the
  rectangular Fourier partial sum at $0$ (`rectFourierPartialSum_zero_eq_folded`), and partial and
  mixed variation bounds (`foldedFunction_var₀`, `foldedFunction_var₁`, `foldedFunction_var₀₁`).
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset MeasureTheory LambdaVariation MultipleFourier
open scoped ENNReal

/-! ## Rectangular Differences and 2D Half-Period Pairing Bounds -/

/-- The rectangular second difference
$\Delta_{x_0, y_0}^{x_1, y_1} G := (G(x_1, y_1) - G(x_0, y_1)) - (G(x_1, y_0) - G(x_0, y_0))$. -/
def rectDiff (G : ℝ → ℝ → ℝ) (x₀ x₁ y₀ y₁ : ℝ) : ℝ :=
  (G x₁ y₁ - G x₀ y₁) - (G x₁ y₀ - G x₀ y₀)

theorem rectDiff_def (G : ℝ → ℝ → ℝ) (x₀ x₁ y₀ y₁ : ℝ) :
    rectDiff G x₀ x₁ y₀ y₁ = (G x₁ y₁ - G x₀ y₁) - (G x₁ y₀ - G x₀ y₀) := by rfl

/-- Boundedness of the 1D partial and 2D mixed $\Gamma$-variations of $G$ over all nonoverlapping
families in $[0, \pi]$ and $[0, \pi]^2$. -/
def BoundedVarOnPi2D (G : ℝ → ℝ → ℝ) (V₀ V₁ V₀₁ : ℝ) : Prop :=
  (∀ y ∈ Set.Icc 0 Real.pi, BoundedVarOnPi1D (fun x ↦ G x y) V₀) ∧
  (∀ x ∈ Set.Icc 0 Real.pi, BoundedVarOnPi1D (G x) V₁) ∧
  (∀ (m n : ℕ) (a b : Fin m → ℝ) (c d : Fin n → ℝ),
    IsHalfPeriodFamily m a b → IsHalfPeriodFamily n c d →
    (∑ k : Fin m, ∑ l : Fin n,
      |rectDiff G (a k) (b k) (c l) (d l)| /
        (gammaLog20 (k.val + 1) * gammaLog20 (l.val + 1))) ≤ V₀₁)

theorem boundedVarOnPi2D_def (G : ℝ → ℝ → ℝ) (V₀ V₁ V₀₁ : ℝ) :
    BoundedVarOnPi2D G V₀ V₁ V₀₁ ↔
      (∀ y ∈ Set.Icc 0 Real.pi, BoundedVarOnPi1D (fun x ↦ G x y) V₀) ∧
      (∀ x ∈ Set.Icc 0 Real.pi, BoundedVarOnPi1D (G x) V₁) ∧
      (∀ (m n : ℕ) (a b : Fin m → ℝ) (c d : Fin n → ℝ),
        IsHalfPeriodFamily m a b → IsHalfPeriodFamily n c d →
        (∑ k : Fin m, ∑ l : Fin n,
          |rectDiff G (a k) (b k) (c l) (d l)| /
            (gammaLog20 (k.val + 1) * gammaLog20 (l.val + 1))) ≤ V₀₁) := by rfl

private def pairedTerm2D (G : ℝ → ℝ → ℝ) (N₀ N₁ J r s : ℕ) (u₀ u₁ : ℝ) : ℝ :=
  pairedTerm1D (fun x ↦ G x (gridPt N₁ (2 * (J + 1 + s)) + u₁)) N₀ J r u₀ *
    dirichletDenomInv (gridPt N₁ (2 * (J + 1 + s)) + u₁) -
  pairedTerm1D (fun x ↦ G x (gridPt N₁ (2 * (J + 1 + s) - 1) + u₁)) N₀ J r u₀ *
    dirichletDenomInv (gridPt N₁ (2 * (J + 1 + s) - 1) + u₁)

private theorem pairedTerm2D_abs_le (G : ℝ → ℝ → ℝ) (a₀ b₀ a₁ b₁ MG : ℝ)
    (hKb₀ : 0 < dirichletDenomInv b₀) (hKb₁ : 0 < dirichletDenomInv b₁)
    (hΔK₀ : 0 ≤ dirichletDenomInv a₀ - dirichletDenomInv b₀)
    (hΔK₁ : 0 ≤ dirichletDenomInv a₁ - dirichletDenomInv b₁) (hG_bd : |G a₀ a₁| ≤ MG) :
    |(G b₀ b₁ * dirichletDenomInv b₀ - G a₀ b₁ * dirichletDenomInv a₀) *
          dirichletDenomInv b₁ -
        (G b₀ a₁ * dirichletDenomInv b₀ - G a₀ a₁ * dirichletDenomInv a₀) *
          dirichletDenomInv a₁| ≤
      |rectDiff G a₀ b₀ a₁ b₁| * dirichletDenomInv b₀ * dirichletDenomInv b₁ +
        |G b₀ a₁ - G a₀ a₁| * dirichletDenomInv b₀ * (dirichletDenomInv a₁ - dirichletDenomInv b₁) +
        |G a₀ b₁ - G a₀ a₁| * (dirichletDenomInv a₀ - dirichletDenomInv b₀) * dirichletDenomInv b₁ +
        MG * (dirichletDenomInv a₀ - dirichletDenomInv b₀) *
          (dirichletDenomInv a₁ - dirichletDenomInv b₁) := by
  set K₀ := dirichletDenomInv b₀; set K₁ := dirichletDenomInv b₁
  set Δ₀ := dirichletDenomInv a₀ - K₀; set Δ₁ := dirichletDenomInv a₁ - K₁
  rw [show (G b₀ b₁ * K₀ - G a₀ b₁ * dirichletDenomInv a₀) * K₁ -
      (G b₀ a₁ * K₀ - G a₀ a₁ * dirichletDenomInv a₀) * dirichletDenomInv a₁ =
    (rectDiff G a₀ b₀ a₁ b₁ * K₀ * K₁ - (G b₀ a₁ - G a₀ a₁) * K₀ * Δ₁) -
      (G a₀ b₁ - G a₀ a₁) * Δ₀ * K₁ + G a₀ a₁ * Δ₀ * Δ₁ by dsimp [rectDiff]; ring]
  have h1 := abs_add_le ((rectDiff G a₀ b₀ a₁ b₁ * K₀ * K₁ - (G b₀ a₁ - G a₀ a₁) * K₀ * Δ₁) -
    (G a₀ b₁ - G a₀ a₁) * Δ₀ * K₁) (G a₀ a₁ * Δ₀ * Δ₁)
  have h2 := abs_sub (rectDiff G a₀ b₀ a₁ b₁ * K₀ * K₁ - (G b₀ a₁ - G a₀ a₁) * K₀ * Δ₁)
    ((G a₀ b₁ - G a₀ a₁) * Δ₀ * K₁)
  have h3 := abs_sub (rectDiff G a₀ b₀ a₁ b₁ * K₀ * K₁) ((G b₀ a₁ - G a₀ a₁) * K₀ * Δ₁)
  simp only [abs_mul, abs_of_pos hKb₀, abs_of_pos hKb₁, abs_of_nonneg hΔK₀,
    abs_of_nonneg hΔK₁] at h1 h2 h3
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG_bd hΔK₀) hΔK₁]

private theorem doubleIntegral_paired_eq (N₀ N₁ J : ℕ) (hN₀ : 1 ≤ N₀) (hN₁ : 1 ≤ N₁)
    (hJM₀ : J ≤ (N₀ - 1) / 2) (hJM₁ : J ≤ (N₁ - 1) / 2)
    {G : ℝ → ℝ → ℝ} (hG : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2)) :
    (∫ x in gridPt N₀ (2 * J + 1)..gridPt N₀ (2 * ((N₀ - 1) / 2) + 1),
      ∫ y in gridPt N₁ (2 * J + 1)..gridPt N₁ (2 * ((N₁ - 1) / 2) + 1),
        G x y * dirichletKernel N₀ x * dirichletKernel N₁ y) =
    ∫ u₀ in (0 : ℝ)..(Real.pi / ((N₀ : ℝ) + 1 / 2)),
      ∫ u₁ in (0 : ℝ)..(Real.pi / ((N₁ : ℝ) + 1 / 2)),
        Real.sin (((N₀ : ℝ) + 1 / 2) * u₀) * Real.sin (((N₁ : ℝ) + 1 / 2) * u₁) *
          ∑ r ∈ Finset.range ((N₀ - 1) / 2 - J),
            ∑ s ∈ Finset.range ((N₁ - 1) / 2 - J), pairedTerm2D G N₀ N₁ J r s u₀ u₁ := by
  let M₀ := (N₀ - 1) / 2; let M₁ := (N₁ - 1) / 2; let m₀ := M₀ - J; let m₁ := M₁ - J
  let h₀ := Real.pi / ((N₀ : ℝ) + 1 / 2); let h₁ := Real.pi / ((N₁ : ℝ) + 1 / 2)
  have ⟨hh₀_pos, hh₁_pos⟩ : 0 < h₀ ∧ 0 < h₁ := ⟨by positivity, by positivity⟩
  have hBE₀ : gridPt N₀ (2 * J + 1) ≤ gridPt N₀ (2 * M₀ + 1) := gridPt_mono N₀ (by omega)
  have hBE₁ : gridPt N₁ (2 * J + 1) ≤ gridPt N₁ (2 * M₁ + 1) := gridPt_mono N₁ (by omega)
  have hcont_F : Continuous (fun p : ℝ × ℝ ↦
      G p.1 p.2 * dirichletKernel N₀ p.1 * dirichletKernel N₁ p.2) :=
    (hG.mul ((continuous_dirichletKernel N₀).comp continuous_fst)).mul
      ((continuous_dirichletKernel N₁).comp continuous_snd)
  let term₀ : ℕ → ℝ → ℝ → ℝ := fun r u₀ y ↦ pairedTerm1D (fun x ↦ G x y) N₀ J r u₀
  let S_sw := Set.Icc (gridPt N₁ (2 * J + 1)) (gridPt N₁ (2 * M₁ + 1)) ×ˢ Set.Icc 0 h₀
  have hcont_swap2 : ContinuousOn (fun p : ℝ × ℝ ↦
      (Real.sin (((N₀ : ℝ) + 1 / 2) * p.2) *
        ∑ r ∈ Finset.range m₀, term₀ r p.2 p.1) * dirichletKernel N₁ p.1) S_sw := by
    refine ContinuousOn.mul ((Real.continuous_sin.comp
      (continuous_const.mul continuous_snd)).continuousOn.mul
      (continuousOn_sum (Finset.range m₀) fun r hr ↦ ?_))
      ((continuous_dirichletKernel N₁).comp continuous_fst).continuousOn
    have hr_lt : r < m₀ := Finset.mem_range.mp hr; let p := J + 1 + r
    have hGsw : ∀ k : ℕ, ContinuousOn (fun q : ℝ × ℝ ↦ G (gridPt N₀ k + q.2) q.1) S_sw :=
      fun _ ↦ (hG.comp ((continuous_const.add continuous_snd).prodMk continuous_fst)).continuousOn
    dsimp [term₀]; simp_rw [pairedTerm1D_def]
    exact ((hGsw (2 * p)).mul ((continuousOn_dirichletDenomInv_shift N₀ (2 * p) (by omega)
      (by omega)).comp (continuousOn_snd (s := S_sw)) fun _ hp ↦ hp.2)).sub
      ((hGsw (2 * p - 1)).mul ((continuousOn_dirichletDenomInv_shift N₀ (2 * p - 1) (by omega)
        (by omega)).comp (continuousOn_snd (s := S_sw)) fun _ hp ↦ hp.2))
  rw [intervalIntegral_swap_of_continuousOn hBE₀ hBE₁ hcont_F.continuousOn,
    show (∫ y in gridPt N₁ (2 * J + 1)..gridPt N₁ (2 * M₁ + 1),
        ∫ x in gridPt N₀ (2 * J + 1)..gridPt N₀ (2 * M₀ + 1),
          G x y * dirichletKernel N₀ x * dirichletKernel N₁ y) =
      ∫ y in gridPt N₁ (2 * J + 1)..gridPt N₁ (2 * M₁ + 1),
        ∫ u₀ in (0 : ℝ)..h₀, (Real.sin (((N₀ : ℝ) + 1 / 2) * u₀) *
          ∑ r ∈ Finset.range m₀, term₀ r u₀ y) * dirichletKernel N₁ y from
      intervalIntegral.integral_congr fun y _ ↦ by
        have hix := intervalIntegral_paired_eq N₀ J hN₀ hJM₀
          (hG.comp (continuous_id.prodMk (continuous_const (y := y))))
        dsimp [M₀, m₀, h₀] at hix
        rw [intervalIntegral.integral_mul_const, hix, ← intervalIntegral.integral_mul_const]; rfl,
    intervalIntegral_swap_of_continuousOn hBE₁ hh₀_pos.le hcont_swap2]
  refine intervalIntegral.integral_congr fun u₀ _ ↦ ?_
  have hcont_term₀ : ∀ r : ℕ, Continuous (fun y : ℝ ↦ term₀ r u₀ y) := fun r ↦ by
    dsimp [term₀]; simp_rw [pairedTerm1D_def]
    exact ((hG.comp (continuous_const.prodMk continuous_id)).mul continuous_const).sub
      ((hG.comp (continuous_const.prodMk continuous_id)).mul continuous_const)
  have hrew1 : (∫ y in gridPt N₁ (2 * J + 1)..gridPt N₁ (2 * M₁ + 1),
        (Real.sin (((N₀ : ℝ) + 1 / 2) * u₀) *
          ∑ r ∈ Finset.range m₀, term₀ r u₀ y) * dirichletKernel N₁ y) =
      Real.sin (((N₀ : ℝ) + 1 / 2) * u₀) * ∑ r ∈ Finset.range m₀,
        ∫ y in gridPt N₁ (2 * J + 1)..gridPt N₁ (2 * M₁ + 1),
          term₀ r u₀ y * dirichletKernel N₁ y := by
    rw [intervalIntegral.integral_congr fun y _ ↦ (by rw [mul_assoc, Finset.sum_mul] :
        (Real.sin (((N₀ : ℝ) + 1 / 2) * u₀) * ∑ r ∈ Finset.range m₀, term₀ r u₀ y) *
          dirichletKernel N₁ y = Real.sin (((N₀ : ℝ) + 1 / 2) * u₀) *
          ∑ r ∈ Finset.range m₀, (term₀ r u₀ y * dirichletKernel N₁ y)),
      intervalIntegral.integral_const_mul, intervalIntegral_sum]
    exact fun r _ ↦ ((hcont_term₀ r).mul (continuous_dirichletKernel N₁)).intervalIntegrable _ _
  have hsum_int : ∀ r ∈ Finset.range m₀,
      IntervalIntegrable (fun u₁ : ℝ ↦ Real.sin (((N₁ : ℝ) + 1 / 2) * u₁) *
        ∑ s ∈ Finset.range m₁, pairedTerm1D (term₀ r u₀) N₁ J s u₁) volume 0 h₁ := fun r _ ↦ by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hh₁_pos.le]
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_sum (Finset.range m₁) fun s hs ↦ continuousOn_pairedTerm1D
        (term₀ r u₀) (hcont_term₀ r) N₁ J s (by have := Finset.mem_range.mp hs; omega))
  rw [hrew1, Finset.sum_congr rfl (fun r _ ↦
      intervalIntegral_paired_eq N₁ J hN₁ hJM₁ (hcont_term₀ r)),
    ← intervalIntegral_sum (Finset.range m₀) hsum_int, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u₁ _ ↦ by
    rw [← Finset.mul_sum _ _ (Real.sin (((N₁ : ℝ) + 1 / 2) * u₁)), mul_assoc]
    simp_rw [pairedTerm1D_def (term₀ _ u₀)]; rfl

private theorem sum_double_mul_dirichletDenomInv_le (N₀ N₁ J m₀ m₁ : ℕ)
    (hN₀ : 1 ≤ N₀) (hN₁ : 1 ≤ N₁) (hJm₀ : J + m₀ ≤ (N₀ - 1) / 2) (hJm₁ : J + m₁ ≤ (N₁ - 1) / 2)
    {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ Set.Icc 0 (Real.pi / ((N₀ : ℝ) + 1 / 2)))
    (hu₁ : u₁ ∈ Set.Icc 0 (Real.pi / ((N₁ : ℝ) + 1 / 2)))
    (W : Fin m₀ → Fin m₁ → ℝ) (hW_nn : ∀ r s, 0 ≤ W r s) {V : ℝ}
    (hW_var : (∑ r : Fin m₀, ∑ s : Fin m₁,
      W r s / (gammaLog20 (r.val + 1) * gammaLog20 (s.val + 1))) ≤ V) :
    (∑ r : Fin m₀, ∑ s : Fin m₁,
      W r s * dirichletDenomInv (gridPt N₀ (2 * (J + 1 + r.val)) + u₀) *
        dirichletDenomInv (gridPt N₁ (2 * (J + 1 + s.val)) + u₁)) ≤
      (9 / ((Real.pi / ((N₀ : ℝ) + 1 / 2)) * (Real.pi / ((N₁ : ℝ) + 1 / 2)) *
        (Real.log ((J : ℝ) + 20)) ^ 2)) * V := by
  let h₀ := Real.pi / ((N₀ : ℝ) + 1 / 2); let h₁ := Real.pi / ((N₁ : ℝ) + 1 / 2)
  have ⟨hh₀_pos, hh₁_pos⟩ : 0 < h₀ ∧ 0 < h₁ := ⟨by positivity, by positivity⟩
  have hlogJ := two_lt_log_add_twenty J
  have hL2_ge : 1 ≤ (Real.log ((J : ℝ) + 20)) ^ 2 := by nlinarith
  have hfam₀ := (isHalfPeriodFamily_def _ _ _).mp
    (halfPeriodGrid_intervalFamily N₀ J m₀ hN₀ hJm₀ hu₀.1 hu₀.2)
  have houter := (sum_mul_dirichletDenomInv_le N₀ J m₀ hN₀ hJm₀ hu₀.1 hu₀.2
    (fun r ↦ ∑ s : Fin m₁, W r s / gammaLog20 (s.val + 1)) (fun r ↦ Finset.sum_nonneg fun s _ ↦
      div_nonneg (hW_nn r s) (gammaLog20_pos (by omega)).le)).trans
    (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun r _ ↦ by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun s _ ↦ le_of_eq (by rw [div_div, mul_comm])).trans hW_var)
      (by positivity))
  have h1 : (∑ r : Fin m₀, ∑ s : Fin m₁,
      W r s * dirichletDenomInv (gridPt N₀ (2 * (J + 1 + r.val)) + u₀) *
        dirichletDenomInv (gridPt N₁ (2 * (J + 1 + s.val)) + u₁)) ≤
      (3 / h₁) * ∑ r : Fin m₀, (∑ s : Fin m₁, W r s / gammaLog20 (s.val + 1)) *
        dirichletDenomInv (gridPt N₀ (2 * (J + 1 + r.val)) + u₀) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
    have hinner := (sum_mul_dirichletDenomInv_le N₁ J m₁ hN₁ hJm₁ hu₁.1 hu₁.2 (W r) (hW_nn r)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hh₁_pos
        ((le_mul_iff_one_le_right hh₁_pos).mpr hL2_ge))
        (Finset.sum_nonneg fun s _ ↦ div_nonneg (hW_nn r s) (gammaLog20_pos (by omega)).le))
    simp_rw [mul_right_comm _ (dirichletDenomInv (gridPt N₀ (2 * (J + 1 + r.val)) + u₀))]
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hinner (dirichletDenomInv_pos
      ((hfam₀.1 r).1.trans_lt (hfam₀.1 r).2.1) (hfam₀.1 r).2.2).le).trans_eq (by ring)
  exact (h1.trans (mul_le_mul_of_nonneg_left houter (by positivity))).trans_eq (by ring)

private theorem sum_row_mul_delta_dirichletDenomInv_le (N₀ N₁ J m₀ m₁ : ℕ)
    (hN₀ : 1 ≤ N₀) (hN₁ : 1 ≤ N₁) (hJm₀ : J + m₀ ≤ (N₀ - 1) / 2) (hJm₁ : J + m₁ ≤ (N₁ - 1) / 2)
    {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ Set.Icc 0 (Real.pi / ((N₀ : ℝ) + 1 / 2)))
    (hu₁ : u₁ ∈ Set.Icc 0 (Real.pi / ((N₁ : ℝ) + 1 / 2)))
    (W : Fin m₀ → Fin m₁ → ℝ) (hW_nn : ∀ r s, 0 ≤ W r s) {V : ℝ} (hV : 0 ≤ V)
    (hW_var : ∀ s : Fin m₁, (∑ r : Fin m₀, W r s / gammaLog20 (r.val + 1)) ≤ V) :
    (∑ r : Fin m₀, ∑ s : Fin m₁,
      W r s * dirichletDenomInv (gridPt N₀ (2 * (J + 1 + r.val)) + u₀) *
        (dirichletDenomInv (gridPt N₁ (2 * (J + 1 + s.val) - 1) + u₁) -
          dirichletDenomInv (gridPt N₁ (2 * (J + 1 + s.val)) + u₁))) ≤
      (9 / ((Real.pi / ((N₀ : ℝ) + 1 / 2)) * (Real.pi / ((N₁ : ℝ) + 1 / 2)) *
        (Real.log ((J : ℝ) + 20)) ^ 2)) * V := by
  let h₀ := Real.pi / ((N₀ : ℝ) + 1 / 2); let h₁ := Real.pi / ((N₁ : ℝ) + 1 / 2)
  have hh₁_pos : 0 < h₁ := by positivity
  have h2J1 : (1 : ℝ) ≤ ((2 * J + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * J + 1)
  have hd₁ : (∑ s : Fin m₁, (dirichletDenomInv (gridPt N₁ (2 * (J + 1 + s.val) - 1) + u₁) -
      dirichletDenomInv (gridPt N₁ (2 * (J + 1 + s.val)) + u₁))) ≤ 3 / h₁ :=
    (sum_delta_dirichletDenomInv_le N₁ J m₁ hN₁ hJm₁ hu₁.1 hu₁.2).trans
      (by rw [div_le_div_iff₀ (by positivity) hh₁_pos]; nlinarith)
  have hfam₁ := (isHalfPeriodFamily_def _ _ _).mp
    (halfPeriodGrid_intervalFamily N₁ J m₁ hN₁ hJm₁ hu₁.1 hu₁.2)
  have h1 : (∑ r : Fin m₀, ∑ s : Fin m₁,
      W r s * dirichletDenomInv (gridPt N₀ (2 * (J + 1 + r.val)) + u₀) *
        (dirichletDenomInv (gridPt N₁ (2 * (J + 1 + s.val) - 1) + u₁) -
          dirichletDenomInv (gridPt N₁ (2 * (J + 1 + s.val)) + u₁))) ≤
      ((3 / (h₀ * (Real.log ((J : ℝ) + 20)) ^ 2)) * V) *
        ∑ s : Fin m₁, (dirichletDenomInv (gridPt N₁ (2 * (J + 1 + s.val) - 1) + u₁) -
          dirichletDenomInv (gridPt N₁ (2 * (J + 1 + s.val)) + u₁)) := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((sum_mul_dirichletDenomInv_le N₀ J m₀ hN₀ hJm₀ hu₀.1 hu₀.2 (fun r ↦ W r s)
        (fun r ↦ hW_nn r s)).trans (mul_le_mul_of_nonneg_left (hW_var s) (by positivity)))
      (sub_nonneg.mpr (dirichletDenomInv_anti
        (gridPt_odd_add_pos N₁ J s.val hu₁.1) (hfam₁.1 s).2.1.le (hfam₁.1 s).2.2))
  exact (h1.trans (mul_le_mul_of_nonneg_left hd₁ (by positivity))).trans_eq (by ring)

private theorem pairedSum2D_abs_le (N₀ N₁ J : ℕ) (hN₀ : 1 ≤ N₀) (hN₁ : 1 ≤ N₁)
    (hJM₀ : J ≤ (N₀ - 1) / 2) (hJM₁ : J ≤ (N₁ - 1) / 2)
    (G : ℝ → ℝ → ℝ) {MG V₀ V₁ V₀₁ : ℝ} (hMG : 0 ≤ MG) (hV₀ : 0 ≤ V₀) (hV₁ : 0 ≤ V₁)
    (hbound : ∀ x ∈ Set.Icc 0 Real.pi, ∀ y ∈ Set.Icc 0 Real.pi, |G x y| ≤ MG)
    (hvar : BoundedVarOnPi2D G V₀ V₁ V₀₁)
    {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ Set.Icc 0 (Real.pi / ((N₀ : ℝ) + 1 / 2)))
    (hu₁ : u₁ ∈ Set.Icc 0 (Real.pi / ((N₁ : ℝ) + 1 / 2))) :
    |∑ r ∈ Finset.range ((N₀ - 1) / 2 - J),
        ∑ s ∈ Finset.range ((N₁ - 1) / 2 - J), pairedTerm2D G N₀ N₁ J r s u₀ u₁| ≤
      (9 / ((Real.pi / ((N₀ : ℝ) + 1 / 2)) * (Real.pi / ((N₁ : ℝ) + 1 / 2)) *
        (Real.log ((J : ℝ) + 20)) ^ 2)) * (V₀₁ + V₀ + V₁) +
      (9 / ((Real.pi / ((N₀ : ℝ) + 1 / 2)) * (Real.pi / ((N₁ : ℝ) + 1 / 2)) *
        ((2 * J + 1 : ℕ) : ℝ) ^ 2)) * MG := by
  let m₀ := (N₀ - 1) / 2 - J; let m₁ := (N₁ - 1) / 2 - J
  have ⟨hJm₀, hJm₁⟩ : J + m₀ ≤ (N₀ - 1) / 2 ∧ J + m₁ ≤ (N₁ - 1) / 2 := ⟨by omega, by omega⟩
  let h₀ := Real.pi / ((N₀ : ℝ) + 1 / 2); let h₁ := Real.pi / ((N₁ : ℝ) + 1 / 2)
  let a₀ : Fin m₀ → ℝ := fun r ↦ gridPt N₀ (2 * (J + 1 + r.val) - 1) + u₀
  let b₀ : Fin m₀ → ℝ := fun r ↦ gridPt N₀ (2 * (J + 1 + r.val)) + u₀
  let a₁ : Fin m₁ → ℝ := fun s ↦ gridPt N₁ (2 * (J + 1 + s.val) - 1) + u₁
  let b₁ : Fin m₁ → ℝ := fun s ↦ gridPt N₁ (2 * (J + 1 + s.val)) + u₁
  have hfam₀ := halfPeriodGrid_intervalFamily N₀ J m₀ hN₀ hJm₀ hu₀.1 hu₀.2
  have hfam₁ := halfPeriodGrid_intervalFamily N₁ J m₁ hN₁ hJm₁ hu₁.1 hu₁.2
  have hfam₀' := (isHalfPeriodFamily_def _ _ _).mp hfam₀
  have hfam₁' := (isHalfPeriodFamily_def _ _ _).mp hfam₁
  let K₀ (r : Fin m₀) := dirichletDenomInv (b₀ r)
  let K₁ (s : Fin m₁) := dirichletDenomInv (b₁ s)
  let Δ₀ (r : Fin m₀) := dirichletDenomInv (a₀ r) - K₀ r
  let Δ₁ (s : Fin m₁) := dirichletDenomInv (a₁ s) - K₁ s
  have hΔK₀_nn : ∀ r, 0 ≤ Δ₀ r := fun r ↦ sub_nonneg.mpr (dirichletDenomInv_anti
    (gridPt_odd_add_pos N₀ J r.val hu₀.1) (hfam₀'.1 r).2.1.le (hfam₀'.1 r).2.2)
  have hΔK₁_nn : ∀ s, 0 ≤ Δ₁ s := fun s ↦ sub_nonneg.mpr (dirichletDenomInv_anti
    (gridPt_odd_add_pos N₁ J s.val hu₁.1) (hfam₁'.1 s).2.1.le (hfam₁'.1 s).2.2)
  have hsum1 := sum_double_mul_dirichletDenomInv_le N₀ N₁ J m₀ m₁ hN₀ hN₁ hJm₀ hJm₁ hu₀ hu₁
    (fun r s ↦ |rectDiff G (a₀ r) (b₀ r) (a₁ s) (b₁ s)|) (fun _ _ ↦ abs_nonneg _)
    (hvar.2.2 m₀ m₁ a₀ b₀ a₁ b₁ hfam₀ hfam₁)
  have hsum2 := sum_row_mul_delta_dirichletDenomInv_le N₀ N₁ J m₀ m₁ hN₀ hN₁ hJm₀ hJm₁ hu₀ hu₁
    (fun r s ↦ |G (b₀ r) (a₁ s) - G (a₀ r) (a₁ s)|) (fun _ _ ↦ abs_nonneg _) hV₀ fun s ↦
    (boundedVarOnPi1D_def _ _).mp (hvar.1 (a₁ s) ⟨(hfam₁'.1 s).1,
      (hfam₁'.1 s).2.1.le.trans (hfam₁'.1 s).2.2⟩) m₀ a₀ b₀ hfam₀
  have hsum3 : (∑ r : Fin m₀, ∑ s : Fin m₁,
      |G (a₀ r) (b₁ s) - G (a₀ r) (a₁ s)| * Δ₀ r * K₁ s) ≤
      (9 / (h₀ * h₁ * (Real.log ((J : ℝ) + 20)) ^ 2)) * V₁ := by
    have hsw := sum_row_mul_delta_dirichletDenomInv_le N₁ N₀ J m₁ m₀ hN₁ hN₀ hJm₁ hJm₀ hu₁ hu₀
      (fun s r ↦ |G (a₀ r) (b₁ s) - G (a₀ r) (a₁ s)|) (fun _ _ ↦ abs_nonneg _) hV₁ fun r ↦
      (boundedVarOnPi1D_def _ _).mp (hvar.2.1 (a₀ r) ⟨(hfam₀'.1 r).1,
        (hfam₀'.1 r).2.1.le.trans (hfam₀'.1 r).2.2⟩) m₁ a₁ b₁ hfam₁
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun r _ ↦
      le_of_eq (by dsimp [K₁, Δ₀]; ring)).trans (hsw.trans_eq (by ring))
  have hsum4 : (∑ r : Fin m₀, ∑ s : Fin m₁, MG * Δ₀ r * Δ₁ s) ≤
      (9 / (h₀ * h₁ * ((2 * J + 1 : ℕ) : ℝ) ^ 2)) * MG := by
    rw [show (∑ r : Fin m₀, ∑ s : Fin m₁, MG * Δ₀ r * Δ₁ s) =
        MG * (∑ r : Fin m₀, Δ₀ r) * (∑ s : Fin m₁, Δ₁ s) by
      rw [Finset.mul_sum _ _ MG, Finset.sum_mul _ _ (∑ s : Fin m₁, _)]
      exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (sum_delta_dirichletDenomInv_le N₀ J m₀ hN₀ hJm₀
      hu₀.1 hu₀.2) hMG) (sum_delta_dirichletDenomInv_le N₁ J m₁ hN₁ hJm₁ hu₁.1 hu₁.2)
      (Finset.sum_nonneg fun s _ ↦ hΔK₁_nn s) (by positivity)).trans_eq (by ring)
  let B (r : Fin m₀) (s : Fin m₁) : ℝ :=
    |rectDiff G (a₀ r) (b₀ r) (a₁ s) (b₁ s)| * K₀ r * K₁ s +
    |G (b₀ r) (a₁ s) - G (a₀ r) (a₁ s)| * K₀ r * Δ₁ s +
    |G (a₀ r) (b₁ s) - G (a₀ r) (a₁ s)| * Δ₀ r * K₁ s + MG * Δ₀ r * Δ₁ s
  have hterm_le : ∀ r s, |pairedTerm2D G N₀ N₁ J r.val s.val u₀ u₁| ≤ B r s := fun r s ↦ by
    have hr := hfam₀'.1 r; have hs := hfam₁'.1 s
    dsimp [pairedTerm2D, B, K₀, K₁, Δ₀, Δ₁]; rw [pairedTerm1D_def, pairedTerm1D_def]
    exact pairedTerm2D_abs_le G (a₀ r) (b₀ r) (a₁ s) (b₁ s) MG
      (dirichletDenomInv_pos (hr.1.trans_lt hr.2.1) hr.2.2)
      (dirichletDenomInv_pos (hs.1.trans_lt hs.2.1) hs.2.2) (hΔK₀_nn r) (hΔK₁_nn s)
      (hbound (a₀ r) ⟨hr.1, hr.2.1.le.trans hr.2.2⟩ (a₁ s) ⟨hs.1, hs.2.1.le.trans hs.2.2⟩)
  change |∑ r ∈ Finset.range m₀, ∑ s ∈ Finset.range m₁, pairedTerm2D G N₀ N₁ J r s u₀ u₁| ≤
    (9 / (h₀ * h₁ * (Real.log ((J : ℝ) + 20)) ^ 2)) * (V₀₁ + V₀ + V₁) +
      (9 / (h₀ * h₁ * ((2 * J + 1 : ℕ) : ℝ) ^ 2)) * MG
  rw [← Fin.sum_univ_eq_sum_range
    (fun r ↦ ∑ s ∈ Finset.range m₁, pairedTerm2D G N₀ N₁ J r s u₀ u₁) m₀]
  simp_rw [← Fin.sum_univ_eq_sum_range (fun s ↦ pairedTerm2D G N₀ N₁ J _ s u₀ u₁) m₁]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦
    Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦
    Finset.sum_le_sum fun s _ ↦ hterm_le r s).trans ?_))
  dsimp only [B]; simp_rw [Finset.sum_add_distrib]
  dsimp only [K₀, K₁, Δ₀, Δ₁] at hsum3 hsum4 ⊢; linarith

/-- The 2D half-period pairing estimate on the bulk rectangle
$[t_{2J+1}^{(N_0)}, t_{2M_0+1}^{(N_0)}] \times [t_{2J+1}^{(N_1)}, t_{2M_1+1}^{(N_1)}]$. -/
theorem abs_doubleIntegral_paired_le (N₀ N₁ J : ℕ) (hN₀ : 1 ≤ N₀) (hN₁ : 1 ≤ N₁)
    (hJM₀ : J ≤ (N₀ - 1) / 2) (hJM₁ : J ≤ (N₁ - 1) / 2)
    {G : ℝ → ℝ → ℝ} (hG : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2))
    {MG V₀ V₁ V₀₁ : ℝ} (hMG : 0 ≤ MG) (hV₀ : 0 ≤ V₀) (hV₁ : 0 ≤ V₁)
    (hbound : ∀ x ∈ Set.Icc 0 Real.pi, ∀ y ∈ Set.Icc 0 Real.pi, |G x y| ≤ MG)
    (hvar : BoundedVarOnPi2D G V₀ V₁ V₀₁) :
    |∫ x in gridPt N₀ (2 * J + 1)..gridPt N₀ (2 * ((N₀ - 1) / 2) + 1),
      ∫ y in gridPt N₁ (2 * J + 1)..gridPt N₁ (2 * ((N₁ - 1) / 2) + 1),
        G x y * dirichletKernel N₀ x * dirichletKernel N₁ y| ≤
      (9 / (Real.log ((J : ℝ) + 20)) ^ 2) * (V₀₁ + V₀ + V₁) +
        (9 / ((2 * J + 1 : ℕ) : ℝ) ^ 2) * MG := by
  let m₀ := (N₀ - 1) / 2 - J; let m₁ := (N₁ - 1) / 2 - J
  let h₀ := Real.pi / ((N₀ : ℝ) + 1 / 2); let h₁ := Real.pi / ((N₁ : ℝ) + 1 / 2)
  have ⟨hh₀_pos, hh₁_pos⟩ : 0 < h₀ ∧ 0 < h₁ := ⟨by positivity, by positivity⟩
  let S2 : ℝ → ℝ → ℝ := fun u₀ u₁ ↦
    ∑ r ∈ Finset.range m₀, ∑ s ∈ Finset.range m₁, pairedTerm2D G N₀ N₁ J r s u₀ u₁
  let C₂ : ℝ := (9 / (h₀ * h₁ * (Real.log ((J : ℝ) + 20)) ^ 2)) * (V₀₁ + V₀ + V₁) +
    (9 / (h₀ * h₁ * ((2 * J + 1 : ℕ) : ℝ) ^ 2)) * MG
  rw [doubleIntegral_paired_eq N₀ N₁ J hN₀ hN₁ hJM₀ hJM₁ hG]
  let S_box := Set.Icc 0 h₀ ×ˢ Set.Icc 0 h₁
  have hcont_big : ContinuousOn (fun p : ℝ × ℝ ↦
      Real.sin (((N₀ : ℝ) + 1 / 2) * p.1) * Real.sin (((N₁ : ℝ) + 1 / 2) * p.2) * S2 p.1 p.2)
      S_box := by
    refine ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_snd)).continuousOn).mul
      (continuousOn_sum (Finset.range m₀) fun r hr ↦
        continuousOn_sum (Finset.range m₁) fun s hs ↦ ?_)
    have hr_lt : r < m₀ := Finset.mem_range.mp hr; have hs_lt : s < m₁ := Finset.mem_range.mp hs
    let p := J + 1 + r; let q := J + 1 + s
    have hG_add : ∀ k₀ k₁ : ℕ, ContinuousOn (fun z : ℝ × ℝ ↦
        G (gridPt N₀ k₀ + z.1) (gridPt N₁ k₁ + z.2)) S_box := fun _ _ ↦
      (hG.comp ((continuous_const.add continuous_fst).prodMk
        (continuous_const.add continuous_snd))).continuousOn
    have ht_fn : ∀ (k₁ : ℕ) (hk₁ : 1 ≤ k₁ ∧ k₁ + 1 ≤ N₁), ContinuousOn (fun z : ℝ × ℝ ↦
        pairedTerm1D (fun x ↦ G x (gridPt N₁ k₁ + z.2)) N₀ J r z.1 *
          dirichletDenomInv (gridPt N₁ k₁ + z.2)) S_box := fun k₁ ⟨h1, h2⟩ ↦ by
      simp_rw [pairedTerm1D_def]
      exact (((hG_add (2 * p) k₁).mul ((continuousOn_dirichletDenomInv_shift N₀ (2 * p)
        (by omega) (by omega)).comp (continuousOn_fst (s := S_box)) fun _ hp ↦ hp.1)).sub
        ((hG_add (2 * p - 1) k₁).mul ((continuousOn_dirichletDenomInv_shift N₀ (2 * p - 1)
          (by omega) (by omega)).comp (continuousOn_fst (s := S_box)) fun _ hp ↦ hp.1))).mul
        ((continuousOn_dirichletDenomInv_shift N₁ k₁ h1 h2).comp
          (continuousOn_snd (s := S_box)) fun _ hp ↦ hp.2)
    exact ContinuousOn.sub (ht_fn (2 * q) ⟨by omega, by omega⟩)
      (ht_fn (2 * q - 1) ⟨by omega, by omega⟩)
  rw [show (∫ u₀ in (0 : ℝ)..h₀, ∫ u₁ in (0 : ℝ)..h₁,
        Real.sin (((N₀ : ℝ) + 1 / 2) * u₀) * Real.sin (((N₁ : ℝ) + 1 / 2) * u₁) * S2 u₀ u₁) =
      ∫ z in S_box, Real.sin (((N₀ : ℝ) + 1 / 2) * z.1) * Real.sin (((N₁ : ℝ) + 1 / 2) * z.2) *
        S2 z.1 z.2 by
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _
      (hcont_big.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
    simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hh₀_pos.le, ← intervalIntegral.integral_of_le hh₁_pos.le]]
  have hvol : (volume : Measure (ℝ × ℝ)) S_box = ENNReal.ofReal (h₀ * h₁) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      sub_zero, sub_zero, ← ENNReal.ofReal_mul hh₀_pos.le]
  have hnorm : ‖∫ z in S_box, Real.sin (((N₀ : ℝ) + 1 / 2) * z.1) *
      Real.sin (((N₁ : ℝ) + 1 / 2) * z.2) * S2 z.1 z.2‖ ≤
      C₂ * (volume : Measure (ℝ × ℝ)).real S_box :=
    MeasureTheory.norm_setIntegral_le_of_norm_le_const (by rw [hvol]; exact ENNReal.ofReal_lt_top)
      fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hS := pairedSum2D_abs_le N₀ N₁ J hN₀ hN₁ hJM₀ hJM₁ G hMG hV₀ hV₁ hbound hvar hz.1 hz.2
        exact (mul_le_mul ((mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)) hS (abs_nonneg _)
          zero_le_one).trans_eq (one_mul C₂)
  rw [Real.norm_eq_abs, Measure.real_def, hvol,
    ENNReal.toReal_ofReal (mul_nonneg hh₀_pos.le hh₁_pos.le)] at hnorm
  have hfinal_eq : C₂ * (h₀ * h₁) = (9 / (Real.log ((J : ℝ) + 20)) ^ 2) * (V₀₁ + V₀ + V₁) +
      (9 / ((2 * J + 1 : ℕ) : ℝ) ^ 2) * MG := by
    dsimp [C₂]; have h2J : ((2 * J + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hlog : Real.log ((J : ℝ) + 20) ≠ 0 := by linarith [two_lt_log_add_twenty J]
    field_simp [hh₀_pos.ne', hh₁_pos.ne', h2J, hlog]
  linarith

/-! ## Symmetry Folding and Variation Bounds on $[0, \pi]^2$ -/

/-- Two-dimensional coordinate vector `![x, y]` in `Fin 2 → ℝ`. -/
def vec2 (x y : ℝ) : Fin 2 → ℝ := ![x, y]

theorem vec2_def (x y : ℝ) : vec2 x y = ![x, y] := by rfl

private theorem continuous_vec2 : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) :=
  continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]

/-- The $2\pi$-periodically folded function
$G_f(x, y) := f(x, y) + f(2\pi - x, y) + f(x, 2\pi - y) + f(2\pi - x, 2\pi - y)$ on $[0, \pi]^2$. -/
def foldedFunction (f : (Fin 2 → ℝ) → ℝ) (x y : ℝ) : ℝ :=
  f (vec2 x y) + f (vec2 (2 * Real.pi - x) y) +
    f (vec2 x (2 * Real.pi - y)) + f (vec2 (2 * Real.pi - x) (2 * Real.pi - y))

theorem foldedFunction_def (f : (Fin 2 → ℝ) → ℝ) (x y : ℝ) :
    foldedFunction f x y =
      f (vec2 x y) + f (vec2 (2 * Real.pi - x) y) +
        f (vec2 x (2 * Real.pi - y)) + f (vec2 (2 * Real.pi - x) (2 * Real.pi - y)) := by rfl

theorem foldedFunction_zero {f : (Fin 2 → ℝ) → ℝ}
    (hf_per : LambdaVariation.IsCoordPeriodic f) (hf0 : f 0 = 0) :
    foldedFunction f 0 0 = 0 := by
  rw [LambdaVariation.isCoordPeriodic_def] at hf_per
  have h00 : vec2 0 0 = 0 := by ext i; fin_cases i <;> rfl
  have h10 : vec2 (2 * Real.pi - 0) 0 = Function.update (0 : Fin 2 → ℝ) 0
      ((0 : Fin 2 → ℝ) 0 + 2 * Real.pi) := by ext i; fin_cases i <;> simp [vec2]
  have h01 : vec2 0 (2 * Real.pi - 0) = Function.update (0 : Fin 2 → ℝ) 1
      ((0 : Fin 2 → ℝ) 1 + 2 * Real.pi) := by ext i; fin_cases i <;> simp [vec2]
  have h11 : vec2 (2 * Real.pi - 0) (2 * Real.pi - 0) = Function.update (vec2 (2 * Real.pi - 0) 0)
      1 (vec2 (2 * Real.pi - 0) 0 1 + 2 * Real.pi) := by ext i; fin_cases i <;> simp [vec2]
  rw [foldedFunction, h00, h11, hf_per 1, h10, hf_per 0, h01, hf_per 1, hf0]; ring

theorem continuous_foldedFunction {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (fun p : ℝ × ℝ ↦ foldedFunction f p.1 p.2) :=
  have hr : Continuous (fun t : ℝ ↦ 2 * Real.pi - t) := continuous_const.sub continuous_id
  (((hf.comp continuous_vec2).add
    (hf.comp (continuous_vec2.comp ((hr.comp continuous_fst).prodMk continuous_snd)))).add
    (hf.comp (continuous_vec2.comp (continuous_fst.prodMk (hr.comp continuous_snd))))).add
    (hf.comp (continuous_vec2.comp ((hr.comp continuous_fst).prodMk (hr.comp continuous_snd))))

private theorem integral_fold_two_pi_mul_const {φ : ℝ → ℝ} (hφ : Continuous φ) (M : ℕ) (c : ℝ) :
    (∫ u in (0 : ℝ)..(2 * Real.pi), φ u * c * dirichletKernel M u) =
      ∫ u in (0 : ℝ)..Real.pi, (φ u + φ (2 * Real.pi - u)) * c * dirichletKernel M u := by
  have hc1 : Continuous (fun u ↦ φ u * c * dirichletKernel M u) :=
    (hφ.mul continuous_const).mul (continuous_dirichletKernel M)
  have hc2 : Continuous (fun u ↦ φ (2 * Real.pi - u) * c * dirichletKernel M u) :=
    ((hφ.comp (continuous_const.sub continuous_id)).mul continuous_const).mul
      (continuous_dirichletKernel M)
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u ↦ φ u * c * dirichletKernel M u) (2 * Real.pi) (a := 0) (b := Real.pi)
  rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hcomp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc1.intervalIntegrable 0 Real.pi)
      (hc1.intervalIntegrable Real.pi (2 * Real.pi)), ← hcomp,
    show (∫ u in (0 : ℝ)..Real.pi, φ (2 * Real.pi - u) * c * dirichletKernel M (2 * Real.pi - u)) =
      ∫ u in (0 : ℝ)..Real.pi, φ (2 * Real.pi - u) * c * dirichletKernel M u from
      intervalIntegral.integral_congr fun u _ ↦ by rw [dirichletKernel_two_pi_sub],
    ← intervalIntegral.integral_add (hc1.intervalIntegrable 0 Real.pi)
      (hc2.intervalIntegrable 0 Real.pi)]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

/-- Reduction of the rectangular Fourier partial sum at $0$ to the $[0, \pi]^2$ integral against
the folded function. -/
theorem rectFourierPartialSum_zero_eq_folded {g : (Fin 2 → ℝ) → ℝ}
    (hg : Continuous g) (N : Fin 2 → ℕ) :
    rectFourierPartialSum N g 0 = (1 / Real.pi ^ 2) *
      ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
        foldedFunction g x y * dirichletKernel (N 0) x * dirichletKernel (N 1) y := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have mp := (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  have hpre : e.symm ⁻¹' LambdaVariation.torusCube 2 =
      Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    ext p; simp only [e, LambdaVariation.torusCube_def, LambdaVariation.torusInterval_def,
      Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, Set.mem_prod, Fin.forall_fin_two]; rfl
  have hcont_prod : Continuous (fun p : ℝ × ℝ ↦ g (vec2 p.1 p.2) *
      dirichletKernel (N 0) p.1 * dirichletKernel (N 1) p.2) :=
    ((hg.comp continuous_vec2).mul ((continuous_dirichletKernel (N 0)).comp continuous_fst)).mul
      ((continuous_dirichletKernel (N 1)).comp continuous_snd)
  have hset_eq : (∫ t in LambdaVariation.torusCube 2,
      g (0 + t) * ∏ s : Fin 2, dirichletKernel (N s) (t s)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        g (vec2 x y) * dirichletKernel (N 0) x * dirichletKernel (N 1) y := by
    rw [(mp.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun t : Fin 2 → ℝ ↦ g (0 + t) * ∏ s : Fin 2, dirichletKernel (N s) (t s))
      (LambdaVariation.torusCube 2)).symm, hpre,
      MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ by
        have hv : 0 + e.symm p = vec2 p.1 p.2 := by ext i; fin_cases i <;> simp [e, vec2]
        rw [hv, Fin.prod_univ_two, show e.symm p 0 = p.1 by simp [e],
          show e.symm p 1 = p.2 by simp [e], ← mul_assoc],
      Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _
        (hcont_prod.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
    simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hfold_y : (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      g (vec2 x y) * dirichletKernel (N 0) x * dirichletKernel (N 1) y) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..Real.pi, (g (vec2 x y) +
        g (vec2 x (2 * Real.pi - y))) * dirichletKernel (N 0) x * dirichletKernel (N 1) y :=
    intervalIntegral.integral_congr fun x _ ↦ integral_fold_two_pi_mul_const
      (hg.comp (continuous_vec2.comp ((continuous_const (y := x)).prodMk continuous_id)))
      (N 1) (dirichletKernel (N 0) x)
  have hcont_half : Continuous (fun p : ℝ × ℝ ↦ (g (vec2 p.1 p.2) +
      g (vec2 p.1 (2 * Real.pi - p.2))) * dirichletKernel (N 0) p.1 * dirichletKernel (N 1) p.2) :=
    (((hg.comp continuous_vec2).add (hg.comp (continuous_vec2.comp (continuous_fst.prodMk
      ((continuous_const (y := 2 * Real.pi)).sub continuous_snd))))).mul
      ((continuous_dirichletKernel (N 0)).comp continuous_fst)).mul
      ((continuous_dirichletKernel (N 1)).comp continuous_snd)
  have hfold_x : (∫ y in (0 : ℝ)..Real.pi, ∫ x in (0 : ℝ)..(2 * Real.pi),
      (g (vec2 x y) + g (vec2 x (2 * Real.pi - y))) *
        dirichletKernel (N 0) x * dirichletKernel (N 1) y) =
      ∫ y in (0 : ℝ)..Real.pi, ∫ x in (0 : ℝ)..Real.pi,
        foldedFunction g x y * dirichletKernel (N 0) x * dirichletKernel (N 1) y :=
    intervalIntegral.integral_congr fun y _ ↦ by
      have hcont_x : Continuous (fun x : ℝ ↦ g (vec2 x y) + g (vec2 x (2 * Real.pi - y))) :=
        (hg.comp (continuous_vec2.comp (continuous_id.prodMk (continuous_const (y := y))))).add
          (hg.comp (continuous_vec2.comp
            (continuous_id.prodMk (continuous_const (y := 2 * Real.pi - y)))))
      simp_rw [mul_right_comm _ (dirichletKernel (N 0) _) (dirichletKernel (N 1) y)]
      rw [integral_fold_two_pi_mul_const hcont_x (N 0) (dirichletKernel (N 1) y)]
      exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [foldedFunction]; ring
  have hcont_full : Continuous (fun p : ℝ × ℝ ↦ foldedFunction g p.1 p.2 *
      dirichletKernel (N 0) p.1 * dirichletKernel (N 1) p.2) :=
    ((continuous_foldedFunction hg).mul ((continuous_dirichletKernel (N 0)).comp
      continuous_fst)).mul ((continuous_dirichletKernel (N 1)).comp continuous_snd)
  rw [rectFourierPartialSum_def]
  change (1 / Real.pi ^ 2) * (∫ t in LambdaVariation.torusCube 2,
    g (0 + t) * ∏ s : Fin 2, dirichletKernel (N s) (t s)) = _
  rw [hset_eq, hfold_y, intervalIntegral_swap_of_continuousOn
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi) Real.pi_pos.le hcont_half.continuousOn,
    hfold_x, ← intervalIntegral_swap_of_continuousOn Real.pi_pos.le Real.pi_pos.le
      hcont_full.continuousOn]

private theorem reflectFamily_isTorus {m : ℕ} {a b : Fin m → ℝ}
    (hab : IsHalfPeriodFamily m a b) :
    LambdaVariation.IsTorusIntervalFamily m a b ∧
      LambdaVariation.IsTorusIntervalFamily m
        (fun k ↦ 2 * Real.pi - b k) (fun k ↦ 2 * Real.pi - a k) := by
  have hab' := (isHalfPeriodFamily_def m a b).mp hab
  rw [LambdaVariation.isTorusIntervalFamily_iff, LambdaVariation.isTorusIntervalFamily_iff]
  refine ⟨⟨fun k ↦ ⟨(hab'.1 k).1, (hab'.1 k).2.1, (hab'.1 k).2.2.trans (by linarith [Real.pi_pos])⟩,
    hab'.2⟩, ⟨fun k ↦ ⟨by linarith [(hab'.1 k).2.2, Real.pi_pos], by linarith [(hab'.1 k).2.1],
      by linarith [(hab'.1 k).1]⟩, fun i j hij ↦ ?_⟩⟩
  dsimp only; rw [Set.disjoint_left]; intro u hui huj; simp only [Set.mem_Ioo] at hui huj
  exact Set.disjoint_left.mp (hab'.2 hij)
    (show 2 * Real.pi - u ∈ Set.Ioo (a i) (b i) from ⟨by linarith, by linarith⟩)
    ⟨by linarith, by linarith⟩

private def pairFamily {m₀ m₁ : ℕ} (f₀ : Fin m₀ → ℝ) (f₁ : Fin m₁ → ℝ) :
    ∀ j : Fin 2, Fin (![m₀, m₁] j) → ℝ
  | ⟨0, _⟩ => f₀ | ⟨1, _⟩ => f₁

private theorem selectEndpoint_fin2 {m₀ m₁ : ℕ} (f₀ : Fin m₀ → ℝ) (f₁ : Fin m₁ → ℝ)
    (i₀ : Fin m₀) (i₁ : Fin m₁) :
    LambdaVariation.selectEndpoint (m := ![m₀, m₁]) (pairFamily f₀ f₁) ![i₀.val, i₁.val] =
      vec2 (f₀ i₀) (f₁ i₁) := by
  ext j; fin_cases j <;> exact LambdaVariation.selectEndpoint_apply_of_lt (m := ![m₀, m₁])
    (pairFamily f₀ f₁) ![i₀.val, i₁.val] (by first | exact i₀.isLt | exact i₁.isLt)

private theorem update_vec2_zero (x y z : ℝ) : Function.update (vec2 x y) 0 z = vec2 z y := by
  ext i; fin_cases i <;> rfl

private theorem update_vec2_one (x y z : ℝ) : Function.update (vec2 x y) 1 z = vec2 x z := by
  ext i; fin_cases i <;> rfl

private theorem mixedDiff_pair_vec2 (f : (Fin 2 → ℝ) → ℝ) (x₀ x₁ y₀ y₁ : ℝ) :
    LambdaVariation.mixedDiff f {0, 1} (vec2 x₀ y₀) (vec2 x₁ y₁) 0 =
      rectDiff (fun x y ↦ f (vec2 x y)) x₀ x₁ y₀ y₁ := by
  rw [show ({0, 1} : Finset (Fin 2)) = insert 1 ({0} : Finset (Fin 2)) by decide,
    LambdaVariation.mixedDiff_insert f (by decide), LambdaVariation.mixedDiff_singleton,
    LambdaVariation.mixedDiff_singleton]
  have hu : ∀ a b : ℝ, Function.update (Function.update (0 : Fin 2 → ℝ) 1 a) 0 b = vec2 b a :=
    fun _ _ ↦ by ext i; fin_cases i <;> rfl
  rw [hu, hu, hu, hu]; rfl

private theorem sum_abs_diff_axis_le {f : (Fin 2 → ℝ) → ℝ} (j : Fin 2)
    (hf_bv : LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {j} f < ⊤)
    {m : ℕ} {a b : Fin m → ℝ} (hab : LambdaVariation.IsTorusIntervalFamily m a b)
    {z : Fin 2 → ℝ} (hz : z ∈ LambdaVariation.torusCube 2) :
    (∑ k : Fin m, |f (Function.update z j (b k)) - f (Function.update z j (a k))| /
      gammaLog20 (k.val + 1)) ≤
      (LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {j} f).toReal := by
  have hle := LambdaVariation.variationFiniteSum_le_indexSetVariation
    (fun _ : Fin 2 ↦ gammaLog20) {j} f (m := fun _ ↦ m) (a := fun _ ↦ a) (b := fun _ ↦ b)
    (fun _ ↦ hab) hz
  rw [LambdaVariation.variationFiniteSum_def,
    show (∑ g ∈ LambdaVariation.boxIndexFinset {j} (fun _ ↦ m), ENNReal.ofReal
        (|LambdaVariation.mixedDiff f {j} (LambdaVariation.selectEndpoint (fun _ ↦ a) g)
          (LambdaVariation.selectEndpoint (fun _ ↦ b) g) z| /
          ∏ i ∈ ({j} : Finset (Fin 2)), |gammaLog20 (g i + 1)|)) =
        ∑ k : Fin m, ENNReal.ofReal (|f (Function.update z j (b k)) -
          f (Function.update z j (a k))| / gammaLog20 (k.val + 1)) from
      (Finset.sum_bij (i := fun (k : Fin m) _ ↦ Function.update (0 : Fin 2 → ℕ) j k.val)
        (fun k _ ↦ LambdaVariation.mem_boxIndexFinset_iff.mpr
          ⟨fun i hi ↦ by rw [Finset.mem_singleton.mp hi, Function.update_self]; exact k.isLt,
            fun i hi ↦ Function.update_of_ne (Finset.mem_singleton.not.mp hi) _ _⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrFun h j))
        (fun g hg ↦ by
          have hg' := LambdaVariation.mem_boxIndexFinset_iff.mp hg
          refine ⟨⟨g j, hg'.1 j (Finset.mem_singleton_self j)⟩, Finset.mem_univ _, ?_⟩
          ext i; by_cases hij : i = j
          · subst hij; simp
          · simp [Function.update_of_ne hij, hg'.2 i (Finset.mem_singleton.not.mpr hij)])
        (fun k _ ↦ by
          have hk : Function.update (0 : Fin 2 → ℕ) j k.val j = k.val := Function.update_self ..
          rw [LambdaVariation.mixedDiff_singleton,
            LambdaVariation.selectEndpoint_apply_of_lt (m := fun _ ↦ m) (fun _ ↦ a) _
              (by rw [hk]; exact k.isLt),
            LambdaVariation.selectEndpoint_apply_of_lt (m := fun _ ↦ m) (fun _ ↦ b) _
              (by rw [hk]; exact k.isLt)]
          simp [abs_of_pos (gammaLog20_pos (Nat.succ_pos k.val))])).symm,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
      div_nonneg (abs_nonneg _) (gammaLog20_pos (by omega)).le),
    ← ENNReal.ofReal_toReal hf_bv.ne] at hle
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

private theorem sum_abs_diff_coord0_le {f : (Fin 2 → ℝ) → ℝ}
    (hf_bv : LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {0} f < ⊤)
    {m : ℕ} {a b : Fin m → ℝ} (hab : LambdaVariation.IsTorusIntervalFamily m a b)
    {y : ℝ} (hy : y ∈ LambdaVariation.torusInterval) :
    (∑ k : Fin m, |f (vec2 (b k) y) - f (vec2 (a k) y)| / gammaLog20 (k.val + 1)) ≤
      (LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {0} f).toReal := by
  have hz : vec2 0 y ∈ LambdaVariation.torusCube 2 := LambdaVariation.mem_torusCube_iff.mpr
    fun i ↦ by fin_cases i <;>
      [exact ⟨le_rfl, by positivity⟩; exact LambdaVariation.mem_torusInterval_iff.mp hy]
  simpa [update_vec2_zero] using sum_abs_diff_axis_le 0 hf_bv hab hz

private theorem sum_abs_diff_coord1_le {f : (Fin 2 → ℝ) → ℝ}
    (hf_bv : LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {1} f < ⊤)
    {n : ℕ} {c d : Fin n → ℝ} (hcd : LambdaVariation.IsTorusIntervalFamily n c d)
    {x : ℝ} (hx : x ∈ LambdaVariation.torusInterval) :
    (∑ l : Fin n, |f (vec2 x (d l)) - f (vec2 x (c l))| / gammaLog20 (l.val + 1)) ≤
      (LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {1} f).toReal := by
  have hz : vec2 x 0 ∈ LambdaVariation.torusCube 2 := LambdaVariation.mem_torusCube_iff.mpr
    fun i ↦ by fin_cases i <;>
      [exact LambdaVariation.mem_torusInterval_iff.mp hx; exact ⟨le_rfl, by positivity⟩]
  simpa [update_vec2_one] using sum_abs_diff_axis_le 1 hf_bv hcd hz

private theorem sum_abs_rectDiff_le {f : (Fin 2 → ℝ) → ℝ}
    (hf_bv : LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {0, 1} f < ⊤)
    {m n : ℕ} {a b : Fin m → ℝ} {c d : Fin n → ℝ}
    (hab : LambdaVariation.IsTorusIntervalFamily m a b)
    (hcd : LambdaVariation.IsTorusIntervalFamily n c d) :
    (∑ k : Fin m, ∑ l : Fin n,
      |rectDiff (fun x y ↦ f (vec2 x y)) (a k) (b k) (c l) (d l)| /
        (gammaLog20 (k.val + 1) * gammaLog20 (l.val + 1))) ≤
      (LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {0, 1} f).toReal := by
  let a_fn := pairFamily a c; let b_fn := pairFamily b d
  have hle := LambdaVariation.variationFiniteSum_le_indexSetVariation
    (fun _ : Fin 2 ↦ gammaLog20) ({0, 1} : Finset (Fin 2)) f (m := ![m, n]) (a := a_fn)
    (b := b_fn) (fun j ↦ by fin_cases j <;> [exact hab; exact hcd])
    (LambdaVariation.zero_mem_torusCube 2)
  rw [LambdaVariation.variationFiniteSum_def,
    show (∑ g ∈ LambdaVariation.boxIndexFinset {0, 1} ![m, n],
        ENNReal.ofReal (|LambdaVariation.mixedDiff f {0, 1}
          (LambdaVariation.selectEndpoint a_fn g) (LambdaVariation.selectEndpoint b_fn g) 0| /
          ∏ j ∈ ({0, 1} : Finset (Fin 2)), |gammaLog20 (g j + 1)|)) =
        ∑ p : Fin m × Fin n, ENNReal.ofReal
          (|rectDiff (fun x y ↦ f (vec2 x y)) (a p.1) (b p.1) (c p.2) (d p.2)| /
            (gammaLog20 (p.1.val + 1) * gammaLog20 (p.2.val + 1))) from
      (Finset.sum_bij (i := fun (p : Fin m × Fin n) _ ↦ (![p.1.val, p.2.val] : Fin 2 → ℕ))
        (fun p _ ↦ LambdaVariation.mem_boxIndexFinset_iff.mpr
          ⟨fun j _ ↦ by fin_cases j <;> [exact p.1.isLt; exact p.2.isLt],
            fun j hj ↦ by fin_cases j <;> simp at hj⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Fin.ext (congrFun h 0)) (Fin.ext (congrFun h 1)))
        (fun g hg ↦ by
          have hg' := LambdaVariation.mem_boxIndexFinset_iff.mp hg
          exact ⟨(⟨g 0, hg'.1 0 (by decide)⟩, ⟨g 1, hg'.1 1 (by decide)⟩), Finset.mem_univ _,
            by ext i; fin_cases i <;> rfl⟩)
        (fun p _ ↦ by
          rw [selectEndpoint_fin2 a c p.1 p.2, selectEndpoint_fin2 b d p.1 p.2,
            mixedDiff_pair_vec2, show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide,
            Fin.prod_univ_two]
          simp [abs_of_pos (gammaLog20_pos (Nat.succ_pos _))])).symm,
    ← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ div_nonneg (abs_nonneg _)
      (mul_nonneg (gammaLog20_pos (by omega)).le (gammaLog20_pos (by omega)).le)),
    Fintype.sum_prod_type, ← ENNReal.ofReal_toReal hf_bv.ne] at hle
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

private theorem mem_torusInterval_and_reflect {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    t ∈ LambdaVariation.torusInterval ∧ 2 * Real.pi - t ∈ LambdaVariation.torusInterval :=
  ⟨LambdaVariation.mem_torusInterval_iff.mpr ⟨ht.1, ht.2.trans (by linarith [Real.pi_pos])⟩,
    LambdaVariation.mem_torusInterval_iff.mpr ⟨by linarith [ht.2, Real.pi_pos], by linarith [ht.1]⟩⟩

/-- Partial $\Gamma$-variation bound in coordinate $0$ for `foldedFunction f` on $[0, \pi]$. -/
theorem foldedFunction_var₀ {f : (Fin 2 → ℝ) → ℝ}
    (hf_bv : LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {0} f < ⊤)
    {y : ℝ} (hy : y ∈ Set.Icc 0 Real.pi) :
    BoundedVarOnPi1D (fun x ↦ foldedFunction f x y)
      (4 * (LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {0} f).toReal) := by
  rw [boundedVarOnPi1D_def]; intro m a b hab; have hfam := reflectFamily_isTorus hab
  obtain ⟨hy1, hy2⟩ := mem_torusInterval_and_reflect hy
  let a' : Fin m → ℝ := fun k ↦ 2 * Real.pi - b k; let b' : Fin m → ℝ := fun k ↦ 2 * Real.pi - a k
  let d₀ (k : Fin m) (y' : ℝ) (u v : Fin m → ℝ) :=
    |f (vec2 (v k) y') - f (vec2 (u k) y')| / gammaLog20 (k.val + 1)
  have hterm : ∀ k : Fin m, |foldedFunction f (b k) y - foldedFunction f (a k) y| /
      gammaLog20 (k.val + 1) ≤ d₀ k y a b + d₀ k y a' b' +
        d₀ k (2 * Real.pi - y) a b + d₀ k (2 * Real.pi - y) a' b' := fun k ↦ by
    rw [show foldedFunction f (b k) y - foldedFunction f (a k) y =
      ((f (vec2 (b k) y) - f (vec2 (a k) y)) - (f (vec2 (b' k) y) - f (vec2 (a' k) y))) +
      ((f (vec2 (b k) (2 * Real.pi - y)) - f (vec2 (a k) (2 * Real.pi - y))) -
      (f (vec2 (b' k) (2 * Real.pi - y)) - f (vec2 (a' k) (2 * Real.pi - y)))) by
      dsimp [foldedFunction, a', b']; ring]
    exact abs_four_signed_div_le _ _ _ _ _ (gammaLog20_pos (by omega))
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  dsimp only [d₀]; simp_rw [Finset.sum_add_distrib]
  linarith [sum_abs_diff_coord0_le hf_bv hfam.1 hy1, sum_abs_diff_coord0_le hf_bv hfam.2 hy1,
    sum_abs_diff_coord0_le hf_bv hfam.1 hy2, sum_abs_diff_coord0_le hf_bv hfam.2 hy2]

/-- Partial $\Gamma$-variation bound in coordinate $1$ for `foldedFunction f` on $[0, \pi]$. -/
theorem foldedFunction_var₁ {f : (Fin 2 → ℝ) → ℝ}
    (hf_bv : LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {1} f < ⊤)
    {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    BoundedVarOnPi1D (foldedFunction f x)
      (4 * (LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {1} f).toReal) := by
  rw [boundedVarOnPi1D_def]; intro n c d hcd; have hfam := reflectFamily_isTorus hcd
  obtain ⟨hx1, hx2⟩ := mem_torusInterval_and_reflect hx
  let c' : Fin n → ℝ := fun l ↦ 2 * Real.pi - d l; let d' : Fin n → ℝ := fun l ↦ 2 * Real.pi - c l
  let d₁ (l : Fin n) (x' : ℝ) (u v : Fin n → ℝ) :=
    |f (vec2 x' (v l)) - f (vec2 x' (u l))| / gammaLog20 (l.val + 1)
  have hterm : ∀ l : Fin n, |foldedFunction f x (d l) - foldedFunction f x (c l)| /
      gammaLog20 (l.val + 1) ≤ d₁ l x c d + d₁ l x c' d' +
        d₁ l (2 * Real.pi - x) c d + d₁ l (2 * Real.pi - x) c' d' := fun l ↦ by
    rw [show foldedFunction f x (d l) - foldedFunction f x (c l) =
      ((f (vec2 x (d l)) - f (vec2 x (c l))) - (f (vec2 x (d' l)) - f (vec2 x (c' l)))) +
      ((f (vec2 (2 * Real.pi - x) (d l)) - f (vec2 (2 * Real.pi - x) (c l))) -
      (f (vec2 (2 * Real.pi - x) (d' l)) - f (vec2 (2 * Real.pi - x) (c' l)))) by
      dsimp [foldedFunction, c', d']; ring]
    exact abs_four_signed_div_le _ _ _ _ _ (gammaLog20_pos (by omega))
  refine (Finset.sum_le_sum fun l _ ↦ hterm l).trans ?_
  dsimp only [d₁]; simp_rw [Finset.sum_add_distrib]
  linarith [sum_abs_diff_coord1_le hf_bv hfam.1 hx1, sum_abs_diff_coord1_le hf_bv hfam.1 hx2,
    sum_abs_diff_coord1_le hf_bv hfam.2 hx1, sum_abs_diff_coord1_le hf_bv hfam.2 hx2]

/-- Mixed 2D $\Gamma$-variation bound for `foldedFunction f` on $[0, \pi]^2$. -/
theorem foldedFunction_var₀₁ {f : (Fin 2 → ℝ) → ℝ}
    (hf_bv : LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {0, 1} f < ⊤) :
    ∀ (m n : ℕ) (a b : Fin m → ℝ) (c d : Fin n → ℝ),
      IsHalfPeriodFamily m a b → IsHalfPeriodFamily n c d →
      (∑ k : Fin m, ∑ l : Fin n,
        |rectDiff (foldedFunction f) (a k) (b k) (c l) (d l)| /
          (gammaLog20 (k.val + 1) * gammaLog20 (l.val + 1))) ≤
        4 * (LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {0, 1} f).toReal := by
  intro m n a b c d hab hcd
  have hfam₀ := reflectFamily_isTorus hab; have hfam₁ := reflectFamily_isTorus hcd
  let a' : Fin m → ℝ := fun k ↦ 2 * Real.pi - b k; let b' : Fin m → ℝ := fun k ↦ 2 * Real.pi - a k
  let c' : Fin n → ℝ := fun l ↦ 2 * Real.pi - d l; let d' : Fin n → ℝ := fun l ↦ 2 * Real.pi - c l
  let R := rectDiff (fun x y ↦ f (vec2 x y))
  let q (k : Fin m) (l : Fin n) (u v : Fin m → ℝ) (s t : Fin n → ℝ) :=
    |R (u k) (v k) (s l) (t l)| / (gammaLog20 (k.val + 1) * gammaLog20 (l.val + 1))
  have hterm : ∀ (k : Fin m) (l : Fin n),
      |rectDiff (foldedFunction f) (a k) (b k) (c l) (d l)| /
        (gammaLog20 (k.val + 1) * gammaLog20 (l.val + 1)) ≤
      q k l a b c d + q k l a' b' c d + q k l a' b' c' d' + q k l a b c' d' := fun k l ↦ by
    rw [show rectDiff (foldedFunction f) (a k) (b k) (c l) (d l) =
      (R (a k) (b k) (c l) (d l) - R (a' k) (b' k) (c l) (d l)) +
      (R (a' k) (b' k) (c' l) (d' l) - R (a k) (b k) (c' l) (d' l)) by
      dsimp [R, rectDiff, foldedFunction, vec2, a', b', c', d']; ring]
    exact abs_four_signed_div_le _ _ _ _ _
      (mul_pos (gammaLog20_pos (by omega)) (gammaLog20_pos (by omega)))
  refine (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hterm k l).trans ?_
  dsimp only [q]; simp_rw [Finset.sum_add_distrib]
  linarith [sum_abs_rectDiff_le hf_bv hfam₀.1 hfam₁.1, sum_abs_rectDiff_le hf_bv hfam₀.2 hfam₁.1,
    sum_abs_rectDiff_le hf_bv hfam₀.1 hfam₁.2, sum_abs_rectDiff_le hf_bv hfam₀.2 hfam₁.2]

end Papers.arxiv_1210_4440

end
end
