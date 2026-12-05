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
public import Papers.arxiv_1210_4440.CounterexampleKernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_1210_4440.CounterexampleFolding
import Papers.arxiv_1210_4440.Defs

/-!
# Pointwise Convergence at the Origin for $BV_\Gamma(T^2)$ with $\gamma_n = n / \log^2(n + 20)$

This module proves directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
that every continuous coordinatewise $2\pi$-periodic function on $T^2$ belonging to
$BV_\Gamma(T^2)$ for the weight sequence $\gamma_n := n / \log^2(n + 20)$ has its rectangular
Fourier partial sums $S_{N_0, N_1}(f; 0, 0)$ converging in the Pringsheim sense to $f(0, 0)$ as
$N_0, N_1 \to \infty$ (`tendsto_rectFourierPartialSum_zero_of_mem_bvGamma_two`).
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset MeasureTheory LambdaVariation MultipleFourier
open scoped ENNReal

/-! ## Part 5: Region Splitting and Uniform Estimates on $[0, \pi]^2$ -/

private theorem abs_integral_mul_dirichletKernel_le {a b C : ℝ} (hab : a ≤ b)
    (N : ℕ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hbd : ∀ t ∈ Set.Icc a b, |ψ t| ≤ C) :
    |∫ t in a..b, ψ t * dirichletKernel N t| ≤ C * ∫ t in a..b, |dirichletKernel N t| := by
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  calc (∫ t in a..b, |ψ t * dirichletKernel N t|)
    _ ≤ ∫ t in a..b, C * |dirichletKernel N t| := intervalIntegral.integral_mono_on hab
        ((hψ.mul (continuous_dirichletKernel N)).abs.intervalIntegrable a b)
        ((continuous_const.mul (continuous_abs_dirichletKernel N)).intervalIntegrable a b)
        fun t ht ↦ (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hbd t ht) (abs_nonneg _))
    _ = C * ∫ t in a..b, |dirichletKernel N t| := intervalIntegral.integral_const_mul _ _

private theorem abs_integral_zero_to_E_le (N : ℕ) (hN : 1 ≤ N) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {Mφ Vφ : ℝ} (hMφ : 0 ≤ Mφ) (hbound : ∀ t ∈ Set.Icc 0 Real.pi, |φ t| ≤ Mφ)
    (hvar : BoundedVarOnPi1D φ Vφ) :
    |∫ t in (0 : ℝ)..gridPt N (2 * ((N - 1) / 2) + 1), φ t * dirichletKernel N t| ≤
      (3 / (Real.log 20) ^ 2) * Vφ + (2 * Real.pi + 3) * Mφ := by
  let M := (N - 1) / 2
  have hc : Continuous (fun t ↦ φ t * dirichletKernel N t) := hφ.mul (continuous_dirichletKernel N)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (gridPt N 1))
    (hc.intervalIntegrable (gridPt N 1) (gridPt N (2 * M + 1)))).symm
  have h01 : (0 : ℝ) ≤ gridPt N 1 := by rw [← gridPt_zero N]; exact gridPt_mono N (Nat.zero_le 1)
  have hhead : |∫ t in (0 : ℝ)..gridPt N 1, φ t * dirichletKernel N t| ≤ 2 * Real.pi * Mφ := by
    have h1 := abs_integral_mul_dirichletKernel_le h01 N hφ
      fun t ht ↦ hbound t ⟨ht.1, ht.2.trans (gridPt_le_pi hN)⟩
    nlinarith [integral_abs_dirichletKernel_head_le N]
  have hpair := abs_intervalIntegral_paired_le N 0 hN (Nat.zero_le M) hφ hMφ hbound hvar
  simp only [Nat.mul_zero, zero_add, CharP.cast_eq_zero, Nat.cast_one, div_one] at hpair
  change |∫ t in (0 : ℝ)..gridPt N (2 * M + 1), φ t * dirichletKernel N t| ≤ _
  rw [hsplit]; linarith [abs_add_le (∫ t in (0 : ℝ)..gridPt N 1, φ t * dirichletKernel N t)
    (∫ t in gridPt N 1..gridPt N (2 * M + 1), φ t * dirichletKernel N t)]

private theorem abs_integral_zero_to_pi_le (N : ℕ) (hN : 4 ≤ N) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {Mφ Vφ : ℝ} (hMφ : 0 ≤ Mφ) (hbound : ∀ t ∈ Set.Icc 0 Real.pi, |φ t| ≤ Mφ)
    (hvar : BoundedVarOnPi1D φ Vφ) :
    |∫ t in (0 : ℝ)..Real.pi, φ t * dirichletKernel N t| ≤
      (3 / (Real.log 20) ^ 2) * Vφ + (4 * Real.pi + 3) * Mφ := by
  let M := (N - 1) / 2; have hEpi : gridPt N (2 * M + 1) ≤ Real.pi := gridPt_le_pi (by omega)
  have hE0 : 0 ≤ gridPt N (2 * M + 1) := by
    rw [← gridPt_zero N]; exact gridPt_mono N (Nat.zero_le _)
  have hc : Continuous (fun t ↦ φ t * dirichletKernel N t) := hφ.mul (continuous_dirichletKernel N)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (gridPt N (2 * M + 1)))
    (hc.intervalIntegrable (gridPt N (2 * M + 1)) Real.pi)).symm
  have h0E := abs_integral_zero_to_E_le N (by omega) hφ hMφ hbound hvar
  have htail : |∫ t in gridPt N (2 * M + 1)..Real.pi, φ t * dirichletKernel N t| ≤
      2 * Real.pi * Mφ := by
    have h1 := abs_integral_mul_dirichletKernel_le hEpi N hφ
      fun t ht ↦ hbound t ⟨hE0.trans ht.1, ht.2⟩
    have hstep_le : Real.pi / ((N : ℝ) + 1 / 2) ≤ Real.pi := by
      have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
      exact div_le_self Real.pi_pos.le (by linarith)
    nlinarith [integral_abs_dirichletKernel_tail_le N hN]
  rw [hsplit]; linarith [abs_add_le (∫ t in (0 : ℝ)..gridPt N (2 * M +
    1), φ t * dirichletKernel N t)
    (∫ t in gridPt N (2 * M + 1)..Real.pi, φ t * dirichletKernel N t)]

private theorem doubleIntegral_folded_le (N₀ N₁ J : ℕ) (hN₀ : 4 ≤ N₀) (hN₁ : 4 ≤ N₁)
    (hJM₀ : J ≤ (N₀ - 1) / 2) (hJM₁ : J ≤ (N₁ - 1) / 2)
    {G : ℝ → ℝ → ℝ} (hG : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2))
    {MG V₀ V₁ V₀₁ η : ℝ} (hMG : 0 ≤ MG) (hV₀ : 0 ≤ V₀) (hV₁ : 0 ≤ V₁) (hη : 0 ≤ η)
    (hbound : ∀ x ∈ Set.Icc 0 Real.pi, ∀ y ∈ Set.Icc 0 Real.pi, |G x y| ≤ MG)
    (hsmall : ∀ x ∈ Set.Icc 0 (gridPt N₀ (2 * J + 1)),
      ∀ y ∈ Set.Icc 0 (gridPt N₁ (2 * J + 1)), |G x y| ≤ η)
    (hvar : BoundedVarOnPi2D G V₀ V₁ V₀₁) :
    |∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
      G x y * dirichletKernel N₀ x * dirichletKernel N₁ y| ≤
      2 * ((3 / (Real.log 20) ^ 2) * V₁ + (4 * Real.pi + 3) * MG) *
          (Real.pi / ((N₀ : ℝ) + 1 / 2)) +
        2 * ((3 / (Real.log 20) ^ 2) * V₀ + (2 * Real.pi + 3) * MG) *
          (Real.pi / ((N₁ : ℝ) + 1 / 2)) +
        η * (2 * Real.pi + 6 * Real.log ((J : ℝ) + 20)) ^ 2 +
        (2 * Real.pi + 6 * Real.log ((J : ℝ) + 20)) *
          ((3 / (Real.log ((J : ℝ) + 20)) ^ 2) * (V₀ + V₁) +
            (6 / ((2 * J + 1 : ℕ) : ℝ)) * MG) +
        ((9 / (Real.log ((J : ℝ) + 20)) ^ 2) * (V₀₁ + V₀ + V₁) +
          (9 / ((2 * J + 1 : ℕ) : ℝ) ^ 2) * MG) := by
  have hvar' := (boundedVarOnPi2D_def G V₀ V₁ V₀₁).mp hvar
  let M₀ := (N₀ - 1) / 2; let M₁ := (N₁ - 1) / 2
  let B₀ := gridPt N₀ (2 * J + 1); let B₁ := gridPt N₁ (2 * J + 1)
  let E₀ := gridPt N₀ (2 * M₀ + 1); let E₁ := gridPt N₁ (2 * M₁ + 1)
  have h0B₀ : 0 ≤ B₀ := by rw [← gridPt_zero N₀]; exact gridPt_mono N₀ (Nat.zero_le _)
  have h0B₁ : 0 ≤ B₁ := by rw [← gridPt_zero N₁]; exact gridPt_mono N₁ (Nat.zero_le _)
  have hBE₀ : B₀ ≤ E₀ := gridPt_mono N₀ (by omega)
  have hBE₁ : B₁ ≤ E₁ := gridPt_mono N₁ (by omega)
  have hEpi₀ : E₀ ≤ Real.pi := gridPt_le_pi (by omega)
  have hEpi₁ : E₁ ≤ Real.pi := gridPt_le_pi (by omega)
  have hcont_F : Continuous (fun p : ℝ × ℝ ↦
      G p.1 p.2 * dirichletKernel N₀ p.1 * dirichletKernel N₁ p.2) :=
    (hG.mul ((continuous_dirichletKernel N₀).comp continuous_fst)).mul
      ((continuous_dirichletKernel N₁).comp continuous_snd)
  let Ibox : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₀ x₁ y₀ y₁ ↦
    ∫ x in x₀..x₁, ∫ y in y₀..y₁, G x y * dirichletKernel N₀ x * dirichletKernel N₁ y
  have hint_x : ∀ a b c d : ℝ, IntervalIntegrable
      (fun x ↦ ∫ y in c..d, G x y * dirichletKernel N₀ x * dirichletKernel N₁ y) volume a b :=
    fun a b c d ↦ by
      have heq : (fun x ↦ ∫ y in c..d, G x y * dirichletKernel N₀ x * dirichletKernel N₁ y) =
          fun x ↦ (∫ y in c..d, G x y * dirichletKernel N₁ y) * dirichletKernel N₀ x :=
        funext fun x ↦ (intervalIntegral.integral_congr fun y _ ↦ by ring).trans
          (intervalIntegral.integral_mul_const _ _)
      rw [heq]; exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hG.mul ((continuous_dirichletKernel N₁).comp continuous_snd)) c d).mul
        (continuous_dirichletKernel N₀)).intervalIntegrable a b
  have hsplit_x : ∀ a b c y₀ y₁ : ℝ, Ibox a c y₀ y₁ = Ibox a b y₀ y₁ + Ibox b c y₀ y₁ :=
    fun a b c y₀ y₁ ↦ (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hint_x a b y₀ y₁) (hint_x b c y₀ y₁)).symm
  have hsplit_y : ∀ x₀ x₁ a b c : ℝ, Ibox x₀ x₁ a c = Ibox x₀ x₁ a b + Ibox x₀ x₁ b c :=
    fun x₀ x₁ a b c ↦ (intervalIntegral.integral_congr fun x _ ↦
      have hfx : Continuous (fun y ↦ G x y * dirichletKernel N₀ x * dirichletKernel N₁ y) :=
        hcont_F.comp ((continuous_const (y := x)).prodMk continuous_id)
      (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hfx.intervalIntegrable a b) (hfx.intervalIntegrable b c)).symm).trans
      (intervalIntegral.integral_add (hint_x x₀ x₁ a b) (hint_x x₀ x₁ b c))
  have hrow_bd : ∀ (x₀ x₁ y₀ y₁ C : ℝ), x₀ ≤ x₁ →
      (∀ x ∈ Set.Icc x₀ x₁, |∫ y in y₀..y₁, G x y * dirichletKernel N₁ y| ≤ C) →
      |Ibox x₀ x₁ y₀ y₁| ≤ C * ∫ x in x₀..x₁, |dirichletKernel N₀ x| :=
        fun x₀ x₁ y₀ y₁ C hx hbd ↦ by
    rw [show Ibox x₀ x₁ y₀ y₁ = ∫ x in x₀..x₁, (∫ y in y₀..y₁, G x y * dirichletKernel N₁ y) *
        dirichletKernel N₀ x from intervalIntegral.integral_congr fun x _ ↦
      (intervalIntegral.integral_congr fun y _ ↦ by ring).trans
        (intervalIntegral.integral_mul_const _ _)]
    exact abs_integral_mul_dirichletKernel_le hx N₀
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hG.mul ((continuous_dirichletKernel N₁).comp continuous_snd)) y₀ y₁) hbd
  have hcol_bd : ∀ (x₀ x₁ y₀ y₁ C : ℝ), x₀ ≤ x₁ → y₀ ≤ y₁ →
      (∀ y ∈ Set.Icc y₀ y₁, |∫ x in x₀..x₁, G x y * dirichletKernel N₀ x| ≤ C) →
      |Ibox x₀ x₁ y₀ y₁| ≤ C * ∫ y in y₀..y₁, |dirichletKernel N₁ y| :=
    fun x₀ x₁ y₀ y₁ C hx hy hbd ↦ by
      dsimp [Ibox]; rw [intervalIntegral_swap_of_continuousOn hx hy hcont_F.continuousOn,
        show (∫ y in y₀..y₁, ∫ x in x₀..x₁, G x y * dirichletKernel N₀ x * dirichletKernel N₁ y) =
          ∫ y in y₀..y₁, (∫ x in x₀..x₁, G x y * dirichletKernel N₀ x) * dirichletKernel N₁ y from
          intervalIntegral.integral_congr fun y _ ↦ intervalIntegral.integral_mul_const _ _]
      exact abs_integral_mul_dirichletKernel_le hy N₁
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          ((hG.comp continuous_swap).mul ((continuous_dirichletKernel N₀).comp continuous_snd))
          x₀ x₁) hbd
  let LJ : ℝ := 2 * Real.pi + 6 * Real.log ((J : ℝ) + 20)
  have hLJ_nn : 0 ≤ LJ := by have := two_lt_log_add_twenty J; positivity
  have hinit₀ := integral_abs_dirichletKernel_initial_le N₀ J (by omega)
  have hinit₁ := integral_abs_dirichletKernel_initial_le N₁ J (by omega)
  have hp1 := (hrow_bd E₀ Real.pi 0 Real.pi _ hEpi₀ fun x hx ↦
    abs_integral_zero_to_pi_le N₁ hN₁ (hG.comp ((continuous_const (y := x)).prodMk continuous_id))
      hMG (fun y hy ↦ hbound x ⟨(h0B₀.trans hBE₀).trans hx.1, hx.2⟩ y hy)
      (hvar'.2.1 x ⟨(h0B₀.trans hBE₀).trans hx.1, hx.2⟩)).trans
    (mul_le_mul_of_nonneg_left (integral_abs_dirichletKernel_tail_le N₀ hN₀) (by positivity))
  have hp2 := (hcol_bd 0 E₀ E₁ Real.pi _ (h0B₀.trans hBE₀) hEpi₁ fun y hy ↦
    abs_integral_zero_to_E_le N₀ (by omega)
      (hG.comp (continuous_id.prodMk (continuous_const (y := y))))
      hMG (fun x hx ↦ hbound x hx y ⟨(h0B₁.trans hBE₁).trans hy.1, hy.2⟩)
      (hvar'.1 y ⟨(h0B₁.trans hBE₁).trans hy.1, hy.2⟩)).trans
    (mul_le_mul_of_nonneg_left (integral_abs_dirichletKernel_tail_le N₁ hN₁) (by positivity))
  have hp3 : |Ibox 0 B₀ 0 B₁| ≤ η * LJ ^ 2 := by
    have h1 := hrow_bd 0 B₀ 0 B₁ (η * LJ) h0B₀ fun x hx ↦
      (abs_integral_mul_dirichletKernel_le h0B₁ N₁
        (hG.comp ((continuous_const (y := x)).prodMk continuous_id))
        fun y hy ↦ hsmall x hx y hy).trans (mul_le_mul_of_nonneg_left hinit₁ hη)
    nlinarith [mul_le_mul_of_nonneg_left hinit₀ (mul_nonneg hη hLJ_nn)]
  have hp4 := (hrow_bd 0 B₀ B₁ E₁ _ h0B₀ fun x hx ↦
    abs_intervalIntegral_paired_le N₁ J (by omega) hJM₁ (φ := fun y ↦ G x y)
      (hG.comp ((continuous_const (y := x)).prodMk continuous_id)) hMG
      (fun y hy ↦ hbound x ⟨hx.1, hx.2.trans (hBE₀.trans hEpi₀)⟩ y hy)
      (hvar'.2.1 x ⟨hx.1, hx.2.trans (hBE₀.trans hEpi₀)⟩)).trans
    (mul_le_mul_of_nonneg_left hinit₀ (by positivity))
  have hp5 := (hcol_bd B₀ E₀ 0 B₁ _ hBE₀ h0B₁ fun y hy ↦
    abs_intervalIntegral_paired_le N₀ J (by omega) hJM₀ (φ := fun x ↦ G x y)
      (hG.comp (continuous_id.prodMk (continuous_const (y := y)))) hMG
      (fun x hx ↦ hbound x hx y ⟨hy.1, hy.2.trans (hBE₁.trans hEpi₁)⟩)
      (hvar'.1 y ⟨hy.1, hy.2.trans (hBE₁.trans hEpi₁)⟩)).trans
    (mul_le_mul_of_nonneg_left hinit₁ (by positivity))
  have hp6 := abs_doubleIntegral_paired_le N₀ N₁ J (by omega) (by omega) hJM₀ hJM₁
    hG hMG hV₀ hV₁ hbound hvar
  have hp1' : |Ibox E₀ Real.pi 0 Real.pi| ≤
      2 * ((3 / (Real.log 20) ^ 2) * V₁ + (4 * Real.pi + 3) * MG) *
        (Real.pi / ((N₀ : ℝ) + 1 / 2)) :=
    hp1.trans_eq (by ring)
  have hp2' : |Ibox 0 E₀ E₁ Real.pi| ≤
      2 * ((3 / (Real.log 20) ^ 2) * V₀ + (2 * Real.pi + 3) * MG) *
        (Real.pi / ((N₁ : ℝ) + 1 / 2)) :=
    hp2.trans_eq (by ring)
  have hp3' : |Ibox 0 B₀ 0 B₁| ≤ η * (2 * Real.pi + 6 * Real.log ((J : ℝ) + 20)) ^ 2 :=
    hp3
  have hp45' : |Ibox 0 B₀ B₁ E₁| + |Ibox B₀ E₀ 0 B₁| ≤
      (2 * Real.pi + 6 * Real.log ((J : ℝ) + 20)) *
        ((3 / (Real.log ((J : ℝ) + 20)) ^ 2) * (V₀ + V₁) +
          (6 / ((2 * J + 1 : ℕ) : ℝ)) * MG) :=
    (add_le_add hp4 hp5).trans_eq (by ring)
  change |Ibox 0 Real.pi 0 Real.pi| ≤ _
  rw [hsplit_x 0 E₀ Real.pi 0 Real.pi, hsplit_y 0 E₀ 0 E₁ Real.pi,
    hsplit_x 0 B₀ E₀ 0 E₁, hsplit_y 0 B₀ 0 B₁ E₁, hsplit_y B₀ E₀ 0 B₁ E₁]
  linarith [abs_add_le (((Ibox 0 B₀ 0 B₁ + Ibox 0 B₀ B₁ E₁) +
      (Ibox B₀ E₀ 0 B₁ + Ibox B₀ E₀ B₁ E₁)) + Ibox 0 E₀ E₁ Real.pi) (Ibox E₀ Real.pi 0 Real.pi),
    abs_add_le ((Ibox 0 B₀ 0 B₁ + Ibox 0 B₀ B₁ E₁) + (Ibox B₀ E₀ 0 B₁ + Ibox B₀ E₀ B₁ E₁))
      (Ibox 0 E₀ E₁ Real.pi),
    abs_add_le (Ibox 0 B₀ 0 B₁ + Ibox 0 B₀ B₁ E₁) (Ibox B₀ E₀ 0 B₁ + Ibox B₀ E₀ B₁ E₁),
    abs_add_le (Ibox 0 B₀ 0 B₁) (Ibox 0 B₀ B₁ E₁),
    abs_add_le (Ibox B₀ E₀ 0 B₁) (Ibox B₀ E₀ B₁ E₁)]

private theorem tendsto_pairingError (MG V₀ V₁ V₀₁ : ℝ) :
    Tendsto (fun J : ℕ ↦
      (2 * Real.pi + 6 * Real.log ((J : ℝ) + 20)) *
          ((3 / (Real.log ((J : ℝ) + 20)) ^ 2) * (V₀ + V₁) +
            (6 / ((2 * J + 1 : ℕ) : ℝ)) * MG) +
        ((9 / (Real.log ((J : ℝ) + 20)) ^ 2) * (V₀₁ + V₀ + V₁) +
          (9 / ((2 * J + 1 : ℕ) : ℝ) ^ 2) * MG)) atTop (𝓝 0) := by
  have hinv_log : Tendsto (fun J : ℕ ↦ 1 / Real.log ((J : ℝ) + 20)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (20 : ℝ)))))
  have hinv_log_sq : Tendsto (fun J : ℕ ↦ 1 / (Real.log ((J : ℝ) + 20)) ^ 2) atTop (𝓝 0) := by
    simpa [sq, one_div, mul_inv] using hinv_log.mul hinv_log
  have hinv_lin : Tendsto (fun J : ℕ ↦ 1 / ((2 * J + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩))
  have hinv_lin_sq : Tendsto (fun J : ℕ ↦ 1 / ((2 * J + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [sq, one_div, mul_inv] using hinv_lin.mul hinv_lin
  have hlog_div_lin :
      Tendsto (fun J : ℕ ↦ Real.log ((J : ℝ) + 20) / ((2 * J + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      ((tendsto_const_nhds (x := (40 : ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (20 : ℝ))))))
      (Filter.Eventually.of_forall fun J ↦ by
        have := two_lt_log_add_twenty J; positivity)
      (Filter.Eventually.of_forall fun J ↦ ?_)
    have hpos : (0 : ℝ) < (J : ℝ) + 20 := by positivity
    have hsq_pos : 0 < Real.sqrt ((J : ℝ) + 20) := Real.sqrt_pos.mpr hpos
    have hlog_le : Real.log ((J : ℝ) + 20) ≤ 2 * Real.sqrt ((J : ℝ) + 20) := by
      rw [show Real.log ((J : ℝ) + 20) = 2 * Real.log (Real.sqrt ((J : ℝ) + 20)) by
        rw [← Real.log_rpow hsq_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.sq_sqrt hpos.le]]
      linarith [Real.log_le_sub_one_of_pos hsq_pos]
    have hden_ge : ((J : ℝ) + 20) / 20 ≤ ((2 * J + 1 : ℕ) : ℝ) := by
      have : (J : ℝ) + 20 ≤ 20 * ((2 * J + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : J + 20 ≤ 20 * (2 * J + 1))
      linarith
    have hcalc : (2 * Real.sqrt ((J : ℝ) + 20)) / (((J : ℝ) + 20) / 20) =
        40 / Real.sqrt ((J : ℝ) + 20) := by
      rw [div_eq_div_iff (by positivity) hsq_pos.ne']
      nlinarith [Real.mul_self_sqrt hpos.le]
    exact (div_le_div₀ (by positivity) hlog_le (by positivity) hden_ge).trans_eq hcalc
  have hlog_div_sq :
      Tendsto (fun J : ℕ ↦ Real.log ((J : ℝ) + 20) / (Real.log ((J : ℝ) + 20)) ^ 2)
        atTop (𝓝 0) := hinv_log.congr fun J ↦ by
    have hne : Real.log ((J : ℝ) + 20) ≠ 0 := by linarith [two_lt_log_add_twenty J]
    field_simp [hne]
  rw [show (fun J : ℕ ↦
      (2 * Real.pi + 6 * Real.log ((J : ℝ) + 20)) *
          ((3 / (Real.log ((J : ℝ) + 20)) ^ 2) * (V₀ + V₁) +
            (6 / ((2 * J + 1 : ℕ) : ℝ)) * MG) +
        ((9 / (Real.log ((J : ℝ) + 20)) ^ 2) * (V₀₁ + V₀ + V₁) +
          (9 / ((2 * J + 1 : ℕ) : ℝ) ^ 2) * MG)) = fun J : ℕ ↦
      (6 * Real.pi * (V₀ + V₁) + 9 * (V₀₁ + V₀ + V₁)) * (1 / (Real.log ((J : ℝ) + 20)) ^ 2) +
      18 * (V₀ + V₁) * (Real.log ((J : ℝ) + 20) / (Real.log ((J : ℝ) + 20)) ^ 2) +
      12 * Real.pi * MG * (1 / ((2 * J + 1 : ℕ) : ℝ)) +
      36 * MG * (Real.log ((J : ℝ) + 20) / ((2 * J + 1 : ℕ) : ℝ)) +
      9 * MG * (1 / ((2 * J + 1 : ℕ) : ℝ) ^ 2) from funext fun _ ↦ by ring]
  simpa using (((tendsto_const_nhds.mul hinv_log_sq).add
    (tendsto_const_nhds.mul hlog_div_sq)).add (tendsto_const_nhds.mul hinv_lin)).add
    (tendsto_const_nhds.mul hlog_div_lin) |>.add (tendsto_const_nhds.mul hinv_lin_sq)

/-! ## Part 6: Convergence at the Origin for $C(T^2) \cap BV_\Gamma(T^2)$ -/

private theorem bvGamma_sub_const {f : (Fin 2 → ℝ) → ℝ} (c : ℝ)
    (hf_bv : f ∈ LambdaVariation.BVLambda 2 gammaLog20) :
    (fun x ↦ f x - c) ∈ LambdaVariation.BVLambda 2 gammaLog20 := by
  rw [LambdaVariation.mem_bvLambda_iff_forall_nonempty] at hf_bv ⊢
  intro α hne; rcases hne with ⟨k, hk⟩
  have hm : ∀ a b x, LambdaVariation.mixedDiff (fun z ↦ f z - c) α a b x =
      LambdaVariation.mixedDiff f α a b x := fun a b x ↦ by
    rw [LambdaVariation.mixedDiff_eq_sum_singleton_erase _ hk,
      LambdaVariation.mixedDiff_eq_sum_singleton_erase _ hk]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [LambdaVariation.mixedDiff_singleton]; ring
  have heq : LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) α (fun z ↦ f z - c) =
      LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) α f := by
    simp_rw [LambdaVariation.indexSetVariation_def, LambdaVariation.sliceVariation_def,
      LambdaVariation.variationFiniteSum_def, hm]
  rw [heq]
  exact hf_bv α ⟨k, hk⟩

private theorem rectFourierPartialSum_sub_const {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f)
    (c : ℝ) (N : Fin 2 → ℕ) :
    rectFourierPartialSum N f 0 =
      rectFourierPartialSum N (fun x ↦ f x - c) 0 + rectFourierPartialSum N (fun _ ↦ c) 0 := by
  rw [rectFourierPartialSum_def, rectFourierPartialSum_def, rectFourierPartialSum_def]
  have hcomp : IsCompact (LambdaVariation.torusCube 2) := by
    rw [LambdaVariation.torusCube_def, LambdaVariation.torusInterval_def]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hprod_cont : Continuous (fun t : Fin 2 → ℝ ↦ ∏ s : Fin 2, dirichletKernel (N s) (t s)) := by
    simp_rw [Fin.prod_univ_two]
    exact ((continuous_dirichletKernel (N 0)).comp (continuous_apply 0)).mul
      ((continuous_dirichletKernel (N 1)).comp (continuous_apply 1))
  have hint1 : IntegrableOn (fun t : Fin 2 → ℝ ↦
      (f (0 + t) - c) * ∏ s : Fin 2, dirichletKernel (N s) (t s))
      (LambdaVariation.torusCube 2) volume :=
    (((hf.sub continuous_const).comp (continuous_const.add continuous_id)).mul
      hprod_cont).continuousOn.integrableOn_compact hcomp
  have hint2 : IntegrableOn (fun t : Fin 2 → ℝ ↦ c * ∏ s : Fin 2, dirichletKernel (N s) (t s))
      (LambdaVariation.torusCube 2) volume :=
    (continuous_const.mul hprod_cont).continuousOn.integrableOn_compact hcomp
  rw [show (fun t : Fin 2 → ℝ ↦ f (0 + t) * ∏ s : Fin 2, dirichletKernel (N s) (t s)) =
    fun t : Fin 2 → ℝ ↦ (f (0 + t) - c) * ∏ s : Fin 2, dirichletKernel (N s) (t s) +
      c * ∏ s : Fin 2, dirichletKernel (N s) (t s) from funext fun _ ↦ by ring,
    MeasureTheory.integral_add hint1 hint2, mul_add]

/-- Every continuous coordinatewise $2\pi$-periodic function on $T^2$ belonging to $BV_\Gamma(T^2)$
with $\gamma_n = n / \log^2(n + 20)$ has its rectangular Fourier partial sums converging in the
Pringsheim sense to $f(0, 0)$ at the origin. -/
theorem tendsto_rectFourierPartialSum_zero_of_mem_bvGamma_two
    {f : (Fin 2 → ℝ) → ℝ} (hf_cp : IsContinuousPeriodic f)
    (hf_bv : f ∈ BVLambda 2 gammaLog20) :
    Tendsto (fun N : Fin 2 → ℕ ↦ rectFourierPartialSum N f 0)
      (Filter.pi fun _ ↦ atTop) (𝓝 (f 0)) := by
  have hf_cont : Continuous f := (isContinuousPeriodic_def f).mp hf_cp |>.1
  have hf_per : LambdaVariation.IsCoordPeriodic f := (isContinuousPeriodic_def f).mp hf_cp |>.2
  let f₀ : (Fin 2 → ℝ) → ℝ := fun x ↦ f x - f 0
  have hf₀_cont : Continuous f₀ := hf_cont.sub continuous_const
  have hf₀_per : LambdaVariation.IsCoordPeriodic f₀ := by
    rw [LambdaVariation.isCoordPeriodic_def] at hf_per ⊢; intro i x; dsimp [f₀]; rw [hf_per i x]
  have hf₀_bv : f₀ ∈ LambdaVariation.BVLambda 2 gammaLog20 := bvGamma_sub_const (f 0) hf_bv
  have hconst_tend : Tendsto (fun N : Fin 2 → ℕ ↦ rectFourierPartialSum N (fun _ ↦ f 0) 0)
      (Filter.pi fun _ ↦ atTop) (𝓝 (f 0)) := by
    have hcc := (isClassOfConvergence_def _).mp (isClassOfConvergence_const 2) (fun _ ↦ f 0) ⟨f 0,
      rfl⟩
    have hres := hcc.1 0 (LambdaVariation.zero_mem_torusCube 2)
      (isRegularPoint_of_continuousAt continuous_const.continuousAt)
    rwa [regularValue_eq_of_continuousAt continuous_const.continuousAt] at hres
  have hf₀_tend : Tendsto (fun N : Fin 2 → ℕ ↦ rectFourierPartialSum N f₀ 0)
      (Filter.pi fun _ ↦ atTop) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let G : ℝ → ℝ → ℝ := foldedFunction f₀
    have hG_cont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2) := continuous_foldedFunction hf₀_cont
    have hG_zero : G 0 0 = 0 := foldedFunction_zero hf₀_per (sub_self (f 0))
    let S_box : Set (ℝ × ℝ) := Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi
    have hS_bdd : BddAbove (Set.image (fun p : ℝ × ℝ ↦ |G p.1 p.2|) S_box) :=
      ((isCompact_Icc.prod isCompact_Icc).image (continuous_abs.comp hG_cont)).bddAbove
    let MG : ℝ := sSup (Set.image (fun p : ℝ × ℝ ↦ |G p.1 p.2|) S_box)
    have hG_bound : ∀ x ∈ Set.Icc 0 Real.pi, ∀ y ∈ Set.Icc 0 Real.pi, |G x y| ≤ MG :=
      fun x hx y hy ↦ le_csSup hS_bdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    have hMG_nonneg : 0 ≤ MG :=
      (abs_nonneg _).trans (hG_bound 0 ⟨le_rfl, Real.pi_pos.le⟩ 0 ⟨le_rfl, Real.pi_pos.le⟩)
    rw [LambdaVariation.mem_bvLambda_iff_forall_nonempty] at hf₀_bv
    have hv0_lt := hf₀_bv {0} (Finset.singleton_nonempty 0)
    have hv1_lt := hf₀_bv {1} (Finset.singleton_nonempty 1)
    have hv01_lt := hf₀_bv {0, 1} ⟨0, by decide⟩
    let V₀ := 4 * (LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {0} f₀).toReal
    let V₁ := 4 * (LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {1} f₀).toReal
    let V₀₁ := 4 * (LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {0, 1} f₀).toReal
    rcases (Filter.eventually_atTop.mp ((tendsto_pairingError MG V₀ V₁ V₀₁).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < Real.pi ^ 2 * ε / 3)))) with ⟨J₀, hJ₀⟩
    let J := max 1 J₀; have hJ_err := hJ₀ J (le_max_right 1 J₀)
    let LJ := 2 * Real.pi + 6 * Real.log ((J : ℝ) + 20)
    have hLJ_pos : 0 < LJ := by have := two_lt_log_add_twenty J; positivity
    let η := Real.pi ^ 2 * ε / (3 * LJ ^ 2)
    rcases (Metric.continuousAt_iff.mp hG_cont.continuousAt) η (by positivity) with
      ⟨δ, hδ_pos, hδ⟩
    let A₀ := 2 * ((3 / (Real.log 20) ^ 2) * V₁ + (4 * Real.pi + 3) * MG)
    let A₁ := 2 * ((3 / (Real.log 20) ^ 2) * V₀ + (2 * Real.pi + 3) * MG)
    let Ctail := A₀ + A₁
    obtain ⟨K₁, hK₁⟩ := exists_nat_ge (((2 * J + 1 : ℕ) : ℝ) * Real.pi / δ)
    obtain ⟨K₂, hK₂⟩ := exists_nat_ge (6 * Ctail * Real.pi / (Real.pi ^ 2 * ε))
    let N₀ := max (2 * J + 2) (max (K₁ + 1) (K₂ + 1))
    have hN₀_ge : ∀ {N : ℕ}, N₀ ≤ N →
        4 ≤ N ∧ J ≤ (N - 1) / 2 ∧ gridPt N (2 * J + 1) < δ ∧
          Ctail * (Real.pi / ((N : ℝ) + 1 / 2)) < Real.pi ^ 2 * ε / 6 := fun {N} hN ↦ by
      have hN1 : 2 * J + 2 ≤ N := (le_max_left _ _).trans hN
      have hN2 : K₁ + 1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
      have hN3 : K₂ + 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
      have hpos_den : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
      refine ⟨by omega, by omega, ?_, ?_⟩
      · have hK1_lt : ((2 * J + 1 : ℕ) : ℝ) * Real.pi / δ < (N : ℝ) + 1 / 2 := by
          linarith [(by exact_mod_cast hN2 : (K₁ : ℝ) + 1 ≤ N)]
        rw [gridPt_def, mul_div_assoc',
          div_lt_iff₀ hpos_den]; rw [div_lt_iff₀ hδ_pos] at hK1_lt; linarith
      · have hK2_lt : 6 * Ctail * Real.pi / (Real.pi ^ 2 * ε) < (N : ℝ) + 1 / 2 := by
          linarith [(by exact_mod_cast hN3 : (K₂ : ℝ) + 1 ≤ N)]
        rw [div_lt_iff₀ (by positivity : 0 < Real.pi ^ 2 * ε)] at hK2_lt
        rw [← mul_div_assoc, div_lt_div_iff₀ hpos_den (by norm_num : (0 : ℝ) < 6)]; linarith
    filter_upwards [(Filter.tendsto_pi.mp tendsto_id 0).eventually (Filter.eventually_ge_atTop N₀),
      (Filter.tendsto_pi.mp tendsto_id 1).eventually (Filter.eventually_ge_atTop N₀)]
      with N hN_0 hN_1
    rcases hN₀_ge hN_0 with ⟨h4_0, hJM_0, hδ_0, htail_0⟩
    rcases hN₀_ge hN_1 with ⟨h4_1, hJM_1, hδ_1, htail_1⟩
    rw [Real.dist_eq, sub_zero, rectFourierPartialSum_zero_eq_folded hf₀_cont N,
      abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi ^ 2)]
    have hsmall : ∀ x ∈ Set.Icc 0 (gridPt (N 0) (2 * J + 1)),
        ∀ y ∈ Set.Icc 0 (gridPt (N 1) (2 * J + 1)), |G x y| ≤ η := fun x hx y hy ↦ by
      have hlt := hδ (show dist (x, y) (0, 0) < δ by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
          abs_of_nonneg hx.1, abs_of_nonneg hy.1]
        exact max_lt (hx.2.trans_lt hδ_0) (hy.2.trans_lt hδ_1))
      rw [Real.dist_eq, hG_zero, sub_zero] at hlt; exact hlt.le
    have hdbl := doubleIntegral_folded_le (N 0) (N 1) J h4_0 h4_1 hJM_0 hJM_1
      hG_cont hMG_nonneg (by positivity) (by positivity) (by positivity) hG_bound hsmall
      ((boundedVarOnPi2D_def G V₀ V₁ V₀₁).mpr ⟨fun _ hy ↦ foldedFunction_var₀ hv0_lt hy,
        fun _ hx ↦ foldedFunction_var₁ hv1_lt hx, foldedFunction_var₀₁ hv01_lt⟩)
    have htail_sum :
        A₀ * (Real.pi / ((N 0 : ℝ) + 1 / 2)) + A₁ * (Real.pi / ((N 1 : ℝ) + 1 / 2)) <
          Real.pi ^ 2 * ε / 3 := by
      have h1 : A₀ * (Real.pi / ((N 0 : ℝ) + 1 / 2)) ≤ Ctail * (Real.pi / ((N 0 : ℝ) + 1 / 2)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
      have h2 : A₁ * (Real.pi / ((N 1 : ℝ) + 1 / 2)) ≤ Ctail * (Real.pi / ((N 1 : ℝ) + 1 / 2)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
      dsimp only [id] at htail_0 htail_1; linarith
    have hsmall_eq : η * LJ ^ 2 = Real.pi ^ 2 * ε / 3 := by dsimp [η]; field_simp [hLJ_pos.ne']
    have htotal_lt : |∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
        G x y * dirichletKernel (N 0) x * dirichletKernel (N 1) y| < Real.pi ^ 2 * ε := by
      dsimp [A₀, A₁, LJ] at hdbl htail_sum hsmall_eq; linarith
    exact (mul_lt_mul_of_pos_left htotal_lt (by positivity)).trans_eq
      (by field_simp [Real.pi_ne_zero])
  have hfinal := hf₀_tend.add hconst_tend; rw [zero_add] at hfinal
  refine hfinal.congr fun N ↦ (rectFourierPartialSum_sub_const hf_cont (f 0) N).symm

end Papers.arxiv_1210_4440

end
end
