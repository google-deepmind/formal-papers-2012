/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.PattersonSullivanConformal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laplace–Beltrami Eigenfunction Theorem for `pattersonEigenfunction`

Proves unconditionally that for **every** Radon functional
$\mu \in \mathrm{WeakDual}\ \mathbb{R}\ C(\mathrm{OnePoint}\ \mathbb{C}, \mathbb{R})$,
every spectral parameter $s \in \mathbb{R}$, and every $p \in \mathbb{H}^3$:
$$\Delta_{\mathbb{H}^3}\!\left(\mathrm{pattersonEigenfunction}\ \mu\ s\right)(p)
  = s (2 - s) \cdot \mathrm{pattersonEigenfunction}\ \mu\ s\ p.$$

Combined with `pattersonEigenfunction_invariant` (`PattersonSullivanConformal.lean`), any
$\Gamma$-conformal density $\mu$ of dimension $\delta$ yields a positive, $\Gamma$-invariant
$\Delta_{\mathbb{H}^3}$-eigenfunction on $\Gamma \backslash \mathbb{H}^3$ with eigenvalue
$\lambda_0 = \delta (2 - \delta)$.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Filter Topology

/-! ### 1. 1D Mean-Value Taylor Remainder Bound -/

/-- If `f` is twice differentiable on `(t₀ - δ, t₀ + δ)` with `|f'' u| ≤ M`, then
`|f t - f t₀ - (t - t₀) * f' t₀| ≤ M * (t - t₀) ^ 2` for all `|t - t₀| < δ`. -/
private lemma abs_taylor_le_of_deriv2_bound (f f' f'' : ℝ → ℝ) (t₀ δ M : ℝ)
    (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf : ∀ u, |u - t₀| < δ → HasDerivAt f (f' u) u)
    (hf' : ∀ u, |u - t₀| < δ → HasDerivAt f' (f'' u) u)
    (hbound : ∀ u, |u - t₀| < δ → |f'' u| ≤ M) :
    ∀ t, |t - t₀| < δ → |f t - f t₀ - (t - t₀) * f' t₀| ≤ M * (t - t₀) ^ 2 := by
  intro t ht
  by_cases hteq : t = t₀
  · subst hteq; simp
  let a := min t t₀
  let b := max t t₀
  have hsub : Set.Icc a b ⊆ {u : ℝ | |u - t₀| < δ} := by
    intro u ⟨hua, hub⟩
    rw [abs_lt] at ht
    change |u - t₀| < δ
    rw [abs_lt]
    have h1 : a ≤ u := hua
    have h2 : u ≤ b := hub
    have ha_ge : t₀ - δ < a := lt_min (by linarith) (by linarith)
    have hb_le : b < t₀ + δ := max_lt (by linarith) (by linarith)
    constructor <;> linarith
  have hconv : Convex ℝ (Set.Icc a b) := convex_Icc a b
  -- First, bound |f' u - f' t₀| ≤ M * |t - t₀| on [a, b]
  have hf'_lip : ∀ u ∈ Set.Icc a b, |f' u - f' t₀| ≤ M * |t - t₀| := by
    intro u hu
    have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f') (f' := f'') (s := Set.Icc a b) (C := M)
      (fun v hv ↦ (hf' v (hsub hv)).hasDerivWithinAt)
      (fun v hv ↦ by simpa [Real.norm_eq_abs] using hbound v (hsub hv))
      (show t₀ ∈ Set.Icc a b from ⟨min_le_right t t₀, le_max_right t t₀⟩) hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hu_le : |u - t₀| ≤ |t - t₀| := by
      rcases le_total t t₀ with hle | hle
      · have ha' : a = t := min_eq_left hle
        have hb' : b = t₀ := max_eq_right hle
        rw [ha', hb'] at hu
        rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith)]
        linarith [hu.1]
      · have ha' : a = t₀ := min_eq_right hle
        have hb' : b = t := max_eq_left hle
        rw [ha', hb'] at hu
        rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith)]
        linarith [hu.2]
    exact hmv.trans (mul_le_mul_of_nonneg_left hu_le hM)
  -- Second, apply MVT to g u = f u - f t₀ - (u - t₀) * f' t₀ on [a, b]
  let g : ℝ → ℝ := fun u ↦ f u - f t₀ - (u - t₀) * f' t₀
  let g' : ℝ → ℝ := fun u ↦ f' u - f' t₀
  have hg_deriv : ∀ u ∈ Set.Icc a b, HasDerivWithinAt g (g' u) (Set.Icc a b) u := by
    intro u hu
    have h1 : HasDerivAt f (f' u) u := hf u (hsub hu)
    have h2 : HasDerivAt (fun u ↦ (u - t₀) * f' t₀) (f' t₀) u := by
      simpa using ((hasDerivAt_id u).sub_const t₀).mul_const (f' t₀)
    exact ((h1.sub_const (f t₀)).sub h2).hasDerivWithinAt
  have hmv2 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := g') (s := Set.Icc a b) (C := M * |t - t₀|)
    hg_deriv
    (fun u hu ↦ by simpa [Real.norm_eq_abs, g'] using hf'_lip u hu)
    (show t₀ ∈ Set.Icc a b from ⟨min_le_right t t₀, le_max_right t t₀⟩)
    (show t ∈ Set.Icc a b from ⟨min_le_left t t₀, le_max_left t t₀⟩)
  have hgt0 : g t₀ = 0 := by simp [g]
  rw [hgt0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv2
  have hsq : M * |t - t₀| * |t - t₀| = M * (t - t₀) ^ 2 := by
    rw [mul_assoc, ← sq, sq_abs]
  rw [hsq] at hmv2
  exact hmv2

/-! ### 2. Continuous Auxiliary Rational Functions on $\partial \mathbb{H}^3$ -/

/-- The denominator `D(x, y, t; ξ) = (x - ξ.re)^2 + (y - ξ.im)^2 + t^2`. -/
private def h3Den (x y t : ℝ) (ξ : ℂ) : ℝ :=
  (x - ξ.re) ^ 2 + (y - ξ.im) ^ 2 + t ^ 2

private lemma h3Den_pos {x y t : ℝ} (ht : 0 < t) (ξ : ℂ) : 0 < h3Den x y t ξ := by
  dsimp only [h3Den]; positivity

private lemma continuous_h3Den (x y t : ℝ) : Continuous (h3Den x y t) := by
  unfold h3Den
  exact (((continuous_const.sub Complex.continuous_re).pow 2).add
    ((continuous_const.sub Complex.continuous_im).pow 2)).add continuous_const

private lemma h3Den_eq_normSq (x y t : ℝ) (ξ : ℂ) :
    h3Den x y t ξ = Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I - ξ) + t ^ 2 := by
  dsimp only [h3Den]
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.add_im,
    Complex.mul_im, zero_add]
  ring

private lemma continuous_onePoint_zero_infty (f : ℂ → ℝ) (hf : Continuous f)
    (htend : Tendsto f (cocompact ℂ) (𝓝 0)) :
    Continuous (fun p : OnePoint ℂ ↦
      match p with | OnePoint.infty => (0 : ℝ) | OnePoint.some ξ => f ξ) := by
  rw [continuous_iff_continuousAt]
  intro p
  cases p with
  | infty =>
    rw [OnePoint.continuousAt_infty]
    intro s hs
    rcases Filter.mem_cocompact.mp (htend hs) with ⟨K, hK_comp, hK_sub⟩
    exact ⟨K, hK_comp.isClosed, hK_comp, hK_sub⟩
  | coe ξ =>
    rw [OnePoint.continuousAt_coe]
    exact hf.continuousAt

/-- Continuous extension of `ξ ↦ (x - ξ.re) / h3Den x y t ξ` by `0` at `∞`. -/
private noncomputable def h3AuxV (x y t : ℝ) (ht : 0 < t) : C(OnePoint ℂ, ℝ) where
  toFun
    | OnePoint.infty => 0
    | OnePoint.some ξ => (x - ξ.re) / h3Den x y t ξ
  continuous_toFun := by
    refine continuous_onePoint_zero_infty _ ?_ ?_
    · exact (continuous_const.sub Complex.continuous_re).div
        (continuous_h3Den x y t) fun ξ ↦ (h3Den_pos ht ξ).ne'
    · rw [Metric.tendsto_nhds]
      intro ε hε
      let R : ℝ := |x| + |y| + 2 / ε + 1
      refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℂ) R,
        isCompact_closedBall 0 R, fun ξ hξ ↦ ?_⟩
      have hgt : R < ‖ξ‖ := by
        simpa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hξ
      have hdist_ge : 2 / ε < ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := by
        have h1 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ |x| + |y| := by
          calc ‖(x : ℂ) + (y : ℂ) * Complex.I‖
              ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |x| + |y| := by simp [Complex.norm_real]
        have h2 : ‖ξ‖ - ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := by
          have h := norm_sub_le ((x : ℂ) + (y : ℂ) * Complex.I)
            ((x : ℂ) + (y : ℂ) * Complex.I - ξ)
          rw [sub_sub_cancel] at h
          linarith
        linarith
      have hden_ge : ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ ^ 2 ≤ h3Den x y t ξ := by
        rw [h3Den_eq_normSq, Complex.normSq_eq_norm_sq]
        linarith [sq_nonneg t]
      have hnum_le : |x - ξ.re| ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := by
        have hre : ((x : ℂ) + (y : ℂ) * Complex.I - ξ).re = x - ξ.re := by simp
        rw [← hre]
        exact Complex.abs_re_le_norm _
      have hd_pos : 0 < ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := lt_trans (by positivity) hdist_ge
      change dist ((x - ξ.re) / h3Den x y t ξ) 0 < ε
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (h3Den_pos ht ξ)]
      calc |x - ξ.re| / h3Den x y t ξ
          ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ / ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ ^ 2 := by
            gcongr
        _ = 1 / ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := by field_simp [hd_pos.ne']
        _ < 1 / (2 / ε) := by gcongr
        _ = ε / 2 := by field_simp [hε.ne']
        _ < ε := half_lt_self hε

/-- Continuous extension of `ξ ↦ (y - ξ.im) / h3Den x y t ξ` by `0` at `∞`. -/
private noncomputable def h3AuxW (x y t : ℝ) (ht : 0 < t) : C(OnePoint ℂ, ℝ) where
  toFun
    | OnePoint.infty => 0
    | OnePoint.some ξ => (y - ξ.im) / h3Den x y t ξ
  continuous_toFun := by
    refine continuous_onePoint_zero_infty _ ?_ ?_
    · exact (continuous_const.sub Complex.continuous_im).div
        (continuous_h3Den x y t) fun ξ ↦ (h3Den_pos ht ξ).ne'
    · rw [Metric.tendsto_nhds]
      intro ε hε
      let R : ℝ := |x| + |y| + 2 / ε + 1
      refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℂ) R,
        isCompact_closedBall 0 R, fun ξ hξ ↦ ?_⟩
      have hgt : R < ‖ξ‖ := by
        simpa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hξ
      have hdist_ge : 2 / ε < ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := by
        have h1 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ |x| + |y| := by
          calc ‖(x : ℂ) + (y : ℂ) * Complex.I‖
              ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |x| + |y| := by simp [Complex.norm_real]
        have h2 : ‖ξ‖ - ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := by
          have h := norm_sub_le ((x : ℂ) + (y : ℂ) * Complex.I)
            ((x : ℂ) + (y : ℂ) * Complex.I - ξ)
          rw [sub_sub_cancel] at h
          linarith
        linarith
      have hden_ge : ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ ^ 2 ≤ h3Den x y t ξ := by
        rw [h3Den_eq_normSq, Complex.normSq_eq_norm_sq]
        linarith [sq_nonneg t]
      have hnum_le : |y - ξ.im| ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := by
        have him : ((x : ℂ) + (y : ℂ) * Complex.I - ξ).im = y - ξ.im := by simp
        rw [← him]
        exact Complex.abs_im_le_norm _
      have hd_pos : 0 < ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := lt_trans (by positivity) hdist_ge
      change dist ((y - ξ.im) / h3Den x y t ξ) 0 < ε
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (h3Den_pos ht ξ)]
      calc |y - ξ.im| / h3Den x y t ξ
          ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ / ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ ^ 2 := by
            gcongr
        _ = 1 / ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := by field_simp [hd_pos.ne']
        _ < 1 / (2 / ε) := by gcongr
        _ = ε / 2 := by field_simp [hε.ne']
        _ < ε := half_lt_self hε

/-- Continuous extension of `ξ ↦ 1 / h3Den x y t ξ` by `0` at `∞`. -/
private noncomputable def h3AuxQ (x y t : ℝ) (ht : 0 < t) : C(OnePoint ℂ, ℝ) where
  toFun
    | OnePoint.infty => 0
    | OnePoint.some ξ => 1 / h3Den x y t ξ
  continuous_toFun := by
    refine continuous_onePoint_zero_infty _ ?_ ?_
    · exact continuous_const.div (continuous_h3Den x y t) fun ξ ↦ (h3Den_pos ht ξ).ne'
    · rw [Metric.tendsto_nhds]
      intro ε hε
      let R : ℝ := |x| + |y| + 2 / ε + 2
      refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℂ) R,
        isCompact_closedBall 0 R, fun ξ hξ ↦ ?_⟩
      have hgt : R < ‖ξ‖ := by
        simpa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hξ
      have hdist_ge : 2 / ε + 1 < ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := by
        have h1 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ |x| + |y| := by
          calc ‖(x : ℂ) + (y : ℂ) * Complex.I‖
              ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |x| + |y| := by simp [Complex.norm_real]
        have h2 : ‖ξ‖ - ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := by
          have h := norm_sub_le ((x : ℂ) + (y : ℂ) * Complex.I)
            ((x : ℂ) + (y : ℂ) * Complex.I - ξ)
          rw [sub_sub_cancel] at h
          linarith
        linarith
      have hden_ge : ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ ^ 2 ≤ h3Den x y t ξ := by
        rw [h3Den_eq_normSq, Complex.normSq_eq_norm_sq]
        linarith [sq_nonneg t]
      have hd_ge1 : 1 ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := by
        have : (0 : ℝ) < 2 / ε := by positivity
        linarith
      have hsq_ge : ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ ≤
          ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ ^ 2 := by nlinarith
      change dist (1 / h3Den x y t ξ) 0 < ε
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos (h3Den_pos ht ξ))]
      calc 1 / h3Den x y t ξ
          ≤ 1 / ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ := by
            gcongr; exact hsq_ge.trans hden_ge
        _ < 1 / (2 / ε) := by gcongr; linarith
        _ = ε / 2 := by field_simp [hε.ne']
        _ < ε := half_lt_self hε

/-- Uniform positive lower and upper bounds on `h3NormPoissonSphere` over a finite box. -/
private lemma h3NormPoissonSphere_box_bounds (x₀ y₀ t₀ x y t : ℝ) (ht₀ : 0 < t₀) (ht : 0 < t)
    (hx : |x - x₀| < t₀ / 2) (hy : |y - y₀| < t₀ / 2)
    (ht_lo : t₀ / 2 < t) (ht_hi : t < 3 * t₀ / 2) (ξ : ℂ) :
    let S : ℝ := |x₀| + |y₀| + t₀ + 1
    (t₀ / 2) / (2 * (S ^ 2 + 1) + (3 * t₀ / 2) ^ 2) ≤
      h3NormPoissonSphere ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ (OnePoint.some ξ) ∧
    h3NormPoissonSphere ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ (OnePoint.some ξ) ≤
      (3 * t₀ / 2) * (2 * (1 + S ^ 2) * (4 / t₀ ^ 2) + 2) := by
  intro S
  have hD_ge_t2 : t ^ 2 ≤ h3Den x y t ξ := by
    dsimp only [h3Den]; linarith [sq_nonneg (x - ξ.re), sq_nonneg (y - ξ.im)]
  have hD_ge_t0 : t₀ ^ 2 / 4 ≤ h3Den x y t ξ := by nlinarith only [ht₀, ht_lo, hD_ge_t2]
  have hP_eq : h3NormPoissonSphere ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ (OnePoint.some ξ) =
      t * (Complex.normSq ξ + 1) / h3Den x y t ξ := by
    change h3NormPoissonKernel ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ ξ = _
    dsimp only [h3NormPoissonKernel, h3PoissonKernel, h3Basepoint]
    rw [h3Den_eq_normSq]
    simp only [zero_sub, norm_neg, Complex.sq_norm, one_pow]
    have h1 : 0 < Complex.normSq ξ + 1 := by linarith [Complex.normSq_nonneg ξ]
    have h2 : 0 < Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I - ξ) + t ^ 2 := by
      linarith [Complex.normSq_nonneg ((x : ℂ) + (y : ℂ) * Complex.I - ξ), sq_pos_of_pos ht]
    field_simp [h1.ne', h2.ne']
  have hxy_le : x ^ 2 + y ^ 2 ≤ S ^ 2 := by
    have hx' : |x| ≤ |x₀| + t₀ / 2 := by
      have := abs_sub_abs_le_abs_sub x x₀; linarith
    have hy' : |y| ≤ |y₀| + t₀ / 2 := by
      have := abs_sub_abs_le_abs_sub y y₀; linarith
    have hsum : |x| + |y| ≤ S := by dsimp only [S]; linarith
    nlinarith only [hsum, sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]
  have hns_eq : Complex.normSq ξ = ξ.re ^ 2 + ξ.im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  have htri_up : Complex.normSq ξ + 1 ≤ 2 * h3Den x y t ξ + (2 * S ^ 2 + 1) := by
    rw [hns_eq]; dsimp only [h3Den]
    have h1 : ξ.re ^ 2 ≤ 2 * (x - ξ.re) ^ 2 + 2 * x ^ 2 := by
      nlinarith only [sq_nonneg (ξ.re - 2 * x)]
    have h2 : ξ.im ^ 2 ≤ 2 * (y - ξ.im) ^ 2 + 2 * y ^ 2 := by
      nlinarith only [sq_nonneg (ξ.im - 2 * y)]
    linarith only [h1, h2, hxy_le, sq_nonneg t]
  have htri_lo : h3Den x y t ξ ≤
      (2 * (S ^ 2 + 1) + (3 * t₀ / 2) ^ 2) * (Complex.normSq ξ + 1) := by
    rw [hns_eq]; dsimp only [h3Den]
    have h1 : (x - ξ.re) ^ 2 ≤ 2 * ξ.re ^ 2 + 2 * x ^ 2 := by
      nlinarith only [sq_nonneg (x + ξ.re)]
    have h2 : (y - ξ.im) ^ 2 ≤ 2 * ξ.im ^ 2 + 2 * y ^ 2 := by
      nlinarith only [sq_nonneg (y + ξ.im)]
    have h3 : t ^ 2 ≤ (3 * t₀ / 2) ^ 2 := by nlinarith only [ht, ht_hi]
    have h4 : 0 ≤ (2 * S ^ 2 + (3 * t₀ / 2) ^ 2) * (ξ.re ^ 2 + ξ.im ^ 2) := by positivity
    linarith only [h1, h2, hxy_le, h3, h4]
  constructor
  · rw [hP_eq]
    have hden_pos : 0 < 2 * (S ^ 2 + 1) + (3 * t₀ / 2) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden_pos (h3Den_pos ht ξ)]
    have h1 : (t₀ / 2) * h3Den x y t ξ ≤
        (t₀ / 2) * ((2 * (S ^ 2 + 1) + (3 * t₀ / 2) ^ 2) * (Complex.normSq ξ + 1)) :=
      mul_le_mul_of_nonneg_left htri_lo (by positivity)
    have h2 : (t₀ / 2) * (Complex.normSq ξ + 1) ≤ t * (Complex.normSq ξ + 1) :=
      mul_le_mul_of_nonneg_right ht_lo.le (by linarith only [Complex.normSq_nonneg ξ])
    have h3 : (2 * (S ^ 2 + 1) + (3 * t₀ / 2) ^ 2) * ((t₀ / 2) * (Complex.normSq ξ + 1)) ≤
        (2 * (S ^ 2 + 1) + (3 * t₀ / 2) ^ 2) * (t * (Complex.normSq ξ + 1)) :=
      mul_le_mul_of_nonneg_left h2 hden_pos.le
    linarith only [h1, h3]
  · rw [hP_eq, div_le_iff₀ (h3Den_pos ht ξ)]
    have h4d : 1 ≤ (4 / t₀ ^ 2) * h3Den x y t ξ := by
      have : (0 : ℝ) < t₀ ^ 2 := sq_pos_of_pos ht₀
      rw [div_mul_eq_mul_div, one_le_div this]
      linarith only [hD_ge_t0]
    have h1 : Complex.normSq ξ + 1 ≤ (2 * (1 + S ^ 2) * (4 / t₀ ^ 2) + 2) * h3Den x y t ξ := by
      have hcoef : 2 * S ^ 2 + 1 ≤ 2 * (1 + S ^ 2) := by linarith only
      have hstep : 2 * (1 + S ^ 2) ≤ 2 * (1 + S ^ 2) * ((4 / t₀ ^ 2) * h3Den x y t ξ) :=
        le_mul_of_one_le_right (by positivity) h4d
      linarith only [htri_up, hcoef, hstep]
    have hA : t * (Complex.normSq ξ + 1) ≤
        t * ((2 * (1 + S ^ 2) * (4 / t₀ ^ 2) + 2) * h3Den x y t ξ) :=
      mul_le_mul_of_nonneg_left h1 ht.le
    have hB : t * ((2 * (1 + S ^ 2) * (4 / t₀ ^ 2) + 2) * h3Den x y t ξ) ≤
        (3 * t₀ / 2) * ((2 * (1 + S ^ 2) * (4 / t₀ ^ 2) + 2) * h3Den x y t ξ) :=
      mul_le_mul_of_nonneg_right ht_hi.le (mul_nonneg (by positivity) (h3Den_pos ht ξ).le)
    linarith only [hA, hB]

/-- Uniform bounds on `h3AuxV`, `h3AuxW`, `h3AuxQ`, and `h3NormPoissonSphereRpow` on any
neighborhood of `(x₀, y₀, t₀)` (`t₀ > 0`). -/
private lemma h3Aux_uniform_bounds (x₀ y₀ t₀ s : ℝ) (ht₀ : 0 < t₀) :
    let δ := t₀ / 2
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ x y t : ℝ, |x - x₀| < δ → |y - y₀| < δ → |t - t₀| < δ →
        ∀ (ht : 0 < t) (p : OnePoint ℂ),
          |h3AuxV x y t ht p| ≤ B ∧
          |h3AuxW x y t ht p| ≤ B ∧
          |h3AuxQ x y t ht p| ≤ B ∧
          |h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s p| ≤ B := by
  intro δ
  have hδ_eq : δ = t₀ / 2 := rfl
  have hδ : 0 < δ := half_pos ht₀
  -- On the box |x - x₀| < δ, |y - y₀| < δ, |t - t₀| < δ:
  -- t ∈ (t₀/2, 3 t₀/2), so 1/D ≤ 4/t₀^2, |x - a|/D ≤ 1/(2t) ≤ 1/t₀, |y - b|/D ≤ 1/t₀,
  -- and P_norm(x,y,t; ξ) is bounded above and below by positive constants depending on x₀,y₀,t₀!
  set S : ℝ := |x₀| + |y₀| + t₀ + 1
  have hS_nn : 0 ≤ S := by positivity
  let M_pos : ℝ := (3 * t₀ / 2) * (2 * (1 + S ^ 2) * (4 / t₀ ^ 2) + 2)
  let m_pos : ℝ := (t₀ / 2) / (2 * (S ^ 2 + 1) + (3 * t₀ / 2) ^ 2)
  have hm_pos : 0 < m_pos := by positivity
  have hM_pos : 0 < M_pos := by positivity
  let B : ℝ := max (max (1 / t₀) (4 / t₀ ^ 2)) (max (M_pos ^ s) (m_pos ^ s))
  refine ⟨B, le_trans (by positivity : (0 : ℝ) ≤ 1 / t₀)
    ((le_max_left _ _).trans (le_max_left _ _)),
    fun x y t hx hy ht_box ht p ↦ ?_⟩
  have ht_lo : t₀ / 2 < t := by rw [abs_lt] at ht_box; linarith
  have ht_hi : t < 3 * t₀ / 2 := by rw [abs_lt] at ht_box; linarith
  have hB_v : 1 / t₀ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB_q : 4 / t₀ ^ 2 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB_hi : M_pos ^ s ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB_lo : m_pos ^ s ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB_nn : 0 ≤ B := le_trans (by positivity : (0 : ℝ) ≤ 1 / t₀) hB_v
  cases p with
  | infty =>
    refine ⟨by simp [h3AuxV, hB_nn], by simp [h3AuxW, hB_nn], by simp [h3AuxQ, hB_nn], ?_⟩
    change |t ^ s| ≤ B
    rw [abs_of_pos (Real.rpow_pos_of_pos ht s)]
    have htm : m_pos ≤ t := by
      have hden_ge1 : (1 : ℝ) ≤ 2 * (S ^ 2 + 1) + (3 * t₀ / 2) ^ 2 := by
        nlinarith [sq_nonneg S, sq_nonneg (3 * t₀ / 2)]
      have : m_pos ≤ t₀ / 2 := div_le_self (by positivity) hden_ge1
      linarith
    have htM : t ≤ M_pos := by
      have hfac : (1 : ℝ) ≤ 2 * (1 + S ^ 2) * (4 / t₀ ^ 2) + 2 := by
        have : (0 : ℝ) ≤ 2 * (1 + S ^ 2) * (4 / t₀ ^ 2) := by positivity
        linarith
      have : 3 * t₀ / 2 ≤ M_pos := by
        dsimp only [M_pos]
        nlinarith
      linarith
    rcases le_total 0 s with hs | hs
    · exact (Real.rpow_le_rpow ht.le htM hs).trans hB_hi
    · exact (Real.rpow_le_rpow_of_nonpos hm_pos htm hs).trans hB_lo
  | coe ξ =>
    have hD_ge_t2 : t ^ 2 ≤ h3Den x y t ξ := by
      dsimp only [h3Den]; linarith [sq_nonneg (x - ξ.re), sq_nonneg (y - ξ.im)]
    have hD_ge_t0 : t₀ ^ 2 / 4 ≤ h3Den x y t ξ := by nlinarith
    have hV : |h3AuxV x y t ht (OnePoint.some ξ)| ≤ 1 / t₀ := by
      change |(x - ξ.re) / h3Den x y t ξ| ≤ 1 / t₀
      rw [abs_div, abs_of_pos (h3Den_pos ht ξ), div_le_div_iff₀ (h3Den_pos ht ξ) ht₀]
      have h1 : |x - ξ.re| * t₀ ≤ 2 * (|x - ξ.re| * t) := by
        have : t₀ ≤ 2 * t := by linarith
        nlinarith [abs_nonneg (x - ξ.re)]
      have h2 : 2 * (|x - ξ.re| * t) ≤ (x - ξ.re) ^ 2 + t ^ 2 := by
        nlinarith [sq_nonneg (|x - ξ.re| - t), sq_abs (x - ξ.re)]
      dsimp only [h3Den]
      linarith [sq_nonneg (y - ξ.im)]
    have hW : |h3AuxW x y t ht (OnePoint.some ξ)| ≤ 1 / t₀ := by
      change |(y - ξ.im) / h3Den x y t ξ| ≤ 1 / t₀
      rw [abs_div, abs_of_pos (h3Den_pos ht ξ), div_le_div_iff₀ (h3Den_pos ht ξ) ht₀]
      have h1 : |y - ξ.im| * t₀ ≤ 2 * (|y - ξ.im| * t) := by
        have : t₀ ≤ 2 * t := by linarith
        nlinarith [abs_nonneg (y - ξ.im)]
      have h2 : 2 * (|y - ξ.im| * t) ≤ (y - ξ.im) ^ 2 + t ^ 2 := by
        nlinarith [sq_nonneg (|y - ξ.im| - t), sq_abs (y - ξ.im)]
      dsimp only [h3Den]
      linarith [sq_nonneg (x - ξ.re)]
    have hQ : |h3AuxQ x y t ht (OnePoint.some ξ)| ≤ 4 / t₀ ^ 2 := by
      change |1 / h3Den x y t ξ| ≤ 4 / t₀ ^ 2
      rw [abs_of_pos (div_pos one_pos (h3Den_pos ht ξ)),
        div_le_div_iff₀ (h3Den_pos ht ξ) (sq_pos_of_pos ht₀)]
      linarith
    have hP_pos : 0 < h3NormPoissonSphere ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩
        (OnePoint.some ξ) := h3NormPoissonSphere_pos _ _
    obtain ⟨hP_ge, hP_le⟩ := h3NormPoissonSphere_box_bounds x₀ y₀ t₀ x y t ht₀ ht
      (by simpa [hδ_eq] using hx) (by simpa [hδ_eq] using hy) ht_lo ht_hi ξ
    refine ⟨hV.trans hB_v, hW.trans hB_v, hQ.trans hB_q, ?_⟩
    change |h3NormPoissonSphere ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ (OnePoint.some ξ) ^ s| ≤ B
    rw [abs_of_pos (Real.rpow_pos_of_pos hP_pos s)]
    rcases le_total 0 s with hs | hs
    · exact (Real.rpow_le_rpow hP_pos.le hP_le hs).trans hB_hi
    · exact (Real.rpow_le_rpow_of_nonpos hm_pos hP_ge hs).trans hB_lo

/-! ### 3. Pointwise Partial Derivatives and Laplace–Beltrami Eigenvalue Identity -/

/-- Exact first and second `x`-partial derivatives of `P_norm(x, y, t; p)^s` as elements of
`C(OnePoint ℂ, ℝ)`. -/
private noncomputable def h3PowDx1 (x y t s : ℝ) (ht : 0 < t) : C(OnePoint ℂ, ℝ) :=
  (-2 * s) • (h3AuxV x y t ht * h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s)

private noncomputable def h3PowDx2 (x y t s : ℝ) (ht : 0 < t) : C(OnePoint ℂ, ℝ) :=
  (((-2 * s) • h3AuxQ x y t ht) + ((4 * s * (s + 1)) • (h3AuxV x y t ht * h3AuxV x y t ht))) *
    h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s

/-- Exact first and second `y`-partial derivatives of `P_norm(x, y, t; p)^s` as elements of
`C(OnePoint ℂ, ℝ)`. -/
private noncomputable def h3PowDy1 (x y t s : ℝ) (ht : 0 < t) : C(OnePoint ℂ, ℝ) :=
  (-2 * s) • (h3AuxW x y t ht * h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s)

private noncomputable def h3PowDy2 (x y t s : ℝ) (ht : 0 < t) : C(OnePoint ℂ, ℝ) :=
  (((-2 * s) • h3AuxQ x y t ht) + ((4 * s * (s + 1)) • (h3AuxW x y t ht * h3AuxW x y t ht))) *
    h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s

/-- Exact first and second `t`-partial derivatives of `P_norm(x, y, t; p)^s` as elements of
`C(OnePoint ℂ, ℝ)`. -/
private noncomputable def h3PowDt1 (x y t s : ℝ) (ht : 0 < t) : C(OnePoint ℂ, ℝ) :=
  (ContinuousMap.const _ (s * t⁻¹) + ((-2 * s * t) • h3AuxQ x y t ht)) *
    h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s

private noncomputable def h3PowDt2 (x y t s : ℝ) (ht : 0 < t) : C(OnePoint ℂ, ℝ) :=
  (ContinuousMap.const _ (s * (s - 1) * t⁻¹ ^ 2) +
      ((-2 * s * (2 * s + 1)) • h3AuxQ x y t ht) +
      ((4 * s * (s + 1) * t ^ 2) • (h3AuxQ x y t ht * h3AuxQ x y t ht))) *
    h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s

/-- **Algebraic Laplacian Identity in `C(OnePoint ℂ, ℝ)`**:
`(-t^2) • (Dx2 + Dy2 + Dt2) + t • Dt1 = (s * (2 - s)) • h3NormPoissonSphereRpow`. -/
private lemma h3Pow_laplacian_eq (x y t s : ℝ) (ht : 0 < t) :
    (-t ^ 2) • (h3PowDx2 x y t s ht + h3PowDy2 x y t s ht + h3PowDt2 x y t s ht) +
      t • h3PowDt1 x y t s ht =
      (s * (2 - s)) • h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s := by
  ext p
  have ht_ne : t ≠ 0 := ht.ne'
  cases p with
  | infty =>
    simp only [h3PowDx2, h3PowDy2, h3PowDt2, h3PowDt1, h3AuxV, h3AuxW, h3AuxQ,
      ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
      ContinuousMap.const_apply, ContinuousMap.coe_mk, smul_eq_mul, mul_zero, add_zero]
    field_simp [ht_ne]
    ring
  | coe ξ =>
    simp only [h3PowDx2, h3PowDy2, h3PowDt2, h3PowDt1, h3AuxV, h3AuxW, h3AuxQ,
      ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
      ContinuousMap.const_apply, ContinuousMap.coe_mk, smul_eq_mul]
    have hD_ne : h3Den x y t ξ ≠ 0 := (h3Den_pos ht ξ).ne'
    have hpyth : ((x - ξ.re) / h3Den x y t ξ) ^ 2 + ((y - ξ.im) / h3Den x y t ξ) ^ 2 +
        t ^ 2 * (1 / h3Den x y t ξ) ^ 2 = 1 / h3Den x y t ξ := by
      dsimp only [h3Den] at hD_ne ⊢
      field_simp [hD_ne]
    set U := h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s (OnePoint.some ξ)
    set V := (x - ξ.re) / h3Den x y t ξ
    set W := (y - ξ.im) / h3Den x y t ξ
    set Q := 1 / h3Den x y t ξ
    have hpyth' : V * V + W * W + t ^ 2 * (Q * Q) = Q := by
      simpa [sq, V, W, Q] using hpyth
    have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_ne
    calc (-t ^ 2) * (((-2 * s * Q + 4 * s * (s + 1) * (V * V)) * U) +
          ((-2 * s * Q + 4 * s * (s + 1) * (W * W)) * U) +
          ((s * (s - 1) * t⁻¹ ^ 2 + -2 * s * (2 * s + 1) * Q +
            4 * s * (s + 1) * t ^ 2 * (Q * Q)) * U)) +
          t * ((s * t⁻¹ + -2 * s * t * Q) * U)
        = (-t ^ 2) * (4 * s * (s + 1) * (V * V + W * W + t ^ 2 * (Q * Q) - Q) * U) +
            (-s * (s - 1) * (t * t⁻¹) ^ 2 + s * (t * t⁻¹)) * U := by ring
      _ = s * (2 - s) * U := by
          rw [hpyth', sub_self, mul_zero, zero_mul, mul_zero, zero_add, htt]
          ring

/-- Pointwise `HasDerivAt` for `x ↦ h3NormPoissonSphereRpow ⟨x + i y, t⟩ s p` (up to 3rd order). -/
private lemma h3Pow_x_hasDerivAt (x y t s : ℝ) (ht : 0 < t) (p : OnePoint ℂ) :
    HasDerivAt (fun u : ℝ ↦ h3NormPoissonSphereRpow ⟨(u : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s p)
      (h3PowDx1 x y t s ht p) x ∧
    HasDerivAt (fun u : ℝ ↦ h3PowDx1 u y t s ht p) (h3PowDx2 x y t s ht p) x ∧
    HasDerivAt (fun u : ℝ ↦ h3PowDx2 u y t s ht p)
      ((12 * s * (s + 1) * h3AuxV x y t ht p * h3AuxQ x y t ht p -
        8 * s * (s + 1) * (s + 2) * h3AuxV x y t ht p ^ 3) *
        h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s p) x := by
  cases p with
  | infty =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [h3PowDx1, h3AuxV, h3NormPoissonSphereRpow, h3NormPoissonSphere] using
        hasDerivAt_const x (t ^ s)
    · simpa [h3PowDx1, h3PowDx2, h3AuxV, h3AuxQ] using hasDerivAt_const x (0 : ℝ)
    · simpa [h3PowDx2, h3AuxV, h3AuxQ] using hasDerivAt_const x (0 : ℝ)
  | coe ξ =>
    have hD_pos : 0 < h3Den x y t ξ := h3Den_pos ht ξ
    have hD_ne : h3Den x y t ξ ≠ 0 := hD_pos.ne'
    have hD_deriv : HasDerivAt (fun u ↦ h3Den u y t ξ) (2 * (x - ξ.re)) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u - ξ.re) ^ 2) (2 * (x - ξ.re)) x := by
        have h := ((hasDerivAt_id x).sub_const ξ.re).pow 2
        have hfun : (fun u : ℝ ↦ (u - ξ.re) ^ 2) = (fun u : ℝ ↦ id u - ξ.re) ^ 2 := rfl
        rw [hfun]; convert h using 1; dsimp only [id]; ring
      simpa [h3Den] using (h1.add_const ((y - ξ.im) ^ 2)).add_const (t ^ 2)
    have hQ_deriv : HasDerivAt (fun u ↦ 1 / h3Den u y t ξ)
        (-2 * ((x - ξ.re) / h3Den x y t ξ) * (1 / h3Den x y t ξ)) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).div hD_deriv hD_ne
      convert h using 1; field_simp [hD_ne]; ring
    have hV_deriv : HasDerivAt (fun u ↦ (u - ξ.re) / h3Den u y t ξ)
        (1 / h3Den x y t ξ - 2 * ((x - ξ.re) / h3Den x y t ξ) ^ 2) x := by
      have h := ((hasDerivAt_id x).sub_const ξ.re).div hD_deriv hD_ne
      have hfun : (fun u : ℝ ↦ (u - ξ.re) / h3Den u y t ξ) =
          (fun u : ℝ ↦ id u - ξ.re) / (fun u : ℝ ↦ h3Den u y t ξ) := rfl
      rw [hfun]
      convert h using 1
      dsimp only [id]
      field_simp [hD_ne]
    have hP_eq : ∀ u : ℝ, h3NormPoissonSphereRpow ⟨(u : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s
        (OnePoint.some ξ) = (t * (Complex.normSq ξ + 1) / h3Den u y t ξ) ^ s := by
      intro u
      change (h3NormPoissonKernel ⟨(u : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ ξ) ^ s = _
      congr 1
      dsimp only [h3NormPoissonKernel, h3PoissonKernel, h3Basepoint]
      rw [h3Den_eq_normSq]
      simp only [zero_sub, norm_neg, Complex.sq_norm, one_pow]
      have h1 : 0 < Complex.normSq ξ + 1 := by linarith [Complex.normSq_nonneg ξ]
      have h2 : 0 < Complex.normSq ((u : ℂ) + (y : ℂ) * Complex.I - ξ) + t ^ 2 := by
        linarith [Complex.normSq_nonneg ((u : ℂ) + (y : ℂ) * Complex.I - ξ), sq_pos_of_pos ht]
      field_simp [h1.ne', h2.ne']
    have hbase_pos : 0 < t * (Complex.normSq ξ + 1) / h3Den x y t ξ := by
      have : 0 < Complex.normSq ξ + 1 := by linarith [Complex.normSq_nonneg ξ]
      positivity
    have hU_deriv : HasDerivAt (fun u ↦ (t * (Complex.normSq ξ + 1) / h3Den u y t ξ) ^ s)
        ((-2 * s) * ((x - ξ.re) / h3Den x y t ξ) *
          (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ s) x := by
      have hbase_d : HasDerivAt (fun u ↦ t * (Complex.normSq ξ + 1) / h3Den u y t ξ)
          ((-2 * ((x - ξ.re) / h3Den x y t ξ)) *
            (t * (Complex.normSq ξ + 1) / h3Den x y t ξ)) x := by
        have h := (hasDerivAt_const x (t * (Complex.normSq ξ + 1))).div hD_deriv hD_ne
        convert h using 1; field_simp [hD_ne]; ring
      have hrp := hbase_d.rpow_const (p := s) (Or.inl hbase_pos.ne')
      convert hrp using 1
      have hpow : (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ (s - 1) *
          (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) =
          (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ s := by
        rw [← Real.rpow_add_one hbase_pos.ne']; ring_nf
      calc (-2 * s) * ((x - ξ.re) / h3Den x y t ξ) *
            (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ s
          = (-2 * s) * ((x - ξ.re) / h3Den x y t ξ) *
            ((t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ (s - 1) *
              (t * (Complex.normSq ξ + 1) / h3Den x y t ξ)) := by rw [hpow]
        _ = (-2 * ((x - ξ.re) / h3Den x y t ξ)) * (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) *
            s * (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ (s - 1) := by ring
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [hP_eq]
      simpa [h3PowDx1, h3AuxV, hP_eq, mul_assoc] using hU_deriv
    · have h1 := (hV_deriv.mul hU_deriv).const_mul (-2 * s)
      simp_rw [h3PowDx1, ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul,
        h3AuxV, ContinuousMap.coe_mk, hP_eq]
      convert h1 using 1
      simp only [h3PowDx2, ContinuousMap.mul_apply, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, smul_eq_mul, h3AuxQ, h3AuxV, ContinuousMap.coe_mk, hP_eq]
      ring
    · have hV2_deriv := hV_deriv.mul hV_deriv
      have hcoef_deriv := (hQ_deriv.const_mul (-2 * s)).add
        (hV2_deriv.const_mul (4 * s * (s + 1)))
      have h2 := hcoef_deriv.mul hU_deriv
      simp_rw [h3PowDx2, ContinuousMap.mul_apply, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, smul_eq_mul, h3AuxQ, h3AuxV, ContinuousMap.coe_mk, hP_eq]
      convert h2 using 1
      dsimp only [Pi.add_apply, Pi.mul_apply]
      ring

/-- Pointwise `HasDerivAt` for `y ↦ h3NormPoissonSphereRpow ⟨x + i y, t⟩ s p` (up to 3rd order). -/
private lemma h3Pow_y_hasDerivAt (x y t s : ℝ) (ht : 0 < t) (p : OnePoint ℂ) :
    HasDerivAt (fun u : ℝ ↦ h3NormPoissonSphereRpow ⟨(x : ℂ) + (u : ℂ) * Complex.I, t, ht⟩ s p)
      (h3PowDy1 x y t s ht p) y ∧
    HasDerivAt (fun u : ℝ ↦ h3PowDy1 x u t s ht p) (h3PowDy2 x y t s ht p) y ∧
    HasDerivAt (fun u : ℝ ↦ h3PowDy2 x u t s ht p)
      ((12 * s * (s + 1) * h3AuxW x y t ht p * h3AuxQ x y t ht p -
        8 * s * (s + 1) * (s + 2) * h3AuxW x y t ht p ^ 3) *
        h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s p) y := by
  cases p with
  | infty =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [h3PowDy1, h3AuxW, h3NormPoissonSphereRpow, h3NormPoissonSphere] using
        hasDerivAt_const y (t ^ s)
    · simpa [h3PowDy1, h3PowDy2, h3AuxW, h3AuxQ] using hasDerivAt_const y (0 : ℝ)
    · simpa [h3PowDy2, h3AuxW, h3AuxQ] using hasDerivAt_const y (0 : ℝ)
  | coe ξ =>
    have hD_pos : 0 < h3Den x y t ξ := h3Den_pos ht ξ
    have hD_ne : h3Den x y t ξ ≠ 0 := hD_pos.ne'
    have hD_deriv : HasDerivAt (fun u ↦ h3Den x u t ξ) (2 * (y - ξ.im)) y := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u - ξ.im) ^ 2) (2 * (y - ξ.im)) y := by
        have h := ((hasDerivAt_id y).sub_const ξ.im).pow 2
        have hfun : (fun u : ℝ ↦ (u - ξ.im) ^ 2) = (fun u : ℝ ↦ id u - ξ.im) ^ 2 := rfl
        rw [hfun]; convert h using 1; dsimp only [id]; ring
      simpa [h3Den] using (h1.const_add ((x - ξ.re) ^ 2)).add_const (t ^ 2)
    have hQ_deriv : HasDerivAt (fun u ↦ 1 / h3Den x u t ξ)
        (-2 * ((y - ξ.im) / h3Den x y t ξ) * (1 / h3Den x y t ξ)) y := by
      have h := (hasDerivAt_const y (1 : ℝ)).div hD_deriv hD_ne
      convert h using 1; field_simp [hD_ne]; ring
    have hW_deriv : HasDerivAt (fun u ↦ (u - ξ.im) / h3Den x u t ξ)
        (1 / h3Den x y t ξ - 2 * ((y - ξ.im) / h3Den x y t ξ) ^ 2) y := by
      have h := ((hasDerivAt_id y).sub_const ξ.im).div hD_deriv hD_ne
      have hfun : (fun u : ℝ ↦ (u - ξ.im) / h3Den x u t ξ) =
          (fun u : ℝ ↦ id u - ξ.im) / (fun u : ℝ ↦ h3Den x u t ξ) := rfl
      rw [hfun]
      convert h using 1
      dsimp only [id]
      field_simp [hD_ne]
    have hP_eq : ∀ u : ℝ, h3NormPoissonSphereRpow ⟨(x : ℂ) + (u : ℂ) * Complex.I, t, ht⟩ s
        (OnePoint.some ξ) = (t * (Complex.normSq ξ + 1) / h3Den x u t ξ) ^ s := by
      intro u
      change (h3NormPoissonKernel ⟨(x : ℂ) + (u : ℂ) * Complex.I, t, ht⟩ ξ) ^ s = _
      congr 1
      dsimp only [h3NormPoissonKernel, h3PoissonKernel, h3Basepoint]
      rw [h3Den_eq_normSq]
      simp only [zero_sub, norm_neg, Complex.sq_norm, one_pow]
      have h1 : 0 < Complex.normSq ξ + 1 := by linarith [Complex.normSq_nonneg ξ]
      have h2 : 0 < Complex.normSq ((x : ℂ) + (u : ℂ) * Complex.I - ξ) + t ^ 2 := by
        linarith [Complex.normSq_nonneg ((x : ℂ) + (u : ℂ) * Complex.I - ξ), sq_pos_of_pos ht]
      field_simp [h1.ne', h2.ne']
    have hbase_pos : 0 < t * (Complex.normSq ξ + 1) / h3Den x y t ξ := by
      have : 0 < Complex.normSq ξ + 1 := by linarith [Complex.normSq_nonneg ξ]
      positivity
    have hU_deriv : HasDerivAt (fun u ↦ (t * (Complex.normSq ξ + 1) / h3Den x u t ξ) ^ s)
        ((-2 * s) * ((y - ξ.im) / h3Den x y t ξ) *
          (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ s) y := by
      have hbase_d : HasDerivAt (fun u ↦ t * (Complex.normSq ξ + 1) / h3Den x u t ξ)
          ((-2 * ((y - ξ.im) / h3Den x y t ξ)) *
            (t * (Complex.normSq ξ + 1) / h3Den x y t ξ)) y := by
        have h := (hasDerivAt_const y (t * (Complex.normSq ξ + 1))).div hD_deriv hD_ne
        convert h using 1; field_simp [hD_ne]; ring
      have hrp := hbase_d.rpow_const (p := s) (Or.inl hbase_pos.ne')
      convert hrp using 1
      have hpow : (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ (s - 1) *
          (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) =
          (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ s := by
        rw [← Real.rpow_add_one hbase_pos.ne']; ring_nf
      calc (-2 * s) * ((y - ξ.im) / h3Den x y t ξ) *
            (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ s
          = (-2 * s) * ((y - ξ.im) / h3Den x y t ξ) *
            ((t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ (s - 1) *
              (t * (Complex.normSq ξ + 1) / h3Den x y t ξ)) := by rw [hpow]
        _ = (-2 * ((y - ξ.im) / h3Den x y t ξ)) * (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) *
            s * (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ (s - 1) := by ring
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [hP_eq]
      simpa [h3PowDy1, h3AuxW, hP_eq, mul_assoc] using hU_deriv
    · have h1 := (hW_deriv.mul hU_deriv).const_mul (-2 * s)
      simp_rw [h3PowDy1, ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul,
        h3AuxW, ContinuousMap.coe_mk, hP_eq]
      convert h1 using 1
      simp only [h3PowDy2, ContinuousMap.mul_apply, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, smul_eq_mul, h3AuxQ, h3AuxW, ContinuousMap.coe_mk, hP_eq]
      ring
    · have hW2_deriv := hW_deriv.mul hW_deriv
      have hcoef_deriv := (hQ_deriv.const_mul (-2 * s)).add
        (hW2_deriv.const_mul (4 * s * (s + 1)))
      have h2 := hcoef_deriv.mul hU_deriv
      simp_rw [h3PowDy2, ContinuousMap.mul_apply, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, smul_eq_mul, h3AuxQ, h3AuxW, ContinuousMap.coe_mk, hP_eq]
      convert h2 using 1
      dsimp only [Pi.add_apply, Pi.mul_apply]
      ring

/-- Pointwise `HasDerivAt` for `t ↦ h3NormPoissonSphereRpow ⟨x + i y, t⟩ s p` (up to 3rd order)
at `t > 0`. -/
private lemma h3Pow_t_hasDerivAt (x y t s : ℝ) (ht : 0 < t) (p : OnePoint ℂ) :
    HasDerivAt (fun u ↦ if hu : 0 < u then
        h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, u, hu⟩ s p else 0)
      (h3PowDt1 x y t s ht p) t ∧
    HasDerivAt (fun u ↦ if hu : 0 < u then h3PowDt1 x y u s hu p else 0)
      (h3PowDt2 x y t s ht p) t ∧
    HasDerivAt (fun u ↦ if hu : 0 < u then h3PowDt2 x y u s hu p else 0)
      ((s * (s - 1) * (s - 2) * t⁻¹ ^ 3 +
        (-6 * s ^ 3 * t⁻¹) * h3AuxQ x y t ht p +
        (12 * s * (s + 1) * (s + 1) * t) * h3AuxQ x y t ht p ^ 2 +
        (-8 * s * (s + 1) * (s + 2) * t ^ 3) * h3AuxQ x y t ht p ^ 3) *
        h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, ht⟩ s p) t := by
  have ht_ne : t ≠ 0 := ht.ne'
  have hinv_d : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-t⁻¹ ^ 2) t := by
    simpa [sq] using hasDerivAt_inv ht_ne
  cases p with
  | infty =>
    have hev0 : (fun u ↦ if hu : 0 < u then
        h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, u, hu⟩ s OnePoint.infty else 0)
        =ᶠ[𝓝 t] (fun u ↦ u ^ s) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      have hu' : 0 < u := Set.mem_Ioi.mp hu
      simp [hu', h3NormPoissonSphereRpow, h3NormPoissonSphere]
    have hev1 : (fun u ↦ if hu : 0 < u then h3PowDt1 x y u s hu OnePoint.infty else 0)
        =ᶠ[𝓝 t] (fun u ↦ s * u⁻¹ * u ^ s) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      have hu' : 0 < u := Set.mem_Ioi.mp hu
      simp [hu', h3PowDt1, h3AuxQ, h3NormPoissonSphereRpow, h3NormPoissonSphere]
    have hev2 : (fun u ↦ if hu : 0 < u then h3PowDt2 x y u s hu OnePoint.infty else 0)
        =ᶠ[𝓝 t] (fun u ↦ s * (s - 1) * u⁻¹ ^ 2 * u ^ s) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      have hu' : 0 < u := Set.mem_Ioi.mp hu
      simp [hu', h3PowDt2, h3AuxQ, h3NormPoissonSphereRpow, h3NormPoissonSphere]
    have hpow_d : HasDerivAt (fun u : ℝ ↦ u ^ s) (s * t⁻¹ * t ^ s) t := by
      have h := Real.hasDerivAt_rpow_const (p := s) (Or.inl ht_ne)
      convert h using 1
      have h1 : t ^ (s - 1) * t = t ^ s := by rw [← Real.rpow_add_one ht_ne]; ring_nf
      rw [← h1]; field_simp [ht_ne]
    refine ⟨?_, ?_, ?_⟩
    · rw [hev0.hasDerivAt_iff]
      simpa [h3PowDt1, h3AuxQ, h3NormPoissonSphereRpow, h3NormPoissonSphere] using hpow_d
    · rw [hev1.hasDerivAt_iff]
      have h1 := ((hinv_d.const_mul s).mul hpow_d)
      convert h1 using 1
      simp only [h3PowDt2, h3AuxQ, ContinuousMap.mul_apply, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, ContinuousMap.const_apply, ContinuousMap.coe_mk, smul_eq_mul,
        mul_zero, add_zero, h3NormPoissonSphereRpow, h3NormPoissonSphere]
      ring
    · rw [hev2.hasDerivAt_iff]
      have hinv2_d : HasDerivAt (fun u : ℝ ↦ u⁻¹ ^ 2) (-2 * t⁻¹ ^ 3) t := by
        have h := hinv_d.pow 2
        convert h using 1; ring
      have h2 := (hinv2_d.const_mul (s * (s - 1))).mul hpow_d
      convert h2 using 1
      simp only [h3AuxQ, ContinuousMap.coe_mk, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero, h3NormPoissonSphereRpow,
        h3NormPoissonSphere]
      ring
  | coe ξ =>
    have hD_pos : 0 < h3Den x y t ξ := h3Den_pos ht ξ
    have hD_ne : h3Den x y t ξ ≠ 0 := hD_pos.ne'
    have hD_deriv : HasDerivAt (fun u ↦ h3Den x y u ξ) (2 * t) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        have h := (hasDerivAt_id t).pow 2
        have hfun : (fun u : ℝ ↦ u ^ 2) = (id : ℝ → ℝ) ^ 2 := rfl
        rw [hfun]; convert h using 1; dsimp only [id]; ring
      simpa [h3Den] using h1.const_add ((x - ξ.re) ^ 2 + (y - ξ.im) ^ 2)
    have hQ_deriv : HasDerivAt (fun u ↦ 1 / h3Den x y u ξ)
        (-2 * t * (1 / h3Den x y t ξ) ^ 2) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).div hD_deriv hD_ne
      convert h using 1; field_simp [hD_ne]; ring
    have hP_eq : ∀ u (hu : 0 < u), h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, u, hu⟩ s
        (OnePoint.some ξ) = (u * (Complex.normSq ξ + 1) / h3Den x y u ξ) ^ s := by
      intro u hu
      change (h3NormPoissonKernel ⟨(x : ℂ) + (y : ℂ) * Complex.I, u, hu⟩ ξ) ^ s = _
      congr 1
      dsimp only [h3NormPoissonKernel, h3PoissonKernel, h3Basepoint]
      rw [h3Den_eq_normSq]
      simp only [zero_sub, norm_neg, Complex.sq_norm, one_pow]
      have h1 : 0 < Complex.normSq ξ + 1 := by linarith [Complex.normSq_nonneg ξ]
      have h2 : 0 < Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I - ξ) + u ^ 2 := by
        linarith [Complex.normSq_nonneg ((x : ℂ) + (y : ℂ) * Complex.I - ξ), sq_pos_of_pos hu]
      field_simp [h1.ne', h2.ne']
    have hbase_pos : 0 < t * (Complex.normSq ξ + 1) / h3Den x y t ξ := by
      have : 0 < Complex.normSq ξ + 1 := by linarith [Complex.normSq_nonneg ξ]
      positivity
    have hU_deriv : HasDerivAt (fun u ↦ (u * (Complex.normSq ξ + 1) / h3Den x y u ξ) ^ s)
        ((s * t⁻¹ + -2 * s * t * (1 / h3Den x y t ξ)) *
          (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ s) t := by
      have hbase_d : HasDerivAt (fun u ↦ u * (Complex.normSq ξ + 1) / h3Den x y u ξ)
          ((t⁻¹ - 2 * t * (1 / h3Den x y t ξ)) *
            (t * (Complex.normSq ξ + 1) / h3Den x y t ξ)) t := by
        have h := ((hasDerivAt_id t).mul_const (Complex.normSq ξ + 1)).div hD_deriv hD_ne
        have hfun : (fun u : ℝ ↦ u * (Complex.normSq ξ + 1) / h3Den x y u ξ) =
            (fun u : ℝ ↦ id u * (Complex.normSq ξ + 1)) / (fun u : ℝ ↦ h3Den x y u ξ) := rfl
        rw [hfun]
        convert h using 1
        dsimp only [id]
        field_simp [ht_ne, hD_ne]
      have hrp := hbase_d.rpow_const (p := s) (Or.inl hbase_pos.ne')
      convert hrp using 1
      have hpow : (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ (s - 1) *
          (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) =
          (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ s := by
        rw [← Real.rpow_add_one hbase_pos.ne']; ring_nf
      calc (s * t⁻¹ + -2 * s * t * (1 / h3Den x y t ξ)) *
            (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ s
          = (s * t⁻¹ + -2 * s * t * (1 / h3Den x y t ξ)) *
            ((t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ (s - 1) *
              (t * (Complex.normSq ξ + 1) / h3Den x y t ξ)) := by rw [hpow]
        _ = (t⁻¹ - 2 * t * (1 / h3Den x y t ξ)) * (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) *
            s * (t * (Complex.normSq ξ + 1) / h3Den x y t ξ) ^ (s - 1) := by ring
    have hev0 : (fun u ↦ if hu : 0 < u then
        h3NormPoissonSphereRpow ⟨(x : ℂ) + (y : ℂ) * Complex.I, u, hu⟩ s (OnePoint.some ξ) else 0)
        =ᶠ[𝓝 t] (fun u ↦ (u * (Complex.normSq ξ + 1) / h3Den x y u ξ) ^ s) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      have hu' : 0 < u := Set.mem_Ioi.mp hu
      simp [hu', hP_eq u hu']
    have hev1 : (fun u ↦ if hu : 0 < u then h3PowDt1 x y u s hu (OnePoint.some ξ) else 0)
        =ᶠ[𝓝 t] (fun u ↦ (s * u⁻¹ + -2 * s * u * (1 / h3Den x y u ξ)) *
          (u * (Complex.normSq ξ + 1) / h3Den x y u ξ) ^ s) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      have hu' : 0 < u := Set.mem_Ioi.mp hu
      simp [hu', h3PowDt1, h3AuxQ, hP_eq u hu']
    have hev2 : (fun u ↦ if hu : 0 < u then h3PowDt2 x y u s hu (OnePoint.some ξ) else 0)
        =ᶠ[𝓝 t] (fun u ↦ (s * (s - 1) * u⁻¹ ^ 2 + -2 * s * (2 * s + 1) * (1 / h3Den x y u ξ) +
          4 * s * (s + 1) * u ^ 2 * ((1 / h3Den x y u ξ) * (1 / h3Den x y u ξ))) *
          (u * (Complex.normSq ξ + 1) / h3Den x y u ξ) ^ s) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      have hu' : 0 < u := Set.mem_Ioi.mp hu
      simp [hu', h3PowDt2, h3AuxQ, hP_eq u hu']
    refine ⟨?_, ?_, ?_⟩
    · rw [hev0.hasDerivAt_iff]
      simpa [h3PowDt1, h3AuxQ, hP_eq t ht] using hU_deriv
    · rw [hev1.hasDerivAt_iff]
      have hcoef1_d : HasDerivAt (fun u ↦ s * u⁻¹ + -2 * s * u * (1 / h3Den x y u ξ))
          (s * (-t⁻¹ ^ 2) + (-2 * s * (1 / h3Den x y t ξ) +
            (-2 * s * t) * (-2 * t * (1 / h3Den x y t ξ) ^ 2))) t := by
        have h1 := hinv_d.const_mul s
        have h2 := ((hasDerivAt_id t).const_mul (-2 * s)).mul hQ_deriv
        have hsum := h1.add h2
        have hfun : (fun u : ℝ ↦ s * u⁻¹ + -2 * s * u * (1 / h3Den x y u ξ)) =
            (fun u : ℝ ↦ s * u⁻¹) +
              (fun u : ℝ ↦ (-2 * s) * id u) * (fun u : ℝ ↦ 1 / h3Den x y u ξ) := by
          ext u; dsimp [id]
        rw [hfun]
        convert hsum using 1
        dsimp only [id]
        ring
      have h1 := hcoef1_d.mul hU_deriv
      convert h1 using 1
      simp only [h3PowDt2, h3AuxQ, ContinuousMap.mul_apply, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, ContinuousMap.const_apply, ContinuousMap.coe_mk, smul_eq_mul,
        hP_eq t ht]
      field_simp [ht_ne]
      ring
    · rw [hev2.hasDerivAt_iff]
      have hinv2_d : HasDerivAt (fun u : ℝ ↦ u⁻¹ ^ 2) (-2 * t⁻¹ ^ 3) t := by
        have h := hinv_d.pow 2; convert h using 1; ring
      have hQ2_d : HasDerivAt (fun u ↦ (1 / h3Den x y u ξ) * (1 / h3Den x y u ξ))
          (2 * (1 / h3Den x y t ξ) * (-2 * t * (1 / h3Den x y t ξ) ^ 2)) t := by
        have h := hQ_deriv.mul hQ_deriv; convert h using 1; ring
      have ht2Q2_d : HasDerivAt (fun u ↦ u ^ 2 * ((1 / h3Den x y u ξ) * (1 / h3Den x y u ξ)))
          (2 * t * ((1 / h3Den x y t ξ) * (1 / h3Den x y t ξ)) +
            t ^ 2 * (2 * (1 / h3Den x y t ξ) * (-2 * t * (1 / h3Den x y t ξ) ^ 2))) t := by
        have h := ((hasDerivAt_id t).pow 2).mul hQ2_d
        have hfun : (fun u : ℝ ↦ u ^ 2 * ((1 / h3Den x y u ξ) * (1 / h3Den x y u ξ))) =
            ((id : ℝ → ℝ) ^ 2) * (fun u : ℝ ↦ (1 / h3Den x y u ξ) * (1 / h3Den x y u ξ)) := rfl
        rw [hfun]
        convert h using 1
        dsimp only [Pi.pow_apply, id]
        ring
      have hcoef2_d := ((hinv2_d.const_mul (s * (s - 1))).add
        (hQ_deriv.const_mul (-2 * s * (2 * s + 1)))).add
        (ht2Q2_d.const_mul (4 * s * (s + 1)))
      have h2 := hcoef2_d.mul hU_deriv
      convert h2 using 1
      · ext u; simp only [Pi.add_apply, Pi.mul_apply]; ring
      · simp only [Pi.add_apply, h3AuxQ, ContinuousMap.coe_mk, hP_eq t ht]
        field_simp [ht_ne]
        ring

/-! ### 4. Main Laplace–Beltrami Eigenfunction Theorem -/

/-- **Hyperbolic Laplace–Beltrami Eigenfunction Theorem for `pattersonEigenfunction`**:
for **every** Radon functional `μ : WeakDual ℝ C(OnePoint ℂ, ℝ)`, every `s : ℝ`, and every
`p : H3Point`,
$$\Delta_{\mathbb{H}^3}\!\left(\mathrm{pattersonEigenfunction}\ \mu\ s\right)(p)
  = s (2 - s) \cdot \mathrm{pattersonEigenfunction}\ \mu\ s\ p.$$ -/
theorem h3Laplacian_pattersonEigenfunction (μ : WeakDual ℝ C(OnePoint ℂ, ℝ))
    (s : ℝ) (p : H3Point) :
    h3Laplacian (pattersonEigenfunction μ s) p =
      s * (2 - s) * pattersonEigenfunction μ s p := by
  let x₀ := p.z.re
  let y₀ := p.z.im
  let t₀ := p.r
  have ht₀ : 0 < t₀ := p.hr
  let δ := t₀ / 2
  have hδ_eq : δ = t₀ / 2 := rfl
  have hδ : 0 < δ := half_pos ht₀
  obtain ⟨B, hB_nn, hB⟩ := h3Aux_uniform_bounds x₀ y₀ t₀ s ht₀
  -- Constants bounding the 2nd and 3rd partials uniformly on the δ-box
  let M_x2 : ℝ := (2 * |s| * B + 4 * |s| * (|s| + 1) * B ^ 2) * B
  let M_x3 : ℝ := (12 * |s| * (|s| + 1) * B ^ 2 + 8 * |s| * (|s| + 1) * (|s| + 2) * B ^ 3) * B
  let Tinv : ℝ := 2 / t₀
  let Thi : ℝ := 3 * t₀ / 2
  let M_t2 : ℝ := (|s| * (|s| + 1) * Tinv ^ 2 + 2 * |s| * (2 * |s| + 1) * B +
    4 * |s| * (|s| + 1) * Thi ^ 2 * B ^ 2) * B
  let M_t3 : ℝ := (|s| * (|s| + 1) * (|s| + 2) * Tinv ^ 3 +
    6 * |s| ^ 3 * Tinv * B +
    12 * |s| * (|s| + 1) ^ 2 * Thi * B ^ 2 +
    8 * |s| * (|s| + 1) * (|s| + 2) * Thi ^ 3 * B ^ 3) * B
  have hMx2_nn : 0 ≤ M_x2 := by positivity
  have hMx3_nn : 0 ≤ M_x3 := by positivity
  have hMt2_nn : 0 ≤ M_t2 := by positivity
  have hMt3_nn : 0 ≤ M_t3 := by positivity
  -- Helper bounds on |s + 1|, |s - 1|, |s + 2|, |s - 2|, |2s + 1|
  have hs1 : |s + 1| ≤ |s| + 1 := by simpa [abs_one] using abs_add_le s 1
  have hsm1 : |s - 1| ≤ |s| + 1 := by
    simpa [abs_one] using abs_sub s 1
  have hs2 : |s + 2| ≤ |s| + 2 := by
    simpa using abs_add_le s 2
  have hsm2 : |s - 2| ≤ |s| + 2 := by
    simpa using abs_sub s 2
  have h2s1 : |2 * s + 1| ≤ 2 * |s| + 1 := by
    calc |2 * s + 1| ≤ |2 * s| + |1| := abs_add_le _ _
      _ = 2 * |s| + 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_one]
  -- 1. x-derivatives
  have hx1_ev : ∀ u, |u - x₀| < δ →
      HasDerivAt (fun v ↦ h3Coord (pattersonEigenfunction μ s) v y₀ t₀)
        (μ (h3PowDx1 u y₀ t₀ s ht₀)) u := by
    intro u hu
    have hcoord : (fun v : ℝ ↦ h3Coord (pattersonEigenfunction μ s) v y₀ t₀) =
        fun v : ℝ ↦ μ (h3NormPoissonSphereRpow ⟨(v : ℂ) + (y₀ : ℂ) * Complex.I, t₀, ht₀⟩ s) := by
      ext v; simp [h3Coord, ht₀, pattersonEigenfunction]
    rw [hcoord]
    let δ' := δ - |u - x₀|
    have hδ' : 0 < δ' := by linarith
    refine hasDerivAt_weakDual_of_unif_taylor μ
      (fun v ↦ h3NormPoissonSphereRpow ⟨(v : ℂ) + (y₀ : ℂ) * Complex.I, t₀, ht₀⟩ s)
      (h3PowDx1 u y₀ t₀ s ht₀) u M_x2 δ' hMx2_nn hδ' ?_
    intro v hv q
    refine abs_taylor_le_of_deriv2_bound
      (fun w ↦ h3NormPoissonSphereRpow ⟨(w : ℂ) + (y₀ : ℂ) * Complex.I, t₀, ht₀⟩ s q)
      (fun w ↦ h3PowDx1 w y₀ t₀ s ht₀ q)
      (fun w ↦ h3PowDx2 w y₀ t₀ s ht₀ q)
      u δ' M_x2 hδ' hMx2_nn
      (fun w _ ↦ (h3Pow_x_hasDerivAt w y₀ t₀ s ht₀ q).1)
      (fun w _ ↦ (h3Pow_x_hasDerivAt w y₀ t₀ s ht₀ q).2.1)
      (fun w hw ↦ ?_) v hv
    have hw_box : |w - x₀| < δ := by
      have : |w - x₀| ≤ |w - u| + |u - x₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (w - u) (u - x₀)
      linarith
    obtain ⟨hV, _, hQ, hU⟩ := hB w y₀ t₀ hw_box (by simpa [hδ_eq] using hδ)
      (by simpa [hδ_eq] using hδ) ht₀ q
    dsimp only [h3PowDx2, M_x2]
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    rw [abs_mul]
    have hcoef : |-2 * s * h3AuxQ w y₀ t₀ ht₀ q +
        4 * s * (s + 1) * (h3AuxV w y₀ t₀ ht₀ q * h3AuxV w y₀ t₀ ht₀ q)| ≤
        2 * |s| * B + 4 * |s| * (|s| + 1) * B ^ 2 := by
      calc |-2 * s * h3AuxQ w y₀ t₀ ht₀ q +
            4 * s * (s + 1) * (h3AuxV w y₀ t₀ ht₀ q * h3AuxV w y₀ t₀ ht₀ q)|
          ≤ |-2 * s * h3AuxQ w y₀ t₀ ht₀ q| +
            |4 * s * (s + 1) * (h3AuxV w y₀ t₀ ht₀ q * h3AuxV w y₀ t₀ ht₀ q)| := abs_add_le _ _
        _ = 2 * |s| * |h3AuxQ w y₀ t₀ ht₀ q| +
            4 * |s| * |s + 1| * |h3AuxV w y₀ t₀ ht₀ q| ^ 2 := by
            simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (by norm_num : (0 : ℝ) < 4), sq]
        _ ≤ 2 * |s| * B + 4 * |s| * (|s| + 1) * B ^ 2 := by gcongr
    exact mul_le_mul hcoef hU (abs_nonneg _) (by positivity)
  have hd2x : deriv (fun u ↦ deriv (fun v ↦ h3Coord (pattersonEigenfunction μ s) v y₀ t₀) u) x₀ =
      μ (h3PowDx2 x₀ y₀ t₀ s ht₀) := by
    have hev : (fun u ↦ deriv (fun v ↦ h3Coord (pattersonEigenfunction μ s) v y₀ t₀) u) =ᶠ[𝓝 x₀]
        (fun u ↦ μ (h3PowDx1 u y₀ t₀ s ht₀)) := by
      filter_upwards [Metric.ball_mem_nhds x₀ hδ] with u hu
      exact (hx1_ev u (by simpa [Metric.mem_ball, Real.dist_eq] using hu)).deriv
    rw [hev.deriv_eq]
    refine (hasDerivAt_weakDual_of_unif_taylor μ
      (fun u ↦ h3PowDx1 u y₀ t₀ s ht₀) (h3PowDx2 x₀ y₀ t₀ s ht₀) x₀ M_x3 δ hMx3_nn hδ ?_).deriv
    intro v hv q
    refine abs_taylor_le_of_deriv2_bound
      (fun w ↦ h3PowDx1 w y₀ t₀ s ht₀ q)
      (fun w ↦ h3PowDx2 w y₀ t₀ s ht₀ q)
      (fun w ↦ (12 * s * (s + 1) * h3AuxV w y₀ t₀ ht₀ q * h3AuxQ w y₀ t₀ ht₀ q -
        8 * s * (s + 1) * (s + 2) * h3AuxV w y₀ t₀ ht₀ q ^ 3) *
        h3NormPoissonSphereRpow ⟨(w : ℂ) + (y₀ : ℂ) * Complex.I, t₀, ht₀⟩ s q)
      x₀ δ M_x3 hδ hMx3_nn
      (fun w _ ↦ (h3Pow_x_hasDerivAt w y₀ t₀ s ht₀ q).2.1)
      (fun w _ ↦ (h3Pow_x_hasDerivAt w y₀ t₀ s ht₀ q).2.2)
      (fun w hw ↦ ?_) v hv
    obtain ⟨hV, _, hQ, hU⟩ := hB w y₀ t₀ hw (by simpa [hδ_eq] using hδ)
      (by simpa [hδ_eq] using hδ) ht₀ q
    dsimp only [M_x3]
    rw [abs_mul]
    have hcoef : |12 * s * (s + 1) * h3AuxV w y₀ t₀ ht₀ q * h3AuxQ w y₀ t₀ ht₀ q -
        8 * s * (s + 1) * (s + 2) * h3AuxV w y₀ t₀ ht₀ q ^ 3| ≤
        12 * |s| * (|s| + 1) * B ^ 2 + 8 * |s| * (|s| + 1) * (|s| + 2) * B ^ 3 := by
      calc |12 * s * (s + 1) * h3AuxV w y₀ t₀ ht₀ q * h3AuxQ w y₀ t₀ ht₀ q -
            8 * s * (s + 1) * (s + 2) * h3AuxV w y₀ t₀ ht₀ q ^ 3|
          ≤ |12 * s * (s + 1) * h3AuxV w y₀ t₀ ht₀ q * h3AuxQ w y₀ t₀ ht₀ q| +
            |8 * s * (s + 1) * (s + 2) * h3AuxV w y₀ t₀ ht₀ q ^ 3| := abs_sub _ _
        _ = 12 * |s| * |s + 1| * |h3AuxV w y₀ t₀ ht₀ q| * |h3AuxQ w y₀ t₀ ht₀ q| +
            8 * |s| * |s + 1| * |s + 2| * |h3AuxV w y₀ t₀ ht₀ q| ^ 3 := by
            simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 12),
              abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        _ ≤ 12 * |s| * (|s| + 1) * B * B + 8 * |s| * (|s| + 1) * (|s| + 2) * B ^ 3 := by gcongr
        _ = 12 * |s| * (|s| + 1) * B ^ 2 + 8 * |s| * (|s| + 1) * (|s| + 2) * B ^ 3 := by ring
    exact mul_le_mul hcoef hU (abs_nonneg _) (by positivity)
  -- 2. y-derivatives (identical to x-derivatives)
  have hy1_ev : ∀ u, |u - y₀| < δ →
      HasDerivAt (fun v ↦ h3Coord (pattersonEigenfunction μ s) x₀ v t₀)
        (μ (h3PowDy1 x₀ u t₀ s ht₀)) u := by
    intro u hu
    have hcoord : (fun v : ℝ ↦ h3Coord (pattersonEigenfunction μ s) x₀ v t₀) =
        fun v : ℝ ↦ μ (h3NormPoissonSphereRpow ⟨(x₀ : ℂ) + (v : ℂ) * Complex.I, t₀, ht₀⟩ s) := by
      ext v; simp [h3Coord, ht₀, pattersonEigenfunction]
    rw [hcoord]
    let δ' := δ - |u - y₀|
    have hδ' : 0 < δ' := by linarith
    refine hasDerivAt_weakDual_of_unif_taylor μ
      (fun v ↦ h3NormPoissonSphereRpow ⟨(x₀ : ℂ) + (v : ℂ) * Complex.I, t₀, ht₀⟩ s)
      (h3PowDy1 x₀ u t₀ s ht₀) u M_x2 δ' hMx2_nn hδ' ?_
    intro v hv q
    refine abs_taylor_le_of_deriv2_bound
      (fun w ↦ h3NormPoissonSphereRpow ⟨(x₀ : ℂ) + (w : ℂ) * Complex.I, t₀, ht₀⟩ s q)
      (fun w ↦ h3PowDy1 x₀ w t₀ s ht₀ q)
      (fun w ↦ h3PowDy2 x₀ w t₀ s ht₀ q)
      u δ' M_x2 hδ' hMx2_nn
      (fun w _ ↦ (h3Pow_y_hasDerivAt x₀ w t₀ s ht₀ q).1)
      (fun w _ ↦ (h3Pow_y_hasDerivAt x₀ w t₀ s ht₀ q).2.1)
      (fun w hw ↦ ?_) v hv
    have hw_box : |w - y₀| < δ := by
      have : |w - y₀| ≤ |w - u| + |u - y₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (w - u) (u - y₀)
      linarith
    obtain ⟨_, hW, hQ, hU⟩ := hB x₀ w t₀ (by simpa [hδ_eq] using hδ) hw_box
      (by simpa [hδ_eq] using hδ) ht₀ q
    dsimp only [h3PowDy2, M_x2]
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    rw [abs_mul]
    have hcoef : |-2 * s * h3AuxQ x₀ w t₀ ht₀ q +
        4 * s * (s + 1) * (h3AuxW x₀ w t₀ ht₀ q * h3AuxW x₀ w t₀ ht₀ q)| ≤
        2 * |s| * B + 4 * |s| * (|s| + 1) * B ^ 2 := by
      calc |-2 * s * h3AuxQ x₀ w t₀ ht₀ q +
            4 * s * (s + 1) * (h3AuxW x₀ w t₀ ht₀ q * h3AuxW x₀ w t₀ ht₀ q)|
          ≤ |-2 * s * h3AuxQ x₀ w t₀ ht₀ q| +
            |4 * s * (s + 1) * (h3AuxW x₀ w t₀ ht₀ q * h3AuxW x₀ w t₀ ht₀ q)| := abs_add_le _ _
        _ = 2 * |s| * |h3AuxQ x₀ w t₀ ht₀ q| +
            4 * |s| * |s + 1| * |h3AuxW x₀ w t₀ ht₀ q| ^ 2 := by
            simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (by norm_num : (0 : ℝ) < 4), sq]
        _ ≤ 2 * |s| * B + 4 * |s| * (|s| + 1) * B ^ 2 := by gcongr
    exact mul_le_mul hcoef hU (abs_nonneg _) (by positivity)
  have hd2y : deriv (fun u ↦ deriv (fun v ↦ h3Coord (pattersonEigenfunction μ s) x₀ v t₀) u) y₀ =
      μ (h3PowDy2 x₀ y₀ t₀ s ht₀) := by
    have hev : (fun u ↦ deriv (fun v ↦ h3Coord (pattersonEigenfunction μ s) x₀ v t₀) u) =ᶠ[𝓝 y₀]
        (fun u ↦ μ (h3PowDy1 x₀ u t₀ s ht₀)) := by
      filter_upwards [Metric.ball_mem_nhds y₀ hδ] with u hu
      exact (hy1_ev u (by simpa [Metric.mem_ball, Real.dist_eq] using hu)).deriv
    rw [hev.deriv_eq]
    refine (hasDerivAt_weakDual_of_unif_taylor μ
      (fun u ↦ h3PowDy1 x₀ u t₀ s ht₀) (h3PowDy2 x₀ y₀ t₀ s ht₀) y₀ M_x3 δ hMx3_nn hδ ?_).deriv
    intro v hv q
    refine abs_taylor_le_of_deriv2_bound
      (fun w ↦ h3PowDy1 x₀ w t₀ s ht₀ q)
      (fun w ↦ h3PowDy2 x₀ w t₀ s ht₀ q)
      (fun w ↦ (12 * s * (s + 1) * h3AuxW x₀ w t₀ ht₀ q * h3AuxQ x₀ w t₀ ht₀ q -
        8 * s * (s + 1) * (s + 2) * h3AuxW x₀ w t₀ ht₀ q ^ 3) *
        h3NormPoissonSphereRpow ⟨(x₀ : ℂ) + (w : ℂ) * Complex.I, t₀, ht₀⟩ s q)
      y₀ δ M_x3 hδ hMx3_nn
      (fun w _ ↦ (h3Pow_y_hasDerivAt x₀ w t₀ s ht₀ q).2.1)
      (fun w _ ↦ (h3Pow_y_hasDerivAt x₀ w t₀ s ht₀ q).2.2)
      (fun w hw ↦ ?_) v hv
    obtain ⟨_, hW, hQ, hU⟩ := hB x₀ w t₀ (by simpa [hδ_eq] using hδ) hw
      (by simpa [hδ_eq] using hδ) ht₀ q
    dsimp only [M_x3]
    rw [abs_mul]
    have hcoef : |12 * s * (s + 1) * h3AuxW x₀ w t₀ ht₀ q * h3AuxQ x₀ w t₀ ht₀ q -
        8 * s * (s + 1) * (s + 2) * h3AuxW x₀ w t₀ ht₀ q ^ 3| ≤
        12 * |s| * (|s| + 1) * B ^ 2 + 8 * |s| * (|s| + 1) * (|s| + 2) * B ^ 3 := by
      calc |12 * s * (s + 1) * h3AuxW x₀ w t₀ ht₀ q * h3AuxQ x₀ w t₀ ht₀ q -
            8 * s * (s + 1) * (s + 2) * h3AuxW x₀ w t₀ ht₀ q ^ 3|
          ≤ |12 * s * (s + 1) * h3AuxW x₀ w t₀ ht₀ q * h3AuxQ x₀ w t₀ ht₀ q| +
            |8 * s * (s + 1) * (s + 2) * h3AuxW x₀ w t₀ ht₀ q ^ 3| := abs_sub _ _
        _ = 12 * |s| * |s + 1| * |h3AuxW x₀ w t₀ ht₀ q| * |h3AuxQ x₀ w t₀ ht₀ q| +
            8 * |s| * |s + 1| * |s + 2| * |h3AuxW x₀ w t₀ ht₀ q| ^ 3 := by
            simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 12),
              abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        _ ≤ 12 * |s| * (|s| + 1) * B * B + 8 * |s| * (|s| + 1) * (|s| + 2) * B ^ 3 := by gcongr
        _ = 12 * |s| * (|s| + 1) * B ^ 2 + 8 * |s| * (|s| + 1) * (|s| + 2) * B ^ 3 := by ring
    exact mul_le_mul hcoef hU (abs_nonneg _) (by positivity)
  -- 3. t-derivatives
  have hbox_pos : ∀ w, |w - t₀| < δ → 0 < w := fun w hw ↦ by rw [abs_lt] at hw; linarith
  have hbox_lo : ∀ w, |w - t₀| < δ → t₀ / 2 < w := fun w hw ↦ by rw [abs_lt] at hw; linarith
  have hbox_hi : ∀ w, |w - t₀| < δ → w < Thi := fun w hw ↦ by
    rw [abs_lt] at hw; dsimp only [Thi]; linarith
  let Ft0 : ℝ → C(OnePoint ℂ, ℝ) := fun u ↦
    if hu : 0 < u then h3NormPoissonSphereRpow ⟨(x₀ : ℂ) + (y₀ : ℂ) * Complex.I, u, hu⟩ s else 0
  let Ft1 : ℝ → C(OnePoint ℂ, ℝ) := fun u ↦
    if hu : 0 < u then h3PowDt1 x₀ y₀ u s hu else 0
  have ht1_ev : ∀ u, (hu : |u - t₀| < δ) →
      HasDerivAt (fun v ↦ h3Coord (pattersonEigenfunction μ s) x₀ y₀ v)
        (μ (h3PowDt1 x₀ y₀ u s (hbox_pos u hu))) u := by
    intro u hu
    have hu_pos : 0 < u := hbox_pos u hu
    have hcoord : (fun v ↦ h3Coord (pattersonEigenfunction μ s) x₀ y₀ v) = fun v ↦ μ (Ft0 v) := by
      ext v
      by_cases hv : 0 < v
      · simp [h3Coord, hv, Ft0, pattersonEigenfunction]
      · simp [h3Coord, hv, Ft0]
    rw [hcoord]
    let δ' := δ - |u - t₀|
    have hδ' : 0 < δ' := by linarith
    refine hasDerivAt_weakDual_of_unif_taylor μ Ft0 (h3PowDt1 x₀ y₀ u s hu_pos) u
      M_t2 δ' hMt2_nn hδ' ?_
    intro v hv q
    have hFt0_q : ∀ w, Ft0 w q =
        if hw : 0 < w then h3NormPoissonSphereRpow ⟨(x₀ : ℂ) + (y₀ : ℂ) * Complex.I, w, hw⟩ s q
        else 0 := fun w ↦ by dsimp only [Ft0]; split_ifs <;> rfl
    simp_rw [hFt0_q]
    have hres := abs_taylor_le_of_deriv2_bound
      (fun w ↦ if hw : 0 < w then
        h3NormPoissonSphereRpow ⟨(x₀ : ℂ) + (y₀ : ℂ) * Complex.I, w, hw⟩ s q else 0)
      (fun w ↦ if hw : 0 < w then h3PowDt1 x₀ y₀ w s hw q else 0)
      (fun w ↦ if hw : 0 < w then h3PowDt2 x₀ y₀ w s hw q else 0)
      u δ' M_t2 hδ' hMt2_nn
      (fun w hw ↦ by
        have hw_box : |w - t₀| < δ := by
          have : |w - t₀| ≤ |w - u| + |u - t₀| := by
            simpa [sub_add_sub_cancel] using abs_add_le (w - u) (u - t₀)
          linarith
        have hw_pos : 0 < w := hbox_pos w hw_box
        simpa [hw_pos] using (h3Pow_t_hasDerivAt x₀ y₀ w s hw_pos q).1)
      (fun w hw ↦ by
        have hw_box : |w - t₀| < δ := by
          have : |w - t₀| ≤ |w - u| + |u - t₀| := by
            simpa [sub_add_sub_cancel] using abs_add_le (w - u) (u - t₀)
          linarith
        have hw_pos : 0 < w := hbox_pos w hw_box
        simpa [hw_pos] using (h3Pow_t_hasDerivAt x₀ y₀ w s hw_pos q).2.1)
      (fun w hw ↦ by
        have hw_box : |w - t₀| < δ := by
          have : |w - t₀| ≤ |w - u| + |u - t₀| := by
            simpa [sub_add_sub_cancel] using abs_add_le (w - u) (u - t₀)
          linarith
        have hw_pos : 0 < w := hbox_pos w hw_box
        have hw_lo : t₀ / 2 < w := hbox_lo w hw_box
        have hw_hi : w < Thi := hbox_hi w hw_box
        have hw_inv : w⁻¹ ≤ Tinv := by
          dsimp only [Tinv]
          rw [inv_eq_one_div, div_le_div_iff₀ hw_pos ht₀]; linarith
        obtain ⟨_, _, hQ, hU⟩ := hB x₀ y₀ w (by simpa [hδ_eq] using hδ)
          (by simpa [hδ_eq] using hδ) hw_box hw_pos q
        simp only [hw_pos, ↓reduceDIte, h3PowDt2, ContinuousMap.mul_apply, ContinuousMap.add_apply,
          ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul]
        rw [abs_mul]
        have hcoef : |s * (s - 1) * w⁻¹ ^ 2 + -2 * s * (2 * s + 1) * h3AuxQ x₀ y₀ w hw_pos q +
            4 * s * (s + 1) * w ^ 2 * (h3AuxQ x₀ y₀ w hw_pos q * h3AuxQ x₀ y₀ w hw_pos q)| ≤
            |s| * (|s| + 1) * Tinv ^ 2 + 2 * |s| * (2 * |s| + 1) * B +
            4 * |s| * (|s| + 1) * Thi ^ 2 * B ^ 2 := by
          have h1 : |s * (s - 1) * w⁻¹ ^ 2 + -2 * s * (2 * s + 1) * h3AuxQ x₀ y₀ w hw_pos q +
              4 * s * (s + 1) * w ^ 2 * (h3AuxQ x₀ y₀ w hw_pos q * h3AuxQ x₀ y₀ w hw_pos q)| ≤
              |s * (s - 1) * w⁻¹ ^ 2| + |-2 * s * (2 * s + 1) * h3AuxQ x₀ y₀ w hw_pos q| +
              |4 * s * (s + 1) * w ^ 2 * (h3AuxQ x₀ y₀ w hw_pos q * h3AuxQ x₀ y₀ w hw_pos q)| := by
            linarith [abs_add_le (s * (s - 1) * w⁻¹ ^ 2 +
              -2 * s * (2 * s + 1) * h3AuxQ x₀ y₀ w hw_pos q)
              (4 * s * (s + 1) * w ^ 2 * (h3AuxQ x₀ y₀ w hw_pos q * h3AuxQ x₀ y₀ w hw_pos q)),
              abs_add_le (s * (s - 1) * w⁻¹ ^ 2)
              (-2 * s * (2 * s + 1) * h3AuxQ x₀ y₀ w hw_pos q)]
          have h2 : |s * (s - 1) * w⁻¹ ^ 2| ≤ |s| * (|s| + 1) * Tinv ^ 2 := by
            simp only [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hw_pos)]
            gcongr
          have h3 : |-2 * s * (2 * s + 1) * h3AuxQ x₀ y₀ w hw_pos q| ≤
              2 * |s| * (2 * |s| + 1) * B := by
            simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            gcongr
          have h4 : |4 * s * (s + 1) * w ^ 2 *
              (h3AuxQ x₀ y₀ w hw_pos q * h3AuxQ x₀ y₀ w hw_pos q)| ≤
              4 * |s| * (|s| + 1) * Thi ^ 2 * B ^ 2 := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_of_pos hw_pos, sq]
            gcongr
          linarith
        exact mul_le_mul hcoef hU (abs_nonneg _) (by positivity)) v hv
    simpa [hu_pos] using hres
  have hd1t : deriv (fun u ↦ h3Coord (pattersonEigenfunction μ s) x₀ y₀ u) t₀ =
      μ (h3PowDt1 x₀ y₀ t₀ s ht₀) :=
    (ht1_ev t₀ (by simpa using hδ)).deriv
  have hd2t : deriv (fun u ↦ deriv (fun v ↦ h3Coord (pattersonEigenfunction μ s) x₀ y₀ v) u) t₀ =
      μ (h3PowDt2 x₀ y₀ t₀ s ht₀) := by
    have hev : (fun u ↦ deriv (fun v ↦ h3Coord (pattersonEigenfunction μ s) x₀ y₀ v) u) =ᶠ[𝓝 t₀]
        (fun u ↦ μ (Ft1 u)) := by
      filter_upwards [Metric.ball_mem_nhds t₀ hδ] with u hu
      have hu' : |u - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
      have hu_pos : 0 < u := hbox_pos u hu'
      rw [(ht1_ev u hu').deriv]
      simp [Ft1, hu_pos]
    rw [hev.deriv_eq]
    refine (hasDerivAt_weakDual_of_unif_taylor μ Ft1 (h3PowDt2 x₀ y₀ t₀ s ht₀) t₀
      M_t3 δ hMt3_nn hδ ?_).deriv
    intro v hv q
    have hFt1_q : ∀ w, Ft1 w q = if hw : 0 < w then h3PowDt1 x₀ y₀ w s hw q else 0 := fun w ↦ by
      dsimp only [Ft1]; split_ifs <;> rfl
    simp_rw [hFt1_q]
    have hres := abs_taylor_le_of_deriv2_bound
      (fun w ↦ if hw : 0 < w then h3PowDt1 x₀ y₀ w s hw q else 0)
      (fun w ↦ if hw : 0 < w then h3PowDt2 x₀ y₀ w s hw q else 0)
      (fun w ↦ if hw : 0 < w then
        (s * (s - 1) * (s - 2) * w⁻¹ ^ 3 +
          (-6 * s ^ 3 * w⁻¹) * h3AuxQ x₀ y₀ w hw q +
          (12 * s * (s + 1) * (s + 1) * w) * h3AuxQ x₀ y₀ w hw q ^ 2 +
          (-8 * s * (s + 1) * (s + 2) * w ^ 3) * h3AuxQ x₀ y₀ w hw q ^ 3) *
        h3NormPoissonSphereRpow ⟨(x₀ : ℂ) + (y₀ : ℂ) * Complex.I, w, hw⟩ s q else 0)
      t₀ δ M_t3 hδ hMt3_nn
      (fun w hw ↦ by
        have hw_pos : 0 < w := hbox_pos w hw
        simpa [hw_pos] using (h3Pow_t_hasDerivAt x₀ y₀ w s hw_pos q).2.1)
      (fun w hw ↦ by
        have hw_pos : 0 < w := hbox_pos w hw
        simpa [hw_pos] using (h3Pow_t_hasDerivAt x₀ y₀ w s hw_pos q).2.2)
      (fun w hw ↦ by
        have hw_pos : 0 < w := hbox_pos w hw
        have hw_lo : t₀ / 2 < w := hbox_lo w hw
        have hw_hi : w < Thi := hbox_hi w hw
        have hw_inv : w⁻¹ ≤ Tinv := by
          dsimp only [Tinv]; rw [inv_eq_one_div, div_le_div_iff₀ hw_pos ht₀]; linarith
        obtain ⟨_, _, hQ, hU⟩ := hB x₀ y₀ w (by simpa [hδ_eq] using hδ)
          (by simpa [hδ_eq] using hδ) hw hw_pos q
        simp only [hw_pos, ↓reduceDIte]
        rw [abs_mul]
        have hcoef : |s * (s - 1) * (s - 2) * w⁻¹ ^ 3 +
            -6 * s ^ 3 * w⁻¹ * h3AuxQ x₀ y₀ w hw_pos q +
            12 * s * (s + 1) * (s + 1) * w * h3AuxQ x₀ y₀ w hw_pos q ^ 2 +
            -8 * s * (s + 1) * (s + 2) * w ^ 3 * h3AuxQ x₀ y₀ w hw_pos q ^ 3| ≤
            |s| * (|s| + 1) * (|s| + 2) * Tinv ^ 3 +
            6 * |s| ^ 3 * Tinv * B +
            12 * |s| * (|s| + 1) ^ 2 * Thi * B ^ 2 +
            8 * |s| * (|s| + 1) * (|s| + 2) * Thi ^ 3 * B ^ 3 := by
          have htri : |s * (s - 1) * (s - 2) * w⁻¹ ^ 3 +
              -6 * s ^ 3 * w⁻¹ * h3AuxQ x₀ y₀ w hw_pos q +
              12 * s * (s + 1) * (s + 1) * w * h3AuxQ x₀ y₀ w hw_pos q ^ 2 +
              -8 * s * (s + 1) * (s + 2) * w ^ 3 * h3AuxQ x₀ y₀ w hw_pos q ^ 3| ≤
              |s * (s - 1) * (s - 2) * w⁻¹ ^ 3| +
              |-6 * s ^ 3 * w⁻¹ * h3AuxQ x₀ y₀ w hw_pos q| +
              |12 * s * (s + 1) * (s + 1) * w * h3AuxQ x₀ y₀ w hw_pos q ^ 2| +
              |-8 * s * (s + 1) * (s + 2) * w ^ 3 * h3AuxQ x₀ y₀ w hw_pos q ^ 3| := by
            linarith [abs_add_le (s * (s - 1) * (s - 2) * w⁻¹ ^ 3 +
              -6 * s ^ 3 * w⁻¹ * h3AuxQ x₀ y₀ w hw_pos q +
              12 * s * (s + 1) * (s + 1) * w * h3AuxQ x₀ y₀ w hw_pos q ^ 2)
              (-8 * s * (s + 1) * (s + 2) * w ^ 3 * h3AuxQ x₀ y₀ w hw_pos q ^ 3),
              abs_add_le (s * (s - 1) * (s - 2) * w⁻¹ ^ 3 +
              -6 * s ^ 3 * w⁻¹ * h3AuxQ x₀ y₀ w hw_pos q)
              (12 * s * (s + 1) * (s + 1) * w * h3AuxQ x₀ y₀ w hw_pos q ^ 2),
              abs_add_le (s * (s - 1) * (s - 2) * w⁻¹ ^ 3)
              (-6 * s ^ 3 * w⁻¹ * h3AuxQ x₀ y₀ w hw_pos q)]
          have h1 : |s * (s - 1) * (s - 2) * w⁻¹ ^ 3| ≤
              |s| * (|s| + 1) * (|s| + 2) * Tinv ^ 3 := by
            simp only [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hw_pos)]; gcongr
          have h2 : |-6 * s ^ 3 * w⁻¹ * h3AuxQ x₀ y₀ w hw_pos q| ≤
              6 * |s| ^ 3 * Tinv * B := by
            simp only [abs_mul, abs_neg, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6),
              abs_of_pos (inv_pos.mpr hw_pos)]
            gcongr
          have h3 : |12 * s * (s + 1) * (s + 1) * w * h3AuxQ x₀ y₀ w hw_pos q ^ 2| ≤
              12 * |s| * (|s| + 1) ^ 2 * Thi * B ^ 2 := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos hw_pos, sq]
            have : 12 * |s| * |s + 1| * |s + 1| * w *
                (|h3AuxQ x₀ y₀ w hw_pos q| * |h3AuxQ x₀ y₀ w hw_pos q|) ≤
                12 * |s| * (|s| + 1) * (|s| + 1) * Thi * (B * B) := by gcongr
            linarith
          have h4 : |-8 * s * (s + 1) * (s + 2) * w ^ 3 * h3AuxQ x₀ y₀ w hw_pos q ^ 3| ≤
              8 * |s| * (|s| + 1) * (|s| + 2) * Thi ^ 3 * B ^ 3 := by
            simp only [abs_mul, abs_neg, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8),
              abs_of_pos hw_pos]
            gcongr
          linarith
        exact mul_le_mul hcoef hU (abs_nonneg _) (by positivity)) v hv
    simpa [ht₀] using hres
  -- 4. Combine via linearity of μ and the algebraic Laplacian identity `h3Pow_laplacian_eq`
  dsimp only [h3Laplacian]
  rw [hd2x, hd2y, hd1t, hd2t]
  have hp_eq : (⟨(x₀ : ℂ) + (y₀ : ℂ) * Complex.I, t₀, ht₀⟩ : H3Point) = p := by
    ext
    · exact Complex.re_add_im p.z
    · rfl
  have hlin : (-t₀ ^ 2) * (μ (h3PowDx2 x₀ y₀ t₀ s ht₀) + μ (h3PowDy2 x₀ y₀ t₀ s ht₀) +
        μ (h3PowDt2 x₀ y₀ t₀ s ht₀)) + t₀ * μ (h3PowDt1 x₀ y₀ t₀ s ht₀) =
      μ ((-t₀ ^ 2) • (h3PowDx2 x₀ y₀ t₀ s ht₀ + h3PowDy2 x₀ y₀ t₀ s ht₀ +
        h3PowDt2 x₀ y₀ t₀ s ht₀) + t₀ • h3PowDt1 x₀ y₀ t₀ s ht₀) := by
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hlin, h3Pow_laplacian_eq x₀ y₀ t₀ s ht₀, map_smul, smul_eq_mul, hp_eq]
  rfl

end Papers.arxiv_1205_4416
