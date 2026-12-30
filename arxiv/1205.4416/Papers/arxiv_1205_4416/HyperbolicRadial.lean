/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.HyperbolicMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial Hyperbolic Laplacian, Spherical Eigenfunctions, and Resolvent Kernel on $\mathbb{H}^3$

Establishes the exact radial spectral theory of the hyperbolic Laplace–Beltrami operator
$\Delta_{\mathbb{H}^3}$ around an arbitrary center $q \in \mathbb{H}^3$:
- `h3GradNormSq_coshDist` and `h3Laplacian_coshDist`: for $u_q(p) = \cosh d(p, q)$,
  $|\nabla_{\mathbb{H}^3} u_q|_{\mathbb{H}^3}^2 = u_q^2 - 1$ and
  $\Delta_{\mathbb{H}^3} u_q = -3 u_q$,
- `h3Laplacian_comp_coshDist`: for any $C^2$ function $H$ near $u = \cosh d(p, q)$,
  $$\Delta_{\mathbb{H}^3}(H \circ \cosh d(\cdot, q))(p)
    = -(u^2 - 1)\, H''(u) - 3 u\, H'(u),$$
- `h3Laplacian_comp_h3Dist`: for any $p \ne q$ ($r = d(p, q) > 0$) and $C^2$ function $F$ near $r$,
  $$\Delta_{\mathbb{H}^3}(F \circ d(\cdot, q))(p)
    = -F''(r) - 2 \frac{\cosh r}{\sinh r}\, F'(r),$$
- `h3SphericalFunc`, `h3SphericalFuncOne`, `h3SphericalOsc`, `h3GreenKernel`:
  - **Discrete/complementary spherical eigenfunctions**
    $\Phi_s(r) = \frac{\sinh((s - 1) r)}{(s - 1) \sinh r}$ ($s \ne 1$) and
    $\Phi_1(r) = \frac{r}{\sinh r}$ with
    $\Delta_{\mathbb{H}^3}(\Phi_s \circ d(\cdot, q))(p) = s(2 - s)\,\Phi_s(d(p, q))$,
    functional equation $\Phi_{2-s} = \Phi_s$, positivity $\Phi_s(r) > 0$,
    asymptotic growth/decay bounds for $s > 1$, and exact Harish-Chandra integral
    $\Phi_s(r) = \frac{1}{2} \int_{-1}^{1} (\cosh r + \xi \sinh r)^{-s}\, d\xi$,
  - **Continuous-spectrum oscillatory spherical eigenfunctions**
    $\Phi_{1 + i\nu}(r) = \frac{\sin(\nu r)}{\nu \sinh r}$ ($\nu \ne 0$) with
    $\Delta_{\mathbb{H}^3}(\Phi_{1 + i\nu} \circ d(\cdot, q))(p) =
      (1 + \nu^2)\,\Phi_{1 + i\nu}(d(p, q))$ and decay $|\Phi_{1+i\nu}(r)| \le 1 / (|\nu|\sinh r)$,
  - **Hyperbolic Green's / resolvent kernel**
    $G_s(r) = \frac{e^{-(s - 1) r}}{4\pi \sinh r}$ with
    $\Delta_{\mathbb{H}^3}(G_s \circ d(\cdot, q))(p) = s(2 - s)\, G_s(d(p, q))$ for all $p \ne q$,
- `h3BallVolume`: the exact hyperbolic ball volume
  $V(R) = 4\pi \int_0^R \sinh^2 r \, dr = \pi (\sinh(2 R) - 2 R)$ and its exponential asymptotics.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex MeasureTheory

/-! ### 1. Radial Chain Rule for $\Delta_{\mathbb{H}^3}$ via $u_q(p) = \cosh d(p, q)$ -/

private lemma h3CoshDist_coord (q : H3Point) (x y t : ℝ) (ht : 0 < t) :
    h3Coord (fun p ↦ h3CoshDist p q) x y t =
      ((x - q.z.re) ^ 2 + (y - q.z.im) ^ 2 + t ^ 2 + q.r ^ 2) / (2 * t * q.r) := by
  dsimp only [h3Coord, h3CoshDist]
  simp only [ht, ↓reduceDIte]
  have hnorm : Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I - q.z) =
      (x - q.z.re) ^ 2 + (y - q.z.im) ^ 2 := by
    rw [Complex.normSq_apply]
    have hre : ((x : ℂ) + (y : ℂ) * Complex.I - q.z).re = x - q.z.re := by simp
    have him : ((x : ℂ) + (y : ℂ) * Complex.I - q.z).im = y - q.z.im := by simp
    rw [hre, him]; ring
  rw [hnorm]
  have ht_ne : t ≠ 0 := ht.ne'
  have hq_ne : q.r ≠ 0 := q.hr.ne'
  field_simp [ht_ne, hq_ne]
  ring

private lemma hasDerivAt_h3CoshDist_x (q : H3Point) (x y t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun a ↦ h3Coord (fun p ↦ h3CoshDist p q) a y t)
      ((x - q.z.re) / (t * q.r)) x := by
  have heq : (fun a ↦ h3Coord (fun p ↦ h3CoshDist p q) a y t) =
      fun a ↦ ((a - q.z.re) ^ 2 + (y - q.z.im) ^ 2 + t ^ 2 + q.r ^ 2) / (2 * t * q.r) := by
    ext a; exact h3CoshDist_coord q a y t ht
  rw [heq]
  have h1 : HasDerivAt (fun a ↦ (a - q.z.re) ^ 2) (2 * (x - q.z.re)) x := by
    have hs := (hasDerivAt_id x).sub_const q.z.re
    have hm := hs.mul hs
    convert hm using 1
    · ext a; simp [sq]
    · simp only [id]; ring
  have h2 := (((h1.add_const ((y - q.z.im) ^ 2)).add_const (t ^ 2)).add_const
    (q.r ^ 2)).div_const (2 * t * q.r)
  convert h2 using 1
  have ht_ne : t ≠ 0 := ht.ne'
  have hq_ne : q.r ≠ 0 := q.hr.ne'
  field_simp [ht_ne, hq_ne]

private lemma hasDerivAt_h3CoshDist_y (q : H3Point) (x y t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun a ↦ h3Coord (fun p ↦ h3CoshDist p q) x a t)
      ((y - q.z.im) / (t * q.r)) y := by
  have heq : (fun a ↦ h3Coord (fun p ↦ h3CoshDist p q) x a t) =
      fun a ↦ ((x - q.z.re) ^ 2 + (a - q.z.im) ^ 2 + t ^ 2 + q.r ^ 2) / (2 * t * q.r) := by
    ext a; exact h3CoshDist_coord q x a t ht
  rw [heq]
  have h1 : HasDerivAt (fun a ↦ (a - q.z.im) ^ 2) (2 * (y - q.z.im)) y := by
    have hs := (hasDerivAt_id y).sub_const q.z.im
    have hm := hs.mul hs
    convert hm using 1
    · ext a; simp [sq]
    · simp only [id]; ring
  have h2 := ((((h1.const_add ((x - q.z.re) ^ 2)).add_const (t ^ 2)).add_const
    (q.r ^ 2))).div_const (2 * t * q.r)
  convert h2 using 1
  have ht_ne : t ≠ 0 := ht.ne'
  have hq_ne : q.r ≠ 0 := q.hr.ne'
  field_simp [ht_ne, hq_ne]

private lemma hasDerivAt_h3CoshDist_t (q : H3Point) (x y t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun a ↦ h3Coord (fun p ↦ h3CoshDist p q) x y a)
      ((t ^ 2 - (x - q.z.re) ^ 2 - (y - q.z.im) ^ 2 - q.r ^ 2) / (2 * t ^ 2 * q.r)) t := by
  have heq : (fun a ↦ h3Coord (fun p ↦ h3CoshDist p q) x y a) =ᶠ[nhds t]
      fun a ↦ ((x - q.z.re) ^ 2 + (y - q.z.im) ^ 2 + a ^ 2 + q.r ^ 2) / (2 * a * q.r) := by
    filter_upwards [Ioi_mem_nhds ht] with a ha
    exact h3CoshDist_coord q x y a ha
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hnum : HasDerivAt (fun a ↦ (x - q.z.re) ^ 2 + (y - q.z.im) ^ 2 + a ^ 2 + q.r ^ 2)
      (2 * t) t := by
    have hsq : HasDerivAt (fun a : ℝ ↦ a ^ 2) (2 * t) t := by
      have hm := (hasDerivAt_id t).mul (hasDerivAt_id t)
      convert hm using 1
      · ext a; simp [sq]
      · simp only [id]; ring
    simpa using (hsq.const_add ((x - q.z.re) ^ 2 + (y - q.z.im) ^ 2)).add_const (q.r ^ 2)
  have hden : HasDerivAt (fun a ↦ 2 * a * q.r) (2 * q.r) t := by
    have h1 := ((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const q.r
    convert h1 using 1
    · ext a; simp only [id]
    · ring
  have ht_ne : t ≠ 0 := ht.ne'
  have hq_ne : q.r ≠ 0 := q.hr.ne'
  have hdiv := hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero ht_ne) hq_ne)
  convert hdiv using 1
  field_simp [ht_ne, hq_ne]
  ring

private lemma hasDerivAt_h3CoshDist_x2 (q : H3Point) (x y t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ h3CoshDist p q) b y t) a)
      (1 / (t * q.r)) x := by
  have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ h3CoshDist p q) b y t) a) =
      fun a ↦ (a - q.z.re) / (t * q.r) := by
    ext a; exact (hasDerivAt_h3CoshDist_x q a y t ht).deriv
  rw [heq]
  simpa using ((hasDerivAt_id x).sub_const q.z.re).div_const (t * q.r)

private lemma hasDerivAt_h3CoshDist_y2 (q : H3Point) (x y t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ h3CoshDist p q) x b t) a)
      (1 / (t * q.r)) y := by
  have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ h3CoshDist p q) x b t) a) =
      fun a ↦ (a - q.z.im) / (t * q.r) := by
    ext a; exact (hasDerivAt_h3CoshDist_y q x a t ht).deriv
  rw [heq]
  simpa using ((hasDerivAt_id y).sub_const q.z.im).div_const (t * q.r)

private lemma hasDerivAt_h3CoshDist_t2 (q : H3Point) (x y t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ h3CoshDist p q) x y b) a)
      (((x - q.z.re) ^ 2 + (y - q.z.im) ^ 2 + q.r ^ 2) / (t ^ 3 * q.r)) t := by
  have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ h3CoshDist p q) x y b) a) =ᶠ[nhds t]
      fun a ↦ (a ^ 2 - (x - q.z.re) ^ 2 - (y - q.z.im) ^ 2 - q.r ^ 2) / (2 * a ^ 2 * q.r) := by
    filter_upwards [Ioi_mem_nhds ht] with a ha
    exact (hasDerivAt_h3CoshDist_t q x y a ha).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hsq : HasDerivAt (fun a : ℝ ↦ a ^ 2) (2 * t) t := by
    have hm := (hasDerivAt_id t).mul (hasDerivAt_id t)
    convert hm using 1
    · ext a; simp [sq]
    · simp only [id]; ring
  have hnum : HasDerivAt (fun a ↦ a ^ 2 - (x - q.z.re) ^ 2 - (y - q.z.im) ^ 2 - q.r ^ 2)
      (2 * t) t := by
    simpa using ((hsq.sub_const ((x - q.z.re) ^ 2)).sub_const
      ((y - q.z.im) ^ 2)).sub_const (q.r ^ 2)
  have hden : HasDerivAt (fun a ↦ 2 * a ^ 2 * q.r) (4 * t * q.r) t := by
    have h1 := (hsq.const_mul (2 : ℝ)).mul_const q.r
    convert h1 using 1; ring
  have ht_ne : t ≠ 0 := ht.ne'
  have hq_ne : q.r ≠ 0 := q.hr.ne'
  have hdiv := hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht_ne)) hq_ne)
  convert hdiv using 1
  field_simp [ht_ne, hq_ne]
  ring

/-- **Eikonal Identity for $\cosh d(p, q)$ on $\mathbb{H}^3$**:
$|\nabla_{\mathbb{H}^3} \cosh d(\cdot, q)|_{\mathbb{H}^3}^2(p) = \cosh^2 d(p, q) - 1$. -/
theorem h3GradNormSq_coshDist (p q : H3Point) :
    h3GradNormSq (fun r ↦ h3CoshDist r q) p = h3CoshDist p q ^ 2 - 1 := by
  dsimp only [h3GradNormSq, h3GradInner, h3GradX, h3GradY, h3GradT]
  rw [(hasDerivAt_h3CoshDist_x q p.z.re p.z.im p.r p.hr).deriv,
    (hasDerivAt_h3CoshDist_y q p.z.re p.z.im p.r p.hr).deriv,
    (hasDerivAt_h3CoshDist_t q p.z.re p.z.im p.r p.hr).deriv]
  have hu : h3CoshDist p q =
      ((p.z.re - q.z.re) ^ 2 + (p.z.im - q.z.im) ^ 2 + p.r ^ 2 + q.r ^ 2) / (2 * p.r * q.r) := by
    have h1 := h3CoshDist_coord q p.z.re p.z.im p.r p.hr
    dsimp only [h3Coord] at h1
    simp only [p.hr, ↓reduceDIte] at h1
    have hp : (⟨(p.z.re : ℂ) + (p.z.im : ℂ) * Complex.I, p.r, p.hr⟩ : H3Point) = p := by
      cases p with
      | mk z r hr => simp only [H3Point.mk.injEq, and_true]; exact Complex.re_add_im z
    rwa [hp] at h1
  rw [hu]
  have hp_ne : p.r ≠ 0 := p.hr.ne'
  have hq_ne : q.r ≠ 0 := q.hr.ne'
  field_simp [hp_ne, hq_ne]
  ring

/-- **Laplacian of $\cosh d(\cdot, q)$ on $\mathbb{H}^3$**:
$\Delta_{\mathbb{H}^3}(\cosh d(\cdot, q))(p) = -3 \cosh d(p, q)$. -/
theorem h3Laplacian_coshDist (p q : H3Point) :
    h3Laplacian (fun r ↦ h3CoshDist r q) p = -3 * h3CoshDist p q := by
  dsimp only [h3Laplacian]
  rw [(hasDerivAt_h3CoshDist_x2 q p.z.re p.z.im p.r p.hr).deriv,
    (hasDerivAt_h3CoshDist_y2 q p.z.re p.z.im p.r p.hr).deriv,
    (hasDerivAt_h3CoshDist_t q p.z.re p.z.im p.r p.hr).deriv,
    (hasDerivAt_h3CoshDist_t2 q p.z.re p.z.im p.r p.hr).deriv]
  have hu : h3CoshDist p q =
      ((p.z.re - q.z.re) ^ 2 + (p.z.im - q.z.im) ^ 2 + p.r ^ 2 + q.r ^ 2) / (2 * p.r * q.r) := by
    have h1 := h3CoshDist_coord q p.z.re p.z.im p.r p.hr
    dsimp only [h3Coord] at h1
    simp only [p.hr, ↓reduceDIte] at h1
    have hp : (⟨(p.z.re : ℂ) + (p.z.im : ℂ) * Complex.I, p.r, p.hr⟩ : H3Point) = p := by
      cases p with
      | mk z r hr => simp only [H3Point.mk.injEq, and_true]; exact Complex.re_add_im z
    rwa [hp] at h1
  rw [hu]
  have hp_ne : p.r ≠ 0 := p.hr.ne'
  have hq_ne : q.r ≠ 0 := q.hr.ne'
  field_simp [hp_ne, hq_ne]
  ring

private lemma deriv2_comp_of_hasDerivAt {H g : ℝ → ℝ} {a : ℝ}
    (hH1 : ∀ᶠ w in nhds (g a), DifferentiableAt ℝ H w)
    (hH2 : DifferentiableAt ℝ (deriv H) (g a))
    (hg1 : ∀ᶠ u in nhds a, DifferentiableAt ℝ g u)
    (hg2 : DifferentiableAt ℝ (deriv g) a) :
    deriv (fun u ↦ deriv (fun v ↦ H (g v)) u) a =
      deriv (deriv H) (g a) * deriv g a ^ 2 + deriv H (g a) * deriv (deriv g) a := by
  have hg_cont : ContinuousAt g a := hg1.self_of_nhds.continuousAt
  have heq : (fun u ↦ deriv (fun v ↦ H (g v)) u) =ᶠ[nhds a]
      fun u ↦ deriv H (g u) * deriv g u := by
    filter_upwards [hg1, hg_cont.eventually hH1] with u hgu hHu
    exact (hHu.hasDerivAt.comp u hgu.hasDerivAt).deriv
  rw [heq.deriv_eq]
  have hd : HasDerivAt (fun u ↦ deriv H (g u) * deriv g u)
      ((deriv (deriv H) (g a) * deriv g a) * deriv g a +
        deriv H (g a) * deriv (deriv g) a) a :=
    (hH2.hasDerivAt.comp a hg1.self_of_nhds.hasDerivAt).mul hg2.hasDerivAt
  rw [hd.deriv]; ring

/-- **Exact Radial Hyperbolic Laplacian in the $\cosh$-Variable**:
for any $p, q \in \mathbb{H}^3$ and any function $H : \mathbb{R} \to \mathbb{R}$ that is
$C^2$ in a neighborhood of $u = \cosh d(p, q)$,
$$\Delta_{\mathbb{H}^3}(H \circ \cosh d(\cdot, q))(p)
  = -(u^2 - 1)\, H''(u) - 3 u\, H'(u).$$ -/
theorem h3Laplacian_comp_coshDist (p q : H3Point) {H : ℝ → ℝ}
    (hH1 : ∀ᶠ w in nhds (h3CoshDist p q), DifferentiableAt ℝ H w)
    (hH2 : DifferentiableAt ℝ (deriv H) (h3CoshDist p q)) :
    h3Laplacian (fun r ↦ H (h3CoshDist r q)) p =
      -(h3CoshDist p q ^ 2 - 1) * deriv (deriv H) (h3CoshDist p q) -
        3 * h3CoshDist p q * deriv H (h3CoshDist p q) := by
  let u : H3Point → ℝ := fun r ↦ h3CoshDist r q
  have hcoord_eq : ∀ x y t : ℝ, 0 < t →
      h3Coord (fun r ↦ H (u r)) x y t = H (h3Coord u x y t) := by
    intro x y t ht; simp [h3Coord, ht]
  have hgx_val : h3Coord u p.z.re p.z.im p.r = u p := by
    dsimp only [h3Coord]
    simp only [p.hr, ↓reduceDIte]
    have hp : (⟨(p.z.re : ℂ) + (p.z.im : ℂ) * Complex.I, p.r, p.hr⟩ : H3Point) = p := by
      cases p with
      | mk z r hr => simp only [H3Point.mk.injEq, and_true]; exact Complex.re_add_im z
    rw [hp]
  have hx_eq : (fun a ↦ h3Coord (fun r ↦ H (u r)) a p.z.im p.r) =
      fun a ↦ H (h3Coord u a p.z.im p.r) := by
    ext a; exact hcoord_eq a p.z.im p.r p.hr
  have hy_eq : (fun a ↦ h3Coord (fun r ↦ H (u r)) p.z.re a p.r) =
      fun a ↦ H (h3Coord u p.z.re a p.r) := by
    ext a; exact hcoord_eq p.z.re a p.r p.hr
  have ht_eq : (fun a ↦ h3Coord (fun r ↦ H (u r)) p.z.re p.z.im a) =ᶠ[nhds p.r]
      fun a ↦ H (h3Coord u p.z.re p.z.im a) := by
    filter_upwards [Ioi_mem_nhds p.hr] with a ha; exact hcoord_eq p.z.re p.z.im a ha
  have hdx2 : deriv (fun a ↦ deriv (fun b ↦ h3Coord (fun r ↦ H (u r)) b p.z.im p.r) a) p.z.re =
      deriv (deriv H) (u p) * deriv (fun b ↦ h3Coord u b p.z.im p.r) p.z.re ^ 2 +
      deriv H (u p) * deriv (deriv (fun b ↦ h3Coord u b p.z.im p.r)) p.z.re := by
    rw [hx_eq]
    have h := deriv2_comp_of_hasDerivAt (H := H) (g := fun b ↦ h3Coord u b p.z.im p.r)
      (hgx_val.symm ▸ hH1) (hgx_val.symm ▸ hH2)
      (Filter.Eventually.of_forall fun a ↦
        (hasDerivAt_h3CoshDist_x q a p.z.im p.r p.hr).differentiableAt)
      (hasDerivAt_h3CoshDist_x2 q p.z.re p.z.im p.r p.hr).differentiableAt
    simpa [hgx_val] using h
  have hdy2 : deriv (fun a ↦ deriv (fun b ↦ h3Coord (fun r ↦ H (u r)) p.z.re b p.r) a) p.z.im =
      deriv (deriv H) (u p) * deriv (fun b ↦ h3Coord u p.z.re b p.r) p.z.im ^ 2 +
      deriv H (u p) * deriv (deriv (fun b ↦ h3Coord u p.z.re b p.r)) p.z.im := by
    rw [hy_eq]
    have h := deriv2_comp_of_hasDerivAt (H := H) (g := fun b ↦ h3Coord u p.z.re b p.r)
      (hgx_val.symm ▸ hH1) (hgx_val.symm ▸ hH2)
      (Filter.Eventually.of_forall fun a ↦
        (hasDerivAt_h3CoshDist_y q p.z.re a p.r p.hr).differentiableAt)
      (hasDerivAt_h3CoshDist_y2 q p.z.re p.z.im p.r p.hr).differentiableAt
    simpa [hgx_val] using h
  have hdt1 : deriv (fun a ↦ h3Coord (fun r ↦ H (u r)) p.z.re p.z.im a) p.r =
      deriv H (u p) * deriv (fun b ↦ h3Coord u p.z.re p.z.im b) p.r := by
    rw [ht_eq.deriv_eq]
    have hH1_at : DifferentiableAt ℝ H (h3Coord u p.z.re p.z.im p.r) := by
      rw [hgx_val]; exact hH1.self_of_nhds
    have h := (hH1_at.hasDerivAt.comp p.r
      (hasDerivAt_h3CoshDist_t q p.z.re p.z.im p.r p.hr).differentiableAt.hasDerivAt).deriv
    rw [hgx_val] at h
    exact h
  have hdt2 : deriv (fun a ↦ deriv (fun b ↦ h3Coord (fun r ↦ H (u r)) p.z.re p.z.im b) a) p.r =
      deriv (deriv H) (u p) * deriv (fun b ↦ h3Coord u p.z.re p.z.im b) p.r ^ 2 +
      deriv H (u p) * deriv (deriv (fun b ↦ h3Coord u p.z.re p.z.im b)) p.r := by
    have hder_eq : (fun a ↦ deriv (fun b ↦ h3Coord (fun r ↦ H (u r)) p.z.re p.z.im b) a) =ᶠ[
        nhds p.r] fun a ↦ deriv (fun b ↦ H (h3Coord u p.z.re p.z.im b)) a := by
      filter_upwards [Ioi_mem_nhds p.hr] with a ha
      have hloc : (fun b ↦ h3Coord (fun r ↦ H (u r)) p.z.re p.z.im b) =ᶠ[nhds a]
          fun b ↦ H (h3Coord u p.z.re p.z.im b) := by
        filter_upwards [Ioi_mem_nhds ha] with b hb; exact hcoord_eq p.z.re p.z.im b hb
      exact hloc.deriv_eq
    rw [hder_eq.deriv_eq]
    have h := deriv2_comp_of_hasDerivAt (H := H) (g := fun b ↦ h3Coord u p.z.re p.z.im b)
      (hgx_val.symm ▸ hH1) (hgx_val.symm ▸ hH2)
      (Filter.mem_of_superset (Ioi_mem_nhds p.hr) fun a ha ↦
        (hasDerivAt_h3CoshDist_t q p.z.re p.z.im a ha).differentiableAt)
      (hasDerivAt_h3CoshDist_t2 q p.z.re p.z.im p.r p.hr).differentiableAt
    simpa [hgx_val] using h
  have hgrad := h3GradNormSq_coshDist p q
  have hlap := h3Laplacian_coshDist p q
  dsimp only [h3Laplacian] at hlap ⊢
  dsimp only [h3GradNormSq, h3GradInner, h3GradX, h3GradY, h3GradT] at hgrad
  rw [hdx2, hdy2, hdt1, hdt2]
  change (-p.r ^ 2) * _ + p.r * _ = -(u p ^ 2 - 1) * deriv (deriv H) (u p) - 3 * u p * deriv H (u p)
  linear_combination (-deriv (deriv H) (u p)) * hgrad + deriv H (u p) * hlap

/-- **Exact Radial Hyperbolic Laplacian in the Distance Variable $r = d(p, q)$**:
for any $p, q \in \mathbb{H}^3$ with $0 < d(p, q)$ and any function $F : \mathbb{R} \to \mathbb{R}$
that is $C^2$ in a neighborhood of $r = d(p, q)$,
$$\Delta_{\mathbb{H}^3}(F \circ d(\cdot, q))(p)
  = -F''(r) - 2 \frac{\cosh r}{\sinh r}\, F'(r).$$ -/
theorem h3Laplacian_comp_h3Dist {p q : H3Point} (hr : 0 < h3Dist p q) {F : ℝ → ℝ}
    (hF1 : ∀ᶠ s in nhds (h3Dist p q), DifferentiableAt ℝ F s)
    (hF2 : DifferentiableAt ℝ (deriv F) (h3Dist p q)) :
    h3Laplacian (fun x ↦ F (h3Dist x q)) p =
      -deriv (deriv F) (h3Dist p q) -
        2 * (Real.cosh (h3Dist p q) / Real.sinh (h3Dist p q)) * deriv F (h3Dist p q) := by
  set r := h3Dist p q
  let arc : ℝ → ℝ := fun w ↦ Real.log (w + Real.sqrt (w ^ 2 - 1))
  let H : ℝ → ℝ := fun w ↦ F (arc w)
  have hfun : (fun x ↦ F (h3Dist x q)) = fun x ↦ H (h3CoshDist x q) := rfl
  have hu : h3CoshDist p q = Real.cosh r := (h3CoshDist_eq_cosh_h3Dist p q).symm
  have hu_gt1 : 1 < h3CoshDist p q := by
    rw [hu]
    have h1 : Real.cosh 0 < Real.cosh r := by
      have hsq : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
      have hs : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
      have hc : 0 < Real.cosh r := Real.cosh_pos r
      nlinarith [Real.cosh_zero]
    simpa [Real.cosh_zero] using h1
  have hsinh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have harc_at : arc (h3CoshDist p q) = r := rfl
  have harc_deriv : ∀ w : ℝ, 1 < w →
      HasDerivAt arc (1 / Real.sqrt (w ^ 2 - 1)) w := by
    intro w hw
    have hw_pos : 0 < w ^ 2 - 1 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (w ^ 2 - 1) := Real.sqrt_pos.mpr hw_pos
    have hinner : HasDerivAt (fun t ↦ t + Real.sqrt (t ^ 2 - 1))
        (1 + 2 * w / (2 * Real.sqrt (w ^ 2 - 1))) w := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * w) w := by
        have hm := (hasDerivAt_id w).mul (hasDerivAt_id w)
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * w) w := by
          convert hm using 1
          · ext t; simp [sq]
          · simp only [id]; ring
        simpa using hsq.sub_const 1
      have hrt : HasDerivAt (fun t ↦ Real.sqrt (t ^ 2 - 1))
          (2 * w / (2 * Real.sqrt (w ^ 2 - 1))) w := by
        have hsqrt_rpow : (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1)) =
            fun t ↦ (t ^ 2 - 1) ^ (1 / 2 : ℝ) := by
          ext t; exact Real.sqrt_eq_rpow (t ^ 2 - 1)
        rw [hsqrt_rpow]
        have h1 := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hw_pos.ne')).comp w hsub
        convert h1 using 1
        · ext t; rfl
        · rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hw_pos.le,
            ← Real.sqrt_eq_rpow]
          ring
      have h1 := (hasDerivAt_id w).add hrt
      convert h1 using 1
      ext t; rfl
    have hpos_arg : 0 < w + Real.sqrt (w ^ 2 - 1) := by linarith
    have hlog := (Real.hasDerivAt_log hpos_arg.ne').comp w hinner
    convert hlog using 1
    · ext t; rfl
    · have hsq_eq : Real.sqrt (w ^ 2 - 1) ^ 2 = w ^ 2 - 1 := Real.sq_sqrt hw_pos.le
      field_simp [hsq_pos.ne', hpos_arg.ne']
      nlinarith [hsq_eq]
  have harc_cont : ContinuousAt arc (h3CoshDist p q) :=
    (harc_deriv (h3CoshDist p q) hu_gt1).continuousAt
  have hH1 : ∀ᶠ w in nhds (h3CoshDist p q), DifferentiableAt ℝ H w := by
    filter_upwards [Ioi_mem_nhds hu_gt1, harc_cont.eventually hF1] with w hw hFw
    exact (hFw.hasDerivAt.comp w (harc_deriv w hw)).differentiableAt
  have hH_deriv_eq : (fun w ↦ deriv H w) =ᶠ[nhds (h3CoshDist p q)]
      fun w ↦ deriv F (arc w) / Real.sqrt (w ^ 2 - 1) := by
    filter_upwards [Ioi_mem_nhds hu_gt1, harc_cont.eventually hF1] with w hw hFw
    have hd : deriv H w = deriv F (arc w) * (1 / Real.sqrt (w ^ 2 - 1)) :=
      (hFw.hasDerivAt.comp w (harc_deriv w hw)).deriv
    rw [hd]; ring
  have hsq_sinh : Real.sqrt (h3CoshDist p q ^ 2 - 1) = Real.sinh r := by
    rw [hu]
    have hsub : Real.cosh r ^ 2 - 1 = Real.sinh r ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq r]
    rw [hsub, Real.sqrt_sq hsinh_pos.le]
  have hH_d1 : deriv H (h3CoshDist p q) = deriv F r / Real.sinh r := by
    have h0 : deriv H (h3CoshDist p q) =
        deriv F (arc (h3CoshDist p q)) / Real.sqrt (h3CoshDist p q ^ 2 - 1) :=
      hH_deriv_eq.self_of_nhds
    rw [h0, harc_at, hsq_sinh]
  have hH_d2_has : HasDerivAt (fun w ↦ deriv F (arc w) / Real.sqrt (w ^ 2 - 1))
      ((deriv (deriv F) r * (1 / Real.sinh r) * Real.sinh r -
          deriv F r * (Real.cosh r / Real.sinh r)) / Real.sinh r ^ 2) (h3CoshDist p q) := by
    have hnum : HasDerivAt (fun w ↦ deriv F (arc w))
        (deriv (deriv F) r * (1 / Real.sinh r)) (h3CoshDist p q) := by
      have h1 := hF2.hasDerivAt.comp (h3CoshDist p q) (harc_deriv (h3CoshDist p q) hu_gt1)
      convert h1 using 1
      · ext w; rfl
      · rw [hsq_sinh]
    have hden : HasDerivAt (fun w ↦ Real.sqrt (w ^ 2 - 1))
        (Real.cosh r / Real.sinh r) (h3CoshDist p q) := by
      have hsub : HasDerivAt (fun w : ℝ ↦ w ^ 2 - 1) (2 * h3CoshDist p q) (h3CoshDist p q) := by
        have hm := (hasDerivAt_id (h3CoshDist p q)).mul (hasDerivAt_id (h3CoshDist p q))
        have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * h3CoshDist p q) (h3CoshDist p q) := by
          convert hm using 1
          · ext w; simp [sq]
          · simp only [id]; ring
        simpa using hsq.sub_const 1
      have hpos_u : 0 < h3CoshDist p q ^ 2 - 1 := by nlinarith
      have hsqrt_rpow : (fun w : ℝ ↦ Real.sqrt (w ^ 2 - 1)) =
          fun w ↦ (w ^ 2 - 1) ^ (1 / 2 : ℝ) := by
        ext w; exact Real.sqrt_eq_rpow (w ^ 2 - 1)
      rw [hsqrt_rpow]
      have hrt := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos_u.ne')).comp
        (h3CoshDist p q) hsub
      convert hrt using 1
      · ext w; rfl
      · rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos_u.le,
          ← Real.sqrt_eq_rpow, hsq_sinh, hu]
        field_simp [hsinh_pos.ne']
    have hdiv := hnum.div hden (by rw [hsq_sinh]; exact hsinh_pos.ne')
    convert hdiv using 1
    rw [harc_at, hsq_sinh]
  have hH2_has : HasDerivAt (deriv H)
      ((deriv (deriv F) r * (1 / Real.sinh r) * Real.sinh r -
          deriv F r * (Real.cosh r / Real.sinh r)) / Real.sinh r ^ 2) (h3CoshDist p q) :=
    hH_d2_has.congr_of_eventuallyEq hH_deriv_eq
  rw [hfun, h3Laplacian_comp_coshDist p q hH1 hH2_has.differentiableAt, hH2_has.deriv, hH_d1, hu]
  have hsq_eq : Real.cosh r ^ 2 - 1 = Real.sinh r ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq r]
  rw [hsq_eq]
  field_simp [hsinh_pos.ne']
  ring

/-! ### 2. Spherical Eigenfunctions $\Phi_s$, $\Phi_1$, $\Phi_{1 + i\nu}$ & Green's Kernel $G_s$ -/

/-- The radial spherical eigenfunction on $\mathbb{H}^3$ with eigenvalue $s(2 - s)$ ($s \ne 1$):
$$\Phi_s(r) = \frac{\sinh((s - 1) r)}{(s - 1) \sinh r}.$$ -/
@[expose] noncomputable def h3SphericalFunc (s r : ℝ) : ℝ :=
  Real.sinh ((s - 1) * r) / ((s - 1) * Real.sinh r)

/-- The critical ($s = 1$, $\lambda = 1$) spherical eigenfunction on $\mathbb{H}^3$:
$\Phi_1(r) = r / \sinh r$. -/
@[expose] noncomputable def h3SphericalFuncOne (r : ℝ) : ℝ :=
  r / Real.sinh r

/-- The continuous-spectrum ($\lambda = 1 + \nu^2$, $s = 1 + i\nu$) oscillatory spherical
eigenfunction on $\mathbb{H}^3$: $\Phi_{1 + i\nu}(r) = \frac{\sin(\nu r)}{\nu \sinh r}$. -/
@[expose] noncomputable def h3SphericalOsc (ν r : ℝ) : ℝ :=
  Real.sin (ν * r) / (ν * Real.sinh r)

/-- The hyperbolic Green's / resolvent kernel on $\mathbb{H}^3$ with eigenvalue $s(2 - s)$:
$$G_s(r) = \frac{e^{-(s - 1) r}}{4 \pi \sinh r}.$$ -/
@[expose] noncomputable def h3GreenKernel (s r : ℝ) : ℝ :=
  Real.exp (-(s - 1) * r) / (4 * Real.pi * Real.sinh r)

/-- **1D $\sinh$-Conjugation Identity for Radial Functions on $\mathbb{H}^3$**:
if $F(r) = G(r) / \sinh r$ for a $C^2$ function $G$ near $r = d(p, q) > 0$, then
$$\Delta_{\mathbb{H}^3}(F \circ d(\cdot, q))(p)
  = \frac{-G''(r) + G(r)}{\sinh r}.$$ -/
theorem h3Laplacian_div_sinh {p q : H3Point} (hr : 0 < h3Dist p q) {G : ℝ → ℝ}
    (hG1 : ∀ᶠ s in nhds (h3Dist p q), DifferentiableAt ℝ G s)
    (hG2 : DifferentiableAt ℝ (deriv G) (h3Dist p q)) :
    h3Laplacian (fun x ↦ G (h3Dist x q) / Real.sinh (h3Dist x q)) p =
      (-deriv (deriv G) (h3Dist p q) + G (h3Dist p q)) / Real.sinh (h3Dist p q) := by
  set r := h3Dist p q
  have hsinh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hF1 : ∀ᶠ s in nhds r, DifferentiableAt ℝ (fun t ↦ G t / Real.sinh t) s := by
    filter_upwards [Ioi_mem_nhds hr, hG1] with s hs hGs
    exact hGs.div Real.differentiableAt_sinh (Real.sinh_pos_iff.mpr hs).ne'
  have hF_d1_eq : (fun s ↦ deriv (fun t ↦ G t / Real.sinh t) s) =ᶠ[nhds r]
      fun s ↦ (deriv G s * Real.sinh s - G s * Real.cosh s) / Real.sinh s ^ 2 := by
    filter_upwards [Ioi_mem_nhds hr, hG1] with s hs hGs
    exact (hGs.hasDerivAt.div (Real.hasDerivAt_sinh s) (Real.sinh_pos_iff.mpr hs).ne').deriv
  have hF_d1 : deriv (fun t ↦ G t / Real.sinh t) r =
      (deriv G r * Real.sinh r - G r * Real.cosh r) / Real.sinh r ^ 2 :=
    hF_d1_eq.self_of_nhds
  have hnum_d : HasDerivAt (fun s ↦ deriv G s * Real.sinh s - G s * Real.cosh s)
      ((deriv (deriv G) r * Real.sinh r + deriv G r * Real.cosh r) -
        (deriv G r * Real.cosh r + G r * Real.sinh r)) r :=
    (hG2.hasDerivAt.mul (Real.hasDerivAt_sinh r)).sub
      (hG1.self_of_nhds.hasDerivAt.mul (Real.hasDerivAt_cosh r))
  have hden_d : HasDerivAt (fun s ↦ Real.sinh s ^ 2) (2 * Real.sinh r * Real.cosh r) r := by
    have hm := (Real.hasDerivAt_sinh r).mul (Real.hasDerivAt_sinh r)
    convert hm using 1
    · ext s; simp [sq]
    · ring
  have hF_d2_has : HasDerivAt (deriv (fun t ↦ G t / Real.sinh t))
      ((((deriv (deriv G) r * Real.sinh r + deriv G r * Real.cosh r) -
          (deriv G r * Real.cosh r + G r * Real.sinh r)) * Real.sinh r ^ 2 -
        (deriv G r * Real.sinh r - G r * Real.cosh r) * (2 * Real.sinh r * Real.cosh r)) /
        (Real.sinh r ^ 2) ^ 2) r :=
    (hnum_d.div hden_d (pow_ne_zero 2 hsinh_pos.ne')).congr_of_eventuallyEq hF_d1_eq
  rw [h3Laplacian_comp_h3Dist hr hF1 hF_d2_has.differentiableAt, hF_d2_has.deriv, hF_d1]
  change -_ - 2 * (Real.cosh r / Real.sinh r) * _ = (-deriv (deriv G) r + G r) / Real.sinh r
  field_simp [hsinh_pos.ne']
  ring

/-- **Eigenvalue Equation for the Spherical Function $\Phi_s$**:
for all $s \ne 1$ and $p \ne q$ in $\mathbb{H}^3$,
$\Delta_{\mathbb{H}^3}(\Phi_s \circ d(\cdot, q))(p) = s (2 - s)\, \Phi_s(d(p, q))$. -/
theorem h3Laplacian_sphericalFunc {p q : H3Point} (hr : 0 < h3Dist p q) {s : ℝ} (hs1 : s ≠ 1) :
    h3Laplacian (fun x ↦ h3SphericalFunc s (h3Dist x q)) p =
      s * (2 - s) * h3SphericalFunc s (h3Dist p q) := by
  have hs : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  let G : ℝ → ℝ := fun r ↦ Real.sinh ((s - 1) * r) / (s - 1)
  have hfun : (fun x ↦ h3SphericalFunc s (h3Dist x q)) =
      fun x ↦ G (h3Dist x q) / Real.sinh (h3Dist x q) := by
    ext x; dsimp only [h3SphericalFunc, G]; rw [div_div, mul_comm]
  have hG1 : ∀ r : ℝ, HasDerivAt G (Real.cosh ((s - 1) * r)) r := fun r ↦ by
    have h1 : HasDerivAt (fun t ↦ (s - 1) * t) (s - 1) r := by
      simpa using (hasDerivAt_id r).const_mul (s - 1)
    have h2 := ((Real.hasDerivAt_sinh ((s - 1) * r)).comp r h1).div_const (s - 1)
    convert h2 using 1
    · ext t; rfl
    · field_simp [hs]
  have hG1_eq : deriv G = fun r ↦ Real.cosh ((s - 1) * r) :=
    funext fun r ↦ (hG1 r).deriv
  have hG2 : HasDerivAt (deriv G) ((s - 1) * Real.sinh ((s - 1) * h3Dist p q)) (h3Dist p q) := by
    rw [hG1_eq]
    have h1 : HasDerivAt (fun t ↦ (s - 1) * t) (s - 1) (h3Dist p q) := by
      simpa using (hasDerivAt_id (h3Dist p q)).const_mul (s - 1)
    have h2 := (Real.hasDerivAt_cosh ((s - 1) * h3Dist p q)).comp (h3Dist p q) h1
    convert h2 using 1
    · ext t; rfl
    · ring
  rw [hfun, h3Laplacian_div_sinh hr
    (Filter.Eventually.of_forall fun t ↦ (hG1 t).differentiableAt) hG2.differentiableAt,
    hG2.deriv]
  dsimp only [G, h3SphericalFunc]
  have hsinh_ne : Real.sinh (h3Dist p q) ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
  field_simp [hs, hsinh_ne]
  ring

/-- **Eigenvalue Equation for the Critical Spherical Function $\Phi_1(r) = r / \sinh r$**:
$\Delta_{\mathbb{H}^3}(\Phi_1 \circ d(\cdot, q))(p) = \Phi_1(d(p, q))$ for all $p \ne q$. -/
theorem h3Laplacian_sphericalFuncOne {p q : H3Point} (hr : 0 < h3Dist p q) :
    h3Laplacian (fun x ↦ h3SphericalFuncOne (h3Dist x q)) p =
      h3SphericalFuncOne (h3Dist p q) := by
  have hfun : (fun x ↦ h3SphericalFuncOne (h3Dist x q)) =
      fun x ↦ id (h3Dist x q) / Real.sinh (h3Dist x q) := rfl
  have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun r ↦ deriv_id r
  have hd2 : HasDerivAt (deriv (id : ℝ → ℝ)) 0 (h3Dist p q) := by
    rw [hd1]; exact hasDerivAt_const _ _
  rw [hfun, h3Laplacian_div_sinh hr
    (Filter.Eventually.of_forall fun _ ↦ differentiableAt_id) hd2.differentiableAt, hd2.deriv]
  simp [h3SphericalFuncOne]

/-- **Eigenvalue Equation for Continuous-Spectrum Oscillatory Spherical Functions**:
for all $\nu \ne 0$ and $p \ne q$ in $\mathbb{H}^3$,
$\Delta_{\mathbb{H}^3}(\Phi_{1 + i\nu} \circ d(\cdot, q))(p)
  = (1 + \nu^2)\, \Phi_{1 + i\nu}(d(p, q))$. -/
theorem h3Laplacian_sphericalOsc {p q : H3Point} (hr : 0 < h3Dist p q) {ν : ℝ} (hν : ν ≠ 0) :
    h3Laplacian (fun x ↦ h3SphericalOsc ν (h3Dist x q)) p =
      (1 + ν ^ 2) * h3SphericalOsc ν (h3Dist p q) := by
  let G : ℝ → ℝ := fun r ↦ Real.sin (ν * r) / ν
  have hfun : (fun x ↦ h3SphericalOsc ν (h3Dist x q)) =
      fun x ↦ G (h3Dist x q) / Real.sinh (h3Dist x q) := by
    ext x; dsimp only [h3SphericalOsc, G]; rw [div_div, mul_comm]
  have hG1 : ∀ r : ℝ, HasDerivAt G (Real.cos (ν * r)) r := fun r ↦ by
    have h1 : HasDerivAt (fun t ↦ ν * t) ν r := by
      simpa using (hasDerivAt_id r).const_mul ν
    have h2 := ((Real.hasDerivAt_sin (ν * r)).comp r h1).div_const ν
    convert h2 using 1
    · ext t; rfl
    · field_simp [hν]
  have hG1_eq : deriv G = fun r ↦ Real.cos (ν * r) :=
    funext fun r ↦ (hG1 r).deriv
  have hG2 : HasDerivAt (deriv G) (-ν * Real.sin (ν * h3Dist p q)) (h3Dist p q) := by
    rw [hG1_eq]
    have h1 : HasDerivAt (fun t ↦ ν * t) ν (h3Dist p q) := by
      simpa using (hasDerivAt_id (h3Dist p q)).const_mul ν
    have h2 := (Real.hasDerivAt_cos (ν * h3Dist p q)).comp (h3Dist p q) h1
    convert h2 using 1
    · ext t; rfl
    · ring
  rw [hfun, h3Laplacian_div_sinh hr
    (Filter.Eventually.of_forall fun t ↦ (hG1 t).differentiableAt) hG2.differentiableAt,
    hG2.deriv]
  dsimp only [G, h3SphericalOsc]
  have hsinh_ne : Real.sinh (h3Dist p q) ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
  field_simp [hν, hsinh_ne]
  ring

/-- **Eigenvalue Equation for the Hyperbolic Green's / Resolvent Kernel $G_s$**:
for all $s \in \mathbb{R}$ and $p \ne q$ in $\mathbb{H}^3$,
$\Delta_{\mathbb{H}^3}(G_s \circ d(\cdot, q))(p) = s (2 - s)\, G_s(d(p, q))$. -/
theorem h3Laplacian_greenKernel {p q : H3Point} (hr : 0 < h3Dist p q) (s : ℝ) :
    h3Laplacian (fun x ↦ h3GreenKernel s (h3Dist x q)) p =
      s * (2 - s) * h3GreenKernel s (h3Dist p q) := by
  let G : ℝ → ℝ := fun r ↦ Real.exp (-(s - 1) * r) / (4 * Real.pi)
  have hfun : (fun x ↦ h3GreenKernel s (h3Dist x q)) =
      fun x ↦ G (h3Dist x q) / Real.sinh (h3Dist x q) := by
    ext x; dsimp only [h3GreenKernel, G]; rw [div_div]
  have hG1 : ∀ r : ℝ, HasDerivAt G (-(s - 1) * Real.exp (-(s - 1) * r) / (4 * Real.pi)) r :=
    fun r ↦ by
      have h1 : HasDerivAt (fun t ↦ -(s - 1) * t) (-(s - 1)) r := by
        simpa using (hasDerivAt_id r).const_mul (-(s - 1))
      have h2 := ((Real.hasDerivAt_exp (-(s - 1) * r)).comp r h1).div_const (4 * Real.pi)
      convert h2 using 1
      · ext t; rfl
      · ring
  have hG1_eq : deriv G = fun r ↦ -(s - 1) * Real.exp (-(s - 1) * r) / (4 * Real.pi) :=
    funext fun r ↦ (hG1 r).deriv
  have hG2 : HasDerivAt (deriv G)
      ((s - 1) ^ 2 * Real.exp (-(s - 1) * h3Dist p q) / (4 * Real.pi)) (h3Dist p q) := by
    rw [hG1_eq]
    have h1 : HasDerivAt (fun t ↦ -(s - 1) * t) (-(s - 1)) (h3Dist p q) := by
      simpa using (hasDerivAt_id (h3Dist p q)).const_mul (-(s - 1))
    have h2 := (((Real.hasDerivAt_exp (-(s - 1) * h3Dist p q)).comp (h3Dist p q) h1).const_mul
      (-(s - 1))).div_const (4 * Real.pi)
    convert h2 using 1
    · ext t; rfl
    · ring
  rw [hfun, h3Laplacian_div_sinh hr
    (Filter.Eventually.of_forall fun t ↦ (hG1 t).differentiableAt) hG2.differentiableAt,
    hG2.deriv]
  dsimp only [G, h3GreenKernel]
  have hsinh_ne : Real.sinh (h3Dist p q) ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hsinh_ne, hpi_ne]
  ring

/-! ### 3. Harish-Chandra Integral, Positivity, Asymptotics, and Hyperbolic Ball Volume -/

/-- Functional equation $\Phi_{2 - s}(r) = \Phi_s(r)$. -/
theorem h3SphericalFunc_symm (s r : ℝ) :
    h3SphericalFunc (2 - s) r = h3SphericalFunc s r := by
  dsimp only [h3SphericalFunc]
  have h1 : (2 - s - 1) * r = -((s - 1) * r) := by ring
  have h2 : 2 - s - 1 = -(s - 1) := by ring
  rw [h1, Real.sinh_neg, h2, neg_mul, div_neg, neg_div, neg_neg]

/-- Positivity $\Phi_s(r) > 0$ for all $s \ne 1$ and $r > 0$. -/
theorem h3SphericalFunc_pos {s r : ℝ} (hs : s ≠ 1) (hr : 0 < r) :
    0 < h3SphericalFunc s r := by
  dsimp only [h3SphericalFunc]
  have hsinh_r : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · have hneg : s - 1 < 0 := sub_neg.mpr hlt
    have hnum : Real.sinh ((s - 1) * r) < 0 := Real.sinh_neg_iff.mpr (mul_neg_of_neg_of_pos hneg hr)
    have hden : (s - 1) * Real.sinh r < 0 := mul_neg_of_neg_of_pos hneg hsinh_r
    exact div_pos_of_neg_of_neg hnum hden
  · have hpos : 0 < s - 1 := sub_pos.mpr hgt
    have hnum : 0 < Real.sinh ((s - 1) * r) := Real.sinh_pos_iff.mpr (mul_pos hpos hr)
    have hden : 0 < (s - 1) * Real.sinh r := mul_pos hpos hsinh_r
    exact div_pos hnum hden

/-- **Harish-Chandra Integral Representation of $\Phi_s(r)$ on $\mathbb{H}^3$**:
for all $s \ne 1$ and $r > 0$,
$$\frac{1}{2} \int_{-1}^{1} (\cosh r + \xi \sinh r)^{-s}\, d\xi = \Phi_s(r).$$ -/
theorem h3SphericalFunc_eq_harishChandra {s r : ℝ} (hs : s ≠ 1) (hr : 0 < r) :
    (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, (Real.cosh r + ξ * Real.sinh r) ^ (-s) =
      h3SphericalFunc s r := by
  have hsinh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hs1 : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have harg_pos : ∀ ξ ∈ Set.uIcc (-1 : ℝ) 1, 0 < Real.cosh r + ξ * Real.sinh r := by
    intro ξ hξ
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
    have h1 : Real.cosh r + (-1) * Real.sinh r = Real.exp (-r) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have h2 : Real.cosh r + (-1) * Real.sinh r ≤ Real.cosh r + ξ * Real.sinh r := by
      nlinarith [hξ.1]
    linarith [Real.exp_pos (-r)]
  have hderiv : ∀ ξ ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x ↦ (Real.cosh r + x * Real.sinh r) ^ (1 - s) / ((1 - s) * Real.sinh r))
        ((Real.cosh r + ξ * Real.sinh r) ^ (-s)) ξ := by
    intro ξ hξ
    have hpos := harg_pos ξ hξ
    have hlin : HasDerivAt (fun x ↦ Real.cosh r + x * Real.sinh r) (Real.sinh r) ξ := by
      simpa using ((hasDerivAt_id ξ).mul_const (Real.sinh r)).const_add (Real.cosh r)
    have hpow := (hlin.rpow_const (Or.inl hpos.ne') (p := 1 - s)).div_const ((1 - s) * Real.sinh r)
    convert hpow using 1
    have hexp : 1 - s - 1 = -s := by ring
    rw [hexp]
    field_simp [hs1, hsinh_pos.ne']
  have hcont : ContinuousOn (fun ξ : ℝ ↦ (Real.cosh r + ξ * Real.sinh r) ^ (-s))
      (Set.uIcc (-1 : ℝ) 1) := by
    refine ContinuousOn.rpow_const ?_ (fun ξ hξ ↦ Or.inl (harg_pos ξ hξ).ne')
    exact (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hplus : Real.cosh r + 1 * Real.sinh r = Real.exp r := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hminus : Real.cosh r + (-1) * Real.sinh r = Real.exp (-r) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [hplus, hminus, ← Real.exp_mul, ← Real.exp_mul]
  dsimp only [h3SphericalFunc]
  rw [Real.sinh_eq ((s - 1) * r)]
  have he1 : r * (1 - s) = -((s - 1) * r) := by ring
  have he2 : -r * (1 - s) = (s - 1) * r := by ring
  rw [he1, he2]
  have hs_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hs1, hs_ne, hsinh_pos.ne']
  ring

/-- **Exact Asymptotic Bounds for $\Phi_s(r)$ ($s > 1$, $r > 0$)**:
for $s > 1$ and $r > 0$,
$$\frac{1 - e^{-2(s - 1) r}}{s - 1}\, e^{(s - 2) r}
  \le \Phi_s(r) \le \frac{1}{(s - 1)(1 - e^{-2 r})}\, e^{(s - 2) r}.$$ -/
theorem h3SphericalFunc_bounds {s r : ℝ} (hs : 1 < s) (hr : 0 < r) :
    (1 - Real.exp (-2 * (s - 1) * r)) / (s - 1) * Real.exp ((s - 2) * r) ≤ h3SphericalFunc s r ∧
    h3SphericalFunc s r ≤
      1 / ((s - 1) * (1 - Real.exp (-2 * r))) * Real.exp ((s - 2) * r) := by
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hsinh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have h2r_pos : 0 < 2 * r := by linarith
  have hexp_lt1 : Real.exp (-2 * r) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have h1m_pos : 0 < 1 - Real.exp (-2 * r) := sub_pos.mpr hexp_lt1
  have hsinh_eq : Real.sinh r = Real.exp r * (1 - Real.exp (-2 * r)) / 2 := by
    rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]
    have : r + -2 * r = -r := by ring
    rw [this]
  have hsinh_sr_eq :
      Real.sinh ((s - 1) * r) = Real.exp ((s - 1) * r) * (1 - Real.exp (-2 * (s - 1) * r)) / 2 := by
    rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]
    have : (s - 1) * r + -2 * (s - 1) * r = -((s - 1) * r) := by ring
    rw [this]
  have hratio : h3SphericalFunc s r =
      (1 - Real.exp (-2 * (s - 1) * r)) / ((s - 1) * (1 - Real.exp (-2 * r))) *
        Real.exp ((s - 2) * r) := by
    dsimp only [h3SphericalFunc]
    rw [hsinh_eq, hsinh_sr_eq]
    have hexp_split : Real.exp ((s - 1) * r) = Real.exp r * Real.exp ((s - 2) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have he_ne : Real.exp r ≠ 0 := (Real.exp_pos r).ne'
    field_simp [hs1.ne', h1m_pos.ne', he_ne]
  rw [hratio]
  have hnum_nn : 0 ≤ 1 - Real.exp (-2 * (s - 1) * r) := by
    have : Real.exp (-2 * (s - 1) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hnum_le1 : 1 - Real.exp (-2 * (s - 1) * r) ≤ 1 := by
    linarith [Real.exp_pos (-2 * (s - 1) * r)]
  have hden_le : (s - 1) * (1 - Real.exp (-2 * r)) ≤ s - 1 := by
    nlinarith [Real.exp_pos (-2 * r)]
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact div_le_div_of_nonneg_left hnum_nn (mul_pos hs1 h1m_pos) hden_le
  · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact div_le_div_of_nonneg_right hnum_le1 (mul_pos hs1 h1m_pos).le

/-- **Continuous-Spectrum Decay Bound**:
for all $\nu \ne 0$ and $r > 0$,
$|\Phi_{1 + i\nu}(r)| \le \frac{1}{|\nu| \sinh r}$. -/
theorem abs_h3SphericalOsc_le {ν r : ℝ} (_hν : ν ≠ 0) (hr : 0 < r) :
    |h3SphericalOsc ν r| ≤ 1 / (|ν| * Real.sinh r) := by
  dsimp only [h3SphericalOsc]
  have hsinh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  rw [abs_div, abs_mul, abs_of_pos hsinh_pos]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (mul_nonneg (abs_nonneg _) hsinh_pos.le)

/-- **Exact Hyperbolic Ball Volume Formula on $\mathbb{H}^3$**:
$$V(R) := 4 \pi \int_0^R \sinh^2 r \, dr = \pi (\sinh(2 R) - 2 R).$$ -/
@[expose] noncomputable def h3BallVolume (R : ℝ) : ℝ :=
  Real.pi * (Real.sinh (2 * R) - 2 * R)

theorem h3BallVolume_eq_integral (R : ℝ) :
    4 * Real.pi * ∫ r in (0 : ℝ)..R, Real.sinh r ^ 2 = h3BallVolume R := by
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun t ↦ Real.sinh (2 * t) / 4 - t / 2) (Real.sinh r ^ 2) r := by
    intro r _
    have h1 : HasDerivAt (fun t ↦ 2 * t) 2 r := by
      simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
    have h2 := (((Real.hasDerivAt_sinh (2 * r)).comp r h1).div_const 4).sub
      ((hasDerivAt_id r).div_const 2)
    convert h2 using 1
    · ext t; rfl
    · rw [Real.cosh_eq, Real.sinh_eq]
      have h2r : Real.exp (2 * r) = Real.exp r ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hm2r : Real.exp (-(2 * r)) = Real.exp (-r) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hprod : Real.exp r * Real.exp (-r) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [h2r, hm2r]
      linear_combination -(1 / 2 : ℝ) * hprod
  have hcont : Continuous (fun r : ℝ ↦ Real.sinh r ^ 2) := Real.continuous_sinh.pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 R)]
  dsimp only [h3BallVolume]
  simp only [mul_zero, Real.sinh_zero, zero_div, sub_zero]
  ring

theorem h3BallVolume_le (R : ℝ) (hR : 0 ≤ R) :
    h3BallVolume R ≤ (Real.pi / 2) * Real.exp (2 * R) := by
  dsimp only [h3BallVolume]
  rw [Real.sinh_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : 0 < Real.exp (-(2 * R)) := Real.exp_pos _
  nlinarith

end Papers.arxiv_1205_4416


