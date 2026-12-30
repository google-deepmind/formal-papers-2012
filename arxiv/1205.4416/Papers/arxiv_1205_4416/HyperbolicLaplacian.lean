/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.PattersonSullivan
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Laplacian on $\mathbb{H}^3$ and Eigenfunctions of the Poisson Kernel

Defines the Laplace–Beltrami operator $\Delta_{\mathbb{H}^3}$ on upper-half-space
$\mathbb{H}^3 = \{(x + i y, t) : t > 0\}$:
$$\Delta_{\mathbb{H}^3} f(x, y, t) =
  -t^2 \left(\frac{\partial^2 f}{\partial x^2} + \frac{\partial^2 f}{\partial y^2}
    + \frac{\partial^2 f}{\partial t^2}\right)
  + t \frac{\partial f}{\partial t},$$
and proves unconditionally:
- `h3Laplacian_t_rpow`: $\Delta_{\mathbb{H}^3}(t^s) = s (2 - s)\, t^s$ for every $s \in \mathbb{R}$,
- `h3Laplacian_poissonKernel_rpow`:
  $\Delta_{\mathbb{H}^3}(P_{\mathbb{H}^3}(\cdot, \xi)^s)
    = s (2 - s)\, P_{\mathbb{H}^3}(\cdot, \xi)^s$
  for every $\xi \in \mathbb{C}$ and $s \in \mathbb{R}$,
- `h3NormPoissonKernel`: the normalized Poisson kernel
  $P_{\mathrm{norm}}(p, \xi) = P_{\mathbb{H}^3}(p, \xi) / P_{\mathbb{H}^3}(j, \xi)
    = \frac{t (\|\xi\|^2 + 1)}{\|z - \xi\|^2 + t^2}$
  with $P_{\mathrm{norm}}(j, \xi) = 1$, satisfying the exact cocycle identity
  `h3NormPoissonKernel_h3Act` and the same Laplace–Beltrami eigenvalue equation
  `h3Laplacian_normPoissonKernel_rpow`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex

/-! ### 1. Hyperbolic Laplace–Beltrami Operator on $\mathbb{H}^3$ -/

/-- Evaluates a function `f : H3Point → ℝ` in real upper-half-space coordinates `(x, y, t)`
(returning `0` when `t ≤ 0`). -/
@[expose] noncomputable def h3Coord (f : H3Point → ℝ) (x y t : ℝ) : ℝ :=
  if h : 0 < t then f ⟨(x : ℂ) + (y : ℂ) * Complex.I, t, h⟩ else 0

/-- The hyperbolic Laplace–Beltrami operator on $\mathbb{H}^3$:
$$\Delta_{\mathbb{H}^3} f(z, t)
  = -t^2 (\partial_x^2 f + \partial_y^2 f + \partial_t^2 f) + t \, \partial_t f.$$ -/
@[expose] noncomputable def h3Laplacian (f : H3Point → ℝ) (p : H3Point) : ℝ :=
  let x := p.z.re
  let y := p.z.im
  let t := p.r
  let d2x := deriv (fun u ↦ deriv (fun v ↦ h3Coord f v y t) u) x
  let d2y := deriv (fun u ↦ deriv (fun v ↦ h3Coord f x v t) u) y
  let d1t := deriv (fun u ↦ h3Coord f x y u) t
  let d2t := deriv (fun u ↦ deriv (fun v ↦ h3Coord f x y v) u) t
  (-t ^ 2) * (d2x + d2y + d2t) + t * d1t

/-! ### 2. Eigenvalue Identity for the Poisson Kernel at $\infty$: $f(z, t) = t^s$ -/

/-- **Eigenvalue Equation at $\infty$**:
for every `s : ℝ` and `p : H3Point`,
$\Delta_{\mathbb{H}^3}(t^s)(p) = s (2 - s)\, p.r^s$. -/
theorem h3Laplacian_t_rpow (s : ℝ) (p : H3Point) :
    h3Laplacian (fun q ↦ q.r ^ s) p = s * (2 - s) * p.r ^ s := by
  have ht : 0 < p.r := p.hr
  have ht_ne : p.r ≠ 0 := ht.ne'
  -- Partial derivatives in x and y vanish identically
  have hx0 :
      deriv (fun u ↦ deriv (fun v ↦ h3Coord (fun q ↦ q.r ^ s) v p.z.im p.r) u) p.z.re = 0 := by
    have hconst : (fun v ↦ h3Coord (fun q ↦ q.r ^ s) v p.z.im p.r) = fun _ ↦ p.r ^ s := by
      ext v; simp [h3Coord, ht]
    simp [hconst]
  have hy0 :
      deriv (fun u ↦ deriv (fun v ↦ h3Coord (fun q ↦ q.r ^ s) p.z.re v p.r) u) p.z.im = 0 := by
    have hconst : (fun v ↦ h3Coord (fun q ↦ q.r ^ s) p.z.re v p.r) = fun _ ↦ p.r ^ s := by
      ext v; simp [h3Coord, ht]
    simp [hconst]
  -- On the open neighborhood (0, ∞) of p.r, h3Coord agrees with u ↦ u ^ s
  have hev : (fun u ↦ h3Coord (fun q ↦ q.r ^ s) p.z.re p.z.im u) =ᶠ[nhds p.r]
      (fun u ↦ u ^ s) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hu' : 0 < u := Set.mem_Ioi.mp hu
    simp [h3Coord, hu']
  have hd1t : deriv (fun u ↦ h3Coord (fun q ↦ q.r ^ s) p.z.re p.z.im u) p.r =
      s * p.r ^ (s - 1) := by
    rw [hev.deriv_eq]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht_ne)).deriv
  have hev_d1 : (fun u ↦ deriv (fun v ↦ h3Coord (fun q ↦ q.r ^ s) p.z.re p.z.im v) u) =ᶠ[nhds p.r]
      (fun u ↦ s * u ^ (s - 1)) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hu' : 0 < u := Set.mem_Ioi.mp hu
    have hev_u : (fun v ↦ h3Coord (fun q ↦ q.r ^ s) p.z.re p.z.im v) =ᶠ[nhds u]
        (fun v ↦ v ^ s) := by
      filter_upwards [Ioi_mem_nhds hu'] with v hv
      have hv' : 0 < v := Set.mem_Ioi.mp hv
      simp [h3Coord, hv']
    rw [hev_u.deriv_eq]
    exact (Real.hasDerivAt_rpow_const (Or.inl hu'.ne')).deriv
  have hd2t : deriv (fun u ↦ deriv (fun v ↦ h3Coord (fun q ↦ q.r ^ s) p.z.re p.z.im v) u) p.r =
      s * ((s - 1) * p.r ^ (s - 2)) := by
    rw [hev_d1.deriv_eq]
    have h := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl ht_ne)).const_mul s
    have h2 : s - 1 - 1 = s - 2 := by ring
    rw [h2] at h
    exact h.deriv
  dsimp only [h3Laplacian]
  rw [hx0, hy0, hd1t, hd2t]
  have hr1 : p.r * p.r ^ (s - 1) = p.r ^ s := by
    conv_lhs => arg 1; rw [← Real.rpow_one p.r]
    rw [← Real.rpow_add ht]
    congr 1; ring
  have hr2 : p.r ^ 2 * p.r ^ (s - 2) = p.r ^ s := by
    rw [← Real.rpow_natCast p.r 2, ← Real.rpow_add ht]
    congr 1; ring
  calc (-p.r ^ 2) * (0 + 0 + s * ((s - 1) * p.r ^ (s - 2))) + p.r * (s * p.r ^ (s - 1))
      = -(s * (s - 1)) * (p.r ^ 2 * p.r ^ (s - 2)) + s * (p.r * p.r ^ (s - 1)) := by ring
    _ = -(s * (s - 1)) * p.r ^ s + s * p.r ^ s := by rw [hr1, hr2]
    _ = s * (2 - s) * p.r ^ s := by ring

/-! ### 3. Eigenvalue Identity for the Poisson Kernel at Finite $\xi \in \mathbb{C}$ -/

private lemma hasDerivAt_sq_add_const (c u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ v ^ 2 + c) (2 * u) u := by
  have h := (hasDerivAt_pow 2 u).add_const c
  have h2 : ((2 : ℕ) : ℝ) * u ^ (2 - 1) = 2 * u := by norm_num
  rwa [h2] at h

private lemma deriv_inv_rpow_quad {c s : ℝ} (hc : 0 < c) (u : ℝ) :
    HasDerivAt (fun v ↦ (v ^ 2 + c) ^ (-s)) ((-2 * s) * u * (u ^ 2 + c) ^ (-s - 1)) u := by
  have hpos : 0 < u ^ 2 + c := by positivity
  have h1 : HasDerivAt (fun v : ℝ ↦ v ^ 2 + c) (2 * u) u := hasDerivAt_sq_add_const c u
  have h2 : HasDerivAt (fun w : ℝ ↦ w ^ (-s)) ((-s) * (u ^ 2 + c) ^ (-s - 1)) (u ^ 2 + c) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hcomp := h2.comp u h1
  have heq : (-s) * (u ^ 2 + c) ^ (-s - 1) * (2 * u) = (-2 * s) * u * (u ^ 2 + c) ^ (-s - 1) := by
    ring
  rw [heq] at hcomp
  exact hcomp

private lemma deriv2_inv_rpow_quad {c s : ℝ} (hc : 0 < c) (u : ℝ) :
    HasDerivAt (fun v ↦ (-2 * s) * v * (v ^ 2 + c) ^ (-s - 1))
      ((-2 * s) * (u ^ 2 + c) ^ (-s - 1) +
        4 * s * (s + 1) * u ^ 2 * (u ^ 2 + c) ^ (-s - 2)) u := by
  have hpos : 0 < u ^ 2 + c := by positivity
  have h1 : HasDerivAt (fun v : ℝ ↦ (-2 * s) * v) (-2 * s) u := by
    simpa using (hasDerivAt_id u).const_mul (-2 * s)
  have h2 : HasDerivAt (fun v : ℝ ↦ (v ^ 2 + c) ^ (-s - 1))
      ((-2 * (s + 1)) * u * (u ^ 2 + c) ^ (-(s + 1) - 1)) u := by
    have h := deriv_inv_rpow_quad (c := c) (s := s + 1) hc u
    convert h using 1
    ext v; congr 1; ring
  have hprod := h1.mul h2
  have hexp : -(s + 1) - 1 = -s - 2 := by ring
  rw [hexp] at hprod
  convert hprod using 1
  ring

/-- **Eigenvalue Equation for the Hyperbolic Poisson Kernel $P_{\mathbb{H}^3}(p, \xi)^s$**:
for every $\xi \in \mathbb{C}$, $s \in \mathbb{R}$, and $p \in \mathbb{H}^3$,
$$\Delta_{\mathbb{H}^3}\bigl(P_{\mathbb{H}^3}(\cdot, \xi)^s\bigr)(p)
  = s (2 - s)\, P_{\mathbb{H}^3}(p, \xi)^s.$$ -/
theorem h3Laplacian_poissonKernel_rpow (ξ : ℂ) (s : ℝ) (p : H3Point) :
    h3Laplacian (fun q ↦ h3PoissonKernel q ξ ^ s) p = s * (2 - s) * h3PoissonKernel p ξ ^ s := by
  have ht : 0 < p.r := p.hr
  have ht_ne : p.r ≠ 0 := ht.ne'
  let a : ℝ := p.z.re - ξ.re
  let b : ℝ := p.z.im - ξ.im
  let D : ℝ := a ^ 2 + b ^ 2 + p.r ^ 2
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  -- Coordinate formula for h3PoissonKernel (x + i y, t) ξ ^ s when t > 0
  have hcoord_eq : ∀ x y t : ℝ, 0 < t →
      h3Coord (fun q ↦ h3PoissonKernel q ξ ^ s) x y t =
        t ^ s * ((x - ξ.re) ^ 2 + (y - ξ.im) ^ 2 + t ^ 2) ^ (-s) := by
    intro x y t ht'
    simp only [h3Coord, ht', ↓reduceDIte, h3PoissonKernel]
    have hnsq : Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I - ξ) =
        (x - ξ.re) ^ 2 + (y - ξ.im) ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]
      ring
    have hnorm : ‖(x : ℂ) + (y : ℂ) * Complex.I - ξ‖ ^ 2 = (x - ξ.re) ^ 2 + (y - ξ.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hnsq]
    rw [hnorm, Real.div_rpow ht'.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity)]
  -- ∂²/∂x²
  have hd2x :
      deriv (fun u ↦ deriv (fun v ↦ h3Coord (fun q ↦ h3PoissonKernel q ξ ^ s) v p.z.im p.r) u)
        p.z.re =
      p.r ^ s * ((-2 * s) * D ^ (-s - 1) + 4 * s * (s + 1) * a ^ 2 * D ^ (-s - 2)) := by
    have hfun : (fun v ↦ h3Coord (fun q ↦ h3PoissonKernel q ξ ^ s) v p.z.im p.r) =
        fun v ↦ p.r ^ s * ((v - ξ.re) ^ 2 + (b ^ 2 + p.r ^ 2)) ^ (-s) := by
      ext v; rw [hcoord_eq v p.z.im p.r ht]; congr 2; dsimp only [b]; ring
    rw [hfun]
    have h1 : ∀ u : ℝ, deriv (fun v ↦ p.r ^ s * ((v - ξ.re) ^ 2 + (b ^ 2 + p.r ^ 2)) ^ (-s)) u =
        p.r ^ s * ((-2 * s) * (u - ξ.re) * ((u - ξ.re) ^ 2 + (b ^ 2 + p.r ^ 2)) ^ (-s - 1)) := by
      intro u
      have hc : 0 < b ^ 2 + p.r ^ 2 := by positivity
      have hsub : HasDerivAt (fun v : ℝ ↦ v - ξ.re) 1 u := (hasDerivAt_id u).sub_const ξ.re
      have hcomp := (deriv_inv_rpow_quad (c := b ^ 2 + p.r ^ 2) (s := s) hc (u - ξ.re)).comp u hsub
      simpa using (hcomp.const_mul (p.r ^ s)).deriv
    simp_rw [h1]
    have hc : 0 < b ^ 2 + p.r ^ 2 := by positivity
    have hsub : HasDerivAt (fun u : ℝ ↦ u - ξ.re) 1 p.z.re := (hasDerivAt_id p.z.re).sub_const ξ.re
    have hcomp := (deriv2_inv_rpow_quad (c := b ^ 2 + p.r ^ 2) (s := s) hc a).comp p.z.re hsub
    have h2 := (hcomp.const_mul (p.r ^ s)).deriv
    have hD_eq : a ^ 2 + (b ^ 2 + p.r ^ 2) = D := by dsimp only [D]; ring
    simpa [hD_eq] using h2
  -- ∂²/∂y²
  have hd2y :
      deriv (fun u ↦ deriv (fun v ↦ h3Coord (fun q ↦ h3PoissonKernel q ξ ^ s) p.z.re v p.r) u)
        p.z.im =
      p.r ^ s * ((-2 * s) * D ^ (-s - 1) + 4 * s * (s + 1) * b ^ 2 * D ^ (-s - 2)) := by
    have hfun : (fun v ↦ h3Coord (fun q ↦ h3PoissonKernel q ξ ^ s) p.z.re v p.r) =
        fun v ↦ p.r ^ s * ((v - ξ.im) ^ 2 + (a ^ 2 + p.r ^ 2)) ^ (-s) := by
      ext v; rw [hcoord_eq p.z.re v p.r ht]; congr 2; dsimp only [a]; ring
    rw [hfun]
    have h1 : ∀ u : ℝ, deriv (fun v ↦ p.r ^ s * ((v - ξ.im) ^ 2 + (a ^ 2 + p.r ^ 2)) ^ (-s)) u =
        p.r ^ s * ((-2 * s) * (u - ξ.im) * ((u - ξ.im) ^ 2 + (a ^ 2 + p.r ^ 2)) ^ (-s - 1)) := by
      intro u
      have hc : 0 < a ^ 2 + p.r ^ 2 := by positivity
      have hsub : HasDerivAt (fun v : ℝ ↦ v - ξ.im) 1 u := (hasDerivAt_id u).sub_const ξ.im
      have hcomp := (deriv_inv_rpow_quad (c := a ^ 2 + p.r ^ 2) (s := s) hc (u - ξ.im)).comp u hsub
      simpa using (hcomp.const_mul (p.r ^ s)).deriv
    simp_rw [h1]
    have hc : 0 < a ^ 2 + p.r ^ 2 := by positivity
    have hsub : HasDerivAt (fun u : ℝ ↦ u - ξ.im) 1 p.z.im := (hasDerivAt_id p.z.im).sub_const ξ.im
    have hcomp := (deriv2_inv_rpow_quad (c := a ^ 2 + p.r ^ 2) (s := s) hc b).comp p.z.im hsub
    have h2 := (hcomp.const_mul (p.r ^ s)).deriv
    have hD_eq : b ^ 2 + (a ^ 2 + p.r ^ 2) = D := by dsimp only [D]; ring
    simpa [hD_eq] using h2
  -- ∂/∂t and ∂²/∂t² on (0, ∞)
  let c₀ : ℝ := a ^ 2 + b ^ 2
  have hc₀_nn : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  have hdt_hasDeriv : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun v ↦ v ^ s * (v ^ 2 + c₀) ^ (-s))
        (s * u ^ (s - 1) * (u ^ 2 + c₀) ^ (-s) +
          u ^ s * ((-2 * s) * u * (u ^ 2 + c₀) ^ (-s - 1))) u := by
    intro u hu
    have hpos : 0 < u ^ 2 + c₀ := by positivity
    have h1 : HasDerivAt (fun v : ℝ ↦ v ^ s) (s * u ^ (s - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.ne')
    have h2 : HasDerivAt (fun v : ℝ ↦ (v ^ 2 + c₀) ^ (-s))
        ((-2 * s) * u * (u ^ 2 + c₀) ^ (-s - 1)) u := by
      have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 + c₀) (2 * u) u := hasDerivAt_sq_add_const c₀ u
      have hrp : HasDerivAt (fun w : ℝ ↦ w ^ (-s)) ((-s) * (u ^ 2 + c₀) ^ (-s - 1)) (u ^ 2 + c₀) :=
        Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
      have hcomp := hrp.comp u hsq
      have heq : (-s) * (u ^ 2 + c₀) ^ (-s - 1) * (2 * u) =
          (-2 * s) * u * (u ^ 2 + c₀) ^ (-s - 1) := by ring
      rw [heq] at hcomp
      exact hcomp
    exact h1.mul h2
  have hev_t : (fun u ↦ h3Coord (fun q ↦ h3PoissonKernel q ξ ^ s) p.z.re p.z.im u) =ᶠ[nhds p.r]
      (fun u ↦ u ^ s * (u ^ 2 + c₀) ^ (-s)) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [hcoord_eq p.z.re p.z.im u (Set.mem_Ioi.mp hu)]; congr 2; dsimp only [c₀, a, b]; ring
  have hd1t : deriv (fun u ↦ h3Coord (fun q ↦ h3PoissonKernel q ξ ^ s) p.z.re p.z.im u) p.r =
      s * p.r ^ (s - 1) * D ^ (-s) + p.r ^ s * ((-2 * s) * p.r * D ^ (-s - 1)) := by
    rw [hev_t.deriv_eq]
    have hD_eq : p.r ^ 2 + c₀ = D := by dsimp only [D, c₀]; ring
    simpa [hD_eq] using (hdt_hasDeriv p.r ht).deriv
  have hev_d1t :
      (fun u ↦ deriv (fun v ↦ h3Coord (fun q ↦ h3PoissonKernel q ξ ^ s) p.z.re p.z.im v) u)
        =ᶠ[nhds p.r]
      (fun u ↦ s * u ^ (s - 1) * (u ^ 2 + c₀) ^ (-s) +
        (-2 * s) * u ^ (s + 1) * (u ^ 2 + c₀) ^ (-s - 1)) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hu' : 0 < u := Set.mem_Ioi.mp hu
    have hev_u : (fun v ↦ h3Coord (fun q ↦ h3PoissonKernel q ξ ^ s) p.z.re p.z.im v) =ᶠ[nhds u]
        (fun v ↦ v ^ s * (v ^ 2 + c₀) ^ (-s)) := by
      filter_upwards [Ioi_mem_nhds hu'] with v hv
      rw [hcoord_eq p.z.re p.z.im v (Set.mem_Ioi.mp hv)]; congr 2; dsimp only [c₀, a, b]; ring
    rw [hev_u.deriv_eq, (hdt_hasDeriv u hu').deriv]
    have hpow : u ^ s * u = u ^ (s + 1) := by
      conv_lhs => arg 2; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu']
    linear_combination (-2 * s) * (u ^ 2 + c₀) ^ (-s - 1) * hpow
  have hd2t :
      deriv (fun u ↦ deriv (fun v ↦ h3Coord (fun q ↦ h3PoissonKernel q ξ ^ s) p.z.re p.z.im v) u)
        p.r =
      s * (s - 1) * p.r ^ (s - 2) * D ^ (-s) +
      (-2 * s * (2 * s + 1)) * p.r ^ s * D ^ (-s - 1) +
      4 * s * (s + 1) * p.r ^ (s + 2) * D ^ (-s - 2) := by
    rw [hev_d1t.deriv_eq]
    have hD_eq : p.r ^ 2 + c₀ = D := by dsimp only [D, c₀]; ring
    have hpos : 0 < p.r ^ 2 + c₀ := by positivity
    -- First term: s * u^(s-1) * (u^2 + c₀)^(-s)
    have hA1 : HasDerivAt (fun u : ℝ ↦ s * u ^ (s - 1)) (s * ((s - 1) * p.r ^ (s - 2))) p.r := by
      have h := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl ht_ne)).const_mul s
      have h2 : s - 1 - 1 = s - 2 := by ring
      rw [h2] at h
      exact h
    have hA2 : HasDerivAt (fun u : ℝ ↦ (u ^ 2 + c₀) ^ (-s))
        ((-2 * s) * p.r * (p.r ^ 2 + c₀) ^ (-s - 1)) p.r := by
      have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 + c₀) (2 * p.r) p.r := hasDerivAt_sq_add_const c₀ p.r
      have hrp : HasDerivAt (fun w : ℝ ↦ w ^ (-s)) ((-s) * (p.r ^ 2 + c₀) ^ (-s - 1))
          (p.r ^ 2 + c₀) := Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
      have hcomp := hrp.comp p.r hsq
      have heq : (-s) * (p.r ^ 2 + c₀) ^ (-s - 1) * (2 * p.r) =
          (-2 * s) * p.r * (p.r ^ 2 + c₀) ^ (-s - 1) := by ring
      rw [heq] at hcomp
      exact hcomp
    have hA := hA1.mul hA2
    -- Second term: (-2*s) * u^(s+1) * (u^2 + c₀)^(-s-1)
    have hB1 : HasDerivAt (fun u : ℝ ↦ (-2 * s) * u ^ (s + 1))
        ((-2 * s) * ((s + 1) * p.r ^ s)) p.r := by
      have h := (Real.hasDerivAt_rpow_const (p := s + 1) (Or.inl ht_ne)).const_mul (-2 * s)
      simpa [add_sub_cancel_right] using h
    have hB2 : HasDerivAt (fun u : ℝ ↦ (u ^ 2 + c₀) ^ (-s - 1))
        ((-2 * (s + 1)) * p.r * (p.r ^ 2 + c₀) ^ (-s - 2)) p.r := by
      have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 + c₀) (2 * p.r) p.r := hasDerivAt_sq_add_const c₀ p.r
      have hrp : HasDerivAt (fun w : ℝ ↦ w ^ (-s - 1)) ((-s - 1) * (p.r ^ 2 + c₀) ^ (-s - 1 - 1))
          (p.r ^ 2 + c₀) := Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
      have hexp : -s - 1 - 1 = -s - 2 := by ring
      rw [hexp] at hrp
      have hcomp := hrp.comp p.r hsq
      have heq : (-s - 1) * (p.r ^ 2 + c₀) ^ (-s - 2) * (2 * p.r) =
          (-2 * (s + 1)) * p.r * (p.r ^ 2 + c₀) ^ (-s - 2) := by ring
      rw [heq] at hcomp
      exact hcomp
    have hB := hB1.mul hB2
    have hAB : HasDerivAt
        (fun u ↦ s * u ^ (s - 1) * (u ^ 2 + c₀) ^ (-s) +
          (-2 * s) * u ^ (s + 1) * (u ^ 2 + c₀) ^ (-s - 1)) _ p.r := hA.add hB
    rw [hAB.deriv, hD_eq]
    have htp1 : p.r ^ (s - 1) * p.r = p.r ^ s := by
      conv_lhs => arg 2; rw [← Real.rpow_one p.r]
      rw [← Real.rpow_add ht]; congr 1; ring
    have htp2 : p.r ^ (s + 1) * p.r = p.r ^ (s + 2) := by
      conv_lhs => arg 2; rw [← Real.rpow_one p.r]
      rw [← Real.rpow_add ht]; congr 1; ring
    calc s * ((s - 1) * p.r ^ (s - 2)) * D ^ (-s) +
          s * p.r ^ (s - 1) * (-2 * s * p.r * D ^ (-s - 1)) +
          (-2 * s * ((s + 1) * p.r ^ s) * D ^ (-s - 1) +
            -2 * s * p.r ^ (s + 1) * (-2 * (s + 1) * p.r * D ^ (-s - 2)))
        = s * (s - 1) * p.r ^ (s - 2) * D ^ (-s) +
          (-2 * s ^ 2) * (p.r ^ (s - 1) * p.r) * D ^ (-s - 1) +
          (-2 * s * (s + 1)) * p.r ^ s * D ^ (-s - 1) +
          4 * s * (s + 1) * (p.r ^ (s + 1) * p.r) * D ^ (-s - 2) := by ring
      _ = s * (s - 1) * p.r ^ (s - 2) * D ^ (-s) +
          (-2 * s * (2 * s + 1)) * p.r ^ s * D ^ (-s - 1) +
          4 * s * (s + 1) * p.r ^ (s + 2) * D ^ (-s - 2) := by rw [htp1, htp2]; ring
  -- Assemble Δ(P^s) = -t^2 (d2x + d2y + d2t) + t * d1t and simplify using a^2 + b^2 + t^2 = D
  dsimp only [h3Laplacian]
  rw [hd2x, hd2y, hd1t, hd2t]
  have hr_t1 : p.r * p.r ^ (s - 1) = p.r ^ s := by
    conv_lhs => arg 1; rw [← Real.rpow_one p.r]
    rw [← Real.rpow_add ht]; congr 1; ring
  have hr_t2 : p.r ^ 2 * p.r ^ (s - 2) = p.r ^ s := by
    rw [← Real.rpow_natCast p.r 2, ← Real.rpow_add ht]; congr 1; ring
  have hr_tp2 : p.r ^ (s + 2) = p.r ^ 2 * p.r ^ s := by
    rw [← Real.rpow_natCast p.r 2, ← Real.rpow_add ht]; congr 1; ring
  have hr_D : D * D ^ (-s - 2) = D ^ (-s - 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one D]
    rw [← Real.rpow_add hD_pos]; congr 1; ring
  have hP_eq : h3PoissonKernel p ξ ^ s = p.r ^ s * D ^ (-s) := by
    have h1 := hcoord_eq p.z.re p.z.im p.r ht
    have hz : (p.z.re : ℂ) + (p.z.im : ℂ) * Complex.I = p.z := Complex.re_add_im p.z
    simp only [h3Coord, ht, ↓reduceDIte, hz] at h1
    exact h1
  rw [hP_eq, hr_tp2]
  have habD : a ^ 2 + b ^ 2 + p.r ^ 2 = D := rfl
  have hcomb :
      -(p.r ^ 2) *
          (p.r ^ s * (-2 * s * D ^ (-s - 1) + 4 * s * (s + 1) * a ^ 2 * D ^ (-s - 2)) +
            p.r ^ s * (-2 * s * D ^ (-s - 1) + 4 * s * (s + 1) * b ^ 2 * D ^ (-s - 2)) +
            (s * (s - 1) * p.r ^ (s - 2) * D ^ (-s) +
              -2 * s * (2 * s + 1) * p.r ^ s * D ^ (-s - 1) +
              4 * s * (s + 1) * (p.r ^ 2 * p.r ^ s) * D ^ (-s - 2))) +
        p.r * (s * p.r ^ (s - 1) * D ^ (-s) + p.r ^ s * (-2 * s * p.r * D ^ (-s - 1))) =
      (-s * (s - 1)) * (p.r ^ 2 * p.r ^ (s - 2)) * D ^ (-s) +
      s * (p.r * p.r ^ (s - 1)) * D ^ (-s) +
      4 * s * (s + 1) * p.r ^ 2 * p.r ^ s * D ^ (-s - 1) -
      4 * s * (s + 1) * p.r ^ 2 * p.r ^ s * ((a ^ 2 + b ^ 2 + p.r ^ 2) * D ^ (-s - 2)) := by
    ring
  rw [hcomb, hr_t1, hr_t2, habD, hr_D]
  ring

/-! ### 4. Normalized Poisson Kernel $P_{\mathrm{norm}}(p, \xi)$ -/

/-- The basepoint-normalized hyperbolic Poisson kernel
$$P_{\mathrm{norm}}(p, \xi) = \frac{P_{\mathbb{H}^3}(p, \xi)}{P_{\mathbb{H}^3}(j, \xi)}
  = \frac{p.r \, (\|\xi\|^2 + 1)}{\|p.z - \xi\|^2 + p.r^2},$$
which equals $1$ at $p = j$ (`h3Basepoint`) and tends to $p.r$ as $|\xi| \to \infty$. -/
@[expose] noncomputable def h3NormPoissonKernel (p : H3Point) (ξ : ℂ) : ℝ :=
  h3PoissonKernel p ξ / h3PoissonKernel h3Basepoint ξ

theorem h3NormPoissonKernel_pos (p : H3Point) (ξ : ℂ) : 0 < h3NormPoissonKernel p ξ :=
  div_pos (h3PoissonKernel_pos p ξ) (h3PoissonKernel_pos h3Basepoint ξ)

theorem h3NormPoissonKernel_basepoint (ξ : ℂ) : h3NormPoissonKernel h3Basepoint ξ = 1 :=
  div_self (h3PoissonKernel_pos h3Basepoint ξ).ne'

/-- **Eigenvalue Equation for the Normalized Poisson Kernel**:
for every $\xi \in \mathbb{C}$, $s \in \mathbb{R}$, and $p \in \mathbb{H}^3$,
$$\Delta_{\mathbb{H}^3}\bigl(P_{\mathrm{norm}}(\cdot, \xi)^s\bigr)(p)
  = s (2 - s)\, P_{\mathrm{norm}}(p, \xi)^s.$$ -/
theorem h3Laplacian_normPoissonKernel_rpow (ξ : ℂ) (s : ℝ) (p : H3Point) :
    h3Laplacian (fun q ↦ h3NormPoissonKernel q ξ ^ s) p =
      s * (2 - s) * h3NormPoissonKernel p ξ ^ s := by
  let c : ℝ := h3PoissonKernel h3Basepoint ξ ^ (-s)
  have hfn : (fun q ↦ h3NormPoissonKernel q ξ ^ s) =
      fun q ↦ c * h3PoissonKernel q ξ ^ s := by
    ext q
    dsimp only [h3NormPoissonKernel, c]
    rw [Real.div_rpow (h3PoissonKernel_pos q ξ).le (h3PoissonKernel_pos h3Basepoint ξ).le,
      div_eq_mul_inv, ← Real.rpow_neg (h3PoissonKernel_pos h3Basepoint ξ).le, mul_comm]
  have hscale : ∀ (f : H3Point → ℝ), h3Laplacian (fun q ↦ c * f q) p = c * h3Laplacian f p := by
    intro f
    have hcoord_c : ∀ x y t : ℝ, h3Coord (fun q ↦ c * f q) x y t = c * h3Coord f x y t := by
      intro x y t; dsimp only [h3Coord]; split_ifs <;> ring
    dsimp only [h3Laplacian]
    simp_rw [hcoord_c, deriv_const_mul_field]
    ring
  have hp := congr_fun hfn p
  rw [hfn, hscale, h3Laplacian_poissonKernel_rpow, hp]
  ring

end Papers.arxiv_1205_4416
