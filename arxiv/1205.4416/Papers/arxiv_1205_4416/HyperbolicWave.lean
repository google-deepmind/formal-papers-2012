/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.HyperbolicRadial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lax–Phillips Shifted Hyperbolic Wave Equation & Energy Positivity on $\mathbb{H}^3$

Establishes the exact radial and spectral theory of the Lax–Phillips shifted wave equation
$$u_{\tau\tau} + (\Delta_{\mathbb{H}^3} - 1) u = 0$$
on $\mathbb{H}^3$:
- `h3Wave_radial_eq`: exact 1D $\sinh$-conjugation reduction for radial functions
  $u(p, \tau) = W(d(p, q), \tau) / \sinh d(p, q)$ ($p \ne q$),
  $$u_{\tau\tau} + (\Delta_{\mathbb{H}^3} - 1) u
    = \frac{W_{\tau\tau}(r, \tau) - W_{rr}(r, \tau)}{\sinh r},$$
- `h3Wave_dAlembert`: exact Huygens-principle d'Alembert radial wave solution
  $u(p, \tau) = (g(d(p, q) + \tau) + g(d(p, q) - \tau)) / \sinh d(p, q)$,
- `h3Wave_eigenfunction_discrete`: exact hyperbolic-cosine wave solution
  $u(p, \tau) = \cosh((s - 1)\tau)\, \varphi(p)$ for any eigenfunction with
  $\Delta_{\mathbb{H}^3}\varphi = s(2 - s)\,\varphi$,
- `h3Wave_eigenfunction_continuous`: exact oscillatory wave solution
  $u(p, \tau) = \cos(\nu \tau)\, \varphi(p)$ for any continuous-spectrum eigenfunction with
  $\Delta_{\mathbb{H}^3}\varphi = (1 + \nu^2)\,\varphi$,
- `h3LaxPhillipsEnergy_nonneg`: unconditional non-negativity of the Lax–Phillips wave energy
  $E_{\mathrm{LP}}(u, v) = \frac{1}{2} \int_B
    (v^2 + |\nabla_{\mathbb{H}^3} u|_{\mathbb{H}^3}^2 - u^2)\, \mathrm{dvol}_{\mathbb{H}^3}
  \ge 0$ on $\mathbb{H}^3$ via `h3McKean_spectral_gap`.
-/

public section

namespace Papers.arxiv_1205_4416

/-! ### 1. Radial Reduction and d'Alembert Huygens Solution on $\mathbb{H}^3$ -/

/-- **Radial Reduction of the Lax–Phillips Wave Operator on $\mathbb{H}^3$**:
for $u(p, \tau) = W(d(p, q), \tau) / \sinh d(p, q)$ ($p \ne q$),
$$u_{\tau\tau}(p, \tau) + (\Delta_{\mathbb{H}^3} - 1) u(\cdot, \tau)(p)
  = \frac{W_{\tau\tau}(r, \tau) - W_{rr}(r, \tau)}{\sinh r}.$$ -/
theorem h3Wave_radial_eq {p q : H3Point} (hr : 0 < h3Dist p q) (W : ℝ → ℝ → ℝ) (τ : ℝ)
    (hWr1 : ∀ᶠ s in nhds (h3Dist p q), DifferentiableAt ℝ (fun r ↦ W r τ) s)
    (hWr2 : DifferentiableAt ℝ (deriv (fun r ↦ W r τ)) (h3Dist p q))
    (hWτ1 : ∀ᶠ t in nhds τ, DifferentiableAt ℝ (fun s ↦ W (h3Dist p q) s) t)
    (hWτ2 : DifferentiableAt ℝ (deriv (fun s ↦ W (h3Dist p q) s)) τ) :
    deriv (fun s ↦ deriv (fun t ↦ W (h3Dist p q) t / Real.sinh (h3Dist p q)) s) τ +
      (h3Laplacian (fun x ↦ W (h3Dist x q) τ / Real.sinh (h3Dist x q)) p -
        W (h3Dist p q) τ / Real.sinh (h3Dist p q)) =
    (deriv (fun s ↦ deriv (fun t ↦ W (h3Dist p q) t) s) τ -
      deriv (fun s ↦ deriv (fun r ↦ W r τ) s) (h3Dist p q)) / Real.sinh (h3Dist p q) := by
  set r := h3Dist p q
  have hlap := h3Laplacian_div_sinh hr (G := fun r ↦ W r τ) hWr1 hWr2
  have hτ_d1 : (fun s ↦ deriv (fun t ↦ W r t / Real.sinh r) s) =ᶠ[nhds τ]
      fun s ↦ deriv (fun t ↦ W r t) s / Real.sinh r := by
    filter_upwards [hWτ1] with s hs
    exact (hs.hasDerivAt.div_const (Real.sinh r)).deriv
  have hτ_d2 : deriv (fun s ↦ deriv (fun t ↦ W r t / Real.sinh r) s) τ =
      deriv (fun s ↦ deriv (fun t ↦ W r t) s) τ / Real.sinh r := by
    rw [hτ_d1.deriv_eq]
    exact (hWτ2.hasDerivAt.div_const (Real.sinh r)).deriv
  rw [hτ_d2, hlap]
  have hsinh_ne : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
  change deriv (fun s ↦ deriv (fun t ↦ W r t) s) τ / Real.sinh r +
      ((-deriv (deriv (fun r ↦ W r τ)) r + W r τ) / Real.sinh r - W r τ / Real.sinh r) =
    (deriv (fun s ↦ deriv (fun t ↦ W r t) s) τ - deriv (deriv (fun r ↦ W r τ)) r) / Real.sinh r
  field_simp [hsinh_ne]
  ring

/-- **Exact d'Alembert / Huygens Radial Wave Solution on $\mathbb{H}^3$**:
for any $C^2$ profile $g : \mathbb{R} \to \mathbb{R}$ and any $p \ne q$,
$u(p, \tau) = (g(d(p, q) + \tau) + g(d(p, q) - \tau)) / \sinh d(p, q)$ satisfies the
Lax–Phillips wave equation $u_{\tau\tau} + (\Delta_{\mathbb{H}^3} - 1) u = 0$. -/
theorem h3Wave_dAlembert {p q : H3Point} (hr : 0 < h3Dist p q) {g : ℝ → ℝ}
    (hg1 : ∀ s : ℝ, DifferentiableAt ℝ g s)
    (hg2 : ∀ s : ℝ, DifferentiableAt ℝ (deriv g) s) (τ : ℝ) :
    let W : ℝ → ℝ → ℝ := fun r t ↦ g (r + t) + g (r - t)
    deriv (fun s ↦ deriv (fun t ↦ W (h3Dist p q) t / Real.sinh (h3Dist p q)) s) τ +
      (h3Laplacian (fun x ↦ W (h3Dist x q) τ / Real.sinh (h3Dist x q)) p -
        W (h3Dist p q) τ / Real.sinh (h3Dist p q)) = 0 := by
  intro W
  set r := h3Dist p q
  have hWr1 : ∀ s : ℝ, HasDerivAt (fun x ↦ W x τ) (deriv g (s + τ) + deriv g (s - τ)) s :=
    fun s ↦ by
      have h1 : HasDerivAt (fun x ↦ g (x + τ)) (deriv g (s + τ)) s := by
        have h := (hg1 (s + τ)).hasDerivAt.comp s ((hasDerivAt_id s).add_const τ)
        convert h using 1; · ext x; rfl
        · ring
      have h2 : HasDerivAt (fun x ↦ g (x - τ)) (deriv g (s - τ)) s := by
        have h := (hg1 (s - τ)).hasDerivAt.comp s ((hasDerivAt_id s).sub_const τ)
        convert h using 1; · ext x; rfl
        · ring
      exact h1.add h2
  have hWr1_eq : deriv (fun x ↦ W x τ) = fun s ↦ deriv g (s + τ) + deriv g (s - τ) :=
    funext fun s ↦ (hWr1 s).deriv
  have hWr2 : HasDerivAt (deriv (fun x ↦ W x τ))
      (deriv (deriv g) (r + τ) + deriv (deriv g) (r - τ)) r := by
    rw [hWr1_eq]
    have h1 : HasDerivAt (fun s ↦ deriv g (s + τ)) (deriv (deriv g) (r + τ)) r := by
      have h := (hg2 (r + τ)).hasDerivAt.comp r ((hasDerivAt_id r).add_const τ)
      convert h using 1; · ext s; rfl
      · ring
    have h2 : HasDerivAt (fun s ↦ deriv g (s - τ)) (deriv (deriv g) (r - τ)) r := by
      have h := (hg2 (r - τ)).hasDerivAt.comp r ((hasDerivAt_id r).sub_const τ)
      convert h using 1; · ext s; rfl
      · ring
    exact h1.add h2
  have hWτ1 : ∀ t : ℝ, HasDerivAt (fun s ↦ W r s) (deriv g (r + t) - deriv g (r - t)) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ g (r + s)) (deriv g (r + t)) t := by
        have h := (hg1 (r + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add r)
        convert h using 1; · ext s; rfl
        · ring
      have h2 : HasDerivAt (fun s ↦ g (r - s)) (-deriv g (r - t)) t := by
        have hs : HasDerivAt (fun s ↦ r - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub r
        have h := (hg1 (r - t)).hasDerivAt.comp t hs
        convert h using 1; · ext s; rfl
        · ring
      have hadd := h1.add h2
      convert hadd using 1
  have hWτ1_eq : deriv (fun s ↦ W r s) = fun t ↦ deriv g (r + t) - deriv g (r - t) :=
    funext fun t ↦ (hWτ1 t).deriv
  have hWτ2 : HasDerivAt (deriv (fun s ↦ W r s))
      (deriv (deriv g) (r + τ) + deriv (deriv g) (r - τ)) τ := by
    rw [hWτ1_eq]
    have h1 : HasDerivAt (fun t ↦ deriv g (r + t)) (deriv (deriv g) (r + τ)) τ := by
      have h := (hg2 (r + τ)).hasDerivAt.comp τ ((hasDerivAt_id τ).const_add r)
      convert h using 1; · ext t; rfl
      · ring
    have h2 : HasDerivAt (fun t ↦ deriv g (r - t)) (-deriv (deriv g) (r - τ)) τ := by
      have hs : HasDerivAt (fun t ↦ r - t) (-1) τ := by
        simpa using (hasDerivAt_id τ).const_sub r
      have h := (hg2 (r - τ)).hasDerivAt.comp τ hs
      convert h using 1; · ext t; rfl
      · ring
    have hsub := h1.sub h2
    convert hsub using 1
    ring
  rw [h3Wave_radial_eq hr W τ
    (Filter.Eventually.of_forall fun s ↦ (hWr1 s).differentiableAt) hWr2.differentiableAt
    (Filter.Eventually.of_forall fun t ↦ (hWτ1 t).differentiableAt) hWτ2.differentiableAt]
  change (deriv (deriv (fun s ↦ W r s)) τ - deriv (deriv (fun x ↦ W x τ)) r) / Real.sinh r = 0
  rw [hWτ2.deriv, hWr2.deriv, sub_self, zero_div]

/-! ### 2. Eigenfunction Wave Solutions & Lax–Phillips Energy Positivity -/

private lemma h3Laplacian_const_mul (c : ℝ) {φ : H3Point → ℝ} (hφ : IsH3C2 φ) (p : H3Point) :
    h3Laplacian (fun x ↦ c * φ x) p = c * h3Laplacian φ p := by
  have hcoord : ∀ x y t : ℝ, 0 < t → h3Coord (fun _ : H3Point ↦ c) x y t = c := fun _ _ _ ht ↦ by
    simp [h3Coord, ht]
  have hdx : ∀ x y t : ℝ, 0 < t →
      deriv (fun a ↦ h3Coord (fun _ : H3Point ↦ c) a y t) x = 0 := by
    intro x y t ht
    have heq : (fun a ↦ h3Coord (fun _ : H3Point ↦ c) a y t) = fun _ ↦ c := by
      ext a; exact hcoord a y t ht
    rw [heq, deriv_const]
  have hdy : ∀ x y t : ℝ, 0 < t →
      deriv (fun a ↦ h3Coord (fun _ : H3Point ↦ c) x a t) y = 0 := by
    intro x y t ht
    have heq : (fun a ↦ h3Coord (fun _ : H3Point ↦ c) x a t) = fun _ ↦ c := by
      ext a; exact hcoord x a t ht
    rw [heq, deriv_const]
  have hdt : ∀ x y t : ℝ, 0 < t →
      deriv (fun a ↦ h3Coord (fun _ : H3Point ↦ c) x y a) t = 0 := by
    intro x y t ht
    have heq : (fun a ↦ h3Coord (fun _ : H3Point ↦ c) x y a) =ᶠ[nhds t] fun _ ↦ c := by
      filter_upwards [Ioi_mem_nhds ht] with a ha; exact hcoord x y a ha
    rw [heq.deriv_eq, deriv_const]
  have hconst : IsH3C2 (fun _ : H3Point ↦ c) :=
    { diffX := fun x y t ht ↦ by
        have heq : (fun a ↦ h3Coord (fun _ : H3Point ↦ c) a y t) = fun _ ↦ c := by
          ext a; exact hcoord a y t ht
        rw [heq]; exact differentiableAt_const c
      diffY := fun x y t ht ↦ by
        have heq : (fun a ↦ h3Coord (fun _ : H3Point ↦ c) x a t) = fun _ ↦ c := by
          ext a; exact hcoord x a t ht
        rw [heq]; exact differentiableAt_const c
      diffT := fun x y t ht ↦ by
        have heq : (fun a ↦ h3Coord (fun _ : H3Point ↦ c) x y a) =ᶠ[nhds t] fun _ ↦ c := by
          filter_upwards [Ioi_mem_nhds ht] with a ha; exact hcoord x y a ha
        exact heq.differentiableAt_iff.mpr (differentiableAt_const c)
      diff2X := fun x y t ht ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun _ : H3Point ↦ c) b y t) a) =
            fun _ ↦ 0 := by ext a; exact hdx a y t ht
        rw [heq]; exact differentiableAt_const 0
      diff2Y := fun x y t ht ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun _ : H3Point ↦ c) x b t) a) =
            fun _ ↦ 0 := by ext a; exact hdy x a t ht
        rw [heq]; exact differentiableAt_const 0
      diff2T := fun x y t ht ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun _ : H3Point ↦ c) x y b) a) =ᶠ[nhds t]
            fun _ ↦ 0 := by filter_upwards [Ioi_mem_nhds ht] with a ha; exact hdt x y a ha
        exact heq.differentiableAt_iff.mpr (differentiableAt_const 0)
      contVal := (continuousOn_const (c := c)).congr fun q hq ↦ hcoord q.1 q.2.1 q.2.2 hq
      contDX := (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ hdx q.1 q.2.1 q.2.2 hq
      contDY := (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ hdy q.1 q.2.1 q.2.2 hq
      contDT := (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ hdt q.1 q.2.1 q.2.2 hq
      contD2X := (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun _ : H3Point ↦ c) b q.2.1 q.2.2) a) =
            fun _ ↦ 0 := by ext a; exact hdx a q.2.1 q.2.2 hq
        simp [heq]
      contD2Y := (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun _ : H3Point ↦ c) q.1 b q.2.2) a) =
            fun _ ↦ 0 := by ext a; exact hdy q.1 a q.2.2 hq
        simp [heq]
      contD2T := (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun _ : H3Point ↦ c) q.1 q.2.1 b) a) =ᶠ[
            nhds q.2.2] fun _ ↦ 0 := by
          filter_upwards [Ioi_mem_nhds hq] with a ha; exact hdt q.1 q.2.1 a ha
        rw [heq.deriv_eq]; simp }
  rw [h3Laplacian_mul hconst hφ p]
  have hgrad0 : h3GradInner (fun _ : H3Point ↦ c) φ p = 0 := by
    have hx0 : h3GradX (fun _ : H3Point ↦ c) p = 0 := hdx p.z.re p.z.im p.r p.hr
    have hy0 : h3GradY (fun _ : H3Point ↦ c) p = 0 := hdy p.z.re p.z.im p.r p.hr
    have ht0 : h3GradT (fun _ : H3Point ↦ c) p = 0 := hdt p.z.re p.z.im p.r p.hr
    simp [h3GradInner, hx0, hy0, ht0]
  have hlap0 : h3Laplacian (fun _ : H3Point ↦ c) p = 0 := by
    dsimp only [h3Laplacian]
    have hx : deriv (fun u ↦ deriv (fun v ↦ h3Coord (fun _ : H3Point ↦ c) v p.z.im p.r) u)
        p.z.re = 0 := by
      have heq : (fun u ↦ deriv (fun v ↦ h3Coord (fun _ : H3Point ↦ c) v p.z.im p.r) u) =
          fun _ ↦ 0 := by ext u; exact hdx u p.z.im p.r p.hr
      rw [heq, deriv_const]
    have hy : deriv (fun u ↦ deriv (fun v ↦ h3Coord (fun _ : H3Point ↦ c) p.z.re v p.r) u)
        p.z.im = 0 := by
      have heq : (fun u ↦ deriv (fun v ↦ h3Coord (fun _ : H3Point ↦ c) p.z.re v p.r) u) =
          fun _ ↦ 0 := by ext u; exact hdy p.z.re u p.r p.hr
      rw [heq, deriv_const]
    have ht1 : deriv (fun u ↦ h3Coord (fun _ : H3Point ↦ c) p.z.re p.z.im u) p.r = 0 :=
      hdt p.z.re p.z.im p.r p.hr
    have ht2 : deriv (fun u ↦ deriv (fun v ↦ h3Coord (fun _ : H3Point ↦ c) p.z.re p.z.im v) u)
        p.r = 0 := by
      have heq : (fun u ↦ deriv (fun v ↦ h3Coord (fun _ : H3Point ↦ c) p.z.re p.z.im v) u) =ᶠ[
          nhds p.r] fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds p.hr] with u hu; exact hdt p.z.re p.z.im u hu
      rw [heq.deriv_eq, deriv_const]
    rw [hx, hy, ht1, ht2]; ring
  rw [hgrad0, hlap0]; ring

/-- **Exact Discrete-Spectrum Wave Solutions on $\mathbb{H}^3$**:
if $\Delta_{\mathbb{H}^3}\varphi = s(2 - s)\,\varphi$, then
$u(p, \tau) = \cosh((s - 1)\tau)\,\varphi(p)$ satisfies the Lax–Phillips wave equation
$u_{\tau\tau} + (\Delta_{\mathbb{H}^3} - 1) u = 0$. -/
theorem h3Wave_eigenfunction_discrete {φ : H3Point → ℝ} {s : ℝ}
    (heig : ∀ p : H3Point, h3Laplacian φ p = s * (2 - s) * φ p)
    (hdiff : IsH3C2 φ) (p : H3Point) (τ : ℝ) :
    deriv (fun a ↦ deriv (fun b ↦ Real.cosh ((s - 1) * b) * φ p) a) τ +
      (h3Laplacian (fun x ↦ Real.cosh ((s - 1) * τ) * φ x) p -
        Real.cosh ((s - 1) * τ) * φ p) = 0 := by
  have hd1 : (fun a ↦ deriv (fun b ↦ Real.cosh ((s - 1) * b) * φ p) a) =
      fun a ↦ (s - 1) * Real.sinh ((s - 1) * a) * φ p := by
    ext a
    have h1 : HasDerivAt (fun b ↦ (s - 1) * b) (s - 1) a := by
      simpa using (hasDerivAt_id a).const_mul (s - 1)
    have h2 := ((Real.hasDerivAt_cosh ((s - 1) * a)).comp a h1).mul_const (φ p)
    have h3 : HasDerivAt (fun b ↦ Real.cosh ((s - 1) * b) * φ p)
        ((s - 1) * Real.sinh ((s - 1) * a) * φ p) a := by
      convert h2 using 1
      · ext b; rfl
      · ring
    exact h3.deriv
  have hd2 : deriv (fun a ↦ deriv (fun b ↦ Real.cosh ((s - 1) * b) * φ p) a) τ =
      (s - 1) ^ 2 * Real.cosh ((s - 1) * τ) * φ p := by
    rw [hd1]
    have h1 : HasDerivAt (fun a ↦ (s - 1) * a) (s - 1) τ := by
      simpa using (hasDerivAt_id τ).const_mul (s - 1)
    have h2 := (((Real.hasDerivAt_sinh ((s - 1) * τ)).comp τ h1).const_mul (s - 1)).mul_const (φ p)
    have h3 : HasDerivAt (fun a ↦ (s - 1) * Real.sinh ((s - 1) * a) * φ p)
        ((s - 1) ^ 2 * Real.cosh ((s - 1) * τ) * φ p) τ := by
      convert h2 using 1
      · ext a; rfl
      · ring
    exact h3.deriv
  rw [hd2, h3Laplacian_const_mul _ hdiff p, heig p]
  ring

/-- **Exact Continuous-Spectrum Wave Solutions on $\mathbb{H}^3$**:
if $\Delta_{\mathbb{H}^3}\varphi = (1 + \nu^2)\,\varphi$, then
$u(p, \tau) = \cos(\nu \tau)\,\varphi(p)$ satisfies the Lax–Phillips wave equation
$u_{\tau\tau} + (\Delta_{\mathbb{H}^3} - 1) u = 0$. -/
theorem h3Wave_eigenfunction_continuous {φ : H3Point → ℝ} {ν : ℝ}
    (heig : ∀ p : H3Point, h3Laplacian φ p = (1 + ν ^ 2) * φ p)
    (hdiff : IsH3C2 φ) (p : H3Point) (τ : ℝ) :
    deriv (fun a ↦ deriv (fun b ↦ Real.cos (ν * b) * φ p) a) τ +
      (h3Laplacian (fun x ↦ Real.cos (ν * τ) * φ x) p -
        Real.cos (ν * τ) * φ p) = 0 := by
  have hd1 : (fun a ↦ deriv (fun b ↦ Real.cos (ν * b) * φ p) a) =
      fun a ↦ -ν * Real.sin (ν * a) * φ p := by
    ext a
    have h1 : HasDerivAt (fun b ↦ ν * b) ν a := by
      simpa using (hasDerivAt_id a).const_mul ν
    have h2 := ((Real.hasDerivAt_cos (ν * a)).comp a h1).mul_const (φ p)
    have h3 : HasDerivAt (fun b ↦ Real.cos (ν * b) * φ p)
        (-ν * Real.sin (ν * a) * φ p) a := by
      convert h2 using 1
      · ext b; rfl
      · ring
    exact h3.deriv
  have hd2 : deriv (fun a ↦ deriv (fun b ↦ Real.cos (ν * b) * φ p) a) τ =
      -ν ^ 2 * Real.cos (ν * τ) * φ p := by
    rw [hd1]
    have h1 : HasDerivAt (fun a ↦ ν * a) ν τ := by
      simpa using (hasDerivAt_id τ).const_mul ν
    have h2 := (((Real.hasDerivAt_sin (ν * τ)).comp τ h1).const_mul (-ν)).mul_const (φ p)
    have h3 : HasDerivAt (fun a ↦ -ν * Real.sin (ν * a) * φ p)
        (-ν ^ 2 * Real.cos (ν * τ) * φ p) τ := by
      convert h2 using 1
      · ext a; rfl
      · ring
    exact h3.deriv
  rw [hd2, h3Laplacian_const_mul _ hdiff p, heig p]
  ring

/-- **Non-Negativity of the Lax–Phillips Wave Energy on $\mathbb{H}^3$**:
for every $u, v \in C^2(\mathbb{H}^3)$ with $u$ vanishing on the boundary of `B : H3Box`,
the Lax–Phillips wave energy
$$E_{\mathrm{LP}}(u, v) := \frac{1}{2} \int_B
  \bigl(v^2 + |\nabla_{\mathbb{H}^3} u|_{\mathbb{H}^3}^2 - u^2\bigr)
  \, \mathrm{dvol}_{\mathbb{H}^3}$$
is non-negative. -/
theorem h3LaxPhillipsEnergy_nonneg (B : H3Box) {u v : H3Point → ℝ}
    (hu : IsH3C2 u) (hvan : VanishesOnH3BoxBoundary B u) :
    0 ≤ (1 / 2 : ℝ) * (h3BoxIntegral B (fun p ↦ v p ^ 2) +
      h3BoxIntegral B (fun p ↦ h3GradNormSq u p) -
      h3BoxIntegral B (fun p ↦ u p ^ 2)) := by
  have hv2 : 0 ≤ h3BoxIntegral B (fun p ↦ v p ^ 2) :=
    h3BoxIntegral_nonneg B fun p ↦ sq_nonneg (v p)
  have hmc := h3McKean_spectral_gap B hu hvan
  have hgr : h3BoxIntegral B (fun p ↦ h3GradNormSq u p) =
      h3BoxIntegral B (fun p ↦ h3Laplacian u p * u p) :=
    (h3Green_first B hu hu hvan).symm
  rw [hgr]
  linarith

end Papers.arxiv_1205_4416
