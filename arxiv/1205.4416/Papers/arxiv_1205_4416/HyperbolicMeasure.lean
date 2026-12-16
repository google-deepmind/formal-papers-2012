/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.PattersonSullivanConstruction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Volume Integral, Green's Identity, and Ground-State Spectral Bound on $\mathbb{H}^3$

Establishes the Riemannian integral and spectral-positivity foundations for the hyperbolic
Laplace–Beltrami operator $\Delta_{\mathbb{H}^3}$ on upper-half-space
$\mathbb{H}^3 = \{(x + iy, t) : t > 0\}$ with volume form $\mathrm{dvol}_{\mathbb{H}^3}
= \frac{dx\,dy\,dt}{t^3}$:
- `h3GradX`, `h3GradY`, `h3GradT`, `h3GradInner`, `h3GradNormSq`: the Riemannian gradient
  inner product $\langle \nabla_{\mathbb{H}^3} u, \nabla_{\mathbb{H}^3} v \rangle_{\mathbb{H}^3}
  = t^2 (\partial_x u \, \partial_x v + \partial_y u \, \partial_y v
    + \partial_t u \, \partial_t v)$,
- `IsH3C2`: coordinatewise $C^2$ regularity on $\mathbb{H}^3$ (with continuous values, first
  partials, and second partials along each coordinate line),
- `h3Laplacian_mul`: exact Riemannian product rule
  $\Delta_{\mathbb{H}^3}(u v) = (\Delta_{\mathbb{H}^3} u) v + u (\Delta_{\mathbb{H}^3} v)
    - 2 \langle \nabla_{\mathbb{H}^3} u, \nabla_{\mathbb{H}^3} v \rangle_{\mathbb{H}^3}$,
- `h3BoxIntegral`: hyperbolic volume integral over a coordinate box
  $[x_0, x_1] \times [y_0, y_1] \times [t_0, t_1] \subset \mathbb{H}^3$ ($0 < t_0 \le t_1$),
- `h3Green_first`, `h3Laplacian_symmetric`, `h3Laplacian_nonneg`: unconditional Green's first
  identity, formal self-adjointness, and non-negativity of $\Delta_{\mathbb{H}^3}$ on compactly
  supported $C^2$ functions on $\mathbb{H}^3$,
- `h3GroundState_identity` and `h3GroundState_rayleigh_ge`: unconditional
  Agmon–Allegretto–Piepenbrink / Sullivan–Elstrodt–Patterson ground-state identity: for any
  strictly positive $C^2$ eigenfunction $\varphi > 0$ with
  $\Delta_{\mathbb{H}^3}\varphi = \lambda \varphi$ and any box-supported
  $u \in C_c^2(\mathbb{H}^3)$,
  $$\int_{\mathbb{H}^3} (\Delta_{\mathbb{H}^3} u)\, u \, \mathrm{dvol}_{\mathbb{H}^3}
    - \lambda \int_{\mathbb{H}^3} u^2 \, \mathrm{dvol}_{\mathbb{H}^3}
    = \int_{\mathbb{H}^3} \varphi^2 \, |\nabla_{\mathbb{H}^3}(u / \varphi)|_{\mathbb{H}^3}^2
      \, \mathrm{dvol}_{\mathbb{H}^3} \ge 0,$$
- `h3McKean_spectral_gap`: unconditional McKean bottom-of-spectrum bound on $\mathbb{H}^3$,
  $\int_{\mathbb{H}^3} (\Delta_{\mathbb{H}^3} u)\, u \, \mathrm{dvol}_{\mathbb{H}^3}
    \ge \int_{\mathbb{H}^3} u^2 \, \mathrm{dvol}_{\mathbb{H}^3}$ (from $\varphi(z, t) = t$
  with $\lambda = 1$).
-/

public section

namespace Papers.arxiv_1205_4416

open Complex MeasureTheory

/-! ### 1. Hyperbolic Gradient, Inner Product, and Coordinatewise $C^2$ Regularity -/

/-- Partial derivative $\partial_x f(x, y, t)$ on $\mathbb{H}^3$. -/
@[expose] noncomputable def h3GradX (f : H3Point → ℝ) (p : H3Point) : ℝ :=
  deriv (fun u ↦ h3Coord f u p.z.im p.r) p.z.re

/-- Partial derivative $\partial_y f(x, y, t)$ on $\mathbb{H}^3$. -/
@[expose] noncomputable def h3GradY (f : H3Point → ℝ) (p : H3Point) : ℝ :=
  deriv (fun u ↦ h3Coord f p.z.re u p.r) p.z.im

/-- Partial derivative $\partial_t f(x, y, t)$ on $\mathbb{H}^3$. -/
@[expose] noncomputable def h3GradT (f : H3Point → ℝ) (p : H3Point) : ℝ :=
  deriv (fun u ↦ h3Coord f p.z.re p.z.im u) p.r

/-- Hyperbolic Riemannian gradient inner product on $\mathbb{H}^3$:
$\langle \nabla_{\mathbb{H}^3} u, \nabla_{\mathbb{H}^3} v \rangle_{\mathbb{H}^3}(z, t)
= t^2 (\partial_x u \, \partial_x v + \partial_y u \, \partial_y v
  + \partial_t u \, \partial_t v)$. -/
@[expose] noncomputable def h3GradInner (u v : H3Point → ℝ) (p : H3Point) : ℝ :=
  p.r ^ 2 * (h3GradX u p * h3GradX v p + h3GradY u p * h3GradY v p + h3GradT u p * h3GradT v p)

/-- Squared hyperbolic Riemannian gradient norm
$|\nabla_{\mathbb{H}^3} u|_{\mathbb{H}^3}^2
  = \langle \nabla_{\mathbb{H}^3} u, \nabla_{\mathbb{H}^3} u \rangle_{\mathbb{H}^3}$. -/
@[expose] noncomputable def h3GradNormSq (u : H3Point → ℝ) (p : H3Point) : ℝ :=
  h3GradInner u u p

theorem h3GradInner_symm (u v : H3Point → ℝ) (p : H3Point) :
    h3GradInner u v p = h3GradInner v u p := by
  dsimp only [h3GradInner]; ring

theorem h3GradNormSq_nonneg (u : H3Point → ℝ) (p : H3Point) :
    0 ≤ h3GradNormSq u p := by
  dsimp only [h3GradNormSq, h3GradInner]
  exact mul_nonneg (sq_nonneg _)
    (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _))

/-- Coordinatewise $C^2$ regularity of a function `f : H3Point → ℝ` on $\mathbb{H}^3$:
along every coordinate line through every `(x, y, t)` with `0 < t`, `f` is twice differentiable
and its value, first partials, and second partials are jointly continuous on `ℝ × ℝ × (0, ∞)`. -/
structure IsH3C2 (f : H3Point → ℝ) : Prop where
  diffX : ∀ x y t : ℝ, 0 < t → DifferentiableAt ℝ (fun u ↦ h3Coord f u y t) x
  diffY : ∀ x y t : ℝ, 0 < t → DifferentiableAt ℝ (fun u ↦ h3Coord f x u t) y
  diffT : ∀ x y t : ℝ, 0 < t → DifferentiableAt ℝ (fun u ↦ h3Coord f x y u) t
  diff2X : ∀ x y t : ℝ, 0 < t →
    DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ h3Coord f v y t) u) x
  diff2Y : ∀ x y t : ℝ, 0 < t →
    DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ h3Coord f x v t) u) y
  diff2T : ∀ x y t : ℝ, 0 < t →
    DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ h3Coord f x y v) u) t
  contVal : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ h3Coord f q.1 q.2.1 q.2.2)
    {q : ℝ × ℝ × ℝ | 0 < q.2.2}
  contDX : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ deriv (fun v ↦ h3Coord f v q.2.1 q.2.2) q.1)
    {q : ℝ × ℝ × ℝ | 0 < q.2.2}
  contDY : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ deriv (fun v ↦ h3Coord f q.1 v q.2.2) q.2.1)
    {q : ℝ × ℝ × ℝ | 0 < q.2.2}
  contDT : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ deriv (fun v ↦ h3Coord f q.1 q.2.1 v) q.2.2)
    {q : ℝ × ℝ × ℝ | 0 < q.2.2}
  contD2X : ContinuousOn
    (fun q : ℝ × ℝ × ℝ ↦ deriv (fun u ↦ deriv (fun v ↦ h3Coord f v q.2.1 q.2.2) u) q.1)
    {q : ℝ × ℝ × ℝ | 0 < q.2.2}
  contD2Y : ContinuousOn
    (fun q : ℝ × ℝ × ℝ ↦ deriv (fun u ↦ deriv (fun v ↦ h3Coord f q.1 v q.2.2) u) q.2.1)
    {q : ℝ × ℝ × ℝ | 0 < q.2.2}
  contD2T : ContinuousOn
    (fun q : ℝ × ℝ × ℝ ↦ deriv (fun u ↦ deriv (fun v ↦ h3Coord f q.1 q.2.1 v) u) q.2.2)
    {q : ℝ × ℝ × ℝ | 0 < q.2.2}

private lemma h3Coord_mul (u v : H3Point → ℝ) (x y t : ℝ) :
    h3Coord (fun p ↦ u p * v p) x y t = h3Coord u x y t * h3Coord v x y t := by
  dsimp only [h3Coord]
  split_ifs <;> ring

private lemma h3Coord_eq_eval (f : H3Point → ℝ) (p : H3Point) :
    h3Coord f p.z.re p.z.im p.r = f p := by
  dsimp only [h3Coord]
  simp only [p.hr, ↓reduceDIte]
  congr 1
  cases p with
  | mk z r hr =>
    simp only [H3Point.mk.injEq, and_true]
    exact Complex.re_add_im z

private lemma deriv_mul_of_diffAt {g h : ℝ → ℝ} {a : ℝ}
    (hg : DifferentiableAt ℝ g a) (hh : DifferentiableAt ℝ h a) :
    deriv (fun u ↦ g u * h u) a = deriv g a * h a + g a * deriv h a :=
  (hg.hasDerivAt.mul hh.hasDerivAt).deriv

private lemma deriv_div_of_diffAt {g h : ℝ → ℝ} {a : ℝ}
    (hg : DifferentiableAt ℝ g a) (hh : DifferentiableAt ℝ h a) (hne : h a ≠ 0) :
    deriv (fun u ↦ g u / h u) a = (deriv g a * h a - g a * deriv h a) / h a ^ 2 :=
  (hg.hasDerivAt.div hh.hasDerivAt hne).deriv

private lemma deriv2_mul_of_diffAt {g h : ℝ → ℝ} {a : ℝ}
    (hg1 : ∀ᶠ u in nhds a, DifferentiableAt ℝ g u)
    (hh1 : ∀ᶠ u in nhds a, DifferentiableAt ℝ h u)
    (hg2 : DifferentiableAt ℝ (deriv g) a)
    (hh2 : DifferentiableAt ℝ (deriv h) a) :
    deriv (fun u ↦ deriv (fun v ↦ g v * h v) u) a =
      deriv (deriv g) a * h a + 2 * deriv g a * deriv h a + g a * deriv (deriv h) a := by
  have heq : (fun u ↦ deriv (fun v ↦ g v * h v) u) =ᶠ[nhds a]
      fun u ↦ deriv g u * h u + g u * deriv h u := by
    filter_upwards [hg1, hh1] with u hgu hhu
    exact deriv_mul_of_diffAt hgu hhu
  rw [heq.deriv_eq]
  have hga : DifferentiableAt ℝ g a := hg1.self_of_nhds
  have hha : DifferentiableAt ℝ h a := hh1.self_of_nhds
  have hd : HasDerivAt (fun u ↦ deriv g u * h u + g u * deriv h u)
      ((deriv (deriv g) a * h a + deriv g a * deriv h a) +
        (deriv g a * deriv h a + g a * deriv (deriv h) a)) a :=
    (hg2.hasDerivAt.mul hha.hasDerivAt).add (hga.hasDerivAt.mul hh2.hasDerivAt)
  rw [hd.deriv]; ring

private lemma h3GradX_mul {u v : H3Point → ℝ} (hu : IsH3C2 u) (hv : IsH3C2 v) (p : H3Point) :
    h3GradX (fun q ↦ u q * v q) p = h3GradX u p * v p + u p * h3GradX v p := by
  dsimp only [h3GradX]
  simp_rw [h3Coord_mul]
  rw [deriv_mul_of_diffAt (hu.diffX p.z.re p.z.im p.r p.hr) (hv.diffX p.z.re p.z.im p.r p.hr),
    h3Coord_eq_eval, h3Coord_eq_eval]

private lemma h3GradY_mul {u v : H3Point → ℝ} (hu : IsH3C2 u) (hv : IsH3C2 v) (p : H3Point) :
    h3GradY (fun q ↦ u q * v q) p = h3GradY u p * v p + u p * h3GradY v p := by
  dsimp only [h3GradY]
  simp_rw [h3Coord_mul]
  rw [deriv_mul_of_diffAt (hu.diffY p.z.re p.z.im p.r p.hr) (hv.diffY p.z.re p.z.im p.r p.hr),
    h3Coord_eq_eval, h3Coord_eq_eval]

private lemma h3GradT_mul {u v : H3Point → ℝ} (hu : IsH3C2 u) (hv : IsH3C2 v) (p : H3Point) :
    h3GradT (fun q ↦ u q * v q) p = h3GradT u p * v p + u p * h3GradT v p := by
  dsimp only [h3GradT]
  simp_rw [h3Coord_mul]
  rw [deriv_mul_of_diffAt (hu.diffT p.z.re p.z.im p.r p.hr) (hv.diffT p.z.re p.z.im p.r p.hr),
    h3Coord_eq_eval, h3Coord_eq_eval]

/-- **Riemannian Product Rule for $\Delta_{\mathbb{H}^3}$**:
for any $u, v \in C^2(\mathbb{H}^3)$ and $p \in \mathbb{H}^3$,
$$\Delta_{\mathbb{H}^3}(u \cdot v)(p)
  = (\Delta_{\mathbb{H}^3} u)(p)\, v(p) + u(p)\, (\Delta_{\mathbb{H}^3} v)(p)
    - 2 \langle \nabla_{\mathbb{H}^3} u, \nabla_{\mathbb{H}^3} v \rangle_{\mathbb{H}^3}(p).$$ -/
theorem h3Laplacian_mul {u v : H3Point → ℝ} (hu : IsH3C2 u) (hv : IsH3C2 v) (p : H3Point) :
    h3Laplacian (fun q ↦ u q * v q) p =
      h3Laplacian u p * v p + u p * h3Laplacian v p - 2 * h3GradInner u v p := by
  dsimp only [h3Laplacian, h3GradInner, h3GradX, h3GradY, h3GradT]
  simp_rw [h3Coord_mul]
  have hdx2 : deriv (fun a ↦ deriv (fun b ↦ h3Coord u b p.z.im p.r * h3Coord v b p.z.im p.r) a)
      p.z.re =
      deriv (deriv (fun b ↦ h3Coord u b p.z.im p.r)) p.z.re * h3Coord v p.z.re p.z.im p.r +
      2 * deriv (fun b ↦ h3Coord u b p.z.im p.r) p.z.re *
        deriv (fun b ↦ h3Coord v b p.z.im p.r) p.z.re +
      h3Coord u p.z.re p.z.im p.r * deriv (deriv (fun b ↦ h3Coord v b p.z.im p.r)) p.z.re :=
    deriv2_mul_of_diffAt
      (Filter.Eventually.of_forall fun a ↦ hu.diffX a p.z.im p.r p.hr)
      (Filter.Eventually.of_forall fun a ↦ hv.diffX a p.z.im p.r p.hr)
      (hu.diff2X p.z.re p.z.im p.r p.hr) (hv.diff2X p.z.re p.z.im p.r p.hr)
  have hdy2 : deriv (fun a ↦ deriv (fun b ↦ h3Coord u p.z.re b p.r * h3Coord v p.z.re b p.r) a)
      p.z.im =
      deriv (deriv (fun b ↦ h3Coord u p.z.re b p.r)) p.z.im * h3Coord v p.z.re p.z.im p.r +
      2 * deriv (fun b ↦ h3Coord u p.z.re b p.r) p.z.im *
        deriv (fun b ↦ h3Coord v p.z.re b p.r) p.z.im +
      h3Coord u p.z.re p.z.im p.r * deriv (deriv (fun b ↦ h3Coord v p.z.re b p.r)) p.z.im :=
    deriv2_mul_of_diffAt
      (Filter.Eventually.of_forall fun a ↦ hu.diffY p.z.re a p.r p.hr)
      (Filter.Eventually.of_forall fun a ↦ hv.diffY p.z.re a p.r p.hr)
      (hu.diff2Y p.z.re p.z.im p.r p.hr) (hv.diff2Y p.z.re p.z.im p.r p.hr)
  have hdt1 : deriv (fun a ↦ h3Coord u p.z.re p.z.im a * h3Coord v p.z.re p.z.im a) p.r =
      deriv (fun a ↦ h3Coord u p.z.re p.z.im a) p.r * h3Coord v p.z.re p.z.im p.r +
      h3Coord u p.z.re p.z.im p.r * deriv (fun a ↦ h3Coord v p.z.re p.z.im a) p.r :=
    deriv_mul_of_diffAt (hu.diffT p.z.re p.z.im p.r p.hr) (hv.diffT p.z.re p.z.im p.r p.hr)
  have hdt2 : deriv (fun a ↦ deriv (fun b ↦ h3Coord u p.z.re p.z.im b *
        h3Coord v p.z.re p.z.im b) a) p.r =
      deriv (deriv (fun b ↦ h3Coord u p.z.re p.z.im b)) p.r * h3Coord v p.z.re p.z.im p.r +
      2 * deriv (fun b ↦ h3Coord u p.z.re p.z.im b) p.r *
        deriv (fun b ↦ h3Coord v p.z.re p.z.im b) p.r +
      h3Coord u p.z.re p.z.im p.r * deriv (deriv (fun b ↦ h3Coord v p.z.re p.z.im b)) p.r :=
    deriv2_mul_of_diffAt
      (Filter.mem_of_superset (Ioi_mem_nhds p.hr) fun a ha ↦ hu.diffT p.z.re p.z.im a ha)
      (Filter.mem_of_superset (Ioi_mem_nhds p.hr) fun a ha ↦ hv.diffT p.z.re p.z.im a ha)
      (hu.diff2T p.z.re p.z.im p.r p.hr) (hv.diff2T p.z.re p.z.im p.r p.hr)
  rw [hdx2, hdy2, hdt1, hdt2, h3Coord_eq_eval, h3Coord_eq_eval]
  ring

/-- Closure of `IsH3C2` under pointwise multiplication. -/
theorem IsH3C2.mul {u v : H3Point → ℝ} (hu : IsH3C2 u) (hv : IsH3C2 v) :
    IsH3C2 (fun p ↦ u p * v p) := by
  have hopen : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have hdx_eq : ∀ q : ℝ × ℝ × ℝ, 0 < q.2.2 →
      deriv (fun a ↦ h3Coord (fun p ↦ u p * v p) a q.2.1 q.2.2) q.1 =
        deriv (fun a ↦ h3Coord u a q.2.1 q.2.2) q.1 * h3Coord v q.1 q.2.1 q.2.2 +
        h3Coord u q.1 q.2.1 q.2.2 * deriv (fun a ↦ h3Coord v a q.2.1 q.2.2) q.1 := by
    intro q hq
    simp_rw [h3Coord_mul]
    exact deriv_mul_of_diffAt (hu.diffX q.1 q.2.1 q.2.2 hq) (hv.diffX q.1 q.2.1 q.2.2 hq)
  have hdy_eq : ∀ q : ℝ × ℝ × ℝ, 0 < q.2.2 →
      deriv (fun a ↦ h3Coord (fun p ↦ u p * v p) q.1 a q.2.2) q.2.1 =
        deriv (fun a ↦ h3Coord u q.1 a q.2.2) q.2.1 * h3Coord v q.1 q.2.1 q.2.2 +
        h3Coord u q.1 q.2.1 q.2.2 * deriv (fun a ↦ h3Coord v q.1 a q.2.2) q.2.1 := by
    intro q hq
    simp_rw [h3Coord_mul]
    exact deriv_mul_of_diffAt (hu.diffY q.1 q.2.1 q.2.2 hq) (hv.diffY q.1 q.2.1 q.2.2 hq)
  have hdt_eq : ∀ q : ℝ × ℝ × ℝ, 0 < q.2.2 →
      deriv (fun a ↦ h3Coord (fun p ↦ u p * v p) q.1 q.2.1 a) q.2.2 =
        deriv (fun a ↦ h3Coord u q.1 q.2.1 a) q.2.2 * h3Coord v q.1 q.2.1 q.2.2 +
        h3Coord u q.1 q.2.1 q.2.2 * deriv (fun a ↦ h3Coord v q.1 q.2.1 a) q.2.2 := by
    intro q hq
    simp_rw [h3Coord_mul]
    exact deriv_mul_of_diffAt (hu.diffT q.1 q.2.1 q.2.2 hq) (hv.diffT q.1 q.2.1 q.2.2 hq)
  refine
    { diffX := fun x y t ht ↦ by
        simp_rw [h3Coord_mul]; exact (hu.diffX x y t ht).mul (hv.diffX x y t ht)
      diffY := fun x y t ht ↦ by
        simp_rw [h3Coord_mul]; exact (hu.diffY x y t ht).mul (hv.diffY x y t ht)
      diffT := fun x y t ht ↦ by
        simp_rw [h3Coord_mul]; exact (hu.diffT x y t ht).mul (hv.diffT x y t ht)
      diff2X := fun x y t ht ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ u p * v p) b y t) a) =
            fun a ↦ deriv (fun b ↦ h3Coord u b y t) a * h3Coord v a y t +
              h3Coord u a y t * deriv (fun b ↦ h3Coord v b y t) a := by
          ext a; exact hdx_eq (a, y, t) ht
        rw [heq]
        exact ((hu.diff2X x y t ht).mul (hv.diffX x y t ht)).add
          ((hu.diffX x y t ht).mul (hv.diff2X x y t ht))
      diff2Y := fun x y t ht ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ u p * v p) x b t) a) =
            fun a ↦ deriv (fun b ↦ h3Coord u x b t) a * h3Coord v x a t +
              h3Coord u x a t * deriv (fun b ↦ h3Coord v x b t) a := by
          ext a; exact hdy_eq (x, a, t) ht
        rw [heq]
        exact ((hu.diff2Y x y t ht).mul (hv.diffY x y t ht)).add
          ((hu.diffY x y t ht).mul (hv.diff2Y x y t ht))
      diff2T := fun x y t ht ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ u p * v p) x y b) a) =ᶠ[nhds t]
            fun a ↦ deriv (fun b ↦ h3Coord u x y b) a * h3Coord v x y a +
              h3Coord u x y a * deriv (fun b ↦ h3Coord v x y b) a := by
          filter_upwards [Ioi_mem_nhds ht] with a ha
          exact hdt_eq (x, y, a) ha
        exact (heq.differentiableAt_iff).mpr
          (((hu.diff2T x y t ht).mul (hv.diffT x y t ht)).add
            ((hu.diffT x y t ht).mul (hv.diff2T x y t ht)))
      contVal := by
        refine (hu.contVal.mul hv.contVal).congr fun q _ ↦ ?_
        exact h3Coord_mul u v q.1 q.2.1 q.2.2
      contDX := ((hu.contDX.mul hv.contVal).add (hu.contVal.mul hv.contDX)).congr hdx_eq
      contDY := ((hu.contDY.mul hv.contVal).add (hu.contVal.mul hv.contDY)).congr hdy_eq
      contDT := ((hu.contDT.mul hv.contVal).add (hu.contVal.mul hv.contDT)).congr hdt_eq
      contD2X := by
        refine (((hu.contD2X.mul hv.contVal).add
          ((continuousOn_const (c := (2 : ℝ)).mul hu.contDX).mul hv.contDX)).add
          (hu.contVal.mul hv.contD2X)).congr fun q hq ↦ ?_
        simp_rw [h3Coord_mul]
        exact deriv2_mul_of_diffAt
          (Filter.Eventually.of_forall fun a ↦ hu.diffX a q.2.1 q.2.2 hq)
          (Filter.Eventually.of_forall fun a ↦ hv.diffX a q.2.1 q.2.2 hq)
          (hu.diff2X q.1 q.2.1 q.2.2 hq) (hv.diff2X q.1 q.2.1 q.2.2 hq)
      contD2Y := by
        refine (((hu.contD2Y.mul hv.contVal).add
          ((continuousOn_const (c := (2 : ℝ)).mul hu.contDY).mul hv.contDY)).add
          (hu.contVal.mul hv.contD2Y)).congr fun q hq ↦ ?_
        simp_rw [h3Coord_mul]
        exact deriv2_mul_of_diffAt
          (Filter.Eventually.of_forall fun a ↦ hu.diffY q.1 a q.2.2 hq)
          (Filter.Eventually.of_forall fun a ↦ hv.diffY q.1 a q.2.2 hq)
          (hu.diff2Y q.1 q.2.1 q.2.2 hq) (hv.diff2Y q.1 q.2.1 q.2.2 hq)
      contD2T := by
        refine (((hu.contD2T.mul hv.contVal).add
          ((continuousOn_const (c := (2 : ℝ)).mul hu.contDT).mul hv.contDT)).add
          (hu.contVal.mul hv.contD2T)).congr fun q hq ↦ ?_
        simp_rw [h3Coord_mul]
        exact deriv2_mul_of_diffAt
          (Filter.mem_of_superset (Ioi_mem_nhds hq) fun a ha ↦ hu.diffT q.1 q.2.1 a ha)
          (Filter.mem_of_superset (Ioi_mem_nhds hq) fun a ha ↦ hv.diffT q.1 q.2.1 a ha)
          (hu.diff2T q.1 q.2.1 q.2.2 hq) (hv.diff2T q.1 q.2.1 q.2.2 hq) }

/-- Closure of `IsH3C2` under reciprocal `1 / φ` when `φ` is everywhere nonzero. -/
theorem IsH3C2.inv {φ : H3Point → ℝ} (hφ : IsH3C2 φ) (hne : ∀ p : H3Point, φ p ≠ 0) :
    IsH3C2 (fun p ↦ (φ p)⁻¹) := by
  have hcoord_inv : ∀ x y t : ℝ, 0 < t →
      h3Coord (fun p ↦ (φ p)⁻¹) x y t = (h3Coord φ x y t)⁻¹ := by
    intro x y t ht; simp [h3Coord, ht]
  have hcoord_ne : ∀ x y t : ℝ, 0 < t → h3Coord φ x y t ≠ 0 := by
    intro x y t ht; simp only [h3Coord, ht, ↓reduceDIte]; exact hne _
  have hdx_eq : ∀ x y t : ℝ, 0 < t →
      deriv (fun a ↦ h3Coord (fun p ↦ (φ p)⁻¹) a y t) x =
        -deriv (fun a ↦ h3Coord φ a y t) x / h3Coord φ x y t ^ 2 := by
    intro x y t ht
    have heq : (fun a ↦ h3Coord (fun p ↦ (φ p)⁻¹) a y t) = fun a ↦ (h3Coord φ a y t)⁻¹ := by
      ext a; exact hcoord_inv a y t ht
    rw [heq]
    exact ((hφ.diffX x y t ht).hasDerivAt.inv (hcoord_ne x y t ht)).deriv
  have hdy_eq : ∀ x y t : ℝ, 0 < t →
      deriv (fun a ↦ h3Coord (fun p ↦ (φ p)⁻¹) x a t) y =
        -deriv (fun a ↦ h3Coord φ x a t) y / h3Coord φ x y t ^ 2 := by
    intro x y t ht
    have heq : (fun a ↦ h3Coord (fun p ↦ (φ p)⁻¹) x a t) = fun a ↦ (h3Coord φ x a t)⁻¹ := by
      ext a; exact hcoord_inv x a t ht
    rw [heq]
    exact ((hφ.diffY x y t ht).hasDerivAt.inv (hcoord_ne x y t ht)).deriv
  have hdt_eq : ∀ x y t : ℝ, 0 < t →
      deriv (fun a ↦ h3Coord (fun p ↦ (φ p)⁻¹) x y a) t =
        -deriv (fun a ↦ h3Coord φ x y a) t / h3Coord φ x y t ^ 2 := by
    intro x y t ht
    have heq : (fun a ↦ h3Coord (fun p ↦ (φ p)⁻¹) x y a) =ᶠ[nhds t]
        fun a ↦ (h3Coord φ x y a)⁻¹ := by
      filter_upwards [Ioi_mem_nhds ht] with a ha
      exact hcoord_inv x y a ha
    rw [heq.deriv_eq]
    exact ((hφ.diffT x y t ht).hasDerivAt.inv (hcoord_ne x y t ht)).deriv
  have hd2_formula : ∀ {g : ℝ → ℝ} {a : ℝ},
      DifferentiableAt ℝ g a → DifferentiableAt ℝ (deriv g) a → g a ≠ 0 →
      HasDerivAt (fun u ↦ -deriv g u / g u ^ 2)
        ((-deriv (deriv g) a * g a ^ 2 - (-deriv g a) * (2 * g a * deriv g a)) /
          (g a ^ 2) ^ 2) a := by
    intro g a hg1 hg2 hga
    have hnum : HasDerivAt (fun u ↦ -deriv g u) (-deriv (deriv g) a) a := hg2.hasDerivAt.neg
    have hden : HasDerivAt (fun u ↦ g u ^ 2) (2 * g a * deriv g a) a := by
      have hm := hg1.hasDerivAt.mul hg1.hasDerivAt
      convert hm using 1
      · ext u; simp [sq]
      · ring
    exact hnum.div hden (pow_ne_zero 2 hga)
  refine
    { diffX := fun x y t ht ↦ by
        have heq : (fun a ↦ h3Coord (fun p ↦ (φ p)⁻¹) a y t) = fun a ↦ (h3Coord φ a y t)⁻¹ := by
          ext a; exact hcoord_inv a y t ht
        rw [heq]; exact (hφ.diffX x y t ht).inv (hcoord_ne x y t ht)
      diffY := fun x y t ht ↦ by
        have heq : (fun a ↦ h3Coord (fun p ↦ (φ p)⁻¹) x a t) = fun a ↦ (h3Coord φ x a t)⁻¹ := by
          ext a; exact hcoord_inv x a t ht
        rw [heq]; exact (hφ.diffY x y t ht).inv (hcoord_ne x y t ht)
      diffT := fun x y t ht ↦ by
        have heq : (fun a ↦ h3Coord (fun p ↦ (φ p)⁻¹) x y a) =ᶠ[nhds t]
            fun a ↦ (h3Coord φ x y a)⁻¹ := by
          filter_upwards [Ioi_mem_nhds ht] with a ha; exact hcoord_inv x y a ha
        exact heq.differentiableAt_iff.mpr ((hφ.diffT x y t ht).inv (hcoord_ne x y t ht))
      diff2X := fun x y t ht ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ (φ p)⁻¹) b y t) a) =
            fun a ↦ -deriv (fun b ↦ h3Coord φ b y t) a / h3Coord φ a y t ^ 2 := by
          ext a; exact hdx_eq a y t ht
        rw [heq]
        exact (hd2_formula (hφ.diffX x y t ht) (hφ.diff2X x y t ht)
          (hcoord_ne x y t ht)).differentiableAt
      diff2Y := fun x y t ht ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ (φ p)⁻¹) x b t) a) =
            fun a ↦ -deriv (fun b ↦ h3Coord φ x b t) a / h3Coord φ x a t ^ 2 := by
          ext a; exact hdy_eq x a t ht
        rw [heq]
        exact (hd2_formula (hφ.diffY x y t ht) (hφ.diff2Y x y t ht)
          (hcoord_ne x y t ht)).differentiableAt
      diff2T := fun x y t ht ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ (φ p)⁻¹) x y b) a) =ᶠ[nhds t]
            fun a ↦ -deriv (fun b ↦ h3Coord φ x y b) a / h3Coord φ x y a ^ 2 := by
          filter_upwards [Ioi_mem_nhds ht] with a ha; exact hdt_eq x y a ha
        exact heq.differentiableAt_iff.mpr
          (hd2_formula (hφ.diffT x y t ht) (hφ.diff2T x y t ht)
            (hcoord_ne x y t ht)).differentiableAt
      contVal := (hφ.contVal.inv₀ fun q hq ↦ hcoord_ne q.1 q.2.1 q.2.2 hq).congr
        fun q hq ↦ hcoord_inv q.1 q.2.1 q.2.2 hq
      contDX := (hφ.contDX.neg.div (hφ.contVal.pow 2)
        fun q hq ↦ pow_ne_zero 2 (hcoord_ne q.1 q.2.1 q.2.2 hq)).congr
        fun q hq ↦ hdx_eq q.1 q.2.1 q.2.2 hq
      contDY := (hφ.contDY.neg.div (hφ.contVal.pow 2)
        fun q hq ↦ pow_ne_zero 2 (hcoord_ne q.1 q.2.1 q.2.2 hq)).congr
        fun q hq ↦ hdy_eq q.1 q.2.1 q.2.2 hq
      contDT := (hφ.contDT.neg.div (hφ.contVal.pow 2)
        fun q hq ↦ pow_ne_zero 2 (hcoord_ne q.1 q.2.1 q.2.2 hq)).congr
        fun q hq ↦ hdt_eq q.1 q.2.1 q.2.2 hq
      contD2X := by
        refine (((hφ.contD2X.neg.mul (hφ.contVal.pow 2)).sub
          (hφ.contDX.neg.mul
            ((continuousOn_const (c := (2 : ℝ)).mul hφ.contVal).mul hφ.contDX))).div
          ((hφ.contVal.pow 2).pow 2)
          fun q hq ↦ pow_ne_zero 2 (pow_ne_zero 2 (hcoord_ne q.1 q.2.1 q.2.2 hq))).congr
          fun q hq ↦ ?_
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ (φ p)⁻¹) b q.2.1 q.2.2) a) =
            fun a ↦ -deriv (fun b ↦ h3Coord φ b q.2.1 q.2.2) a / h3Coord φ a q.2.1 q.2.2 ^ 2 := by
          ext a; exact hdx_eq a q.2.1 q.2.2 hq
        rw [heq]
        exact (hd2_formula (hφ.diffX q.1 q.2.1 q.2.2 hq) (hφ.diff2X q.1 q.2.1 q.2.2 hq)
          (hcoord_ne q.1 q.2.1 q.2.2 hq)).deriv
      contD2Y := by
        refine (((hφ.contD2Y.neg.mul (hφ.contVal.pow 2)).sub
          (hφ.contDY.neg.mul
            ((continuousOn_const (c := (2 : ℝ)).mul hφ.contVal).mul hφ.contDY))).div
          ((hφ.contVal.pow 2).pow 2)
          fun q hq ↦ pow_ne_zero 2 (pow_ne_zero 2 (hcoord_ne q.1 q.2.1 q.2.2 hq))).congr
          fun q hq ↦ ?_
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ (φ p)⁻¹) q.1 b q.2.2) a) =
            fun a ↦ -deriv (fun b ↦ h3Coord φ q.1 b q.2.2) a / h3Coord φ q.1 a q.2.2 ^ 2 := by
          ext a; exact hdy_eq q.1 a q.2.2 hq
        rw [heq]
        exact (hd2_formula (hφ.diffY q.1 q.2.1 q.2.2 hq) (hφ.diff2Y q.1 q.2.1 q.2.2 hq)
          (hcoord_ne q.1 q.2.1 q.2.2 hq)).deriv
      contD2T := by
        refine (((hφ.contD2T.neg.mul (hφ.contVal.pow 2)).sub
          (hφ.contDT.neg.mul
            ((continuousOn_const (c := (2 : ℝ)).mul hφ.contVal).mul hφ.contDT))).div
          ((hφ.contVal.pow 2).pow 2)
          fun q hq ↦ pow_ne_zero 2 (pow_ne_zero 2 (hcoord_ne q.1 q.2.1 q.2.2 hq))).congr
          fun q hq ↦ ?_
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p ↦ (φ p)⁻¹) q.1 q.2.1 b) a) =ᶠ[nhds q.2.2]
            fun a ↦ -deriv (fun b ↦ h3Coord φ q.1 q.2.1 b) a / h3Coord φ q.1 q.2.1 a ^ 2 := by
          filter_upwards [Ioi_mem_nhds hq] with a ha; exact hdt_eq q.1 q.2.1 a ha
        rw [heq.deriv_eq]
        exact (hd2_formula (hφ.diffT q.1 q.2.1 q.2.2 hq) (hφ.diff2T q.1 q.2.1 q.2.2 hq)
          (hcoord_ne q.1 q.2.1 q.2.2 hq)).deriv }

/-- Closure of `IsH3C2` under pointwise division `u / φ` when `φ` is everywhere nonzero. -/
theorem IsH3C2.div {u φ : H3Point → ℝ} (hu : IsH3C2 u) (hφ : IsH3C2 φ)
    (hne : ∀ p : H3Point, φ p ≠ 0) :
    IsH3C2 (fun p ↦ u p / φ p) := by
  simpa only [div_eq_mul_inv] using hu.mul (hφ.inv hne)

/-! ### 2. Hyperbolic Box Volume Integral over `[x0, x1] × [y0, y1] × [t0, t1]` -/

/-- Coordinate box $[x_0, x_1] \times [y_0, y_1] \times [t_0, t_1] \subset \mathbb{H}^3$
with $0 < t_0 \le t_1$. -/
structure H3Box where
  /-- Lower $x$-endpoint of the box. -/
  x0 : ℝ
  /-- Upper $x$-endpoint of the box. -/
  x1 : ℝ
  /-- Lower $y$-endpoint of the box. -/
  y0 : ℝ
  /-- Upper $y$-endpoint of the box. -/
  y1 : ℝ
  /-- Lower $t$-endpoint of the box (strictly positive). -/
  t0 : ℝ
  /-- Upper $t$-endpoint of the box. -/
  t1 : ℝ
  hx : x0 ≤ x1
  hy : y0 ≤ y1
  ht0 : 0 < t0
  ht : t0 ≤ t1

/-- The hyperbolic volume integral of `f : H3Point → ℝ` over a coordinate box `B : H3Box`:
$$\int_{t_0}^{t_1} \int_{y_0}^{y_1} \int_{x_0}^{x_1}
  f(x + i y, t) \, \frac{dx\,dy\,dt}{t^3}.$$ -/
@[expose] noncomputable def h3BoxIntegral (B : H3Box) (f : H3Point → ℝ) : ℝ :=
  ∫ t in B.t0..B.t1, ∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, h3Coord f x y t / t ^ 3

/-- A function `v : H3Point → ℝ` vanishes on the boundary of the box `B : H3Box`. -/
def VanishesOnH3BoxBoundary (B : H3Box) (v : H3Point → ℝ) : Prop :=
  (∀ y ∈ Set.Icc B.y0 B.y1, ∀ t ∈ Set.Icc B.t0 B.t1,
    h3Coord v B.x0 y t = 0 ∧ h3Coord v B.x1 y t = 0) ∧
  (∀ x ∈ Set.Icc B.x0 B.x1, ∀ t ∈ Set.Icc B.t0 B.t1,
    h3Coord v x B.y0 t = 0 ∧ h3Coord v x B.y1 t = 0) ∧
  (∀ x ∈ Set.Icc B.x0 B.x1, ∀ y ∈ Set.Icc B.y0 B.y1,
    h3Coord v x y B.t0 = 0 ∧ h3Coord v x y B.t1 = 0)

private lemma continuousOn_h3Box_of_pos {B : H3Box} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContinuousOn F {q : ℝ × ℝ × ℝ | 0 < q.2.2}) :
    ContinuousOn F ((Set.Icc B.x0 B.x1) ×ˢ ((Set.Icc B.y0 B.y1) ×ˢ (Set.Icc B.t0 B.t1))) := by
  refine hF.mono fun q hq ↦ ?_
  exact lt_of_lt_of_le B.ht0 hq.2.2.1

private lemma continuousOn_slice_x {B : H3Box} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContinuousOn F {q : ℝ × ℝ × ℝ | 0 < q.2.2})
    {y t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x ↦ F (x, y, t)) (Set.Icc B.x0 B.x1) := by
  have hcomp : ContinuousOn (fun x : ℝ ↦ (x, y, t)) (Set.Icc B.x0 B.x1) :=
    continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const)
  exact hF.comp hcomp fun x _ ↦ ht

private lemma continuousOn_slice_y {B : H3Box} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContinuousOn F {q : ℝ × ℝ × ℝ | 0 < q.2.2})
    {x t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun y ↦ F (x, y, t)) (Set.Icc B.y0 B.y1) := by
  have hcomp : ContinuousOn (fun y : ℝ ↦ (x, y, t)) (Set.Icc B.y0 B.y1) :=
    continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const)
  exact hF.comp hcomp fun y _ ↦ ht

private lemma continuousOn_slice_t {B : H3Box} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContinuousOn F {q : ℝ × ℝ × ℝ | 0 < q.2.2})
    (x y : ℝ) :
    ContinuousOn (fun t ↦ F (x, y, t)) (Set.Icc B.t0 B.t1) := by
  have hcomp : ContinuousOn (fun t : ℝ ↦ (x, y, t)) (Set.Icc B.t0 B.t1) :=
    continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id)
  exact hF.comp hcomp fun t ht ↦ lt_of_lt_of_le B.ht0 ht.1

private lemma intervalIntegrable_Icc_of_continuousOn {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) : IntervalIntegrable g volume a b := by
  rw [← Set.uIcc_of_le hab] at hg
  exact hg.intervalIntegrable

private lemma continuousOn_integral_x {B : H3Box} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContinuousOn F {q : ℝ × ℝ × ℝ | 0 < q.2.2}) :
    ContinuousOn (fun yt : ℝ × ℝ ↦ ∫ x in B.x0..B.x1, F (x, yt.1, yt.2))
      ((Set.Icc B.y0 B.y1) ×ˢ (Set.Icc B.t0 B.t1)) := by
  have hbox := continuousOn_h3Box_of_pos (B := B) hF
  have hcomp_box :
      IsCompact ((Set.Icc B.x0 B.x1) ×ˢ ((Set.Icc B.y0 B.y1) ×ˢ (Set.Icc B.t0 B.t1))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hunif := hcomp_box.uniformContinuousOn_of_continuous hbox
  rw [Metric.continuousOn_iff]
  intro yt hyt ε hε
  by_cases hlen : B.x0 = B.x1
  · refine ⟨1, zero_lt_one, fun yt' _ _ ↦ ?_⟩
    simp [hlen, hε]
  · have hlen_pos : 0 < B.x1 - B.x0 := sub_pos.mpr (lt_of_le_of_ne B.hx hlen)
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / (2 * (B.x1 - B.x0))) (by positivity)
    refine ⟨δ, hδ_pos, fun yt' hyt' hdist ↦ ?_⟩
    have hi1 : IntervalIntegrable (fun x ↦ F (x, yt'.1, yt'.2)) volume B.x0 B.x1 :=
      intervalIntegrable_Icc_of_continuousOn B.hx
        (continuousOn_slice_x hF (lt_of_lt_of_le B.ht0 hyt'.2.1))
    have hi2 : IntervalIntegrable (fun x ↦ F (x, yt.1, yt.2)) volume B.x0 B.x1 :=
      intervalIntegrable_Icc_of_continuousOn B.hx
        (continuousOn_slice_x hF (lt_of_lt_of_le B.ht0 hyt.2.1))
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
    have hnorm : |∫ x in B.x0..B.x1, (F (x, yt'.1, yt'.2) - F (x, yt.1, yt.2))| ≤
        (ε / (2 * (B.x1 - B.x0))) * (B.x1 - B.x0) := by
      refine (intervalIntegral.abs_integral_le_integral_abs B.hx).trans ?_
      have hle : ∫ x in B.x0..B.x1, |F (x, yt'.1, yt'.2) - F (x, yt.1, yt.2)| ≤
          ∫ _x in B.x0..B.x1, (ε / (2 * (B.x1 - B.x0))) := by
        refine intervalIntegral.integral_mono_on B.hx (hi1.sub hi2).abs
          intervalIntegrable_const fun x hx ↦ ?_
        have hp : dist (x, yt'.1, yt'.2) (x, yt.1, yt.2) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact hdist
        have hlt := hδ (x, yt'.1, yt'.2) ⟨hx, hyt'⟩ (x, yt.1, yt.2) ⟨hx, hyt⟩ hp
        exact le_of_lt (by simpa [Real.dist_eq] using hlt)
      have hconst : ∫ _x in B.x0..B.x1, (ε / (2 * (B.x1 - B.x0))) =
          (ε / (2 * (B.x1 - B.x0))) * (B.x1 - B.x0) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact hle.trans_eq hconst
    have hlt : (ε / (2 * (B.x1 - B.x0))) * (B.x1 - B.x0) < ε := by
      have hne : B.x1 - B.x0 ≠ 0 := hlen_pos.ne'
      have heq : (ε / (2 * (B.x1 - B.x0))) * (B.x1 - B.x0) = ε / 2 := by field_simp [hne]
      linarith
    exact lt_of_le_of_lt hnorm hlt

private lemma continuousOn_integral_yx {B : H3Box} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContinuousOn F {q : ℝ × ℝ × ℝ | 0 < q.2.2}) :
    ContinuousOn (fun t : ℝ ↦ ∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, F (x, y, t))
      (Set.Icc B.t0 B.t1) := by
  have hG : ContinuousOn (fun yt : ℝ × ℝ ↦ ∫ x in B.x0..B.x1, F (x, yt.1, yt.2))
      ((Set.Icc B.y0 B.y1) ×ˢ (Set.Icc B.t0 B.t1)) := continuousOn_integral_x hF
  have hcomp : IsCompact ((Set.Icc B.y0 B.y1) ×ˢ (Set.Icc B.t0 B.t1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hunif := hcomp.uniformContinuousOn_of_continuous hG
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  by_cases hlen : B.y0 = B.y1
  · refine ⟨1, zero_lt_one, fun t' _ _ ↦ ?_⟩
    simp [hlen, hε]
  · have hlen_pos : 0 < B.y1 - B.y0 := sub_pos.mpr (lt_of_le_of_ne B.hy hlen)
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / (2 * (B.y1 - B.y0))) (by positivity)
    refine ⟨δ, hδ_pos, fun t' ht' hdist ↦ ?_⟩
    have hi1 : IntervalIntegrable (fun y ↦ ∫ x in B.x0..B.x1, F (x, y, t')) volume B.y0 B.y1 :=
      intervalIntegrable_Icc_of_continuousOn B.hy
        (hG.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht'⟩)
    have hi2 : IntervalIntegrable (fun y ↦ ∫ x in B.x0..B.x1, F (x, y, t)) volume B.y0 B.y1 :=
      intervalIntegrable_Icc_of_continuousOn B.hy
        (hG.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht⟩)
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
    have hnorm : |∫ y in B.y0..B.y1,
          ((∫ x in B.x0..B.x1, F (x, y, t')) - (∫ x in B.x0..B.x1, F (x, y, t)))| ≤
        (ε / (2 * (B.y1 - B.y0))) * (B.y1 - B.y0) := by
      refine (intervalIntegral.abs_integral_le_integral_abs B.hy).trans ?_
      have hle : ∫ y in B.y0..B.y1,
            |(∫ x in B.x0..B.x1, F (x, y, t')) - (∫ x in B.x0..B.x1, F (x, y, t))| ≤
          ∫ _y in B.y0..B.y1, (ε / (2 * (B.y1 - B.y0))) := by
        refine intervalIntegral.integral_mono_on B.hy (hi1.sub hi2).abs
          intervalIntegrable_const fun y hy ↦ ?_
        have hp : dist (y, t') (y, t) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact hdist
        have hlt := hδ (y, t') ⟨hy, ht'⟩ (y, t) ⟨hy, ht⟩ hp
        exact le_of_lt (by simpa [Real.dist_eq] using hlt)
      have hconst : ∫ _y in B.y0..B.y1, (ε / (2 * (B.y1 - B.y0))) =
          (ε / (2 * (B.y1 - B.y0))) * (B.y1 - B.y0) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact hle.trans_eq hconst
    have hlt : (ε / (2 * (B.y1 - B.y0))) * (B.y1 - B.y0) < ε := by
      have hne : B.y1 - B.y0 ≠ 0 := hlen_pos.ne'
      have heq : (ε / (2 * (B.y1 - B.y0))) * (B.y1 - B.y0) = ε / 2 := by field_simp [hne]
      linarith
    exact lt_of_le_of_lt hnorm hlt

private lemma box_integral_add {B : H3Box} {F G : ℝ × ℝ × ℝ → ℝ}
    (hF : ContinuousOn F {q : ℝ × ℝ × ℝ | 0 < q.2.2})
    (hG : ContinuousOn G {q : ℝ × ℝ × ℝ | 0 < q.2.2}) :
    (∫ t in B.t0..B.t1, ∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, (F (x, y, t) + G (x, y, t))) =
      (∫ t in B.t0..B.t1, ∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, F (x, y, t)) +
      (∫ t in B.t0..B.t1, ∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, G (x, y, t)) := by
  have h1 : ∀ t ∈ Set.Icc B.t0 B.t1, ∀ y ∈ Set.Icc B.y0 B.y1,
      (∫ x in B.x0..B.x1, (F (x, y, t) + G (x, y, t))) =
        (∫ x in B.x0..B.x1, F (x, y, t)) + (∫ x in B.x0..B.x1, G (x, y, t)) := by
    intro t ht y _
    exact intervalIntegral.integral_add
      (intervalIntegrable_Icc_of_continuousOn B.hx
        (continuousOn_slice_x hF (lt_of_lt_of_le B.ht0 ht.1)))
      (intervalIntegrable_Icc_of_continuousOn B.hx
        (continuousOn_slice_x hG (lt_of_lt_of_le B.ht0 ht.1)))
  have h2 : ∀ t ∈ Set.Icc B.t0 B.t1,
      (∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, (F (x, y, t) + G (x, y, t))) =
        (∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, F (x, y, t)) +
        (∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, G (x, y, t)) := by
    intro t ht
    rw [intervalIntegral.integral_congr (fun y hy ↦
      h1 t ht y (by rwa [Set.uIcc_of_le B.hy] at hy))]
    exact intervalIntegral.integral_add
      (intervalIntegrable_Icc_of_continuousOn B.hy
        ((continuousOn_integral_x hF).comp
          (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht⟩))
      (intervalIntegrable_Icc_of_continuousOn B.hy
        ((continuousOn_integral_x hG).comp
          (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht⟩))
  rw [intervalIntegral.integral_congr (fun t ht ↦
    h2 t (by rwa [Set.uIcc_of_le B.ht] at ht))]
  exact intervalIntegral.integral_add
    (intervalIntegrable_Icc_of_continuousOn B.ht (continuousOn_integral_yx hF))
    (intervalIntegrable_Icc_of_continuousOn B.ht (continuousOn_integral_yx hG))

private lemma intervalIntegral_swap_of_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) ((Set.Icc a b) ×ˢ (Set.Icc c d))) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact MeasureTheory.integral_integral_swap hint

private lemma box_integral_swap_xy {B : H3Box} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContinuousOn F {q : ℝ × ℝ × ℝ | 0 < q.2.2})
    {t : ℝ} (ht : 0 < t) :
    (∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, F (x, y, t)) =
      ∫ x in B.x0..B.x1, ∫ y in B.y0..B.y1, F (x, y, t) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ F (p.2, p.1, t))
      ((Set.Icc B.y0 B.y1) ×ˢ (Set.Icc B.x0 B.x1)) :=
    hF.comp (continuousOn_snd.prodMk (continuousOn_fst.prodMk continuousOn_const))
      fun _ _ ↦ ht
  exact intervalIntegral_swap_of_continuousOn B.hy B.hx hcont

private lemma box_integral_swap_ty {B : H3Box} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContinuousOn F {q : ℝ × ℝ × ℝ | 0 < q.2.2}) :
    (∫ t in B.t0..B.t1, ∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, F (x, y, t)) =
      ∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, ∫ t in B.t0..B.t1, F (x, y, t) := by
  have h1 : (∫ t in B.t0..B.t1, ∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, F (x, y, t)) =
      ∫ y in B.y0..B.y1, ∫ t in B.t0..B.t1, ∫ x in B.x0..B.x1, F (x, y, t) := by
    have hG : ContinuousOn (fun ty : ℝ × ℝ ↦ ∫ x in B.x0..B.x1, F (x, ty.2, ty.1))
        ((Set.Icc B.t0 B.t1) ×ˢ (Set.Icc B.y0 B.y1)) :=
      (continuousOn_integral_x hF).comp (continuousOn_snd.prodMk continuousOn_fst)
        fun _ h ↦ ⟨h.2, h.1⟩
    exact intervalIntegral_swap_of_continuousOn B.ht B.hy hG
  rw [h1]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hcont : ContinuousOn (fun tx : ℝ × ℝ ↦ F (tx.2, y, tx.1))
      ((Set.Icc B.t0 B.t1) ×ˢ (Set.Icc B.x0 B.x1)) :=
    hF.comp (continuousOn_snd.prodMk (continuousOn_const.prodMk continuousOn_fst))
      fun tx htx ↦ lt_of_lt_of_le B.ht0 htx.1.1
  exact intervalIntegral_swap_of_continuousOn B.ht B.hx hcont

theorem h3BoxIntegral_nonneg (B : H3Box) {f : H3Point → ℝ}
    (hf : ∀ p : H3Point, 0 ≤ f p) :
    0 ≤ h3BoxIntegral B f := by
  dsimp only [h3BoxIntegral]
  refine intervalIntegral.integral_nonneg B.ht fun t ht ↦ ?_
  refine intervalIntegral.integral_nonneg B.hy fun y _ ↦ ?_
  refine intervalIntegral.integral_nonneg B.hx fun x _ ↦ ?_
  have ht_pos : 0 < t := lt_of_lt_of_le B.ht0 ht.1
  dsimp only [h3Coord]
  simp only [ht_pos, ↓reduceDIte]
  exact div_nonneg (hf _) (by positivity)

/-! ### 3. Green's First Identity, Formal Self-Adjointness, and Non-Negativity -/

/-- **Green's First Identity on $\mathbb{H}^3$**:
for any $u, v \in C^2(\mathbb{H}^3)$ such that $v$ vanishes on the boundary of a coordinate box
`B : H3Box` (note that $u$ need NOT vanish on the boundary!),
$$\int_B (\Delta_{\mathbb{H}^3} u)\, v \, \mathrm{dvol}_{\mathbb{H}^3}
  = \int_B \langle \nabla_{\mathbb{H}^3} u, \nabla_{\mathbb{H}^3} v \rangle_{\mathbb{H}^3}
    \, \mathrm{dvol}_{\mathbb{H}^3}.$$ -/
theorem h3Green_first (B : H3Box) {u v : H3Point → ℝ}
    (hu : IsH3C2 u) (hv : IsH3C2 v) (hvan : VanishesOnH3BoxBoundary B v) :
    h3BoxIntegral B (fun p ↦ h3Laplacian u p * v p) =
      h3BoxIntegral B (fun p ↦ h3GradInner u v p) := by
  -- Define the three coordinate divergence terms Fx, Fy, Ft
  let Fx : ℝ × ℝ × ℝ → ℝ := fun q ↦
    -(deriv (fun a ↦ deriv (fun b ↦ h3Coord u b q.2.1 q.2.2) a) q.1 * h3Coord v q.1 q.2.1 q.2.2 +
      deriv (fun b ↦ h3Coord u b q.2.1 q.2.2) q.1 * deriv (fun b ↦ h3Coord v b q.2.1 q.2.2) q.1) /
      q.2.2
  let Fy : ℝ × ℝ × ℝ → ℝ := fun q ↦
    -(deriv (fun a ↦ deriv (fun b ↦ h3Coord u q.1 b q.2.2) a) q.2.1 * h3Coord v q.1 q.2.1 q.2.2 +
      deriv (fun b ↦ h3Coord u q.1 b q.2.2) q.2.1 * deriv (fun b ↦ h3Coord v q.1 b q.2.2) q.2.1) /
      q.2.2
  let Ft : ℝ × ℝ × ℝ → ℝ := fun q ↦
    -((deriv (fun a ↦ deriv (fun b ↦ h3Coord u q.1 q.2.1 b) a) q.2.2 * h3Coord v q.1 q.2.1 q.2.2 +
      deriv (fun b ↦ h3Coord u q.1 q.2.1 b) q.2.2 * deriv (fun b ↦ h3Coord v q.1 q.2.1 b) q.2.2) *
      q.2.2 - deriv (fun b ↦ h3Coord u q.1 q.2.1 b) q.2.2 * h3Coord v q.1 q.2.1 q.2.2) /
      q.2.2 ^ 2
  have hpos_t : ∀ q ∈ {q : ℝ × ℝ × ℝ | 0 < q.2.2}, q.2.2 ≠ 0 := fun _ hq ↦ ne_of_gt hq
  have hcont_t : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2) {q : ℝ × ℝ × ℝ | 0 < q.2.2} :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hFx_cont : ContinuousOn Fx {q : ℝ × ℝ × ℝ | 0 < q.2.2} :=
    (((hu.contD2X.mul hv.contVal).add (hu.contDX.mul hv.contDX)).neg).div hcont_t hpos_t
  have hFy_cont : ContinuousOn Fy {q : ℝ × ℝ × ℝ | 0 < q.2.2} :=
    (((hu.contD2Y.mul hv.contVal).add (hu.contDY.mul hv.contDY)).neg).div hcont_t hpos_t
  have hFt_cont : ContinuousOn Ft {q : ℝ × ℝ × ℝ | 0 < q.2.2} :=
    ((((hu.contD2T.mul hv.contVal).add (hu.contDT.mul hv.contDT)).mul hcont_t).sub
      (hu.contDT.mul hv.contVal)).neg.div (hcont_t.pow 2) fun q hq ↦ pow_ne_zero 2 (hpos_t q hq)
  -- Pointwise identity: (Δ u * v - ⟨∇u, ∇v⟩) / t^3 = Fx + Fy + Ft
  have hpt : ∀ x y t : ℝ, 0 < t →
      h3Coord (fun p ↦ h3Laplacian u p * v p) x y t / t ^ 3 -
        h3Coord (fun p ↦ h3GradInner u v p) x y t / t ^ 3 =
      Fx (x, y, t) + Fy (x, y, t) + Ft (x, y, t) := by
    intro x y t ht
    have ht_ne : t ≠ 0 := ht.ne'
    dsimp only [h3Coord, h3Laplacian, h3GradInner, h3GradX, h3GradY, h3GradT, Fx, Fy, Ft]
    simp only [ht, ↓reduceDIte]
    have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
    have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    simp only [hre, him]
    field_simp [ht_ne]
    ring
  -- Each of the three box integrals of Fx, Fy, Ft vanishes by FTC
  have hIx : (∫ t in B.t0..B.t1, ∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, Fx (x, y, t)) = 0 := by
    have h1 : ∀ t ∈ Set.uIcc B.t0 B.t1,
        (∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, Fx (x, y, t)) = 0 := by
      intro t ht
      have ht_mem : t ∈ Set.Icc B.t0 B.t1 := by rwa [Set.uIcc_of_le B.ht] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le B.ht0 ht_mem.1
      have h2 : ∀ y ∈ Set.uIcc B.y0 B.y1, (∫ x in B.x0..B.x1, Fx (x, y, t)) = 0 := by
        intro y hy
        have hy_mem : y ∈ Set.Icc B.y0 B.y1 := by rwa [Set.uIcc_of_le B.hy] at hy
        have hderiv : ∀ x ∈ Set.uIcc B.x0 B.x1,
            HasDerivAt (fun a ↦ -(deriv (fun b ↦ h3Coord u b y t) a * h3Coord v a y t) / t)
              (Fx (x, y, t)) x := fun x _ ↦
          ((hu.diff2X x y t ht_pos).hasDerivAt.mul
            (hv.diffX x y t ht_pos).hasDerivAt).neg.div_const t
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (intervalIntegrable_Icc_of_continuousOn B.hx (continuousOn_slice_x hFx_cont ht_pos))]
        rcases hvan.1 y hy_mem t ht_mem with ⟨h0, h1⟩
        simp [h0, h1]
      rw [intervalIntegral.integral_congr h2, intervalIntegral.integral_zero]
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_zero]
  have hIy : (∫ t in B.t0..B.t1, ∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, Fy (x, y, t)) = 0 := by
    have h1 : ∀ t ∈ Set.uIcc B.t0 B.t1,
        (∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, Fy (x, y, t)) = 0 := by
      intro t ht
      have ht_mem : t ∈ Set.Icc B.t0 B.t1 := by rwa [Set.uIcc_of_le B.ht] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le B.ht0 ht_mem.1
      rw [box_integral_swap_xy hFy_cont ht_pos]
      have h2 : ∀ x ∈ Set.uIcc B.x0 B.x1, (∫ y in B.y0..B.y1, Fy (x, y, t)) = 0 := by
        intro x hx
        have hx_mem : x ∈ Set.Icc B.x0 B.x1 := by rwa [Set.uIcc_of_le B.hx] at hx
        have hderiv : ∀ y ∈ Set.uIcc B.y0 B.y1,
            HasDerivAt (fun a ↦ -(deriv (fun b ↦ h3Coord u x b t) a * h3Coord v x a t) / t)
              (Fy (x, y, t)) y := fun y _ ↦
          ((hu.diff2Y x y t ht_pos).hasDerivAt.mul
            (hv.diffY x y t ht_pos).hasDerivAt).neg.div_const t
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (intervalIntegrable_Icc_of_continuousOn B.hy (continuousOn_slice_y hFy_cont ht_pos))]
        rcases hvan.2.1 x hx_mem t ht_mem with ⟨h0, h1⟩
        simp [h0, h1]
      rw [intervalIntegral.integral_congr h2, intervalIntegral.integral_zero]
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_zero]
  have hIt : (∫ t in B.t0..B.t1, ∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1, Ft (x, y, t)) = 0 := by
    rw [box_integral_swap_ty hFt_cont]
    have h1 : ∀ y ∈ Set.uIcc B.y0 B.y1,
        (∫ x in B.x0..B.x1, ∫ t in B.t0..B.t1, Ft (x, y, t)) = 0 := by
      intro y hy
      have hy_mem : y ∈ Set.Icc B.y0 B.y1 := by rwa [Set.uIcc_of_le B.hy] at hy
      have h2 : ∀ x ∈ Set.uIcc B.x0 B.x1, (∫ t in B.t0..B.t1, Ft (x, y, t)) = 0 := by
        intro x hx
        have hx_mem : x ∈ Set.Icc B.x0 B.x1 := by rwa [Set.uIcc_of_le B.hx] at hx
        have hderiv : ∀ t ∈ Set.uIcc B.t0 B.t1,
            HasDerivAt (fun a ↦ -(deriv (fun b ↦ h3Coord u x y b) a * h3Coord v x y a) / a)
              (Ft (x, y, t)) t := by
          intro t ht
          have ht_mem : t ∈ Set.Icc B.t0 B.t1 := by rwa [Set.uIcc_of_le B.ht] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le B.ht0 ht_mem.1
          have hnum : HasDerivAt (fun a ↦ -(deriv (fun b ↦ h3Coord u x y b) a * h3Coord v x y a))
              (-(deriv (fun a ↦ deriv (fun b ↦ h3Coord u x y b) a) t * h3Coord v x y t +
                deriv (fun b ↦ h3Coord u x y b) t * deriv (fun b ↦ h3Coord v x y b) t)) t :=
            ((hu.diff2T x y t ht_pos).hasDerivAt.mul (hv.diffT x y t ht_pos).hasDerivAt).neg
          have hq := hnum.div (hasDerivAt_id t) ht_pos.ne'
          convert hq using 1
          · ext a; simp [div_eq_mul_inv]
          · dsimp only [Ft, id]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (intervalIntegrable_Icc_of_continuousOn B.ht (continuousOn_slice_t hFt_cont x y))]
        rcases hvan.2.2 x hx_mem y hy_mem with ⟨h0, h1⟩
        simp [h0, h1]
      rw [intervalIntegral.integral_congr h2, intervalIntegral.integral_zero]
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_zero]
  -- Assemble the box integrals
  let G : ℝ × ℝ × ℝ → ℝ := fun q ↦ h3Coord (fun p ↦ h3GradInner u v p) q.1 q.2.1 q.2.2 / q.2.2 ^ 3
  have hG_cont : ContinuousOn G {q : ℝ × ℝ × ℝ | 0 < q.2.2} := by
    have hG_eq : ∀ q : ℝ × ℝ × ℝ, 0 < q.2.2 →
        G q = (deriv (fun b ↦ h3Coord u b q.2.1 q.2.2) q.1 *
                deriv (fun b ↦ h3Coord v b q.2.1 q.2.2) q.1 +
              deriv (fun b ↦ h3Coord u q.1 b q.2.2) q.2.1 *
                deriv (fun b ↦ h3Coord v q.1 b q.2.2) q.2.1 +
              deriv (fun b ↦ h3Coord u q.1 q.2.1 b) q.2.2 *
                deriv (fun b ↦ h3Coord v q.1 q.2.1 b) q.2.2) / q.2.2 := by
      intro q hq
      have ht_ne : q.2.2 ≠ 0 := hq.ne'
      dsimp only [G, h3Coord, h3GradInner, h3GradX, h3GradY, h3GradT]
      simp only [hq, ↓reduceDIte]
      have hre : ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I).re = q.1 := by simp
      have him : ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I).im = q.2.1 := by simp
      simp only [hre, him]
      field_simp [ht_ne]
    exact (((hu.contDX.mul hv.contDX).add (hu.contDY.mul hv.contDY)).add
      (hu.contDT.mul hv.contDT)).div hcont_t hpos_t |>.congr hG_eq
  have hsum : h3BoxIntegral B (fun p ↦ h3Laplacian u p * v p) =
      (∫ t in B.t0..B.t1, ∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1,
        ((Fx (x, y, t) + Fy (x, y, t) + Ft (x, y, t)) + G (x, y, t))) := by
    dsimp only [h3BoxIntegral]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_mem : t ∈ Set.Icc B.t0 B.t1 := by rwa [Set.uIcc_of_le B.ht] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le B.ht0 ht_mem.1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [G]
    linarith [hpt x y t ht_pos]
  rw [hsum,
    box_integral_add (F := fun q ↦ Fx q + Fy q + Ft q) (G := G)
      ((hFx_cont.add hFy_cont).add hFt_cont) hG_cont,
    box_integral_add (F := fun q ↦ Fx q + Fy q) (G := Ft) (hFx_cont.add hFy_cont) hFt_cont,
    box_integral_add (F := Fx) (G := Fy) hFx_cont hFy_cont, hIx, hIy, hIt]
  simp only [add_zero, zero_add, G, h3BoxIntegral]

/-- **Formal Self-Adjointness of $\Delta_{\mathbb{H}^3}$**:
for any $u, v \in C^2(\mathbb{H}^3)$ vanishing on the boundary of `B : H3Box`,
$$\int_B (\Delta_{\mathbb{H}^3} u)\, v \, \mathrm{dvol}_{\mathbb{H}^3}
  = \int_B u \, (\Delta_{\mathbb{H}^3} v) \, \mathrm{dvol}_{\mathbb{H}^3}.$$ -/
theorem h3Laplacian_symmetric (B : H3Box) {u v : H3Point → ℝ}
    (hu : IsH3C2 u) (hv : IsH3C2 v)
    (hvanU : VanishesOnH3BoxBoundary B u) (hvanV : VanishesOnH3BoxBoundary B v) :
    h3BoxIntegral B (fun p ↦ h3Laplacian u p * v p) =
      h3BoxIntegral B (fun p ↦ u p * h3Laplacian v p) := by
  rw [h3Green_first B hu hv hvanV]
  have hsym : h3BoxIntegral B (fun p ↦ h3GradInner u v p) =
      h3BoxIntegral B (fun p ↦ h3GradInner v u p) := by
    simp_rw [h3GradInner_symm]
  rw [hsym, ← h3Green_first B hv hu hvanU]
  simp_rw [mul_comm]

/-- **Non-Negativity of $\Delta_{\mathbb{H}^3}$**:
for any $u \in C^2(\mathbb{H}^3)$ vanishing on the boundary of `B : H3Box`,
$0 \le \int_B (\Delta_{\mathbb{H}^3} u)\, u \, \mathrm{dvol}_{\mathbb{H}^3}$. -/
theorem h3Laplacian_nonneg (B : H3Box) {u : H3Point → ℝ}
    (hu : IsH3C2 u) (hvan : VanishesOnH3BoxBoundary B u) :
    0 ≤ h3BoxIntegral B (fun p ↦ h3Laplacian u p * u p) := by
  rw [h3Green_first B hu hu hvan]
  exact h3BoxIntegral_nonneg B fun p ↦ h3GradNormSq_nonneg u p

/-! ### 4. Ground-State Identity (Sullivan–Elstrodt–Patterson) & McKean Spectral Gap -/

/-- **Agmon–Allegretto–Piepenbrink / Sullivan–Elstrodt–Patterson Ground-State Identity**:
if $\varphi \in C^2(\mathbb{H}^3)$ is strictly positive and satisfies
$\Delta_{\mathbb{H}^3}\varphi = \lambda \varphi$ on $\mathbb{H}^3$, then for every
$u \in C^2(\mathbb{H}^3)$ vanishing on the boundary of `B : H3Box`,
$$\int_B (\Delta_{\mathbb{H}^3} u)\, u \, \mathrm{dvol}_{\mathbb{H}^3}
  - \lambda \int_B u^2 \, \mathrm{dvol}_{\mathbb{H}^3}
  = \int_B \varphi^2 \, |\nabla_{\mathbb{H}^3}(u / \varphi)|_{\mathbb{H}^3}^2
    \, \mathrm{dvol}_{\mathbb{H}^3}.$$ -/
theorem h3GroundState_identity (B : H3Box) {φ u : H3Point → ℝ} {lam : ℝ}
    (hφ : IsH3C2 φ) (hφ_pos : ∀ p : H3Point, 0 < φ p)
    (heig : ∀ p : H3Point, h3Laplacian φ p = lam * φ p)
    (hu : IsH3C2 u) (hvan : VanishesOnH3BoxBoundary B u) :
    h3BoxIntegral B (fun p ↦ h3Laplacian u p * u p) -
      lam * h3BoxIntegral B (fun p ↦ u p ^ 2) =
    h3BoxIntegral B (fun p ↦ φ p ^ 2 * h3GradNormSq (fun q ↦ u q / φ q) p) := by
  have hφ_ne : ∀ p : H3Point, φ p ≠ 0 := fun p ↦ (hφ_pos p).ne'
  let ψ : H3Point → ℝ := fun p ↦ u p / φ p
  have hψ : IsH3C2 ψ := hu.div hφ hφ_ne
  let w : H3Point → ℝ := fun p ↦ φ p * ψ p ^ 2
  have hw : IsH3C2 w := hφ.mul (by simpa only [sq] using hψ.mul hψ)
  have hu_eq : ∀ p : H3Point, u p = φ p * ψ p := fun p ↦ by
    dsimp only [ψ]; field_simp [hφ_ne p]
  have hw_van : VanishesOnH3BoxBoundary B w := by
    have hmul_zero : ∀ x y t : ℝ, 0 < t → h3Coord u x y t = 0 → h3Coord w x y t = 0 := by
      intro x y t ht hu0
      dsimp only [h3Coord, w, ψ] at hu0 ⊢
      simp only [ht, ↓reduceDIte] at hu0 ⊢
      simp [hu0]
    refine ⟨fun y hy t ht ↦ ⟨hmul_zero _ _ _ (lt_of_lt_of_le B.ht0 ht.1) (hvan.1 y hy t ht).1,
        hmul_zero _ _ _ (lt_of_lt_of_le B.ht0 ht.1) (hvan.1 y hy t ht).2⟩,
      fun x hx t ht ↦ ⟨hmul_zero _ _ _ (lt_of_lt_of_le B.ht0 ht.1) (hvan.2.1 x hx t ht).1,
        hmul_zero _ _ _ (lt_of_lt_of_le B.ht0 ht.1) (hvan.2.1 x hx t ht).2⟩,
      fun x hx y hy ↦ ⟨hmul_zero _ _ _ B.ht0 (hvan.2.2 x hx y hy).1,
        hmul_zero _ _ _ (lt_of_lt_of_le B.ht0 B.ht) (hvan.2.2 x hx y hy).2⟩⟩
  -- Pointwise identity: |∇(φ ψ)|² = φ² |∇ψ|² + ⟨∇φ, ∇(φ ψ²)⟩
  have hpt : ∀ p : H3Point,
      h3GradInner u u p = φ p ^ 2 * h3GradNormSq ψ p + h3GradInner φ w p := by
    intro p
    have hu_fun : u = fun q ↦ φ q * ψ q := funext hu_eq
    have hw_fun : w = fun q ↦ φ q * (ψ q * ψ q) := by
      ext q; dsimp only [w]; ring
    have hψ2 : IsH3C2 (fun q ↦ ψ q * ψ q) := hψ.mul hψ
    have hux : h3GradX u p = h3GradX φ p * ψ p + φ p * h3GradX ψ p := by
      rw [hu_fun]; exact h3GradX_mul hφ hψ p
    have huy : h3GradY u p = h3GradY φ p * ψ p + φ p * h3GradY ψ p := by
      rw [hu_fun]; exact h3GradY_mul hφ hψ p
    have hut : h3GradT u p = h3GradT φ p * ψ p + φ p * h3GradT ψ p := by
      rw [hu_fun]; exact h3GradT_mul hφ hψ p
    have hwx : h3GradX w p = h3GradX φ p * (ψ p * ψ p) + φ p * (2 * ψ p * h3GradX ψ p) := by
      rw [hw_fun, h3GradX_mul hφ hψ2 p, h3GradX_mul hψ hψ p]; ring
    have hwy : h3GradY w p = h3GradY φ p * (ψ p * ψ p) + φ p * (2 * ψ p * h3GradY ψ p) := by
      rw [hw_fun, h3GradY_mul hφ hψ2 p, h3GradY_mul hψ hψ p]; ring
    have hwt : h3GradT w p = h3GradT φ p * (ψ p * ψ p) + φ p * (2 * ψ p * h3GradT ψ p) := by
      rw [hw_fun, h3GradT_mul hφ hψ2 p, h3GradT_mul hψ hψ p]; ring
    dsimp only [h3GradNormSq, h3GradInner]
    rw [hux, huy, hut, hwx, hwy, hwt]
    ring
  -- Use Green's first identity on both (u, u) and (φ, w)
  have hG1 := h3Green_first B hu hu hvan
  have hG2 := h3Green_first B hφ hw hw_van
  have hlam_eq : h3BoxIntegral B (fun p ↦ h3Laplacian φ p * w p) =
      lam * h3BoxIntegral B (fun p ↦ u p ^ 2) := by
    have hfun : (fun p ↦ h3Laplacian φ p * w p) = fun p ↦ lam * u p ^ 2 := by
      ext p
      rw [heig p]
      dsimp only [w, ψ]
      field_simp [hφ_ne p]
    rw [hfun]
    dsimp only [h3BoxIntegral]
    have hpull : ∀ t y x : ℝ, 0 < t →
        h3Coord (fun p ↦ lam * u p ^ 2) x y t / t ^ 3 =
          lam * (h3Coord (fun p ↦ u p ^ 2) x y t / t ^ 3) := by
      intro t y x ht
      simp only [h3Coord, ht, ↓reduceDIte]; ring
    have h1 : ∀ t ∈ Set.Icc B.t0 B.t1,
        (∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1,
          h3Coord (fun p ↦ lam * u p ^ 2) x y t / t ^ 3) =
        lam * (∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1,
          h3Coord (fun p ↦ u p ^ 2) x y t / t ^ 3) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le B.ht0 ht.1
      have hinner : ∀ y ∈ Set.uIcc B.y0 B.y1,
          (∫ x in B.x0..B.x1, h3Coord (fun p ↦ lam * u p ^ 2) x y t / t ^ 3) =
            lam * (∫ x in B.x0..B.x1, h3Coord (fun p ↦ u p ^ 2) x y t / t ^ 3) := by
        intro y _
        rw [intervalIntegral.integral_congr fun x _ ↦ hpull t y x ht_pos,
          intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr (fun t ht ↦ h1 t (by rwa [Set.uIcc_of_le B.ht] at ht)),
      intervalIntegral.integral_const_mul]
  -- Split h3BoxIntegral B (h3GradInner u u) into φ² |∇ψ|² + ⟨∇φ, ∇w⟩
  have hcont_t : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2) {q : ℝ × ℝ × ℝ | 0 < q.2.2} :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hpos_t : ∀ q ∈ {q : ℝ × ℝ × ℝ | 0 < q.2.2}, q.2.2 ≠ 0 := fun _ hq ↦ ne_of_gt hq
  have hF1_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦
        h3Coord (fun p ↦ φ p ^ 2 * h3GradNormSq ψ p) q.1 q.2.1 q.2.2 / q.2.2 ^ 3)
      {q : ℝ × ℝ × ℝ | 0 < q.2.2} := by
    have heq : ∀ q : ℝ × ℝ × ℝ, 0 < q.2.2 →
        h3Coord (fun p ↦ φ p ^ 2 * h3GradNormSq ψ p) q.1 q.2.1 q.2.2 / q.2.2 ^ 3 =
          h3Coord φ q.1 q.2.1 q.2.2 ^ 2 *
            (deriv (fun b ↦ h3Coord ψ b q.2.1 q.2.2) q.1 ^ 2 +
              deriv (fun b ↦ h3Coord ψ q.1 b q.2.2) q.2.1 ^ 2 +
              deriv (fun b ↦ h3Coord ψ q.1 q.2.1 b) q.2.2 ^ 2) / q.2.2 := by
      intro q hq
      have ht_ne : q.2.2 ≠ 0 := hq.ne'
      dsimp only [h3Coord, h3GradNormSq, h3GradInner, h3GradX, h3GradY, h3GradT]
      simp only [hq, ↓reduceDIte]
      have hre : ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I).re = q.1 := by simp
      have him : ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I).im = q.2.1 := by simp
      simp only [hre, him]
      field_simp [ht_ne]
    exact ((hφ.contVal.pow 2).mul
      (((hψ.contDX.pow 2).add (hψ.contDY.pow 2)).add (hψ.contDT.pow 2))).div hcont_t hpos_t
      |>.congr heq
  have hF2_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ h3Coord (fun p ↦ h3GradInner φ w p) q.1 q.2.1 q.2.2 / q.2.2 ^ 3)
      {q : ℝ × ℝ × ℝ | 0 < q.2.2} := by
    have heq : ∀ q : ℝ × ℝ × ℝ, 0 < q.2.2 →
        h3Coord (fun p ↦ h3GradInner φ w p) q.1 q.2.1 q.2.2 / q.2.2 ^ 3 =
          (deriv (fun b ↦ h3Coord φ b q.2.1 q.2.2) q.1 *
              deriv (fun b ↦ h3Coord w b q.2.1 q.2.2) q.1 +
            deriv (fun b ↦ h3Coord φ q.1 b q.2.2) q.2.1 *
              deriv (fun b ↦ h3Coord w q.1 b q.2.2) q.2.1 +
            deriv (fun b ↦ h3Coord φ q.1 q.2.1 b) q.2.2 *
              deriv (fun b ↦ h3Coord w q.1 q.2.1 b) q.2.2) / q.2.2 := by
      intro q hq
      have ht_ne : q.2.2 ≠ 0 := hq.ne'
      dsimp only [h3Coord, h3GradInner, h3GradX, h3GradY, h3GradT]
      simp only [hq, ↓reduceDIte]
      have hre : ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I).re = q.1 := by simp
      have him : ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I).im = q.2.1 := by simp
      simp only [hre, him]
      field_simp [ht_ne]
    exact (((hφ.contDX.mul hw.contDX).add (hφ.contDY.mul hw.contDY)).add
      (hφ.contDT.mul hw.contDT)).div hcont_t hpos_t |>.congr heq
  have hsplit : h3BoxIntegral B (fun p ↦ h3GradInner u u p) =
      h3BoxIntegral B (fun p ↦ φ p ^ 2 * h3GradNormSq ψ p) +
        h3BoxIntegral B (fun p ↦ h3GradInner φ w p) := by
    have hcongr : h3BoxIntegral B (fun p ↦ h3GradInner u u p) =
        ∫ t in B.t0..B.t1, ∫ y in B.y0..B.y1, ∫ x in B.x0..B.x1,
          (h3Coord (fun p ↦ φ p ^ 2 * h3GradNormSq ψ p) x y t / t ^ 3 +
            h3Coord (fun p ↦ h3GradInner φ w p) x y t / t ^ 3) := by
      dsimp only [h3BoxIntegral]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht_mem : t ∈ Set.Icc B.t0 B.t1 := by rwa [Set.uIcc_of_le B.ht] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le B.ht0 ht_mem.1
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [h3Coord, ht_pos, ↓reduceDIte]
      rw [hpt, add_div]
    rw [hcongr, box_integral_add hF1_cont hF2_cont]
    simp only [h3BoxIntegral]
  rw [hG1, hsplit, ← hG2, hlam_eq]
  ring

/-- **Rayleigh Quotient Lower Bound from Any Positive Eigenfunction**:
if $\varphi \in C^2(\mathbb{H}^3)$ is strictly positive with
$\Delta_{\mathbb{H}^3}\varphi = \lambda \varphi$, then for every $u \in C^2(\mathbb{H}^3)$
vanishing on the boundary of `B : H3Box`,
$$\lambda \int_B u^2 \, \mathrm{dvol}_{\mathbb{H}^3}
  \le \int_B (\Delta_{\mathbb{H}^3} u)\, u \, \mathrm{dvol}_{\mathbb{H}^3}.$$ -/
theorem h3GroundState_rayleigh_ge (B : H3Box) {φ u : H3Point → ℝ} {lam : ℝ}
    (hφ : IsH3C2 φ) (hφ_pos : ∀ p : H3Point, 0 < φ p)
    (heig : ∀ p : H3Point, h3Laplacian φ p = lam * φ p)
    (hu : IsH3C2 u) (hvan : VanishesOnH3BoxBoundary B u) :
    lam * h3BoxIntegral B (fun p ↦ u p ^ 2) ≤
      h3BoxIntegral B (fun p ↦ h3Laplacian u p * u p) := by
  have hid := h3GroundState_identity B hφ hφ_pos heig hu hvan
  have hnn : 0 ≤ h3BoxIntegral B (fun p ↦ φ p ^ 2 * h3GradNormSq (fun q ↦ u q / φ q) p) :=
    h3BoxIntegral_nonneg B fun p ↦ mul_nonneg (sq_nonneg _) (h3GradNormSq_nonneg _ p)
  linarith

/-- The coordinate function `p ↦ p.r` (i.e. $t$) is $C^2$ on $\mathbb{H}^3$. -/
theorem isH3C2_r : IsH3C2 (fun p : H3Point ↦ p.r) := by
  have hdx : ∀ x y t : ℝ, 0 < t → deriv (fun a ↦ h3Coord (fun p : H3Point ↦ p.r) a y t) x = 0 := by
    intro x y t ht
    have hconst : (fun a ↦ h3Coord (fun p : H3Point ↦ p.r) a y t) = fun _ ↦ t := by
      ext a; simp [h3Coord, ht]
    simp [hconst]
  have hdy : ∀ x y t : ℝ, 0 < t → deriv (fun a ↦ h3Coord (fun p : H3Point ↦ p.r) x a t) y = 0 := by
    intro x y t ht
    have hconst : (fun a ↦ h3Coord (fun p : H3Point ↦ p.r) x a t) = fun _ ↦ t := by
      ext a; simp [h3Coord, ht]
    simp [hconst]
  have hdt : ∀ x y t : ℝ, 0 < t → deriv (fun a ↦ h3Coord (fun p : H3Point ↦ p.r) x y a) t = 1 := by
    intro x y t ht
    have heq : (fun a ↦ h3Coord (fun p : H3Point ↦ p.r) x y a) =ᶠ[nhds t] id := by
      filter_upwards [Ioi_mem_nhds ht] with a ha
      have ha_pos : 0 < a := ha
      simp [h3Coord, ha_pos]
    rw [heq.deriv_eq]; exact deriv_id t
  refine
    { diffX := fun x y t ht ↦ by
        have hconst : (fun a ↦ h3Coord (fun p : H3Point ↦ p.r) a y t) = fun _ ↦ t := by
          ext a; simp [h3Coord, ht]
        rw [hconst]; exact differentiableAt_const t
      diffY := fun x y t ht ↦ by
        have hconst : (fun a ↦ h3Coord (fun p : H3Point ↦ p.r) x a t) = fun _ ↦ t := by
          ext a; simp [h3Coord, ht]
        rw [hconst]; exact differentiableAt_const t
      diffT := fun x y t ht ↦ by
        have heq : (fun a ↦ h3Coord (fun p : H3Point ↦ p.r) x y a) =ᶠ[nhds t] id := by
          filter_upwards [Ioi_mem_nhds ht] with a ha
          have ha_pos : 0 < a := ha
          simp [h3Coord, ha_pos]
        exact heq.differentiableAt_iff.mpr differentiableAt_id
      diff2X := fun x y t ht ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p : H3Point ↦ p.r) b y t) a) =
            fun _ ↦ 0 := by
          ext a; exact hdx a y t ht
        rw [heq]; exact differentiableAt_const 0
      diff2Y := fun x y t ht ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p : H3Point ↦ p.r) x b t) a) =
            fun _ ↦ 0 := by
          ext a; exact hdy x a t ht
        rw [heq]; exact differentiableAt_const 0
      diff2T := fun x y t ht ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p : H3Point ↦ p.r) x y b) a) =ᶠ[nhds t]
            fun _ ↦ 1 := by
          filter_upwards [Ioi_mem_nhds ht] with a ha; exact hdt x y a ha
        exact heq.differentiableAt_iff.mpr (differentiableAt_const 1)
      contVal := ((continuous_snd.comp continuous_snd).continuousOn).congr fun q hq ↦ by
        have hq_pos : 0 < q.2.2 := hq
        simp [h3Coord, hq_pos]
      contDX := (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ hdx q.1 q.2.1 q.2.2 hq
      contDY := (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ hdy q.1 q.2.1 q.2.2 hq
      contDT := (continuousOn_const (c := (1 : ℝ))).congr fun q hq ↦ hdt q.1 q.2.1 q.2.2 hq
      contD2X := (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p : H3Point ↦ p.r) b q.2.1 q.2.2) a) =
            fun _ ↦ 0 := by
          ext a; exact hdx a q.2.1 q.2.2 hq
        simp [heq]
      contD2Y := (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p : H3Point ↦ p.r) q.1 b q.2.2) a) =
            fun _ ↦ 0 := by
          ext a; exact hdy q.1 a q.2.2 hq
        simp [heq]
      contD2T := (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ by
        have heq : (fun a ↦ deriv (fun b ↦ h3Coord (fun p : H3Point ↦ p.r) q.1 q.2.1 b) a) =ᶠ[
            nhds q.2.2] fun _ ↦ 1 := by
          filter_upwards [Ioi_mem_nhds hq] with a ha; exact hdt q.1 q.2.1 a ha
        rw [heq.deriv_eq]; simp }

/-- **Unconditional McKean Bottom-of-Spectrum Theorem on $\mathbb{H}^3$**:
for every $u \in C^2(\mathbb{H}^3)$ vanishing on the boundary of a coordinate box `B : H3Box`,
$$\int_B u^2 \, \mathrm{dvol}_{\mathbb{H}^3}
  \le \int_B (\Delta_{\mathbb{H}^3} u)\, u \, \mathrm{dvol}_{\mathbb{H}^3}.$$ -/
theorem h3McKean_spectral_gap (B : H3Box) {u : H3Point → ℝ}
    (hu : IsH3C2 u) (hvan : VanishesOnH3BoxBoundary B u) :
    h3BoxIntegral B (fun p ↦ u p ^ 2) ≤
      h3BoxIntegral B (fun p ↦ h3Laplacian u p * u p) := by
  have heig : ∀ p : H3Point, h3Laplacian (fun q ↦ q.r) p = 1 * p.r := fun p ↦ by
    have h1 := h3Laplacian_t_rpow 1 p
    have hfun : (fun q : H3Point ↦ q.r ^ (1 : ℝ)) = fun q ↦ q.r := by ext q; simp
    rw [hfun] at h1
    rw [h1, Real.rpow_one]; ring
  simpa using h3GroundState_rayleigh_ge B isH3C2_r (fun p ↦ p.hr) heig hu hvan

end Papers.arxiv_1205_4416
