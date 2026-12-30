/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.HyperbolicSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Patterson–Sullivan Theory, Busemann Cocycle, and Poincaré Series on $\mathbb{H}^3$

Formalizes the foundational $\mathbb{H}^3$ hyperbolic spectral-theoretic objects:
- Upper half-space Poisson kernel `h3PoissonKernel` and Busemann cocycle `h3Busemann`
  (both at finite boundary points $\xi \in \mathbb{C}$ and at $\infty$),
- Cocycle identity and the sharp Lipschitz bound
  $|\beta_\xi(p_1, p_2)| \le d_{\mathbb{H}^3}(p_1, p_2)$,
- Partial Poincaré series `poincarePartial` and Chebyshev orbital-counting bounds, and
- Bisector / two-sided $\mathbb{H}^3$-ball sandwich bounds for $g_1 \gamma g_2$.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-- Upper half-space Poisson kernel $P(p, \xi) = \frac{r}{\|z - \xi\|^2 + r^2}$ at $p = (z, r)$
and $\xi \in \mathbb{C}$. -/
@[expose] noncomputable def h3PoissonKernel (p : H3Point) (ξ : ℂ) : ℝ :=
  p.r / (‖p.z - ξ‖ ^ 2 + p.r ^ 2)

theorem h3PoissonKernel_pos (p : H3Point) (ξ : ℂ) : 0 < h3PoissonKernel p ξ := by
  unfold h3PoissonKernel
  have hr : 0 < p.r := p.hr
  positivity

/-- Busemann cocycle $\beta_\xi(p_1, p_2) = \log \frac{P(p_2, \xi)}{P(p_1, \xi)}$ at
$\xi \in \mathbb{C}$. -/
@[expose] noncomputable def h3Busemann (ξ : ℂ) (p₁ p₂ : H3Point) : ℝ :=
  Real.log (h3PoissonKernel p₂ ξ / h3PoissonKernel p₁ ξ)

theorem h3Busemann_self (ξ : ℂ) (p : H3Point) : h3Busemann ξ p p = 0 := by
  unfold h3Busemann
  rw [div_self (h3PoissonKernel_pos p ξ).ne', Real.log_one]

theorem h3Busemann_antisymm (ξ : ℂ) (p₁ p₂ : H3Point) :
    h3Busemann ξ p₁ p₂ = -h3Busemann ξ p₂ p₁ := by
  unfold h3Busemann
  have h1 := (h3PoissonKernel_pos p₁ ξ).ne'
  have h2 := (h3PoissonKernel_pos p₂ ξ).ne'
  rw [← Real.log_inv, inv_div]

theorem h3Busemann_cocycle (ξ : ℂ) (p₁ p₂ p₃ : H3Point) :
    h3Busemann ξ p₁ p₃ = h3Busemann ξ p₁ p₂ + h3Busemann ξ p₂ p₃ := by
  unfold h3Busemann
  have h1 := h3PoissonKernel_pos p₁ ξ
  have h2 := h3PoissonKernel_pos p₂ ξ
  have h3 := h3PoissonKernel_pos p₃ ξ
  rw [← Real.log_mul (div_pos h2 h1).ne' (div_pos h3 h2).ne']
  congr 1
  field_simp

/-- Busemann cocycle at $\infty$: $\beta_\infty(p_1, p_2) = \log(r_2 / r_1)$. -/
@[expose] noncomputable def h3BusemannInf (p₁ p₂ : H3Point) : ℝ :=
  Real.log (p₂.r / p₁.r)

theorem h3BusemannInf_self (p : H3Point) : h3BusemannInf p p = 0 := by
  unfold h3BusemannInf
  rw [div_self p.hr.ne', Real.log_one]

theorem h3BusemannInf_cocycle (p₁ p₂ p₃ : H3Point) :
    h3BusemannInf p₁ p₃ = h3BusemannInf p₁ p₂ + h3BusemannInf p₂ p₃ := by
  unfold h3BusemannInf
  have h1 := p₁.hr
  have h2 := p₂.hr
  have h3 := p₃.hr
  rw [← Real.log_mul (div_pos h2 h1).ne' (div_pos h3 h2).ne']
  congr 1
  field_simp

private lemma abs_log_le_h3Dist_of_cosh {x : ℝ} (hx : 0 < x) {p₁ p₂ : H3Point}
    (hcosh : (x + x⁻¹) / 2 ≤ h3CoshDist p₁ p₂) :
    |Real.log x| ≤ h3Dist p₁ p₂ := by
  have hcosh_eq : Real.cosh (|Real.log x|) = (x + x⁻¹) / 2 := by
    rw [Real.cosh_abs, Real.cosh_eq, Real.exp_log hx, Real.exp_neg, Real.exp_log hx]
  have hle : Real.cosh (|Real.log x|) ≤ Real.cosh (h3Dist p₁ p₂) := by
    rw [hcosh_eq, h3CoshDist_eq_cosh_h3Dist]
    exact hcosh
  exact (Real.cosh_le_cosh.mp hle) |>.trans_eq (abs_of_nonneg (h3Dist_nonneg p₁ p₂))
    |>.trans' (by rw [abs_of_nonneg (abs_nonneg _)])

theorem abs_h3BusemannInf_le_h3Dist (p₁ p₂ : H3Point) :
    |h3BusemannInf p₁ p₂| ≤ h3Dist p₁ p₂ := by
  unfold h3BusemannInf
  have hr1 : 0 < p₁.r := p₁.hr
  have hr2 : 0 < p₂.r := p₂.hr
  refine abs_log_le_h3Dist_of_cosh (div_pos hr2 hr1) ?_
  unfold h3CoshDist
  rw [Complex.normSq_eq_norm_sq]
  have hz_nn : 0 ≤ ‖p₁.z - p₂.z‖ ^ 2 := sq_nonneg _
  have h1 : (p₂.r / p₁.r + (p₂.r / p₁.r)⁻¹) / 2 =
      1 + (p₁.r - p₂.r) ^ 2 / (2 * p₁.r * p₂.r) := by
    field_simp
    ring
  rw [h1]
  gcongr
  linarith

/-- Sharp Lipschitz bound $|\beta_\xi(p_1, p_2)| \le d_{\mathbb{H}^3}(p_1, p_2)$ for every
boundary point $\xi \in \mathbb{C}$. -/
theorem abs_h3Busemann_le_h3Dist (ξ : ℂ) (p₁ p₂ : H3Point) :
    |h3Busemann ξ p₁ p₂| ≤ h3Dist p₁ p₂ := by
  unfold h3Busemann
  have hP1 := h3PoissonKernel_pos p₁ ξ
  have hP2 := h3PoissonKernel_pos p₂ ξ
  refine abs_log_le_h3Dist_of_cosh (div_pos hP2 hP1) ?_
  let u₁ : ℝ := ‖p₁.z - ξ‖
  let u₂ : ℝ := ‖p₂.z - ξ‖
  let a₁ : ℝ := u₁ ^ 2 + p₁.r ^ 2
  let a₂ : ℝ := u₂ ^ 2 + p₂.r ^ 2
  have hr1 : 0 < p₁.r := p₁.hr
  have hr2 : 0 < p₂.r := p₂.hr
  have ha1 : 0 < a₁ := by dsimp [a₁]; positivity
  have ha2 : 0 < a₂ := by dsimp [a₂]; positivity
  have hlagrange :
      (p₁.r * a₂ - p₂.r * a₁) ^ 2 ≤ a₁ * a₂ * ((u₁ - u₂) ^ 2 + (p₁.r - p₂.r) ^ 2) := by
    have hid : a₁ * a₂ * ((u₁ - u₂) ^ 2 + (p₁.r - p₂.r) ^ 2) -
        (p₁.r * a₂ - p₂.r * a₁) ^ 2 = (u₁ * a₂ - u₂ * a₁) ^ 2 := by
      dsimp only [a₁, a₂]
      ring
    linarith [sq_nonneg (u₁ * a₂ - u₂ * a₁)]
  have htri : (u₁ - u₂) ^ 2 ≤ ‖p₁.z - p₂.z‖ ^ 2 := by
    have h1 : |u₁ - u₂| ≤ ‖(p₁.z - ξ) - (p₂.z - ξ)‖ := abs_norm_sub_norm_le _ _
    have h2 : (p₁.z - ξ) - (p₂.z - ξ) = p₁.z - p₂.z := by ring
    rw [h2] at h1
    calc (u₁ - u₂) ^ 2 = |u₁ - u₂| ^ 2 := (sq_abs _).symm
      _ ≤ ‖p₁.z - p₂.z‖ ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (u₁ - u₂), norm_nonneg (p₁.z - p₂.z)]) h1
  have hstep1 :
      (h3PoissonKernel p₂ ξ / h3PoissonKernel p₁ ξ +
        (h3PoissonKernel p₂ ξ / h3PoissonKernel p₁ ξ)⁻¹) / 2 - 1 =
      (p₁.r * a₂ - p₂.r * a₁) ^ 2 / (2 * p₁.r * p₂.r * a₁ * a₂) := by
    unfold h3PoissonKernel
    dsimp only [a₁, a₂, u₁, u₂]
    field_simp
    ring
  have hstep2 :
      (p₁.r * a₂ - p₂.r * a₁) ^ 2 / (2 * p₁.r * p₂.r * a₁ * a₂) ≤
      ((u₁ - u₂) ^ 2 + (p₁.r - p₂.r) ^ 2) / (2 * p₁.r * p₂.r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (p₁.r * a₂ - p₂.r * a₁) ^ 2 * (2 * p₁.r * p₂.r)
        ≤ (a₁ * a₂ * ((u₁ - u₂) ^ 2 + (p₁.r - p₂.r) ^ 2)) * (2 * p₁.r * p₂.r) :=
          mul_le_mul_of_nonneg_right hlagrange (by positivity)
      _ = ((u₁ - u₂) ^ 2 + (p₁.r - p₂.r) ^ 2) * (2 * p₁.r * p₂.r * a₁ * a₂) := by ring
  have hstep3 :
      ((u₁ - u₂) ^ 2 + (p₁.r - p₂.r) ^ 2) / (2 * p₁.r * p₂.r) ≤
      (‖p₁.z - p₂.z‖ ^ 2 + (p₁.r - p₂.r) ^ 2) / (2 * p₁.r * p₂.r) := by
    gcongr
  unfold h3CoshDist
  rw [Complex.normSq_eq_norm_sq]
  linarith

/-- Partial Poincaré series $P_F(s) = \sum_{\gamma \in F} e^{-s \, d(\gamma o, o)}$ for a
finite subset $F \subset \mathrm{SL}_2(\mathbb{C})$. -/
@[expose] noncomputable def poincarePartial
    (F : Finset (SpecialLinearGroup (Fin 2) ℂ)) (s : ℝ) : ℝ :=
  ∑ γ ∈ F, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint)

theorem poincarePartial_nonneg (F : Finset (SpecialLinearGroup (Fin 2) ℂ)) (s : ℝ) :
    0 ≤ poincarePartial F s :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

theorem poincarePartial_antitone (F : Finset (SpecialLinearGroup (Fin 2) ℂ))
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    poincarePartial F s₂ ≤ poincarePartial F s₁ := by
  refine Finset.sum_le_sum fun γ _ ↦ Real.exp_le_exp.mpr ?_
  have hd : 0 ≤ h3Dist (h3Act γ h3Basepoint) h3Basepoint := h3Dist_nonneg _ _
  nlinarith

/-- Chebyshev / Markov orbital-counting upper bound: for any $s \ge 0$ and $R \in \mathbb{R}$,
$\#\{\gamma \in F \mid d(\gamma o, o) \le R\} \le e^{s R} P_F(s)$. -/
theorem h3BallCard_le_exp_mul_poincarePartial
    (F : Finset (SpecialLinearGroup (Fin 2) ℂ)) {s : ℝ} (hs : 0 ≤ s) (R : ℝ) :
    ((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R)).card : ℝ) ≤
      Real.exp (s * R) * poincarePartial F s := by
  let B := F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R)
  have h1 : (B.card : ℝ) * Real.exp (-s * R) ≤
      ∑ g ∈ B, Real.exp (-s * h3Dist (h3Act g h3Basepoint) h3Basepoint) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun g hg ↦ Real.exp_le_exp.mpr ?_
    have hR := (Finset.mem_filter.mp hg).2
    nlinarith
  have h2 : ∑ g ∈ B, Real.exp (-s * h3Dist (h3Act g h3Basepoint) h3Basepoint) ≤
      poincarePartial F s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ (Real.exp_pos _).le)
  have h3 : (B.card : ℝ) * Real.exp (-s * R) ≤ poincarePartial F s := h1.trans h2
  calc (B.card : ℝ)
      = (B.card : ℝ) * Real.exp (-s * R) * Real.exp (s * R) := by
        rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ poincarePartial F s * Real.exp (s * R) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp (s * R) * poincarePartial F s := mul_comm _ _

/-- **Two-sided bisector $\mathbb{H}^3$-ball sandwich**: for any $g_1, g_2, \gamma \in
\mathrm{SL}_2(\mathbb{C})$, $d(g_1 \gamma g_2 o, o)$ differs from $d(\gamma o, o)$ by at most
$d(g_1 o, o) + d(g_2 o, o)$, yielding lower and upper $\mathbb{H}^3$-ball count inclusions. -/
theorem abs_h3Dist_sandwich_sub_le (g₁ γ g₂ : SpecialLinearGroup (Fin 2) ℂ) :
    |h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint -
        h3Dist (h3Act γ h3Basepoint) h3Basepoint| ≤
      h3Dist (h3Act g₁ h3Basepoint) h3Basepoint +
        h3Dist (h3Act g₂ h3Basepoint) h3Basepoint := by
  have h1a : h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤
      h3Dist (h3Act (g₁ * γ) h3Basepoint) h3Basepoint +
        h3Dist (h3Act g₂ h3Basepoint) h3Basepoint := h3Dist_basepoint_mul_le (g₁ * γ) g₂
  have h1b : h3Dist (h3Act (g₁ * γ) h3Basepoint) h3Basepoint ≤
      h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint +
        h3Dist (h3Act g₂ h3Basepoint) h3Basepoint := by
    have hmul := h3Dist_basepoint_mul_le (g₁ * γ * g₂) g₂⁻¹
    rw [mul_assoc, mul_inv_cancel, mul_one, h3Dist_basepoint_inv] at hmul
    exact hmul
  have h2 := abs_le.mp (abs_h3Dist_basepoint_mul_sub_le g₁ γ)
  rw [abs_le]
  constructor <;> linarith

theorem bisector_h3BallCard_bounds
    (F : Finset (SpecialLinearGroup (Fin 2) ℂ))
    (g₁ g₂ : SpecialLinearGroup (Fin 2) ℂ) (R : ℝ) :
    let r₁₂ : ℝ := h3Dist (h3Act g₁ h3Basepoint) h3Basepoint +
      h3Dist (h3Act g₂ h3Basepoint) h3Basepoint
    (F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R - r₁₂)).card ≤
      (F.filter (fun γ ↦ h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤ R)).card ∧
    (F.filter (fun γ ↦ h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤ R)).card ≤
      (F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R + r₁₂)).card := by
  intro r₁₂
  constructor
  · refine Finset.card_le_card fun γ hγ ↦ ?_
    obtain ⟨hγF, hle⟩ := Finset.mem_filter.mp hγ
    refine Finset.mem_filter.mpr ⟨hγF, ?_⟩
    have hdiff := (abs_le.mp (abs_h3Dist_sandwich_sub_le g₁ γ g₂)).2
    linarith
  · refine Finset.card_le_card fun γ hγ ↦ ?_
    obtain ⟨hγF, hle⟩ := Finset.mem_filter.mp hγ
    refine Finset.mem_filter.mpr ⟨hγF, ?_⟩
    have hdiff := (abs_le.mp (abs_h3Dist_sandwich_sub_le g₁ γ g₂)).1
    linarith

/-- Möbius action of $g \in \mathrm{SL}_2(\mathbb{C})$ on $\xi \in \mathbb{C}$
(away from the pole $c \xi + d = 0$). -/
@[expose] noncomputable def mobiusAct (g : SpecialLinearGroup (Fin 2) ℂ) (ξ : ℂ) : ℂ :=
  (g.val 0 0 * ξ + g.val 0 1) / (g.val 1 0 * ξ + g.val 1 1)

/-- **$\mathrm{SL}_2(\mathbb{C})$-equivariance of the upper half-space Poisson kernel**:
$P(g \cdot p, g \cdot \xi) = |c \xi + d|^2 P(p, \xi)$ whenever $c \xi + d \ne 0$. -/
theorem h3PoissonKernel_h3Act (g : SpecialLinearGroup (Fin 2) ℂ) (p : H3Point) {ξ : ℂ}
    (hξ : g.val 1 0 * ξ + g.val 1 1 ≠ 0) :
    h3PoissonKernel (h3Act g p) (mobiusAct g ξ) =
      Complex.normSq (g.val 1 0 * ξ + g.val 1 1) * h3PoissonKernel p ξ := by
  let a := g.val 0 0
  let b := g.val 0 1
  let c := g.val 1 0
  let d := g.val 1 1
  have hdet : a * d - b * c = 1 := by
    have h := g.prop
    rw [Matrix.det_fin_two] at h
    exact h
  let D := h3Denom g p
  have hD_pos : 0 < D := h3Denom_pos g p
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  let w : ℂ := starRingEnd ℂ (c * p.z + d) * (p.z - ξ) + starRingEnd ℂ c * (p.r ^ 2 : ℂ)
  have hdiff : (h3Act g p).z - mobiusAct g ξ = w / ((D : ℂ) * (c * ξ + d)) := by
    dsimp only [h3Act, mobiusAct, D, w, a, b, c, d]
    rw [div_sub_div _ _ hD_ne hξ]
    congr 1
    have hD_eq : (D : ℂ) =
        (c * p.z + d) * starRingEnd ℂ (c * p.z + d) +
          c * starRingEnd ℂ c * (p.r ^ 2 : ℂ) := by
      dsimp only [D, h3Denom, a, b, c, d]
      push_cast
      rw [Complex.mul_conj, Complex.mul_conj]
    rw [hD_eq]
    have halg :
        ((a * p.z + b) * starRingEnd ℂ (c * p.z + d) +
            a * starRingEnd ℂ c * (p.r : ℂ) ^ 2) * (c * ξ + d) -
          (a * ξ + b) * ((c * p.z + d) * starRingEnd ℂ (c * p.z + d) +
            c * starRingEnd ℂ c * (p.r : ℂ) ^ 2) =
        starRingEnd ℂ (c * p.z + d) * (p.z - ξ) + starRingEnd ℂ c * (p.r : ℂ) ^ 2 := by
      have h1 :
          ((a * p.z + b) * starRingEnd ℂ (c * p.z + d) +
              a * starRingEnd ℂ c * (p.r : ℂ) ^ 2) * (c * ξ + d) -
            (a * ξ + b) * ((c * p.z + d) * starRingEnd ℂ (c * p.z + d) +
              c * starRingEnd ℂ c * (p.r : ℂ) ^ 2) =
          (starRingEnd ℂ (c * p.z + d) * (p.z - ξ) +
            starRingEnd ℂ c * (p.r : ℂ) ^ 2) * (a * d - b * c) := by ring
      rw [h1, hdet, mul_one]
    rw [mul_comm _ (g.val 0 0 * ξ + g.val 0 1)]
    exact halg
  have hnorm_id :
      Complex.normSq w + p.r ^ 2 * Complex.normSq (c * ξ + d) =
        D * (Complex.normSq (p.z - ξ) + p.r ^ 2) := by
    have hc_eq :
        w * starRingEnd ℂ w +
          (p.r ^ 2 : ℂ) * ((c * ξ + d) * starRingEnd ℂ (c * ξ + d)) =
        (D : ℂ) * ((p.z - ξ) * starRingEnd ℂ (p.z - ξ) + (p.r ^ 2 : ℂ)) := by
      have hD_eq : (D : ℂ) = (c * p.z + d) * starRingEnd ℂ (c * p.z + d) +
          c * starRingEnd ℂ c * (p.r ^ 2 : ℂ) := by
        dsimp only [D, h3Denom, a, b, c, d]
        push_cast
        rw [Complex.mul_conj, Complex.mul_conj]
      rw [hD_eq]
      dsimp only [w]
      simp only [map_add, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        Complex.conj_ofReal, map_pow]
      ring
    have hre := congrArg Complex.re hc_eq
    simpa only [Complex.add_re, Complex.mul_conj, Complex.ofReal_re,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add] using hre
  unfold h3PoissonKernel
  rw [hdiff]
  dsimp only [h3Act]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal]
  have hcξ_pos : 0 < Complex.normSq (c * ξ + d) := Complex.normSq_pos.mpr hξ
  have hden_pos : 0 < Complex.normSq (p.z - ξ) + p.r ^ 2 := by
    have := p.hr
    have := Complex.normSq_nonneg (p.z - ξ)
    positivity
  calc (p.r / D) / (Complex.normSq w / (D * D * Complex.normSq (c * ξ + d)) + (p.r / D) ^ 2)
      = (p.r * D * Complex.normSq (c * ξ + d)) /
          (Complex.normSq w + p.r ^ 2 * Complex.normSq (c * ξ + d)) := by
        field_simp [hD_pos.ne', hcξ_pos.ne']
    _ = (p.r * D * Complex.normSq (c * ξ + d)) /
          (D * (Complex.normSq (p.z - ξ) + p.r ^ 2)) := by rw [hnorm_id]
    _ = Complex.normSq (c * ξ + d) * (p.r / (Complex.normSq (p.z - ξ) + p.r ^ 2)) := by
        field_simp [hD_pos.ne', hden_pos.ne']

/-- **$\mathrm{SL}_2(\mathbb{C})$-invariance of the Busemann cocycle**:
$\beta_{g \cdot \xi}(g \cdot p_1, g \cdot p_2) = \beta_\xi(p_1, p_2)$ whenever
$c \xi + d \ne 0$. -/
theorem h3Busemann_h3Act (g : SpecialLinearGroup (Fin 2) ℂ) (p₁ p₂ : H3Point) {ξ : ℂ}
    (hξ : g.val 1 0 * ξ + g.val 1 1 ≠ 0) :
    h3Busemann (mobiusAct g ξ) (h3Act g p₁) (h3Act g p₂) = h3Busemann ξ p₁ p₂ := by
  unfold h3Busemann
  rw [h3PoissonKernel_h3Act g p₁ hξ, h3PoissonKernel_h3Act g p₂ hξ]
  have hcs : Complex.normSq (g.val 1 0 * ξ + g.val 1 1) ≠ 0 :=
    (Complex.normSq_pos.mpr hξ).ne'
  rw [mul_div_mul_left _ _ hcs]

/-- **Patterson–Sullivan Harnack inequality** for the Poincaré series at a shifted basepoint
$p \in \mathbb{H}^3$: for any $s \ge 0$,
$$e^{-s \, d(p, o)} P_F(s) \le \sum_{\gamma \in F} e^{-s \, d(p, \gamma o)}
  \le e^{s \, d(p, o)} P_F(s).$$ -/
theorem patterson_harnack (F : Finset (SpecialLinearGroup (Fin 2) ℂ))
    (p : H3Point) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s * h3Dist p h3Basepoint) * poincarePartial F s ≤
      ∑ γ ∈ F, Real.exp (-s * h3Dist p (h3Act γ h3Basepoint)) ∧
    ∑ γ ∈ F, Real.exp (-s * h3Dist p (h3Act γ h3Basepoint)) ≤
      Real.exp (s * h3Dist p h3Basepoint) * poincarePartial F s := by
  unfold poincarePartial
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun γ _ ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri := h3Dist_triangle p h3Basepoint (h3Act γ h3Basepoint)
    have hsymm := h3Dist_symm (h3Act γ h3Basepoint) h3Basepoint
    nlinarith
  · refine Finset.sum_le_sum fun γ _ ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri := h3Dist_triangle h3Basepoint p (h3Act γ h3Basepoint)
    have hsymm1 := h3Dist_symm h3Basepoint p
    have hsymm2 := h3Dist_symm h3Basepoint (h3Act γ h3Basepoint)
    nlinarith

/-- **Annulus counting bound** on $\mathbb{H}^3$ from $\mathbb{H}^3$-ball asymptotics:
for $0 \le R_1 \le R_2$, the number of elements in $F$ with $R_1 < d(\gamma o, o) \le R_2$
is at most $C_{\mathrm{main}} (e^{\delta R_2} - e^{\delta R_1}) +
C_{\mathrm{err}} (e^{\Theta_0 R_2} + e^{\Theta_0 R_1})$. -/
theorem annulus_h3BallCard_bound
    (F : Finset (SpecialLinearGroup (Fin 2) ℂ))
    {R₁ R₂ δ Θ₀ C_main C_err : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    (hcount : ∀ r : ℝ, 0 ≤ r →
      |((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r)) :
    ((F.filter (fun g ↦
        R₁ < h3Dist (h3Act g h3Basepoint) h3Basepoint ∧
        h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R₂)).card : ℝ) ≤
      C_main * (Real.exp (δ * R₂) - Real.exp (δ * R₁)) +
        C_err * (Real.exp (Θ₀ * R₂) + Real.exp (Θ₀ * R₁)) := by
  let B₂ := F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R₂)
  let B₁ := F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R₁)
  let A := F.filter (fun g ↦
    R₁ < h3Dist (h3Act g h3Basepoint) h3Basepoint ∧
    h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R₂)
  have hsub : B₁ ⊆ B₂ := fun g hg ↦ by
    obtain ⟨hgF, hle⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨hgF, hle.trans hR₁₂⟩
  have hA_eq : A = B₂ \ B₁ := by
    ext g
    simp only [A, B₂, B₁, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hgF, hlt, hle⟩
      exact ⟨⟨hgF, hle⟩, fun h ↦ not_le.mpr hlt h.2⟩
    · rintro ⟨⟨hgF, hle⟩, hn⟩
      refine ⟨hgF, ?_, hle⟩
      by_contra hle1
      push Not at hle1
      exact hn ⟨hgF, hle1⟩
  have hcard : (A.card : ℝ) = (B₂.card : ℝ) - (B₁.card : ℝ) := by
    rw [hA_eq, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have hc2 := (abs_le.mp (hcount R₂ (hR₁.trans hR₁₂))).2
  have hc1 := (abs_le.mp (hcount R₁ hR₁)).1
  linarith

/-- **Effective bisector-ball error bound** from $\mathbb{H}^3$-ball asymptotics:
for $g_1, g_2 \in \mathrm{SL}_2(\mathbb{C})$ with $d(g_1 o, o) + d(g_2 o, o) \le \eta \le 1$ and
$\eta \le R$, the bisector ball count $\#\{\gamma \in F \mid d(g_1 \gamma g_2 o, o) \le R\}$
satisfies
$$|\#\{\gamma \in F \mid d(g_1 \gamma g_2 o, o) \le R\} - C_{\mathrm{main}} e^{\delta R}|
  \le C_{\mathrm{main}} \delta e^{\delta} \eta e^{\delta R} +
      C_{\mathrm{err}} e^{\Theta_0 (R + 1)}$$
for $\delta \ge 0, \Theta_0 \ge 0, C_{\mathrm{main}} \ge 0$. -/
theorem bisector_h3BallCard_error_bound
    (F : Finset (SpecialLinearGroup (Fin 2) ℂ))
    (g₁ g₂ : SpecialLinearGroup (Fin 2) ℂ)
    {R η δ Θ₀ C_main C_err : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηR : η ≤ R)
    (hδ0 : 0 ≤ δ) (hΘ0 : 0 ≤ Θ₀) (hC_main : 0 ≤ C_main)
    (hg₁₂ : h3Dist (h3Act g₁ h3Basepoint) h3Basepoint +
      h3Dist (h3Act g₂ h3Basepoint) h3Basepoint ≤ η)
    (hcount : ∀ r : ℝ, 0 ≤ r →
      |((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r)) :
    |((F.filter (fun γ ↦
        h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤ R)).card : ℝ) -
      C_main * Real.exp (δ * R)| ≤
      C_main * δ * Real.exp δ * η * Real.exp (δ * R) +
        C_err * Real.exp (Θ₀ * (R + 1)) := by
  have hsand := bisector_h3BallCard_bounds F g₁ g₂ R
  let r₁₂ : ℝ := h3Dist (h3Act g₁ h3Basepoint) h3Basepoint +
    h3Dist (h3Act g₂ h3Basepoint) h3Basepoint
  have hr₁₂_nn : 0 ≤ r₁₂ := add_nonneg (h3Dist_nonneg _ _) (h3Dist_nonneg _ _)
  have hR_sub : 0 ≤ R - η := by linarith
  have hR_add : 0 ≤ R + η := by linarith
  have hlow_sub : (F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R - η)).card ≤
      (F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R - r₁₂)).card := by
    refine Finset.card_le_card fun γ hγ ↦ ?_
    obtain ⟨hγF, hle⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr ⟨hγF, by linarith⟩
  have hup_add : (F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R + r₁₂)).card ≤
      (F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R + η)).card := by
    refine Finset.card_le_card fun γ hγ ↦ ?_
    obtain ⟨hγF, hle⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr ⟨hγF, by linarith⟩
  have hlow_real :
      ((F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R - η)).card : ℝ) ≤
      ((F.filter (fun γ ↦
        h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤ R)).card : ℝ) := by
    exact_mod_cast hlow_sub.trans hsand.1
  have hup_real :
      ((F.filter (fun γ ↦
        h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤ R)).card : ℝ) ≤
      ((F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R + η)).card : ℝ) := by
    exact_mod_cast hsand.2.trans hup_add
  have hc_sub := (abs_le.mp (hcount (R - η) hR_sub)).1
  have hc_add := (abs_le.mp (hcount (R + η) hR_add)).2
  have hexp_up : Real.exp (δ * (R + η)) - Real.exp (δ * R) ≤
      δ * Real.exp δ * η * Real.exp (δ * R) := by
    have h1 : Real.exp (δ * η) - 1 ≤ δ * η * Real.exp (δ * η) := by
      have h := Real.add_one_le_exp (-(δ * η))
      have hpos : 0 < Real.exp (δ * η) := Real.exp_pos _
      have hmul : (-(δ * η) + 1) * Real.exp (δ * η) ≤ Real.exp (-(δ * η)) * Real.exp (δ * η) :=
        mul_le_mul_of_nonneg_right h hpos.le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have h2 : Real.exp (δ * η) ≤ Real.exp δ := Real.exp_le_exp.mpr (by nlinarith)
    have h3 : Real.exp (δ * (R + η)) - Real.exp (δ * R) =
        (Real.exp (δ * η) - 1) * Real.exp (δ * R) := by
      rw [mul_add, Real.exp_add]
      ring
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc Real.exp (δ * η) - 1
        ≤ δ * η * Real.exp (δ * η) := h1
      _ ≤ δ * η * Real.exp δ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hδ0 hη0)
      _ = δ * Real.exp δ * η := by ring
  have hexp_low : Real.exp (δ * R) - Real.exp (δ * (R - η)) ≤
      δ * Real.exp δ * η * Real.exp (δ * R) := by
    have h1 : 1 - Real.exp (-(δ * η)) ≤ δ * η := by
      have h := Real.add_one_le_exp (-(δ * η))
      linarith
    have h2 : Real.exp (δ * R) - Real.exp (δ * (R - η)) =
        (1 - Real.exp (-(δ * η))) * Real.exp (δ * R) := by
      rw [show δ * (R - η) = -(δ * η) + δ * R by ring, Real.exp_add]
      ring
    have h3 : 1 ≤ Real.exp δ := Real.one_le_exp hδ0
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc 1 - Real.exp (-(δ * η))
        ≤ δ * η := h1
      _ = δ * 1 * η := by ring
      _ ≤ δ * Real.exp δ * η := by gcongr
  have hΘ_sub : C_err * Real.exp (Θ₀ * (R - η)) ≤ C_err * Real.exp (Θ₀ * (R + 1)) := by
    have hexp_le : Real.exp (Θ₀ * (R - η)) ≤ Real.exp (Θ₀ * (R + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    -- Wait: what if C_err < 0? Actually hcount gives 0 ≤ |...| ≤ C_err * exp(...), so 0 ≤ C_err!
    have hC_err : 0 ≤ C_err := by
      have h0 := (abs_nonneg _).trans (hcount 0 le_rfl)
      simpa using h0
    exact mul_le_mul_of_nonneg_left hexp_le hC_err
  have hΘ_add : C_err * Real.exp (Θ₀ * (R + η)) ≤ C_err * Real.exp (Θ₀ * (R + 1)) := by
    have hexp_le : Real.exp (Θ₀ * (R + η)) ≤ Real.exp (Θ₀ * (R + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hC_err : 0 ≤ C_err := by
      have h0 := (abs_nonneg _).trans (hcount 0 le_rfl)
      simpa using h0
    exact mul_le_mul_of_nonneg_left hexp_le hC_err
  rw [abs_le]
  constructor
  · have hmul : C_main * (Real.exp (δ * R) - Real.exp (δ * (R - η))) ≤
        C_main * (δ * Real.exp δ * η * Real.exp (δ * R)) :=
      mul_le_mul_of_nonneg_left hexp_low hC_main
    linarith
  · have hmul : C_main * (Real.exp (δ * (R + η)) - Real.exp (δ * R)) ≤
        C_main * (δ * Real.exp δ * η * Real.exp (δ * R)) :=
      mul_le_mul_of_nonneg_left hexp_up hC_main
    linarith

private lemma geom_sum_exp_neg_le {α : ℝ} (hα : 0 < α) (K : ℕ) :
    ∑ k ∈ Finset.range K, Real.exp (-α * (k : ℝ)) ≤ 1 / (1 - Real.exp (-α)) := by
  have hr_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hne : Real.exp (-α) ≠ 1 := hr_lt.ne
  have h1_pos : 0 < 1 - Real.exp (-α) := by linarith
  have hpow : ∑ k ∈ Finset.range K, Real.exp (-α * (k : ℝ)) =
      ∑ k ∈ Finset.range K, (Real.exp (-α)) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [hpow, geom_sum_eq hne]
  have hnum : Real.exp (-α) ^ K - 1 ≤ 0 := by
    have : Real.exp (-α) ^ K ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hr_lt.le
    linarith
  have hneg : (Real.exp (-α) ^ K - 1) / (Real.exp (-α) - 1) =
      (1 - Real.exp (-α) ^ K) / (1 - Real.exp (-α)) := by
    field_simp [(by linarith : Real.exp (-α) - 1 ≠ 0), h1_pos.ne']
    ring
  rw [hneg]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-α)).le K]) h1_pos.le

/-- **Uniform Poincaré series convergence above $\delta$** (`s > δ`):
given $\mathbb{H}^3$-ball asymptotics `|card(B_r) - C_main * exp (δ * r)| ≤ C_err * exp (Θ₀ * r)`
with `0 ≤ Θ₀ < δ` on a finite subset $F \subseteq B_K(o)$, `poincarePartial F s` is bounded
uniformly in $K$ and $F$:
$$P_F(s) \le C_{\mathrm{main}} + C_{\mathrm{err}}
  + \frac{C_{\mathrm{main}} e^\delta}{1 - e^{-(s - \delta)}}
  + \frac{2 C_{\mathrm{err}} e^{\Theta_0}}{1 - e^{-(s - \Theta_0)}}.$$ -/
theorem poincarePartial_upper_of_hcount
    (F : Finset (SpecialLinearGroup (Fin 2) ℂ)) (K : ℕ)
    {s δ Θ₀ C_main C_err : ℝ}
    (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ < δ) (hδs : δ < s)
    (hC_main : 0 ≤ C_main)
    (hsupp : ∀ γ ∈ F, h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ (K : ℝ))
    (hcount : ∀ r : ℝ, 0 ≤ r →
      |((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r)) :
    poincarePartial F s ≤
      (C_main + C_err) +
        C_main * Real.exp δ / (1 - Real.exp (-(s - δ))) +
        2 * C_err * Real.exp Θ₀ / (1 - Real.exp (-(s - Θ₀))) := by
  have hs0 : 0 ≤ s := by linarith
  have hC_err : 0 ≤ C_err := by
    have h0 := (abs_nonneg _).trans (hcount 0 le_rfl)
    simpa using h0
  let B₀ := F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ 0)
  let A : ℕ → Finset (SpecialLinearGroup (Fin 2) ℂ) := fun k ↦
    F.filter (fun g ↦
      (k : ℝ) < h3Dist (h3Act g h3Basepoint) h3Basepoint ∧
      h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ ((k + 1 : ℕ) : ℝ))
  have hpart : F ⊆ B₀ ∪ (Finset.range K).biUnion A := by
    intro g hg
    have hd_nn : 0 ≤ h3Dist (h3Act g h3Basepoint) h3Basepoint := h3Dist_nonneg _ _
    have hd_le : h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ (K : ℝ) := hsupp g hg
    by_cases h0 : h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg, h0⟩)
    · push Not at h0
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      let k : ℕ := Nat.ceil (h3Dist (h3Act g h3Basepoint) h3Basepoint) - 1
      have hceil_pos : 1 ≤ Nat.ceil (h3Dist (h3Act g h3Basepoint) h3Basepoint) :=
        Nat.succ_le_of_lt (Nat.ceil_pos.mpr h0)
      have hk_lt : k < K := by
        have hceil_le : Nat.ceil (h3Dist (h3Act g h3Basepoint) h3Basepoint) ≤ K :=
          Nat.ceil_le.mpr hd_le
        omega
      have hk_succ : k + 1 = Nat.ceil (h3Dist (h3Act g h3Basepoint) h3Basepoint) := by omega
      have hlt_k : (k : ℝ) < h3Dist (h3Act g h3Basepoint) h3Basepoint := by
        by_contra hle
        push Not at hle
        have hceil_le_k : Nat.ceil (h3Dist (h3Act g h3Basepoint) h3Basepoint) ≤ k :=
          Nat.ceil_le.mpr hle
        omega
      have hle_succ : h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ ((k + 1 : ℕ) : ℝ) := by
        rw [hk_succ]
        exact Nat.le_ceil _
      exact ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨hg, hlt_k, hle_succ⟩⟩
  have hsum_union_le : ∀ (s t : Finset (SpecialLinearGroup (Fin 2) ℂ))
      (f : SpecialLinearGroup (Fin 2) ℂ → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := fun s t f hf ↦ by
    classical
    have h1 : ∑ x ∈ s ∪ t, f x + ∑ x ∈ s ∩ t, f x = ∑ x ∈ s, f x + ∑ x ∈ t, f x :=
      Finset.sum_union_inter
    have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith
  have hsum_biUnion_le : ∀ (S : Finset ℕ)
      (g : ℕ → Finset (SpecialLinearGroup (Fin 2) ℂ))
      (f : SpecialLinearGroup (Fin 2) ℂ → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x ∈ S.biUnion g, f x ≤ ∑ k ∈ S, ∑ x ∈ g k, f x := fun S g f hf ↦ by
    classical
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (hsum_union_le _ _ f hf).trans (by linarith)
  have hpoinc_split : poincarePartial F s ≤
      (∑ γ ∈ B₀, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint)) +
      ∑ k ∈ Finset.range K,
        ∑ γ ∈ A k, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint) := by
    unfold poincarePartial
    calc ∑ γ ∈ F, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint)
        ≤ ∑ γ ∈ B₀ ∪ (Finset.range K).biUnion A,
            Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint) :=
          Finset.sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ ↦ (Real.exp_pos _).le)
      _ ≤ (∑ γ ∈ B₀, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint)) +
          ∑ γ ∈ (Finset.range K).biUnion A,
            Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint) :=
          hsum_union_le _ _ _ (fun _ ↦ (Real.exp_pos _).le)
      _ ≤ _ := by
          gcongr
          exact hsum_biUnion_le _ _ _ (fun _ ↦ (Real.exp_pos _).le)
  have hB0_bd : ∑ γ ∈ B₀, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint) ≤
      C_main + C_err := by
    have h1 : ∑ γ ∈ B₀, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint) ≤
        (B₀.card : ℝ) := by
      calc ∑ γ ∈ B₀, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint)
          ≤ ∑ _γ ∈ B₀, (1 : ℝ) := Finset.sum_le_sum fun γ _ ↦ by
            refine Real.exp_le_one_iff.mpr ?_
            have hd := h3Dist_nonneg (h3Act γ h3Basepoint) h3Basepoint
            nlinarith
        _ = (B₀.card : ℝ) := by simp
    have hc0 := (abs_le.mp (hcount 0 le_rfl)).2
    simp only [mul_zero, Real.exp_zero, mul_one] at hc0
    exact h1.trans (by linarith)
  have hAk_bd : ∀ k ∈ Finset.range K,
      ∑ γ ∈ A k, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint) ≤
        C_main * Real.exp δ * Real.exp (-(s - δ) * (k : ℝ)) +
        2 * C_err * Real.exp Θ₀ * Real.exp (-(s - Θ₀) * (k : ℝ)) := by
    intro k _
    have h1 : ∑ γ ∈ A k, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint) ≤
        ((A k).card : ℝ) * Real.exp (-s * (k : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun γ hγ ↦ Real.exp_le_exp.mpr ?_
      have hk_lt := (Finset.mem_filter.mp hγ).2.1
      nlinarith
    have hann := annulus_h3BallCard_bound F (R₁ := (k : ℝ)) (R₂ := ((k + 1 : ℕ) : ℝ))
      (δ := δ) (Θ₀ := Θ₀) (C_main := C_main) (C_err := C_err)
      (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) hcount
    have hcard_le : ((A k).card : ℝ) ≤
        C_main * Real.exp δ * Real.exp (δ * (k : ℝ)) +
        2 * C_err * Real.exp Θ₀ * Real.exp (Θ₀ * (k : ℝ)) := by
      have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hk1] at hann
      have hd1 : Real.exp (δ * ((k : ℝ) + 1)) - Real.exp (δ * (k : ℝ)) ≤
          Real.exp δ * Real.exp (δ * (k : ℝ)) := by
        rw [mul_add, mul_one, Real.exp_add]
        linarith [Real.exp_pos (δ * (k : ℝ))]
      have hd2 : Real.exp (Θ₀ * ((k : ℝ) + 1)) + Real.exp (Θ₀ * (k : ℝ)) ≤
          2 * Real.exp Θ₀ * Real.exp (Θ₀ * (k : ℝ)) := by
        rw [mul_add, mul_one, Real.exp_add]
        have hle : 1 ≤ Real.exp Θ₀ := Real.one_le_exp hΘ0
        have hexp_pos : 0 ≤ Real.exp (Θ₀ * (k : ℝ)) := (Real.exp_pos _).le
        nlinarith
      calc ((A k).card : ℝ)
          ≤ C_main * (Real.exp (δ * ((k : ℝ) + 1)) - Real.exp (δ * (k : ℝ))) +
              C_err * (Real.exp (Θ₀ * ((k : ℝ) + 1)) + Real.exp (Θ₀ * (k : ℝ))) := by
            simpa only [A, Nat.cast_add, Nat.cast_one] using hann
        _ ≤ C_main * (Real.exp δ * Real.exp (δ * (k : ℝ))) +
              C_err * (2 * Real.exp Θ₀ * Real.exp (Θ₀ * (k : ℝ))) := by gcongr
        _ = C_main * Real.exp δ * Real.exp (δ * (k : ℝ)) +
              2 * C_err * Real.exp Θ₀ * Real.exp (Θ₀ * (k : ℝ)) := by ring
    calc ∑ γ ∈ A k, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint)
        ≤ ((A k).card : ℝ) * Real.exp (-s * (k : ℝ)) := h1
      _ ≤ (C_main * Real.exp δ * Real.exp (δ * (k : ℝ)) +
            2 * C_err * Real.exp Θ₀ * Real.exp (Θ₀ * (k : ℝ))) * Real.exp (-s * (k : ℝ)) := by
          gcongr
      _ = C_main * Real.exp δ * Real.exp (-(s - δ) * (k : ℝ)) +
            2 * C_err * Real.exp Θ₀ * Real.exp (-(s - Θ₀) * (k : ℝ)) := by
          rw [add_mul]
          congr 1
          · rw [mul_assoc (C_main * Real.exp δ), ← Real.exp_add]
            congr 2; ring
          · rw [mul_assoc (2 * C_err * Real.exp Θ₀), ← Real.exp_add]
            congr 2; ring
  have hsum_shells :
      ∑ k ∈ Finset.range K,
        ∑ γ ∈ A k, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint) ≤
      C_main * Real.exp δ / (1 - Real.exp (-(s - δ))) +
        2 * C_err * Real.exp Θ₀ / (1 - Real.exp (-(s - Θ₀))) := by
    calc ∑ k ∈ Finset.range K,
          ∑ γ ∈ A k, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint)
        ≤ ∑ k ∈ Finset.range K,
            (C_main * Real.exp δ * Real.exp (-(s - δ) * (k : ℝ)) +
             2 * C_err * Real.exp Θ₀ * Real.exp (-(s - Θ₀) * (k : ℝ))) :=
          Finset.sum_le_sum hAk_bd
      _ = C_main * Real.exp δ * (∑ k ∈ Finset.range K, Real.exp (-(s - δ) * (k : ℝ))) +
            2 * C_err * Real.exp Θ₀ *
              (∑ k ∈ Finset.range K, Real.exp (-(s - Θ₀) * (k : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ C_main * Real.exp δ * (1 / (1 - Real.exp (-(s - δ)))) +
            2 * C_err * Real.exp Θ₀ * (1 / (1 - Real.exp (-(s - Θ₀)))) := by
          gcongr
          · exact geom_sum_exp_neg_le (by linarith) K
          · exact geom_sum_exp_neg_le (by linarith) K
      _ = C_main * Real.exp δ / (1 - Real.exp (-(s - δ))) +
            2 * C_err * Real.exp Θ₀ / (1 - Real.exp (-(s - Θ₀))) := by ring
  linarith

/-- **Poincaré series divergence at the critical exponent $s = \delta$**:
given $\mathbb{H}^3$-ball asymptotics `|card(B_r) - C_main * exp (δ * r)| ≤ C_err * exp (Θ₀ * r)`
with `0 ≤ Θ₀ < δ` and `0 < C_main`, `poincarePartial F δ` grows at least linearly in `K`:
$$P_F(\delta) \ge K \cdot C_{\mathrm{main}} (1 - e^{-\delta})
  - \frac{C_{\mathrm{err}} (e^{\Theta_0} + 1) e^{-\delta}}{1 - e^{-(\delta - \Theta_0)}}.$$ -/
theorem poincarePartial_lower_at_delta_of_hcount
    (F : Finset (SpecialLinearGroup (Fin 2) ℂ)) (K : ℕ)
    {δ Θ₀ C_main C_err : ℝ}
    (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ < δ) (_hC_main : 0 ≤ C_main)
    (hcount : ∀ r : ℝ, 0 ≤ r →
      |((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r)) :
    (K : ℝ) * C_main * (1 - Real.exp (-δ)) -
      C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) / (1 - Real.exp (-(δ - Θ₀))) ≤
      poincarePartial F δ := by
  have hδ : 0 < δ := lt_of_le_of_lt hΘ0 hΘδ
  have hC_err : 0 ≤ C_err := by
    have h0 := (abs_nonneg _).trans (hcount 0 le_rfl)
    simpa using h0
  let A : ℕ → Finset (SpecialLinearGroup (Fin 2) ℂ) := fun k ↦
    F.filter (fun g ↦
      (k : ℝ) < h3Dist (h3Act g h3Basepoint) h3Basepoint ∧
      h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ ((k + 1 : ℕ) : ℝ))
  have hsub : (Finset.range K).biUnion A ⊆ F := by
    intro g hg
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hg
    exact (Finset.mem_filter.mp hk).1
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) A := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    have h1 := (Finset.mem_filter.mp hg₁).2
    have h2 := (Finset.mem_filter.mp hg₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      linarith
    · have hk : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      linarith
  have hpoinc_ge :
      ∑ k ∈ Finset.range K,
        ∑ γ ∈ A k, Real.exp (-δ * h3Dist (h3Act γ h3Basepoint) h3Basepoint) ≤
      poincarePartial F δ := by
    unfold poincarePartial
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ (Real.exp_pos _).le)
  have hAk_ge : ∀ k ∈ Finset.range K,
      C_main * (1 - Real.exp (-δ)) -
        C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) * Real.exp (-(δ - Θ₀) * (k : ℝ)) ≤
      ∑ γ ∈ A k, Real.exp (-δ * h3Dist (h3Act γ h3Basepoint) h3Basepoint) := by
    intro k _
    have h1 : ((A k).card : ℝ) * Real.exp (-δ * ((k + 1 : ℕ) : ℝ)) ≤
        ∑ γ ∈ A k, Real.exp (-δ * h3Dist (h3Act γ h3Basepoint) h3Basepoint) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun γ hγ ↦ Real.exp_le_exp.mpr ?_
      have hle := (Finset.mem_filter.mp hγ).2.2
      nlinarith
    let B₂ := F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ ((k + 1 : ℕ) : ℝ))
    let B₁ := F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ (k : ℝ))
    have hB12 : B₁ ⊆ B₂ := fun g hg ↦ by
      obtain ⟨hgF, hle⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨hgF, hle.trans (by exact_mod_cast Nat.le_succ k)⟩
    have hA_eq : A k = B₂ \ B₁ := by
      ext g
      simp only [A, B₂, B₁, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hgF, hlt, hle⟩
        exact ⟨⟨hgF, hle⟩, fun h ↦ not_le.mpr hlt h.2⟩
      · rintro ⟨⟨hgF, hle⟩, hn⟩
        refine ⟨hgF, ?_, hle⟩
        by_contra hle1
        push Not at hle1
        exact hn ⟨hgF, hle1⟩
    have hcard_eq : ((A k).card : ℝ) = (B₂.card : ℝ) - (B₁.card : ℝ) := by
      rw [hA_eq, Finset.card_sdiff_of_subset hB12, Nat.cast_sub (Finset.card_le_card hB12)]
    have hc2 := (abs_le.mp (hcount ((k + 1 : ℕ) : ℝ) (Nat.cast_nonneg _))).1
    have hc1 := (abs_le.mp (hcount (k : ℝ) (Nat.cast_nonneg k))).2
    have hcard_lb :
        C_main * (Real.exp (δ * ((k + 1 : ℕ) : ℝ)) - Real.exp (δ * (k : ℝ))) -
          C_err * (Real.exp (Θ₀ * ((k + 1 : ℕ) : ℝ)) + Real.exp (Θ₀ * (k : ℝ))) ≤
        ((A k).card : ℝ) := by
      linarith
    have hmul_lb := mul_le_mul_of_nonneg_right hcard_lb
      (Real.exp_pos (-δ * ((k + 1 : ℕ) : ℝ))).le
    have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hmain_eq :
        (C_main * (Real.exp (δ * ((k + 1 : ℕ) : ℝ)) - Real.exp (δ * (k : ℝ))) -
          C_err * (Real.exp (Θ₀ * ((k + 1 : ℕ) : ℝ)) + Real.exp (Θ₀ * (k : ℝ)))) *
          Real.exp (-δ * ((k + 1 : ℕ) : ℝ)) =
        C_main * (1 - Real.exp (-δ)) -
          C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) * Real.exp (-(δ - Θ₀) * (k : ℝ)) := by
      rw [hk1, sub_mul]
      congr 1
      · rw [mul_assoc, sub_mul, ← Real.exp_add, ← Real.exp_add]
        congr 2
        · ring_nf; rw [Real.exp_zero]
        · congr 1; ring
      · have h1e : Real.exp (Θ₀ * ((k : ℝ) + 1)) = Real.exp Θ₀ * Real.exp (Θ₀ * (k : ℝ)) := by
          rw [mul_add, mul_one, Real.exp_add, mul_comm]
        have h2e : Real.exp (-δ * ((k : ℝ) + 1)) = Real.exp (-δ) * Real.exp (-δ * (k : ℝ)) := by
          rw [mul_add, mul_one, Real.exp_add, mul_comm]
        rw [h1e, h2e, mul_assoc, add_mul]
        have h3e : Real.exp (Θ₀ * (k : ℝ)) * (Real.exp (-δ) * Real.exp (-δ * (k : ℝ))) =
            Real.exp (-δ) * Real.exp (-(δ - Θ₀) * (k : ℝ)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2; ring
        calc C_err * (Real.exp Θ₀ * Real.exp (Θ₀ * (k : ℝ)) *
                (Real.exp (-δ) * Real.exp (-δ * (k : ℝ))) +
              Real.exp (Θ₀ * (k : ℝ)) * (Real.exp (-δ) * Real.exp (-δ * (k : ℝ))))
            = C_err * (Real.exp Θ₀ *
                  (Real.exp (Θ₀ * (k : ℝ)) * (Real.exp (-δ) * Real.exp (-δ * (k : ℝ)))) +
                Real.exp (Θ₀ * (k : ℝ)) * (Real.exp (-δ) * Real.exp (-δ * (k : ℝ)))) := by ring
          _ = C_err * (Real.exp Θ₀ * (Real.exp (-δ) * Real.exp (-(δ - Θ₀) * (k : ℝ))) +
                Real.exp (-δ) * Real.exp (-(δ - Θ₀) * (k : ℝ))) := by rw [h3e]
          _ = C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) * Real.exp (-(δ - Θ₀) * (k : ℝ)) := by ring
    exact (hmul_lb.trans h1).trans_eq' hmain_eq
  have hsum_lb :
      (K : ℝ) * C_main * (1 - Real.exp (-δ)) -
        C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) / (1 - Real.exp (-(δ - Θ₀))) ≤
      ∑ k ∈ Finset.range K,
        ∑ γ ∈ A k, Real.exp (-δ * h3Dist (h3Act γ h3Basepoint) h3Basepoint) := by
    have h1 :
        ∑ k ∈ Finset.range K, (C_main * (1 - Real.exp (-δ)) -
          C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) * Real.exp (-(δ - Θ₀) * (k : ℝ))) ≤
        ∑ k ∈ Finset.range K,
          ∑ γ ∈ A k, Real.exp (-δ * h3Dist (h3Act γ h3Basepoint) h3Basepoint) :=
      Finset.sum_le_sum hAk_ge
    have h2 :
        ∑ k ∈ Finset.range K, (C_main * (1 - Real.exp (-δ)) -
          C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) * Real.exp (-(δ - Θ₀) * (k : ℝ))) =
        (K : ℝ) * C_main * (1 - Real.exp (-δ)) -
          C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) *
            ∑ k ∈ Finset.range K, Real.exp (-(δ - Θ₀) * (k : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    have hgeom := geom_sum_exp_neg_le (sub_pos.mpr hΘδ) K
    have hpre_nn : 0 ≤ C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) := by positivity
    have h3 :
        C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) *
          ∑ k ∈ Finset.range K, Real.exp (-(δ - Θ₀) * (k : ℝ)) ≤
        C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) / (1 - Real.exp (-(δ - Θ₀))) := by
      calc C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) *
            ∑ k ∈ Finset.range K, Real.exp (-(δ - Θ₀) * (k : ℝ))
          ≤ C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) * (1 / (1 - Real.exp (-(δ - Θ₀)))) :=
            mul_le_mul_of_nonneg_left hgeom hpre_nn
        _ = C_err * (Real.exp Θ₀ + 1) * Real.exp (-δ) / (1 - Real.exp (-(δ - Θ₀))) := by ring
    linarith
  exact hsum_lb.trans hpoinc_ge

/-- **Busemann-cocycle Harnack inequality**: for any $\xi \in \mathbb{C}$, $s \ge 0$, and
$p_1, p_2 \in \mathbb{H}^3$, shifting the basepoint in a Busemann-weighted sum changes the
total mass by at most $e^{\pm s \, d_{\mathbb{H}^3}(p_1, p_2)}$. -/
theorem busemannSum_harnack
    (F : Finset (SpecialLinearGroup (Fin 2) ℂ))
    (ξ : ℂ) (p₁ p₂ : H3Point) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s * h3Dist p₁ p₂) *
        ∑ γ ∈ F, Real.exp (s * h3Busemann ξ p₁ (h3Act γ h3Basepoint)) ≤
      ∑ γ ∈ F, Real.exp (s * h3Busemann ξ p₂ (h3Act γ h3Basepoint)) ∧
    ∑ γ ∈ F, Real.exp (s * h3Busemann ξ p₂ (h3Act γ h3Basepoint)) ≤
      Real.exp (s * h3Dist p₁ p₂) *
        ∑ γ ∈ F, Real.exp (s * h3Busemann ξ p₁ (h3Act γ h3Basepoint)) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  have hlip := abs_le.mp (abs_h3Busemann_le_h3Dist ξ p₂ p₁)
  have hsymm : h3Dist p₂ p₁ = h3Dist p₁ p₂ := h3Dist_symm p₂ p₁
  constructor
  · refine Finset.sum_le_sum fun γ _ ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [h3Busemann_cocycle ξ p₂ p₁ (h3Act γ h3Basepoint)]
    nlinarith
  · refine Finset.sum_le_sum fun γ _ ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [h3Busemann_cocycle ξ p₂ p₁ (h3Act γ h3Basepoint)]
    nlinarith

/-- **Smooth-bump-to-sharp-ball transfer** (Kontorovich–Oh $\mathbb{H}^3$ un-smoothing):
if lower and upper radial test functions
$\psi_{\mathrm{lo}}, \psi_{\mathrm{hi}} : \mathbb{R} \to \mathbb{R}$
sandwich $\mathbf{1}_{[0, R]}$ and each has orbital sum within $E$ of
$C_{\mathrm{main}} e^{\delta (R \mp \eta)}$ ($0 \le \eta \le 1$, $\delta \ge 0$,
$C_{\mathrm{main}} \ge 0$), then the sharp ball count differs from $C_{\mathrm{main}} e^{\delta R}$
by at most $C_{\mathrm{main}} \delta e^\delta \eta e^{\delta R} + E$. -/
theorem smoothed_h3Ball_to_sharp_bound
    (F : Finset (SpecialLinearGroup (Fin 2) ℂ))
    (g₁ g₂ : SpecialLinearGroup (Fin 2) ℂ)
    (ψ_lo ψ_hi : ℝ → ℝ) {R η δ C_main E : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hδ0 : 0 ≤ δ) (hC_main : 0 ≤ C_main)
    (hψ_lo : ∀ r : ℝ, 0 ≤ r → ψ_lo r ≤ if r ≤ R then 1 else 0)
    (hψ_hi : ∀ r : ℝ, 0 ≤ r → (if r ≤ R then 1 else 0) ≤ ψ_hi r)
    (hsum_lo : |∑ γ ∈ F, ψ_lo (h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint) -
        C_main * Real.exp (δ * (R - η))| ≤ E)
    (hsum_hi : |∑ γ ∈ F, ψ_hi (h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint) -
        C_main * Real.exp (δ * (R + η))| ≤ E) :
    |((F.filter (fun γ ↦
        h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤ R)).card : ℝ) -
      C_main * Real.exp (δ * R)| ≤
      C_main * δ * Real.exp δ * η * Real.exp (δ * R) + E := by
  have hcard_eq :
      ((F.filter (fun γ ↦
          h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤ R)).card : ℝ) =
        ∑ γ ∈ F,
          if h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤ R then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  have hlo_le :
      ∑ γ ∈ F, ψ_lo (h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint) ≤
        ((F.filter (fun γ ↦
          h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤ R)).card : ℝ) := by
    rw [hcard_eq]
    exact Finset.sum_le_sum fun γ _ ↦ hψ_lo _ (h3Dist_nonneg _ _)
  have hhi_ge :
      ((F.filter (fun γ ↦
          h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤ R)).card : ℝ) ≤
        ∑ γ ∈ F, ψ_hi (h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint) := by
    rw [hcard_eq]
    exact Finset.sum_le_sum fun γ _ ↦ hψ_hi _ (h3Dist_nonneg _ _)
  have hexp_up : Real.exp (δ * (R + η)) - Real.exp (δ * R) ≤
      δ * Real.exp δ * η * Real.exp (δ * R) := by
    have h1 : Real.exp (δ * η) - 1 ≤ δ * η * Real.exp (δ * η) := by
      have h := Real.add_one_le_exp (-(δ * η))
      have hpos : 0 < Real.exp (δ * η) := Real.exp_pos _
      have hmul : (-(δ * η) + 1) * Real.exp (δ * η) ≤
          Real.exp (-(δ * η)) * Real.exp (δ * η) :=
        mul_le_mul_of_nonneg_right h hpos.le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have h2 : Real.exp (δ * η) ≤ Real.exp δ := Real.exp_le_exp.mpr (by nlinarith)
    have h3 : Real.exp (δ * (R + η)) - Real.exp (δ * R) =
        (Real.exp (δ * η) - 1) * Real.exp (δ * R) := by
      rw [mul_add, Real.exp_add]
      ring
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc Real.exp (δ * η) - 1
        ≤ δ * η * Real.exp (δ * η) := h1
      _ ≤ δ * η * Real.exp δ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hδ0 hη0)
      _ = δ * Real.exp δ * η := by ring
  have hexp_low : Real.exp (δ * R) - Real.exp (δ * (R - η)) ≤
      δ * Real.exp δ * η * Real.exp (δ * R) := by
    have h1 : 1 - Real.exp (-(δ * η)) ≤ δ * η := by
      have h := Real.add_one_le_exp (-(δ * η))
      linarith
    have h2 : Real.exp (δ * R) - Real.exp (δ * (R - η)) =
        (1 - Real.exp (-(δ * η))) * Real.exp (δ * R) := by
      rw [show δ * (R - η) = -(δ * η) + δ * R by ring, Real.exp_add]
      ring
    have h3 : 1 ≤ Real.exp δ := Real.one_le_exp hδ0
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc 1 - Real.exp (-(δ * η))
        ≤ δ * η := h1
      _ = δ * 1 * η := by ring
      _ ≤ δ * Real.exp δ * η := by gcongr
  have h1 := (abs_le.mp hsum_lo).1
  have h2 := (abs_le.mp hsum_hi).2
  rw [abs_le]
  constructor
  · have hmul : C_main * (Real.exp (δ * R) - Real.exp (δ * (R - η))) ≤
        C_main * (δ * Real.exp δ * η * Real.exp (δ * R)) :=
      mul_le_mul_of_nonneg_left hexp_low hC_main
    linarith
  · have hmul : C_main * (Real.exp (δ * (R + η)) - Real.exp (δ * R)) ≤
        C_main * (δ * Real.exp δ * η * Real.exp (δ * R)) :=
      mul_le_mul_of_nonneg_left hexp_up hC_main
    linarith

/-- **Archimedean Curvature-Cutoff Lower Bound from $\mathbb{H}^3$ Ball Counting**:
if $|{\rm val}(\gamma)| \le C_{\rm val} \cdot \|\gamma\|_2^2$ on $F$ and $F$ satisfies the
hyperbolic-ball asymptotic `hcount` with exponent $\delta$ and error exponent $\Theta_0$,
then for $N \ge 5 K_0 C_{\rm val}$ with $2 C_{\rm err} e^{\Theta_0 R} \le C_{\rm main} e^{\delta R}$
(where $R = \log(N / (5 K_0 C_{\rm val}))$), the Archimedean count of $\gamma \in F$ with
$|{\rm val}(\gamma)| < N / (2 K_0)$ satisfies
$$c_{\rm arch} \cdot \frac{N}{K_0} \cdot N^{\delta - 1} \le
  \#\{\gamma \in F : |{\rm val}(\gamma)| < N / (2 K_0)\}$$
with $c_{\rm arch} = \frac{1}{2} C_{\rm main} (5 C_{\rm val})^{-\delta} K_0^{1 - \delta}$. -/
theorem archimedean_card_lower_of_h3BallCount
    (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (val : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ)
    (N K₀ C_val δ Θ₀ C_main C_err : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hC_val : 0 < C_val)
    (hval_le : ∀ γ ∈ F, |val γ| ≤ C_val * sl2NormSq γ)
    (hN_large : 5 * K₀ * C_val ≤ N)
    (hcount : ∀ r : ℝ, 0 ≤ r →
      |((F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (herr_dom : let R := Real.log (N / (5 * K₀ * C_val))
      2 * C_err * Real.exp (Θ₀ * R) ≤ C_main * Real.exp (δ * R)) :
    let c_arch : ℝ := (1 / 2) * C_main * (5 * C_val) ^ (-δ) * K₀ ^ (1 - δ)
    c_arch * (N / K₀) * N ^ (δ - 1) ≤
      ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ) := by
  intro c_arch
  let R : ℝ := Real.log (N / (5 * K₀ * C_val))
  have hden_pos : 0 < 5 * K₀ * C_val := by positivity
  have hratio_ge1 : 1 ≤ N / (5 * K₀ * C_val) := (one_le_div hden_pos).mpr hN_large
  have hR_nn : 0 ≤ R := Real.log_nonneg hratio_ge1
  have hexpR : Real.exp R = N / (5 * K₀ * C_val) := Real.exp_log (div_pos hN hden_pos)
  have hsub : F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R) ⊆
      F.filter (fun γ ↦ |val γ| < N / (2 * K₀)) := by
    intro γ hγ
    rw [Finset.mem_filter] at hγ ⊢
    refine ⟨hγ.1, ?_⟩
    have hnorm := (exp_h3Dist_basepoint_bounds γ).1
    have hexp_le : Real.exp (h3Dist (h3Act γ h3Basepoint) h3Basepoint) ≤ Real.exp R :=
      Real.exp_le_exp.mpr hγ.2
    have hsl2_le : sl2NormSq γ ≤ 2 * (N / (5 * K₀ * C_val)) := by
      rw [← hexpR]
      linarith
    have hval := hval_le γ hγ.1
    have hbound : C_val * sl2NormSq γ ≤ 2 * N / (5 * K₀) := by
      calc C_val * sl2NormSq γ
          ≤ C_val * (2 * (N / (5 * K₀ * C_val))) := mul_le_mul_of_nonneg_left hsl2_le hC_val.le
        _ = 2 * N / (5 * K₀) := by field_simp [hC_val.ne', hK₀.ne']
    have hlt : 2 * N / (5 * K₀) < N / (2 * K₀) := by
      have hdiff : N / (2 * K₀) - 2 * N / (5 * K₀) = N / (10 * K₀) := by
        field_simp [hK₀.ne']; ring
      have hpos : 0 < N / (10 * K₀) := by positivity
      linarith
    linarith
  have hcard_le :
      ((F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R)).card : ℝ) ≤
        ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hc_lb := (abs_le.mp (hcount R hR_nn)).1
  have herr_le : 2 * C_err * Real.exp (Θ₀ * R) ≤ C_main * Real.exp (δ * R) := herr_dom
  have hhalf_lb : (1 / 2 : ℝ) * C_main * Real.exp (δ * R) ≤
      ((F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R)).card : ℝ) := by
    linarith
  have hexp_δ : Real.exp (δ * R) = (5 * C_val) ^ (-δ) * K₀ ^ (-δ) * N ^ δ := by
    rw [mul_comm δ R, Real.exp_mul, hexpR]
    have h5C_pos : 0 < 5 * C_val := by positivity
    rw [Real.div_rpow hN.le hden_pos.le, show 5 * K₀ * C_val = (5 * C_val) * K₀ by ring,
      Real.mul_rpow h5C_pos.le hK₀.le, Real.rpow_neg h5C_pos.le, Real.rpow_neg hK₀.le]
    ring
  have hN_pow : K₀ ^ (-δ) * N ^ δ = K₀ ^ (1 - δ) * (N / K₀) * N ^ (δ - 1) := by
    have hN1 : N ^ δ = N * N ^ (δ - 1) := by
      conv_lhs => rw [show δ = 1 + (δ - 1) by ring]
      rw [Real.rpow_add hN, Real.rpow_one]
    have hK1 : K₀ ^ (-δ) = K₀ ^ (1 - δ) / K₀ := by
      conv_rhs => rw [show (1 - δ : ℝ) = 1 + (-δ) by ring, Real.rpow_add hK₀, Real.rpow_one]
      field_simp [hK₀.ne']
    rw [hN1, hK1]
    ring
  have heq_main : c_arch * (N / K₀) * N ^ (δ - 1) = (1 / 2 : ℝ) * C_main * Real.exp (δ * R) := by
    rw [hexp_δ, mul_assoc ((5 * C_val) ^ (-δ)), hN_pow]
    dsimp only [c_arch]
    ring
  linarith

/-- Explicit diagonal hyperbolic translation
$\mathrm{diag}(e^{t/2}, e^{-t/2}) \in \mathrm{SL}_2(\mathbb{C})$
moving the basepoint $j = (0, 1) \in \mathbb{H}^3$ by hyperbolic distance $|t|$. -/
@[expose] noncomputable def h3Diag (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (-t / 2) : ℂ)], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, mul_zero, sub_zero]
    rw [← Complex.ofReal_mul, ← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero,
      Complex.ofReal_one]⟩

/-- Exact hyperbolic displacement of `h3Diag t` at `h3Basepoint`:
$d_{\mathbb{H}^3}(\mathrm{diag}(e^{t/2}, e^{-t/2}) \cdot j, j) = |t|$. -/
theorem h3Dist_h3Act_h3Diag (t : ℝ) :
    h3Dist (h3Act (h3Diag t) h3Basepoint) h3Basepoint = |t| := by
  have hcosh : h3CoshDist (h3Act (h3Diag t) h3Basepoint) h3Basepoint = Real.cosh |t| := by
    have hnorm : sl2NormSq (h3Diag t) / 2 = (Real.exp t + Real.exp (-t)) / 2 := by
      rw [sl2NormSq]
      simp only [h3Diag, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
        Complex.normSq_zero, Complex.normSq_ofReal, add_zero]
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [h3CoshDist_basepoint, hnorm, ← Real.cosh_eq, Real.cosh_abs]
  dsimp only [h3Dist]
  rw [hcosh, Real.arcosh_cosh (abs_nonneg t)]

/-- Patterson–Sullivan Poincaré weight $e^{-s \, d_{\mathbb{H}^3}(\gamma \cdot j, j)}$. -/
@[expose] noncomputable def pattersonWeight (s : ℝ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : ℝ :=
  Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint)

/-- Finite-orbit Patterson–Sullivan probability measure $\mu_{F, s}(A)$ on subsets
$A \subseteq F$:
$$\mu_{F, s}(A) = \frac{\sum_{\gamma \in A} e^{-s \, d_{\mathbb{H}^3}(\gamma \cdot j, j)}}
  {\sum_{\gamma \in F} e^{-s \, d_{\mathbb{H}^3}(\gamma \cdot j, j)}}.$$ -/
@[expose] noncomputable def pattersonMeasure
    (F A : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)) (s : ℝ) : ℝ :=
  (∑ γ ∈ A, pattersonWeight s γ) / poincarePartial F s

theorem pattersonMeasure_nonneg
    (F A : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)) (s : ℝ) :
    0 ≤ pattersonMeasure F A s := by
  dsimp only [pattersonMeasure, pattersonWeight]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    (poincarePartial_nonneg F s)

theorem pattersonMeasure_le_one
    (F A : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)) (s : ℝ)
    (hAF : A ⊆ F) :
    pattersonMeasure F A s ≤ 1 := by
  dsimp only [pattersonMeasure]
  by_cases hP : poincarePartial F s = 0
  · simp [hP]
  · have hP_pos : 0 < poincarePartial F s :=
      lt_of_le_of_ne (poincarePartial_nonneg F s) (Ne.symm hP)
    rw [div_le_one hP_pos]
    exact Finset.sum_le_sum_of_subset_of_nonneg hAF
      (fun _ _ _ ↦ (Real.exp_pos _).le)

theorem pattersonMeasure_self
    (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)) (s : ℝ)
    (hF : F.Nonempty) :
    pattersonMeasure F F s = 1 := by
  dsimp only [pattersonMeasure, pattersonWeight, poincarePartial]
  have hP_pos : 0 < ∑ γ ∈ F, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hF
  exact div_self hP_pos.ne'

/-- **Quasi-conformal $\mathrm{SL}_2(\mathbb{C})$ Harnack inequality for `pattersonMeasure`**:
for $s \ge 0$ and any $g \in \mathrm{SL}_2(\mathbb{C})$, left multiplication by $g$ distorts
the Patterson–Sullivan mass of $A$ by at most $e^{\pm s \, d_{\mathbb{H}^3}(g \cdot j, j)}$. -/
theorem pattersonMeasure_leftMul_harnack
    (F A : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s * h3Dist (h3Act g h3Basepoint) h3Basepoint) * pattersonMeasure F A s ≤
        (∑ γ ∈ A, pattersonWeight s (g * γ)) / poincarePartial F s ∧
      (∑ γ ∈ A, pattersonWeight s (g * γ)) / poincarePartial F s ≤
        Real.exp (s * h3Dist (h3Act g h3Basepoint) h3Basepoint) * pattersonMeasure F A s := by
  have hwt_bounds : ∀ γ ∈ A,
      Real.exp (-s * h3Dist (h3Act g h3Basepoint) h3Basepoint) * pattersonWeight s γ ≤
        pattersonWeight s (g * γ) ∧
      pattersonWeight s (g * γ) ≤
        Real.exp (s * h3Dist (h3Act g h3Basepoint) h3Basepoint) * pattersonWeight s γ := by
    intro γ _
    have htri := abs_le.mp (abs_h3Dist_basepoint_mul_sub_le g γ)
    dsimp only [pattersonWeight]
    constructor
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hup : h3Dist (h3Act (g * γ) h3Basepoint) h3Basepoint ≤
          h3Dist (h3Act g h3Basepoint) h3Basepoint + h3Dist (h3Act γ h3Basepoint) h3Basepoint := by
        linarith [htri.2]
      nlinarith
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlo : h3Dist (h3Act γ h3Basepoint) h3Basepoint -
          h3Dist (h3Act g h3Basepoint) h3Basepoint ≤
          h3Dist (h3Act (g * γ) h3Basepoint) h3Basepoint := by
        linarith [htri.1]
      nlinarith
  have hP_nn : 0 ≤ poincarePartial F s := poincarePartial_nonneg F s
  dsimp only [pattersonMeasure]
  constructor
  · calc Real.exp (-s * h3Dist (h3Act g h3Basepoint) h3Basepoint) *
          ((∑ γ ∈ A, pattersonWeight s γ) / poincarePartial F s)
        = (∑ γ ∈ A, Real.exp (-s * h3Dist (h3Act g h3Basepoint) h3Basepoint) *
            pattersonWeight s γ) / poincarePartial F s := by
          rw [mul_div_assoc', Finset.mul_sum]
      _ ≤ (∑ γ ∈ A, pattersonWeight s (g * γ)) / poincarePartial F s :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun γ hγ ↦ (hwt_bounds γ hγ).1) hP_nn
  · calc (∑ γ ∈ A, pattersonWeight s (g * γ)) / poincarePartial F s
        ≤ (∑ γ ∈ A, Real.exp (s * h3Dist (h3Act g h3Basepoint) h3Basepoint) *
            pattersonWeight s γ) / poincarePartial F s :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun γ hγ ↦ (hwt_bounds γ hγ).2) hP_nn
      _ = Real.exp (s * h3Dist (h3Act g h3Basepoint) h3Basepoint) *
            ((∑ γ ∈ A, pattersonWeight s γ) / poincarePartial F s) := by
          rw [mul_div_assoc', Finset.mul_sum]

/-- **Quantitative Patterson–Sullivan Tail Decay**:
if `s > δ ≥ 0`, `poincarePartial F s ≥ c_P > 0`, and `F` satisfies the upper ball-growth
bound `#(F ∩ B_r) ≤ C_up * e^{δ r}` for all `r ≥ 0`, then for any `R ≥ 0` and `K : ℕ`,
the Patterson–Sullivan measure of the annulus `{γ ∈ F | R < d(γ·j, j) ≤ R + K}` is at most
$$\frac{C_{\mathrm{up}} \, e^\delta}{c_P \, (1 - e^{-(s - \delta)})} \, e^{-(s - \delta) R}.$$ -/
theorem pattersonMeasure_annulus_le
    (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {s δ C_up c_P R : ℝ} (K : ℕ)
    (hδ0 : 0 ≤ δ) (hδs : δ < s) (hC_up : 0 ≤ C_up) (hc_P : 0 < c_P) (hR : 0 ≤ R)
    (hP_lb : c_P ≤ poincarePartial F s)
    (hball_ub : ∀ r : ℝ, 0 ≤ r →
      ((F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ r)).card : ℝ) ≤
        C_up * Real.exp (δ * r)) :
    pattersonMeasure F
        (F.filter (fun γ ↦ R < h3Dist (h3Act γ h3Basepoint) h3Basepoint ∧
          h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R + (K : ℝ))) s ≤
      (C_up * Real.exp δ / (c_P * (1 - Real.exp (-(s - δ))))) *
        Real.exp (-(s - δ) * R) := by
  let d : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ :=
    fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint
  let shell : ℕ → Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
    fun k ↦ F.filter (fun γ ↦ R + (k : ℝ) ≤ d γ ∧ d γ ≤ R + ((k + 1 : ℕ) : ℝ))
  let A := F.filter (fun γ ↦ R < d γ ∧ d γ ≤ R + (K : ℝ))
  have hsub : A ⊆ (Finset.range (K + 1)).biUnion shell := by
    intro γ hγ
    simp only [A, Finset.mem_filter] at hγ
    have hdiff_nn : 0 ≤ d γ - R := sub_nonneg.mpr hγ.2.1.le
    let k : ℕ := Nat.floor (d γ - R)
    have hk_le_K : k ≤ K := Nat.floor_le_of_le (by linarith [hγ.2.2])
    have hk_lo : (k : ℝ) ≤ d γ - R := Nat.floor_le hdiff_nn
    have hk_hi : d γ - R < ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (d γ - R)
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [shell, Finset.mem_filter]
    exact ⟨hγ.1, by linarith, by linarith⟩
  have hs0 : 0 ≤ s := hδ0.trans hδs.le
  have hsum_A_le : ∑ γ ∈ A, pattersonWeight s γ ≤
      ∑ k ∈ Finset.range (K + 1), ∑ γ ∈ shell k, pattersonWeight s γ := by
    calc ∑ γ ∈ A, pattersonWeight s γ
        ≤ ∑ γ ∈ (Finset.range (K + 1)).biUnion shell, pattersonWeight s γ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ (Real.exp_pos _).le)
      _ ≤ ∑ k ∈ Finset.range (K + 1), ∑ γ ∈ shell k, pattersonWeight s γ := by
          have hbi : ∀ T : Finset ℕ,
              ∑ γ ∈ T.biUnion shell, pattersonWeight s γ ≤
                ∑ k ∈ T, ∑ γ ∈ shell k, pattersonWeight s γ := by
            intro T
            induction T using Finset.induction_on with
            | empty => simp
            | @insert k T hk ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert hk]
              have hui := Finset.sum_union_inter (s₁ := shell k) (s₂ := T.biUnion shell)
                (f := pattersonWeight s)
              have hinter_nn : 0 ≤ ∑ γ ∈ shell k ∩ T.biUnion shell, pattersonWeight s γ :=
                Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
              linarith
          exact hbi (Finset.range (K + 1))
  have hshell_le : ∀ k : ℕ, ∑ γ ∈ shell k, pattersonWeight s γ ≤
      C_up * Real.exp δ * Real.exp (-(s - δ) * R) * (Real.exp (-(s - δ))) ^ k := by
    intro k
    have hpt : ∀ γ ∈ shell k, pattersonWeight s γ ≤ Real.exp (-s * (R + (k : ℝ))) := by
      intro γ hγ
      simp only [shell, Finset.mem_filter] at hγ
      dsimp only [pattersonWeight]
      exact Real.exp_le_exp.mpr (by nlinarith [hγ.2.1])
    have hcard_le : ((shell k).card : ℝ) ≤ C_up * Real.exp (δ * (R + ((k + 1 : ℕ) : ℝ))) := by
      have hsub_k : shell k ⊆ F.filter (fun γ ↦ d γ ≤ R + ((k + 1 : ℕ) : ℝ)) := by
        intro γ hγ
        simp only [shell, Finset.mem_filter] at hγ ⊢
        exact ⟨hγ.1, hγ.2.2⟩
      have hle1 : ((shell k).card : ℝ) ≤
          ((F.filter (fun γ ↦ d γ ≤ R + ((k + 1 : ℕ) : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_k
      exact hle1.trans (hball_ub (R + ((k + 1 : ℕ) : ℝ)) (by positivity))
    calc ∑ γ ∈ shell k, pattersonWeight s γ
        ≤ ∑ _γ ∈ shell k, Real.exp (-s * (R + (k : ℝ))) := Finset.sum_le_sum hpt
      _ = ((shell k).card : ℝ) * Real.exp (-s * (R + (k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_up * Real.exp (δ * (R + ((k + 1 : ℕ) : ℝ)))) * Real.exp (-s * (R + (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
      _ = C_up * Real.exp δ * Real.exp (-(s - δ) * R) * (Real.exp (-(s - δ))) ^ k := by
          have hk1 : (R + ((k + 1 : ℕ) : ℝ)) = R + (k : ℝ) + 1 := by push_cast; ring
          rw [hk1, ← Real.exp_natCast_mul]
          have hmul : C_up * Real.exp (δ * (R + (k : ℝ) + 1)) * Real.exp (-s * (R + (k : ℝ))) =
              C_up * (Real.exp (δ * (R + (k : ℝ) + 1)) * Real.exp (-s * (R + (k : ℝ)))) := by
            ring
          rw [hmul, ← Real.exp_add]
          have hmul2 : C_up * Real.exp δ * Real.exp (-(s - δ) * R) *
              Real.exp ((k : ℝ) * -(s - δ)) =
              C_up * (Real.exp δ * Real.exp (-(s - δ) * R) *
                Real.exp ((k : ℝ) * -(s - δ))) := by ring
          rw [hmul2, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
  let q : ℝ := Real.exp (-(s - δ))
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hgeom : ∑ k ∈ Finset.range (K + 1), q ^ k ≤ 1 / (1 - q) := by
    have hmul : (1 - q) * ∑ k ∈ Finset.range (K + 1), q ^ k = 1 - q ^ (K + 1) := by
      have h := geom_sum_mul q (K + 1)
      linarith
    have hle1 : (1 - q) * ∑ k ∈ Finset.range (K + 1), q ^ k ≤ 1 := by
      rw [hmul]
      linarith [pow_nonneg hq_nn (K + 1)]
    exact (le_div_iff₀' h1q_pos).mpr hle1
  have hnum_le : ∑ γ ∈ A, pattersonWeight s γ ≤
      (C_up * Real.exp δ / (1 - q)) * Real.exp (-(s - δ) * R) := by
    calc ∑ γ ∈ A, pattersonWeight s γ
        ≤ ∑ k ∈ Finset.range (K + 1), ∑ γ ∈ shell k, pattersonWeight s γ := hsum_A_le
      _ ≤ ∑ k ∈ Finset.range (K + 1),
            C_up * Real.exp δ * Real.exp (-(s - δ) * R) * q ^ k :=
          Finset.sum_le_sum fun k _ ↦ hshell_le k
      _ = C_up * Real.exp δ * Real.exp (-(s - δ) * R) * ∑ k ∈ Finset.range (K + 1), q ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ C_up * Real.exp δ * Real.exp (-(s - δ) * R) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (C_up * Real.exp δ / (1 - q)) * Real.exp (-(s - δ) * R) := by ring
  dsimp only [pattersonMeasure]
  calc (∑ γ ∈ A, pattersonWeight s γ) / poincarePartial F s
      ≤ (∑ γ ∈ A, pattersonWeight s γ) / c_P :=
        div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) hc_P hP_lb
    _ ≤ ((C_up * Real.exp δ / (1 - q)) * Real.exp (-(s - δ) * R)) / c_P :=
        div_le_div_of_nonneg_right hnum_le hc_P.le
    _ = (C_up * Real.exp δ / (c_P * (1 - Real.exp (-(s - δ))))) * Real.exp (-(s - δ) * R) := by
        dsimp only [q]
        field_simp [hc_P.ne', h1q_pos.ne']

/-- **Patterson–Sullivan Ball Concentration**:
under the hypotheses of `pattersonMeasure_annulus_le`, if `F` is nonempty and contained in
the ball of radius `R + K`, then
$$1 - \frac{C_{\mathrm{up}} \, e^\delta}{c_P \, (1 - e^{-(s - \delta)})} \, e^{-(s - \delta) R}
  \le \mu_{F, s}(F \cap B_R(j)).$$ -/
theorem pattersonMeasure_ball_ge_of_hcount
    (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hF : F.Nonempty)
    {s δ C_up c_P R : ℝ} (K : ℕ)
    (hδ0 : 0 ≤ δ) (hδs : δ < s) (hC_up : 0 ≤ C_up) (hc_P : 0 < c_P) (hR : 0 ≤ R)
    (hP_lb : c_P ≤ poincarePartial F s)
    (hF_rad : ∀ γ ∈ F, h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R + (K : ℝ))
    (hball_ub : ∀ r : ℝ, 0 ≤ r →
      ((F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ r)).card : ℝ) ≤
        C_up * Real.exp (δ * r)) :
    1 - (C_up * Real.exp δ / (c_P * (1 - Real.exp (-(s - δ))))) *
        Real.exp (-(s - δ) * R) ≤
      pattersonMeasure F
        (F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R)) s := by
  let B := F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R)
  let A := F.filter (fun γ ↦ R < h3Dist (h3Act γ h3Basepoint) h3Basepoint ∧
    h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R + (K : ℝ))
  have hunion : F = B ∪ A := by
    ext γ
    simp only [B, A, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hγ
      by_cases hle : h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R
      · exact Or.inl ⟨hγ, hle⟩
      · exact Or.inr ⟨hγ, lt_of_not_ge hle, hF_rad γ hγ⟩
    · rintro (⟨hγ, _⟩ | ⟨hγ, _⟩) <;> exact hγ
  have hdisj : Disjoint B A := by
    rw [Finset.disjoint_left]
    intro γ hB hA
    simp only [B, A, Finset.mem_filter] at hB hA
    linarith [hB.2, hA.2.1]
  have hadd : pattersonMeasure F F s = pattersonMeasure F B s + pattersonMeasure F A s := by
    dsimp only [pattersonMeasure]
    conv_lhs => rw [hunion, Finset.sum_union hdisj]
    rw [← hunion, add_div]
  have hself : pattersonMeasure F F s = 1 := pattersonMeasure_self F s hF
  have hann := pattersonMeasure_annulus_le F K hδ0 hδs hC_up hc_P hR hP_lb hball_ub
  linarith

/-- **Two-Sided Quasi-Conformal $\mathrm{SL}_2(\mathbb{C})$ Harnack Inequality for
`pattersonMeasure`**:
for $s \ge 0$ and any $g_1, g_2 \in \mathrm{SL}_2(\mathbb{C})$, two-sided multiplication
$g_1 \gamma g_2$ distorts the Patterson–Sullivan mass of $A$ by at most
$e^{\pm s (d_{\mathbb{H}^3}(g_1 \cdot j, j) + d_{\mathbb{H}^3}(g_2 \cdot j, j))}$. -/
theorem pattersonMeasure_sandwich_harnack
    (F A : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) {s : ℝ} (hs : 0 ≤ s) :
    let D : ℝ := h3Dist (h3Act g₁ h3Basepoint) h3Basepoint +
      h3Dist (h3Act g₂ h3Basepoint) h3Basepoint
    Real.exp (-s * D) * pattersonMeasure F A s ≤
        (∑ γ ∈ A, pattersonWeight s (g₁ * γ * g₂)) / poincarePartial F s ∧
      (∑ γ ∈ A, pattersonWeight s (g₁ * γ * g₂)) / poincarePartial F s ≤
        Real.exp (s * D) * pattersonMeasure F A s := by
  intro D
  have hwt_bounds : ∀ γ ∈ A,
      Real.exp (-s * D) * pattersonWeight s γ ≤ pattersonWeight s (g₁ * γ * g₂) ∧
      pattersonWeight s (g₁ * γ * g₂) ≤ Real.exp (s * D) * pattersonWeight s γ := by
    intro γ _
    have htri := abs_le.mp (abs_h3Dist_sandwich_sub_le g₁ γ g₂)
    dsimp only [pattersonWeight]
    constructor
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hup : h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤
          D + h3Dist (h3Act γ h3Basepoint) h3Basepoint := by
        dsimp only [D]; linarith [htri.2]
      nlinarith
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlo : h3Dist (h3Act γ h3Basepoint) h3Basepoint - D ≤
          h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint := by
        dsimp only [D]; linarith [htri.1]
      nlinarith
  have hP_nn : 0 ≤ poincarePartial F s := poincarePartial_nonneg F s
  dsimp only [pattersonMeasure]
  constructor
  · calc Real.exp (-s * D) * ((∑ γ ∈ A, pattersonWeight s γ) / poincarePartial F s)
        = (∑ γ ∈ A, Real.exp (-s * D) * pattersonWeight s γ) / poincarePartial F s := by
          rw [mul_div_assoc', Finset.mul_sum]
      _ ≤ (∑ γ ∈ A, pattersonWeight s (g₁ * γ * g₂)) / poincarePartial F s :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun γ hγ ↦ (hwt_bounds γ hγ).1) hP_nn
  · calc (∑ γ ∈ A, pattersonWeight s (g₁ * γ * g₂)) / poincarePartial F s
        ≤ (∑ γ ∈ A, Real.exp (s * D) * pattersonWeight s γ) / poincarePartial F s :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun γ hγ ↦ (hwt_bounds γ hγ).2) hP_nn
      _ = Real.exp (s * D) * ((∑ γ ∈ A, pattersonWeight s γ) / poincarePartial F s) := by
          rw [mul_div_assoc', Finset.mul_sum]

private lemma not_lt_of_poincare_hcount
    (F : ℕ → Finset (SpecialLinearGroup (Fin 2) ℂ))
    {δ₁ Θ₁ C_main₁ C_err₁ δ₂ Θ₂ C_main₂ C_err₂ : ℝ}
    (hΘ₁ : 0 ≤ Θ₁) (hΘδ₁ : Θ₁ < δ₁) (hC₁ : 0 ≤ C_main₁)
    (hΘ₂ : 0 ≤ Θ₂) (hΘδ₂ : Θ₂ < δ₂) (hC₂ : 0 < C_main₂)
    (hsupp : ∀ K : ℕ, ∀ γ ∈ F K, h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ (K : ℝ))
    (hcount₁ : ∀ K : ℕ, ∀ r : ℝ, 0 ≤ r →
      |(((F K).filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main₁ * Real.exp (δ₁ * r)| ≤ C_err₁ * Real.exp (Θ₁ * r))
    (hcount₂ : ∀ K : ℕ, ∀ r : ℝ, 0 ≤ r →
      |(((F K).filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main₂ * Real.exp (δ₂ * r)| ≤ C_err₂ * Real.exp (Θ₂ * r))
    (h12 : δ₁ < δ₂) : False := by
  let U : ℝ := (C_main₁ + C_err₁) +
    C_main₁ * Real.exp δ₁ / (1 - Real.exp (-(δ₂ - δ₁))) +
    2 * C_err₁ * Real.exp Θ₁ / (1 - Real.exp (-(δ₂ - Θ₁)))
  let E : ℝ := C_err₂ * (Real.exp Θ₂ + 1) * Real.exp (-δ₂) / (1 - Real.exp (-(δ₂ - Θ₂)))
  have hδ₂_pos : 0 < δ₂ := lt_of_le_of_lt hΘ₂ hΘδ₂
  have hslope_pos : 0 < C_main₂ * (1 - Real.exp (-δ₂)) := by
    have h1 : Real.exp (-δ₂) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ₂_pos)
    exact mul_pos hC₂ (sub_pos.mpr h1)
  obtain ⟨K, hK⟩ := exists_nat_gt ((U + E) / (C_main₂ * (1 - Real.exp (-δ₂))))
  have hup := poincarePartial_upper_of_hcount (F K) K hΘ₁ hΘδ₁ h12 hC₁ (hsupp K) (hcount₁ K)
  have hlo := poincarePartial_lower_at_delta_of_hcount (F K) K hΘ₂ hΘδ₂ hC₂.le (hcount₂ K)
  have hmul : U + E < (K : ℝ) * (C_main₂ * (1 - Real.exp (-δ₂))) :=
    (div_lt_iff₀ hslope_pos).mp hK
  linarith

/-- **Uniqueness of the Critical Exponent from $\mathbb{H}^3$ Ball Counting**:
if a growing ball family `F K ⊆ B_K(o)` satisfies effective ball counting for two tuples
`(δ₁, Θ₁, C_main₁, C_err₁)` and `(δ₂, Θ₂, C_main₂, C_err₂)` with `0 ≤ Θᵢ < δᵢ` and
`0 < C_mainᵢ`, then `δ₁ = δ₂`. -/
theorem critical_exponent_unique_of_hcount
    (F : ℕ → Finset (SpecialLinearGroup (Fin 2) ℂ))
    {δ₁ Θ₁ C_main₁ C_err₁ δ₂ Θ₂ C_main₂ C_err₂ : ℝ}
    (hΘ₁ : 0 ≤ Θ₁) (hΘδ₁ : Θ₁ < δ₁) (hC₁ : 0 < C_main₁)
    (hΘ₂ : 0 ≤ Θ₂) (hΘδ₂ : Θ₂ < δ₂) (hC₂ : 0 < C_main₂)
    (hsupp : ∀ K : ℕ, ∀ γ ∈ F K, h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ (K : ℝ))
    (hcount₁ : ∀ K : ℕ, ∀ r : ℝ, 0 ≤ r →
      |(((F K).filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main₁ * Real.exp (δ₁ * r)| ≤ C_err₁ * Real.exp (Θ₁ * r))
    (hcount₂ : ∀ K : ℕ, ∀ r : ℝ, 0 ≤ r →
      |(((F K).filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main₂ * Real.exp (δ₂ * r)| ≤ C_err₂ * Real.exp (Θ₂ * r)) :
    δ₁ = δ₂ := by
  rcases lt_trichotomy δ₁ δ₂ with h | h | h
  · exact False.elim (not_lt_of_poincare_hcount F hΘ₁ hΘδ₁ hC₁.le hΘ₂ hΘδ₂ hC₂
      hsupp hcount₁ hcount₂ h)
  · exact h
  · exact False.elim (not_lt_of_poincare_hcount F hΘ₂ hΘδ₂ hC₂.le hΘ₁ hΘδ₁ hC₁
      hsupp hcount₂ hcount₁ h)

end Papers.arxiv_1205_4416
