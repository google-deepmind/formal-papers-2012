/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.GaussianPoisson
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Gaussian Poisson Summation & Pointwise Section 7 Bound (`eq:cRfuIs`, `eq:hatRfuBnd`)

Applies Mathlib's 1D Poisson summation (`Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable`)
iteratively to prove the exact 2D Poisson summation identity (`eq:cRfuIs`) for the
Gaussian-windowed quadratic exponential sum `gaussQuadSum A B C X d θ` at rational shifts
$\theta = r / q + \beta$:
$$\widehat{\mathcal{R}}^{\mathrm{gauss}}_{f, d}\!\left(\frac{r}{q} + \beta\right) =
  \frac{1}{d^2} \sum_{n \in \mathbb{Z}} \sum_{m \in \mathbb{Z}}
    \mathcal{J}^{\mathrm{gauss}}\!\left(A, B, C, X, \beta, \frac{n}{d q_0}, \frac{m}{d q_0}\right)
    \mathcal{S}_f(q_0, r u_0; n, m),$$
and deduces the unconditional Section 7 pointwise bound `norm_gaussQuadSum_le` (`eq:hatRfuBnd`)
via `lemma_5_5_general`, `norm_gaussQuadIntegral_le`, and `tsum_exp_neg_sq_le`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex MeasureTheory Real Filter
open scoped FourierTransform

/-! ### 1. 1D Complex Gaussian Poisson Summation -/

/-- For `0 < a` and any `B : ℝ`, `fun x : ℝ ↦ exp (-a * x^2 + B * x)` is `O(|x| ^ (-2))` at
`cocompact ℝ`. -/
private lemma isBigO_exp_neg_sq_add_linear {a : ℝ} (ha : 0 < a) (B : ℝ) :
    (fun x : ℝ ↦ Real.exp (-a * x ^ 2 + B * x)) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
  have h1 : ∀ x : ℝ, -a * x ^ 2 + B * x ≤ -(a / 2) * x ^ 2 + B ^ 2 / (2 * a) := by
    intro x
    have hsq : 0 ≤ (Real.sqrt (a / 2) * x - B / (2 * Real.sqrt (a / 2))) ^ 2 := sq_nonneg _
    have hsq_eq : (Real.sqrt (a / 2) * x - B / (2 * Real.sqrt (a / 2))) ^ 2 =
        (a / 2) * x ^ 2 - B * x + B ^ 2 / (2 * a) := by
      have hs : Real.sqrt (a / 2) ^ 2 = a / 2 := Real.sq_sqrt (by positivity)
      have hs_ne : Real.sqrt (a / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs_ne]
      rw [hs]
      ring
    linarith
  have h2 : ∀ x : ℝ, 0 ≤ Real.exp (-a * x ^ 2 + B * x) := fun _ ↦ Real.exp_nonneg _
  have h3 : ∀ x : ℝ, Real.exp (-a * x ^ 2 + B * x) ≤
      Real.exp (B ^ 2 / (2 * a)) * (2 / a) * |x| ^ (-(2 : ℝ)) ∨ x = 0 := by
    intro x
    by_cases hx : x = 0
    · exact Or.inr hx
    · left
      have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      have hexp_le : Real.exp (-(a / 2) * x ^ 2) ≤ (2 / a) * (x ^ 2)⁻¹ := by
        have ht : (a / 2) * x ^ 2 + 1 ≤ Real.exp ((a / 2) * x ^ 2) := Real.add_one_le_exp _
        have hpos : 0 < (a / 2) * x ^ 2 := by positivity
        have hinv : Real.exp (-(a / 2) * x ^ 2) = (Real.exp ((a / 2) * x ^ 2))⁻¹ := by
          rw [← Real.exp_neg]; ring_nf
        rw [hinv]
        calc (Real.exp ((a / 2) * x ^ 2))⁻¹
            ≤ ((a / 2) * x ^ 2)⁻¹ := inv_anti₀ hpos (by linarith)
          _ = (2 / a) * (x ^ 2)⁻¹ := by field_simp [ha.ne', hx]
      have hpow : |x| ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
        rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
          zpow_two, ← pow_two, sq_abs]
      rw [hpow]
      calc Real.exp (-a * x ^ 2 + B * x)
          ≤ Real.exp (-(a / 2) * x ^ 2 + B ^ 2 / (2 * a)) := Real.exp_le_exp.mpr (h1 x)
        _ = Real.exp (B ^ 2 / (2 * a)) * Real.exp (-(a / 2) * x ^ 2) := by
            rw [Real.exp_add, mul_comm]
        _ ≤ Real.exp (B ^ 2 / (2 * a)) * ((2 / a) * (x ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg _)
        _ = Real.exp (B ^ 2 / (2 * a)) * (2 / a) * (x ^ 2)⁻¹ := by ring
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp (B ^ 2 / (2 * a)) * (2 / a), ?_⟩
  rw [Filter.Eventually, Filter.mem_cocompact]
  refine ⟨Metric.closedBall (0 : ℝ) 1, isCompact_closedBall 0 1, ?_⟩
  intro x hx
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hx
    rw [h0, Metric.mem_closedBall, dist_self]
    exact zero_le_one
  rcases h3 x with hle | h0
  · change ‖Real.exp (-a * x ^ 2 + B * x)‖ ≤
      Real.exp (B ^ 2 / (2 * a)) * (2 / a) * ‖|x| ^ (-(2 : ℝ))‖
    rw [Real.norm_of_nonneg (h2 x), Real.norm_of_nonneg (by positivity)]
    exact hle
  · exact absurd h0 hx_ne

/-- **1D Complex Gaussian Poisson Summation**:
for any $b, c, d \in \mathbb{C}$ with $\operatorname{Re}(b) < 0$,
$$\sum_{s \in \mathbb{Z}} \exp(b s^2 + c s + d) =
  \sum_{n \in \mathbb{Z}} \int_{\mathbb{R}}
    \exp(-2\pi i n s + b s^2 + c s + d)\, ds.$$ -/
theorem poisson_cexp_quadratic {b : ℂ} (hb : b.re < 0) (c d : ℂ) :
    ∑' s : ℤ, Complex.exp (b * (s : ℂ) ^ 2 + c * (s : ℂ) + d) =
      ∑' n : ℤ, ∫ s : ℝ,
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (s : ℂ) +
          b * (s : ℂ) ^ 2 + c * (s : ℂ) + d) := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp (b * (x : ℂ) ^ 2 + c * (x : ℂ) + d)
  have hf_cont : Continuous f := by fun_prop
  have hnorm_f : ∀ x : ℝ, ‖f x‖ = Real.exp d.re * Real.exp (b.re * x ^ 2 + c.re * x) := by
    intro x
    simp only [f, Complex.norm_exp]
    rw [← Real.exp_add]
    congr 1
    rw [show (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    simp only [add_re, mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hf_decay : f =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
    have hO := isBigO_exp_neg_sq_add_linear (neg_pos.mpr hb) c.re
    rw [Asymptotics.isBigO_iff] at hO ⊢
    obtain ⟨C, hC⟩ := hO
    refine ⟨Real.exp d.re * C, hC.mono fun x hx ↦ ?_⟩
    rw [hnorm_f x]
    have hnorm_eq : ‖Real.exp (-(-b.re) * x ^ 2 + c.re * x)‖ =
        Real.exp (b.re * x ^ 2 + c.re * x) := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), neg_neg]
    rw [← hnorm_eq]
    calc Real.exp d.re * ‖Real.exp (-(-b.re) * x ^ 2 + c.re * x)‖
        ≤ Real.exp d.re * (C * ‖|x| ^ (-(2 : ℝ))‖) :=
          mul_le_mul_of_nonneg_left hx (Real.exp_nonneg _)
      _ = Real.exp d.re * C * ‖|x| ^ (-(2 : ℝ))‖ := by ring
  -- Evaluate 𝓕 f n explicitly to prove summability
  have hFf_eq : ∀ n : ℤ, 𝓕 f (n : ℝ) =
      ∫ s : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (s : ℂ) +
        b * (s : ℂ) ^ 2 + c * (s : ℂ) + d) := by
    intro n
    rw [Real.fourier_eq]
    congr 1; ext s
    simp only [f, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hFf_eval : ∀ n : ℤ, 𝓕 f (n : ℝ) =
      ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) *
        Complex.exp (d - (c - 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ 2 / (4 * b)) := by
    intro n
    rw [hFf_eq n]
    have hrew : ∀ s : ℝ,
        -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (s : ℂ) + b * (s : ℂ) ^ 2 + c * (s : ℂ) + d =
        b * (s : ℂ) ^ 2 + (c - 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * (s : ℂ) + d := by
      intro s; ring
    simp_rw [hrew]
    exact integral_cexp_quadratic hb (c - 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) d
  have hFf_summable : Summable (fun n : ℤ ↦ 𝓕 f (n : ℝ)) := by
    -- Real part of -(c - 2πin)² / (4b) is a negative quadratic in n
    have hb_ns : 0 < Complex.normSq b := Complex.normSq_pos.mpr (by
      intro h0; rw [h0] at hb; simp at hb)
    have ha_pos : 0 < (Real.pi ^ 2 * (-b.re)) / Complex.normSq b := by
      have : 0 < -b.re := neg_pos.mpr hb
      positivity
    have hnorm_le : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n : ℤ,
        ‖𝓕 f (n : ℝ)‖ ≤ C₀ * Real.exp (-((Real.pi ^ 2 * (-b.re)) / (2 * Complex.normSq b)) *
          (n : ℝ) ^ 2) := by
      let α : ℝ := (Real.pi ^ 2 * (-b.re)) / Complex.normSq b
      -- Expand Re(d - (c - 2πin)² / (4b)) = -α n² + β₁ n + γ₀
      have hre_quad : ∃ β₁ γ₀ : ℝ, ∀ n : ℤ,
          (d - (c - 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ 2 / (4 * b)).re =
            -α * (n : ℝ) ^ 2 + β₁ * (n : ℝ) + γ₀ := by
        refine ⟨(4 * Real.pi * (c.re * b.im - c.im * b.re)) / (4 * Complex.normSq b),
          d.re - ((c.re ^ 2 - c.im ^ 2) * b.re + (2 * c.re * c.im) * b.im) /
            (4 * Complex.normSq b), fun n ↦ ?_⟩
        rw [Complex.sub_re, Complex.div_re]
        have h4b_re : (4 * b).re = 4 * b.re := by simp
        have h4b_im : (4 * b).im = 4 * b.im := by simp
        have h4b_ns : Complex.normSq (4 * b) = 16 * Complex.normSq b := by
          rw [map_mul]; norm_num
        have hsq_re : ((c - 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ 2).re =
            c.re ^ 2 - (c.im - 2 * Real.pi * (n : ℝ)) ^ 2 := by
          simp [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.I_re,
            Complex.I_im]
        have hsq_im : ((c - 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ 2).im =
            2 * c.re * (c.im - 2 * Real.pi * (n : ℝ)) := by
          simp [pow_two, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
            Complex.I_im]
          ring
        rw [h4b_re, h4b_im, h4b_ns, hsq_re, hsq_im]
        simp only [α]
        field_simp [hb_ns.ne']
        ring
      obtain ⟨β₁, γ₀, hre_eq⟩ := hre_quad
      refine ⟨‖((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ)‖ * Real.exp (γ₀ + β₁ ^ 2 / (2 * α)),
        by positivity, fun n ↦ ?_⟩
      rw [hFf_eval n, norm_mul, Complex.norm_exp, hre_eq n]
      have hquad_le : -α * (n : ℝ) ^ 2 + β₁ * (n : ℝ) + γ₀ ≤
          γ₀ + β₁ ^ 2 / (2 * α) + -(α / 2) * (n : ℝ) ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt (α / 2) * (n : ℝ) - β₁ / (2 * Real.sqrt (α / 2))) ^ 2 :=
          sq_nonneg _
        have hsq_eq : (Real.sqrt (α / 2) * (n : ℝ) - β₁ / (2 * Real.sqrt (α / 2))) ^ 2 =
            (α / 2) * (n : ℝ) ^ 2 - β₁ * (n : ℝ) + β₁ ^ 2 / (2 * α) := by
          have hs : Real.sqrt (α / 2) ^ 2 = α / 2 := Real.sq_sqrt (by positivity)
          have hs_ne : Real.sqrt (α / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have hα_ne : α ≠ 0 := ha_pos.ne'
          field_simp [hs_ne, hα_ne]
          rw [hs]
          field_simp [hα_ne]
          ring
        linarith
      calc ‖((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ)‖ *
            Real.exp (-α * (n : ℝ) ^ 2 + β₁ * (n : ℝ) + γ₀)
          ≤ ‖((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ)‖ *
            Real.exp (γ₀ + β₁ ^ 2 / (2 * α) + -(α / 2) * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad_le) (norm_nonneg _)
        _ = ‖((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ)‖ * Real.exp (γ₀ + β₁ ^ 2 / (2 * α)) *
            Real.exp (-((Real.pi ^ 2 * (-b.re)) / (2 * Complex.normSq b)) * (n : ℝ) ^ 2) := by
            rw [Real.exp_add]
            have hα2 : -(α / 2) = -((Real.pi ^ 2 * (-b.re)) / (2 * Complex.normSq b)) := by
              simp only [α]; ring
            rw [hα2]; ring
    obtain ⟨C₀, _, hC₀⟩ := hnorm_le
    refine Summable.of_norm_bounded (g := fun n : ℤ ↦
        C₀ * Real.exp (-((Real.pi ^ 2 * (-b.re)) / (2 * Complex.normSq b)) * (n : ℝ) ^ 2)) ?_ hC₀
    have hc_pos : 0 < (Real.pi ^ 2 * (-b.re)) / (2 * Complex.normSq b) :=
      div_pos (mul_pos (sq_pos_of_pos Real.pi_pos) (neg_pos.mpr hb)) (by positivity)
    exact (summable_exp_neg_sq hc_pos).mul_left C₀
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf_cont
    (b := 2) (by norm_num) hf_decay hFf_summable 0
  have hf0 : ∀ n : ℤ, AddCircle.fourier n (0 : UnitAddCircle) = 1 := fun n ↦ by
    rw [← QuotientAddGroup.mk_zero, AddCircle.fourier_coe_apply]; simp
  simp only [zero_add, QuotientAddGroup.mk_zero, hf0, mul_one] at hP
  simpa only [f, hFf_eq, Complex.ofReal_intCast] using hP

/-! ### 2. Gaussian-Weighted 2D Quadratic Exponential Sum & Exact 2D Poisson Identity -/

/-- The Gaussian-weighted 2D quadratic exponential sum at Möbius slice $d \ge 1$ and scale $X > 0$:
$$\widehat{\mathcal{R}}^{\mathrm{gauss}}_{A, B, C, d}(X, \theta) =
  \sum_{u \in \mathbb{Z}} \sum_{v \in \mathbb{Z}}
    \exp\!\left(-\pi \frac{d^2 (u^2 + v^2)}{X^2}\right)
    e\bigl(\theta d^2 (A u^2 + 2 B u v + C v^2)\bigr).$$ -/
@[expose] noncomputable def gaussQuadSum (A B C : ℤ) (X : ℝ) (d : ℕ) (θ : ℝ) : ℂ :=
  ∑' v : ℤ, ∑' u : ℤ,
    Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
        (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ))

/-- Splitting a `tsum` over `ℤ` into residue classes modulo `q₀ ≥ 1`:
`∑' u : ℤ, g u = ∑ k ∈ Finset.range q₀, ∑' s : ℤ, g (q₀ * s + k)`. -/
private lemma tsum_int_split_mod {q₀ : ℕ} (hq₀ : 1 ≤ q₀) {g : ℤ → ℂ} (hg : Summable g) :
    ∑' u : ℤ, g u = ∑ k ∈ Finset.range q₀, ∑' s : ℤ, g ((q₀ : ℤ) * s + (k : ℤ)) := by
  have hq0_pos : (0 : ℤ) < (q₀ : ℤ) := by exact_mod_cast hq₀
  let e : (Fin q₀ × ℤ) ≃ ℤ :=
    { toFun := fun p ↦ (q₀ : ℤ) * p.2 + (p.1.val : ℤ)
      invFun := fun u ↦ (⟨(u % (q₀ : ℤ)).toNat, by
        have hnn : 0 ≤ u % (q₀ : ℤ) := Int.emod_nonneg u hq0_pos.ne'
        have hlt : u % (q₀ : ℤ) < (q₀ : ℤ) := Int.emod_lt_of_pos u hq0_pos
        omega⟩, u / (q₀ : ℤ))
      left_inv := fun ⟨⟨k, hk⟩, s⟩ ↦ by
        ext
        · simp only
          have h1 : ((q₀ : ℤ) * s + (k : ℤ)) % (q₀ : ℤ) = (k : ℤ) := by
            rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [h1]
          exact Int.toNat_natCast k
        · simp only
          rw [Int.mul_add_ediv_left _ _ hq0_pos.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
            add_zero]
      right_inv := fun u ↦ by
        simp only
        have hnn : 0 ≤ u % (q₀ : ℤ) := Int.emod_nonneg u hq0_pos.ne'
        rw [Int.toNat_of_nonneg hnn]
        exact Int.mul_ediv_add_emod u (q₀ : ℤ) }
  rw [← e.tsum_eq]
  have hsum_e : Summable (fun p : Fin q₀ × ℤ ↦ g (e p)) := hg.comp_injective e.injective
  rw [hsum_e.tsum_prod]
  rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Unconditional lower bound on the real part of the dual quadratic form (valid for all
`A, B, C : ℝ` without positivity assumptions):
`(ξ² + η²) / (X⁶ * normSq Δ) ≤ Re((m₂₂ ξ² - 2 m₁₂ ξ η + m₁₁ η²) / Δ)`. -/
private lemma gaussDualQuad_re_ge_uncond (A B C : ℝ) {X : ℝ} (hX : 0 < X) (β ξ η : ℝ) :
    (ξ ^ 2 + η ^ 2) / (X ^ 6 * Complex.normSq (gaussDet A B C X β)) ≤
      ((gaussM22 C X β * (ξ : ℂ) ^ 2 - 2 * gaussM12 B β * (ξ : ℂ) * (η : ℂ) +
        gaussM11 A X β * (η : ℂ) ^ 2) / gaussDet A B C X β).re := by
  have hden_pos : 0 < Complex.normSq (gaussDet A B C X β) :=
    Complex.normSq_pos.mpr (gaussDet_ne_zero A B C hX β)
  let Q : ℂ := gaussM22 C X β * (ξ : ℂ) ^ 2 -
    2 * gaussM12 B β * (ξ : ℂ) * (η : ℂ) + gaussM11 A X β * (η : ℂ) ^ 2
  have hQ_re : Q.re = (ξ ^ 2 + η ^ 2) / X ^ 2 := by
    simp only [Q, gaussM22, gaussM12, gaussM11]
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, pow_two]
    ring
  have hQ_im : Q.im = -2 * β * (C * ξ ^ 2 - 2 * B * ξ * η + A * η ^ 2) := by
    simp only [Q, gaussM22, gaussM12, gaussM11]
    simp [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, pow_two]
    ring
  rw [show (gaussM22 C X β * (ξ : ℂ) ^ 2 -
      2 * gaussM12 B β * (ξ : ℂ) * (η : ℂ) + gaussM11 A X β * (η : ℂ) ^ 2) =
      Q from rfl, Complex.div_re, hQ_re, hQ_im, gaussDet_re, gaussDet_im]
  have hnum : (ξ ^ 2 + η ^ 2) / X ^ 2 *
        (1 / X ^ 4 - 4 * β ^ 2 * (A * C - B ^ 2)) /
        Complex.normSq (gaussDet A B C X β) +
      (-2 * β * (C * ξ ^ 2 - 2 * B * ξ * η + A * η ^ 2)) *
        (-2 * β * (A + C) / X ^ 2) /
        Complex.normSq (gaussDet A B C X β) =
      ((ξ ^ 2 + η ^ 2) / X ^ 6 +
        (4 * β ^ 2 / X ^ 2) * ((C * ξ - B * η) ^ 2 + (B * ξ - A * η) ^ 2)) /
        Complex.normSq (gaussDet A B C X β) := by ring
  rw [hnum, show (ξ ^ 2 + η ^ 2) / (X ^ 6 * Complex.normSq (gaussDet A B C X β)) =
      ((ξ ^ 2 + η ^ 2) / X ^ 6) / Complex.normSq (gaussDet A B C X β) by ring]
  apply div_le_div_of_nonneg_right _ hden_pos.le
  have hnn2 : 0 ≤ (4 * β ^ 2 / X ^ 2) * ((C * ξ - B * η) ^ 2 + (B * ξ - A * η) ^ 2) := by
    positivity
  linarith

private lemma summable_gaussQuadIntegral_m (A B C : ℤ) {X : ℝ} (hX : 0 < X)
    {d q₀ : ℕ} (hd : 1 ≤ d) (hq₀ : 1 ≤ q₀) (β : ℝ) (n : ℤ) :
    Summable (fun m : ℤ ↦
      ‖gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
        ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hden_pos : 0 < Complex.normSq (gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β) :=
    Complex.normSq_pos.mpr (gaussDet_ne_zero (A : ℝ) (B : ℝ) (C : ℝ) hX β)
  let c₀ : ℝ := Real.pi / (X ^ 6 * Complex.normSq (gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β) *
      ((d : ℝ) * (q₀ : ℝ)) ^ 2)
  have hc₀ : 0 < c₀ := by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_exp_neg_sq hc₀).mul_left (1 / Real.sqrt ‖gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β‖))
  rw [norm_gaussQuadIntegral_eq (A : ℝ) (B : ℝ) (C : ℝ) hX]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hre := gaussDualQuad_re_ge_uncond (A : ℝ) (B : ℝ) (C : ℝ) hX β
    ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
  have hpi := Real.pi_pos
  have hmul : Real.pi * (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ^ 2 +
      ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ^ 2) /
      (X ^ 6 * Complex.normSq (gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β)) =
      c₀ * (n : ℝ) ^ 2 + c₀ * (m : ℝ) ^ 2 := by
    simp only [c₀]; ring
  have hnn : 0 ≤ c₀ * (n : ℝ) ^ 2 := by positivity
  have hre' : Real.pi * ((((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ^ 2 +
      ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ^ 2) /
      (X ^ 6 * Complex.normSq (gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β))) =
      c₀ * (n : ℝ) ^ 2 + c₀ * (m : ℝ) ^ 2 := by rw [← mul_div_assoc, hmul]
  nlinarith

private lemma summable_gaussQuadIntegral_n (A B C : ℤ) {X : ℝ} (hX : 0 < X)
    {d q₀ : ℕ} (hd : 1 ≤ d) (hq₀ : 1 ≤ q₀) (β : ℝ) :
    Summable (fun n : ℤ ↦ ∑' m : ℤ,
      ‖gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
        ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hden_pos : 0 < Complex.normSq (gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β) :=
    Complex.normSq_pos.mpr (gaussDet_ne_zero (A : ℝ) (B : ℝ) (C : ℝ) hX β)
  let c₀ : ℝ := Real.pi / (X ^ 6 * Complex.normSq (gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β) *
      ((d : ℝ) * (q₀ : ℝ)) ^ 2)
  have hc₀ : 0 < c₀ := by positivity
  let C_m : ℝ := (1 / Real.sqrt ‖gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β‖) *
      ∑' m : ℤ, Real.exp (-c₀ * (m : ℝ) ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_exp_neg_sq hc₀).mul_left C_m)
  have hpt : ∀ m : ℤ,
      ‖gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
        ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ ≤
      (1 / Real.sqrt ‖gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β‖) *
        Real.exp (-c₀ * (n : ℝ) ^ 2) * Real.exp (-c₀ * (m : ℝ) ^ 2) := by
    intro m
    rw [norm_gaussQuadIntegral_eq (A : ℝ) (B : ℝ) (C : ℝ) hX]
    conv_rhs => rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hre := gaussDualQuad_re_ge_uncond (A : ℝ) (B : ℝ) (C : ℝ) hX β
      ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
    have hpi := Real.pi_pos
    have hre' : Real.pi * ((((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ^ 2 +
        ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ^ 2) /
        (X ^ 6 * Complex.normSq (gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β))) =
        c₀ * (n : ℝ) ^ 2 + c₀ * (m : ℝ) ^ 2 := by simp only [c₀]; ring
    nlinarith
  calc ∑' m : ℤ, ‖gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
          ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖
      ≤ ∑' m : ℤ, (1 / Real.sqrt ‖gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β‖) *
          Real.exp (-c₀ * (n : ℝ) ^ 2) * Real.exp (-c₀ * (m : ℝ) ^ 2) :=
        Summable.tsum_le_tsum hpt (summable_gaussQuadIntegral_m A B C hX hd hq₀ β n)
          ((summable_exp_neg_sq hc₀).mul_left _)
    _ = C_m * Real.exp (-c₀ * (n : ℝ) ^ 2) := by
        rw [tsum_mul_left]; simp only [C_m]; ring

private lemma cpow_ofReal_mul_pos {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((r : ℂ) * z) ^ w = (r : ℂ) ^ w * z ^ w := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr hz, Complex.ofReal_log hr.le,
    add_mul, Complex.exp_add]

private lemma gaussQuadSum_class_poisson (A B C : ℤ) {X : ℝ} (hX : 0 < X)
    {d q₀ : ℕ} (hd : 1 ≤ d) (hq₀_pos : 1 ≤ q₀) (β : ℝ) (k ℓ : ℕ) :
    (∑' t : ℤ, ∑' s : ℤ,
      Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 *
          ((((q₀ : ℤ) * s + (k : ℤ) : ℤ) : ℂ) ^ 2 +
            (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
          (((d : ℤ) ^ 2 * (A * ((q₀ : ℤ) * s + (k : ℤ)) ^ 2 +
            2 * B * ((q₀ : ℤ) * s + (k : ℤ)) * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
            C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2) : ℤ) : ℂ))) =
    (1 / ((d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2)) * ∑' n : ℤ, ∑' m : ℤ,
      addCharMod q₀ (n * (k : ℤ) + m * (ℓ : ℤ)) *
        gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
          ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
  have hdq₀_pos : (0 : ℝ) < (d : ℝ) * (q₀ : ℝ) := by positivity
  -- Inner 1D Poisson summation in s for each fixed t
  have hb_s : (-(Real.pi : ℂ) * (d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2 * gaussM11 (A : ℝ) X β).re < 0 := by
    have hre : (-(Real.pi : ℂ) * (d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2 * gaussM11 (A : ℝ) X β).re =
        -(Real.pi * (d : ℝ) ^ 2 * (q₀ : ℝ) ^ 2 / X ^ 2) := by
      have h1 : (-(Real.pi : ℂ) * (d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2) =
          ((-(Real.pi * (d : ℝ) ^ 2 * (q₀ : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, gaussM11_re]
      ring
    rw [hre]
    have : 0 < Real.pi * (d : ℝ) ^ 2 * (q₀ : ℝ) ^ 2 / X ^ 2 := by positivity
    linarith
  have hinner_s : ∀ t : ℤ,
      (∑' s : ℤ,
        Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 *
            ((((q₀ : ℤ) * s + (k : ℤ) : ℤ) : ℂ) ^ 2 +
              (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
            (((d : ℤ) ^ 2 * (A * ((q₀ : ℤ) * s + (k : ℤ)) ^ 2 +
              2 * B * ((q₀ : ℤ) * s + (k : ℤ)) * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
              C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2) : ℤ) : ℂ))) =
      ∑' n : ℤ, (1 / ((d : ℂ) * (q₀ : ℂ))) * addCharMod q₀ (n * (k : ℤ)) *
        ((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ) *
        Complex.exp ((-(Real.pi : ℂ) * gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) *
            ((d : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ)) ^ 2 +
          (2 * (Real.pi : ℂ) * Complex.I *
            (gaussM12 (B : ℝ) β / gaussM11 (A : ℝ) X β *
              (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ))) *
            ((d : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ)) +
          (-(Real.pi : ℂ) * (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ) ^ 2 /
            gaussM11 (A : ℝ) X β)) := by
    intro t
    set y_t : ℝ := (d : ℝ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ)
    let c_s : ℂ := -2 * (Real.pi : ℂ) * (d : ℂ) * (q₀ : ℂ) *
      (gaussM11 (A : ℝ) X β * ((d : ℂ) * (k : ℂ)) + gaussM12 (B : ℝ) β * (y_t : ℂ))
    let d_s : ℂ := -(Real.pi : ℂ) * gaussM11 (A : ℝ) X β * ((d : ℂ) * (k : ℂ)) ^ 2 -
      2 * (Real.pi : ℂ) * gaussM12 (B : ℝ) β * ((d : ℂ) * (k : ℂ)) * (y_t : ℂ) -
      (Real.pi : ℂ) * gaussM22 (C : ℝ) X β * (y_t : ℂ) ^ 2
    have hrew_s : ∀ s : ℝ,
        -(Real.pi : ℂ) * ((d : ℂ) ^ 2 *
            (((q₀ : ℂ) * (s : ℂ) + (k : ℂ)) ^ 2 + (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ) ^ 2)) /
            (X : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
            ((d : ℂ) ^ 2 * ((A : ℂ) * ((q₀ : ℂ) * (s : ℂ) + (k : ℂ)) ^ 2 +
              2 * (B : ℂ) * ((q₀ : ℂ) * (s : ℂ) + (k : ℂ)) *
                (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ) +
              (C : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ) ^ 2)) =
        (-(Real.pi : ℂ) * (d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2 * gaussM11 (A : ℝ) X β) * (s : ℂ) ^ 2 +
          c_s * (s : ℂ) + d_s := by
      intro s
      simp only [c_s, d_s, y_t, gaussM11, gaussM12, gaussM22]
      push_cast; ring
    have hterm_s : ∀ s : ℤ,
        Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 *
            ((((q₀ : ℤ) * s + (k : ℤ) : ℤ) : ℂ) ^ 2 +
              (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
            (((d : ℤ) ^ 2 * (A * ((q₀ : ℤ) * s + (k : ℤ)) ^ 2 +
              2 * B * ((q₀ : ℤ) * s + (k : ℤ)) * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
              C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2) : ℤ) : ℂ)) =
        Complex.exp ((-(Real.pi : ℂ) * (d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2 * gaussM11 (A : ℝ) X β) *
          (s : ℂ) ^ 2 + c_s * (s : ℂ) + d_s) := by
      intro s
      congr 1
      have h := hrew_s (s : ℝ)
      push_cast at h ⊢
      exact h
    simp_rw [hterm_s]
    rw [poisson_cexp_quadratic hb_s c_s d_s]
    congr 1; ext n
    -- Evaluate the 1D integral via integral_cexp_quadratic and compare
    have hrew2 : ∀ s : ℝ,
        -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (s : ℂ) +
          (-(Real.pi : ℂ) * (d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2 * gaussM11 (A : ℝ) X β) * (s : ℂ) ^ 2 +
          c_s * (s : ℂ) + d_s =
        (-(Real.pi : ℂ) * (d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2 * gaussM11 (A : ℝ) X β) * (s : ℂ) ^ 2 +
          (c_s - 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * (s : ℂ) + d_s := by
      intro s; ring
    simp_rw [hrew2]
    rw [integral_cexp_quadratic hb_s]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq₀_ne : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hm11_ne : gaussM11 (A : ℝ) X β ≠ 0 := gaussM11_ne_zero (A : ℝ) hX β
    have hpref :
        ((Real.pi : ℂ) / -(-(Real.pi : ℂ) * (d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2 *
          gaussM11 (A : ℝ) X β)) ^ (1 / 2 : ℂ) =
        (1 / ((d : ℂ) * (q₀ : ℂ))) * ((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ) := by
      have h1 : (Real.pi : ℂ) / -(-(Real.pi : ℂ) * (d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2 *
          gaussM11 (A : ℝ) X β) =
          ((1 / ((d : ℝ) * (q₀ : ℝ)) ^ 2 : ℝ) : ℂ) * ((1 : ℂ) / gaussM11 (A : ℝ) X β) := by
        push_cast; field_simp [hpi_ne, hd_ne, hq₀_ne, hm11_ne]
      rw [h1, cpow_ofReal_mul_pos (by positivity) (div_ne_zero one_ne_zero hm11_ne)]
      have h2 : ((1 / ((d : ℝ) * (q₀ : ℝ)) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
          (1 / ((d : ℂ) * (q₀ : ℂ))) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
          Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hdq₀_pos.le]
        push_cast; rfl
      rw [h2]
    rw [hpref]
    -- Combine addCharMod q₀ (n * k) with exp
    simp only [addCharMod]
    rw [show (1 / ((d : ℂ) * (q₀ : ℂ))) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n * (k : ℤ) : ℤ) : ℂ) / (q₀ : ℂ)) *
        ((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ) *
        Complex.exp ((-(Real.pi : ℂ) * gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) *
            ((d : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ)) ^ 2 +
          (2 * (Real.pi : ℂ) * Complex.I *
            (gaussM12 (B : ℝ) β / gaussM11 (A : ℝ) X β *
              (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ))) *
            ((d : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ)) +
          (-(Real.pi : ℂ) * (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ) ^ 2 /
            gaussM11 (A : ℝ) X β)) =
        (1 / ((d : ℂ) * (q₀ : ℂ))) * ((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n * (k : ℤ) : ℤ) : ℂ) / (q₀ : ℂ)) *
          Complex.exp ((-(Real.pi : ℂ) * gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) *
              ((d : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ)) ^ 2 +
            (2 * (Real.pi : ℂ) * Complex.I *
              (gaussM12 (B : ℝ) β / gaussM11 (A : ℝ) X β *
                (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ))) *
              ((d : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ)) +
            (-(Real.pi : ℂ) * (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ) ^ 2 /
              gaussM11 (A : ℝ) X β))) by ring]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    simp only [c_s, d_s, y_t, gaussSchur]
    push_cast
    field_simp [hpi_ne, hd_ne, hq₀_ne, hm11_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hinner_s]
  -- Now swap ∑' t and ∑' n via Summable.tsum_comm
  have hm11_re : 0 < (gaussM11 (A : ℝ) X β).re := by rw [gaussM11_re]; positivity
  have hsch_re : 0 < (gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β).re :=
    gaussSchur_re_pos (A : ℝ) (B : ℝ) (C : ℝ) hX β
  have hswap : Summable (fun p : ℤ × ℤ ↦
      (1 / ((d : ℂ) * (q₀ : ℂ))) * addCharMod q₀ (p.2 * (k : ℤ)) *
        ((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ) *
        Complex.exp ((-(Real.pi : ℂ) * gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) *
            ((d : ℂ) * (((q₀ : ℤ) * p.1 + (ℓ : ℤ) : ℤ) : ℂ)) ^ 2 +
          (2 * (Real.pi : ℂ) * Complex.I *
            (gaussM12 (B : ℝ) β / gaussM11 (A : ℝ) X β *
              (((p.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ))) *
            ((d : ℂ) * (((q₀ : ℤ) * p.1 + (ℓ : ℤ) : ℤ) : ℂ)) +
          (-(Real.pi : ℂ) * (((p.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ) ^ 2 /
            gaussM11 (A : ℝ) X β))) := by
    -- Bound the real part of the exponent as -c₁ t² - c₂ n² + const
    have hinv_re : 0 < (gaussM11 (A : ℝ) X β)⁻¹.re := by
      rw [Complex.inv_re]
      exact div_pos hm11_re (Complex.normSq_pos.mpr (gaussM11_ne_zero (A : ℝ) hX β))
    -- Notice: Re(-π m_schur y² + 2πi (m12/m11) ξ y - π ξ² / m11)
    --   = -π (y²/X²) - π Re(1/m11) (ξ - 2 β B y)² (EXACT completion of square!)
    have hre_exact : ∀ (y ξ : ℝ),
        ((-(Real.pi : ℂ) * gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) * (y : ℂ) ^ 2 +
          (2 * (Real.pi : ℂ) * Complex.I * (gaussM12 (B : ℝ) β / gaussM11 (A : ℝ) X β *
            (ξ : ℂ))) * (y : ℂ) +
          (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2 / gaussM11 (A : ℝ) X β)).re =
        -(Real.pi / X ^ 2) * y ^ 2 -
          Real.pi * (gaussM11 (A : ℝ) X β)⁻¹.re * (ξ - 2 * β * (B : ℝ) * y) ^ 2 := by
      intro y ξ
      have hm12_sq : gaussM12 (B : ℝ) β ^ 2 = ((-(4 * β ^ 2 * (B : ℝ) ^ 2) : ℝ) : ℂ) := by
        simp only [gaussM12]; ring_nf; rw [Complex.I_sq]; push_cast; ring
      have hI_m12 : Complex.I * gaussM12 (B : ℝ) β = ((2 * β * (B : ℝ) : ℝ) : ℂ) := by
        simp only [gaussM12]; ring_nf; rw [Complex.I_sq]; push_cast; ring
      have hsplit : (-(Real.pi : ℂ) * gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) * (y : ℂ) ^ 2 +
          (2 * (Real.pi : ℂ) * Complex.I * (gaussM12 (B : ℝ) β / gaussM11 (A : ℝ) X β *
            (ξ : ℂ))) * (y : ℂ) +
          (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2 / gaussM11 (A : ℝ) X β) =
          -(Real.pi : ℂ) * gaussM22 (C : ℝ) X β * (y : ℂ) ^ 2 -
            ((Real.pi * (ξ - 2 * β * (B : ℝ) * y) ^ 2 : ℝ) : ℂ) *
              (gaussM11 (A : ℝ) X β)⁻¹ := by
        simp only [gaussSchur, div_eq_mul_inv]
        have h1 : 2 * (Real.pi : ℂ) * Complex.I *
            (gaussM12 (B : ℝ) β * (gaussM11 (A : ℝ) X β)⁻¹ * (ξ : ℂ)) =
            2 * (Real.pi : ℂ) * (Complex.I * gaussM12 (B : ℝ) β) *
              (gaussM11 (A : ℝ) X β)⁻¹ * (ξ : ℂ) := by ring
        rw [h1, hI_m12, hm12_sq]
        push_cast; ring
      rw [hsplit, sub_re]
      have hr1 : (-(Real.pi : ℂ) * gaussM22 (C : ℝ) X β * (y : ℂ) ^ 2).re =
          -(Real.pi / X ^ 2) * y ^ 2 := by
        have : -(Real.pi : ℂ) * gaussM22 (C : ℝ) X β * (y : ℂ) ^ 2 =
            ((-(Real.pi * y ^ 2) : ℝ) : ℂ) * gaussM22 (C : ℝ) X β := by push_cast; ring
        rw [this, mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, gaussM22_re]
        ring
      have hr2 : (((Real.pi * (ξ - 2 * β * (B : ℝ) * y) ^ 2 : ℝ) : ℂ) *
          (gaussM11 (A : ℝ) X β)⁻¹).re =
          Real.pi * (gaussM11 (A : ℝ) X β)⁻¹.re * (ξ - 2 * β * (B : ℝ) * y) ^ 2 := by
        rw [mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      rw [hr1, hr2]
    -- From -a y² - b (ξ - M y)² ≤ -(a / (2 (1 + ...))) y² - ...:
    -- Use elementary Cauchy: (ξ - M y)² ≥ (1/2) ξ² - M² y² → pick δ₀ ∈ (0, 1) small enough!
    let a₀ : ℝ := Real.pi / X ^ 2
    let b₀ : ℝ := Real.pi * (gaussM11 (A : ℝ) X β)⁻¹.re
    let M₀ : ℝ := 2 * β * (B : ℝ)
    let θ₀ : ℝ := min (1 / 2) (a₀ / (2 * (b₀ * M₀ ^ 2 + 1)))
    have hθ₀_pos : 0 < θ₀ := lt_min (by norm_num) (by positivity)
    have hθ₀_le : θ₀ ≤ 1 / 2 := min_le_left _ _
    have hquad_sep : ∀ y ξ : ℝ,
        -a₀ * y ^ 2 - b₀ * (ξ - M₀ * y) ^ 2 ≤
          -(a₀ / 2) * y ^ 2 - (b₀ * θ₀ / 2) * ξ ^ 2 := by
      intro y ξ
      have h1 : (ξ - M₀ * y) ^ 2 ≥ (θ₀ / 2) * ξ ^ 2 - θ₀ * M₀ ^ 2 * y ^ 2 := by
        have h2 : ξ ^ 2 ≤ 2 * (ξ - M₀ * y) ^ 2 + 2 * (M₀ * y) ^ 2 := by
          nlinarith [sq_nonneg (ξ - 2 * M₀ * y)]
        have h3 : (θ₀ / 2) * ξ ^ 2 - θ₀ * M₀ ^ 2 * y ^ 2 ≤ θ₀ * (ξ - M₀ * y) ^ 2 := by
          nlinarith [hθ₀_pos]
        have h4 : θ₀ * (ξ - M₀ * y) ^ 2 ≤ (ξ - M₀ * y) ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) (by linarith)
        linarith
      have h2 : b₀ * θ₀ * M₀ ^ 2 ≤ a₀ / 2 := by
        have hθ2 : θ₀ ≤ a₀ / (2 * (b₀ * M₀ ^ 2 + 1)) := min_le_right _ _
        have hden : 0 < 2 * (b₀ * M₀ ^ 2 + 1) := by positivity
        have hmul : θ₀ * (2 * (b₀ * M₀ ^ 2 + 1)) ≤ a₀ := (le_div_iff₀ hden).mp hθ2
        nlinarith [hθ₀_pos]
      have h3 : b₀ * ((θ₀ / 2) * ξ ^ 2 - θ₀ * M₀ ^ 2 * y ^ 2) ≤ b₀ * (ξ - M₀ * y) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      nlinarith [sq_nonneg y]
    -- Bound y² = (d q₀ t + d ℓ)² ≥ (1/2) (d q₀)² t² - (d ℓ)²
    let c_t : ℝ := (a₀ / 4) * ((d : ℝ) * (q₀ : ℝ)) ^ 2
    let c_n : ℝ := (b₀ * θ₀ / 2) / ((d : ℝ) * (q₀ : ℝ)) ^ 2
    let K_pref : ℝ := ‖(1 / ((d : ℂ) * (q₀ : ℂ))) *
      ((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ)‖ *
      Real.exp ((a₀ / 2) * ((d : ℝ) * (ℓ : ℝ)) ^ 2)
    have hprod_sum : Summable (fun p : ℤ × ℤ ↦
        K_pref * (Real.exp (-c_t * (p.1 : ℝ) ^ 2) * Real.exp (-c_n * (p.2 : ℝ) ^ 2))) :=
      ((summable_exp_neg_sq (by positivity)).mul_of_nonneg
        (summable_exp_neg_sq (by positivity))
        (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)).mul_left K_pref
    refine Summable.of_norm_bounded hprod_sum (fun ⟨t, n⟩ ↦ ?_)
    have hadd_norm : ‖addCharMod q₀ (n * (k : ℤ))‖ = 1 := by
      simp only [addCharMod, Complex.norm_exp]
      have : (2 * (Real.pi : ℂ) * Complex.I * ((n * (k : ℤ) : ℤ) : ℂ) / (q₀ : ℂ)).re = 0 := by
        have h : 2 * (Real.pi : ℂ) * Complex.I * ((n * (k : ℤ) : ℤ) : ℂ) / (q₀ : ℂ) =
            ((2 * Real.pi * ((n * (k : ℤ) : ℤ) : ℝ) / (q₀ : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [this, Real.exp_zero]
    rw [norm_mul, norm_mul, norm_mul, hadd_norm, mul_one, Complex.norm_exp]
    have hre := hre_exact ((d : ℝ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ))
      ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
    have hcast_y : ((d : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ)) =
        (((d : ℝ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast_y, hre]
    have hsep := hquad_sep ((d : ℝ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ))
      ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
    have hy_sq : ((d : ℝ) * (q₀ : ℝ)) ^ 2 * (t : ℝ) ^ 2 / 2 - ((d : ℝ) * (ℓ : ℝ)) ^ 2 ≤
        ((d : ℝ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ)) ^ 2 := by
      have h1 : (d : ℝ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ) =
          (d : ℝ) * (q₀ : ℝ) * (t : ℝ) + (d : ℝ) * (ℓ : ℝ) := by push_cast; ring
      rw [h1]
      nlinarith [sq_nonneg ((d : ℝ) * (q₀ : ℝ) * (t : ℝ) + 2 * (d : ℝ) * (ℓ : ℝ))]
    have hexp_le :
        -a₀ * ((d : ℝ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ)) ^ 2 -
          b₀ * ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)) -
            M₀ * ((d : ℝ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ))) ^ 2 ≤
        (a₀ / 2) * ((d : ℝ) * (ℓ : ℝ)) ^ 2 + (-c_t * (t : ℝ) ^ 2) + (-c_n * (n : ℝ) ^ 2) := by
      have hcn : (b₀ * θ₀ / 2) * ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ^ 2 = c_n * (n : ℝ) ^ 2 := by
        simp only [c_n]; ring
      have hct : (a₀ / 2) * (((d : ℝ) * (q₀ : ℝ)) ^ 2 * (t : ℝ) ^ 2 / 2 -
          ((d : ℝ) * (ℓ : ℝ)) ^ 2) =
          c_t * (t : ℝ) ^ 2 - (a₀ / 2) * ((d : ℝ) * (ℓ : ℝ)) ^ 2 := by
        simp only [c_t]; ring
      have ha_mul : (a₀ / 2) * (((d : ℝ) * (q₀ : ℝ)) ^ 2 * (t : ℝ) ^ 2 / 2 -
          ((d : ℝ) * (ℓ : ℝ)) ^ 2) ≤
          (a₀ / 2) * ((d : ℝ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hy_sq (by positivity)
      linarith
    calc ‖(1 : ℂ) / ((d : ℂ) * (q₀ : ℂ))‖ * ‖((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ)‖ *
          Real.exp (-a₀ * ((d : ℝ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ)) ^ 2 -
            b₀ * ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)) -
              M₀ * ((d : ℝ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ))) ^ 2)
        ≤ ‖(1 : ℂ) / ((d : ℂ) * (q₀ : ℂ))‖ * ‖((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ)‖ *
          Real.exp ((a₀ / 2) * ((d : ℝ) * (ℓ : ℝ)) ^ 2 +
            (-c_t * (t : ℝ) ^ 2) + (-c_n * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = K_pref * (Real.exp (-c_t * (t : ℝ) ^ 2) * Real.exp (-c_n * (n : ℝ) ^ 2)) := by
          simp only [K_pref, norm_mul, Real.exp_add]; ring
  rw [← Summable.tsum_comm (f := fun t n : ℤ ↦
      (1 / ((d : ℂ) * (q₀ : ℂ))) * addCharMod q₀ (n * (k : ℤ)) *
        ((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ) *
        Complex.exp ((-(Real.pi : ℂ) * gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) *
            ((d : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ)) ^ 2 +
          (2 * (Real.pi : ℂ) * Complex.I *
            (gaussM12 (B : ℝ) β / gaussM11 (A : ℝ) X β *
              (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ))) *
            ((d : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ)) +
          (-(Real.pi : ℂ) * (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ) ^ 2 /
            gaussM11 (A : ℝ) X β))) hswap]
  -- Outer 1D Poisson summation in t for each fixed n
  have houter_n : ∀ n : ℤ,
      (∑' t : ℤ, (1 / ((d : ℂ) * (q₀ : ℂ))) * addCharMod q₀ (n * (k : ℤ)) *
        ((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ) *
        Complex.exp ((-(Real.pi : ℂ) * gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) *
            ((d : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ)) ^ 2 +
          (2 * (Real.pi : ℂ) * Complex.I *
            (gaussM12 (B : ℝ) β / gaussM11 (A : ℝ) X β *
              (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ))) *
            ((d : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ)) +
          (-(Real.pi : ℂ) * (((n : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ) ^ 2 /
            gaussM11 (A : ℝ) X β))) =
      (1 / ((d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2)) * ∑' m : ℤ,
        addCharMod q₀ (n * (k : ℤ) + m * (ℓ : ℤ)) *
          gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
            ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) := by
    intro n
    rw [tsum_mul_left]
    set ξ_n : ℝ := (n : ℝ) / ((d : ℝ) * (q₀ : ℝ))
    let b_t : ℂ := -(Real.pi : ℂ) * (d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2 *
      gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β
    have hb_t : b_t.re < 0 := by
      have h1 : b_t = ((-(Real.pi * (d : ℝ) ^ 2 * (q₀ : ℝ) ^ 2) : ℝ) : ℂ) *
          gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β := by
        simp only [b_t]; push_cast; ring
      rw [h1, mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have : 0 < Real.pi * (d : ℝ) ^ 2 * (q₀ : ℝ) ^ 2 := by positivity
      nlinarith
    let c_t' : ℂ := -2 * (Real.pi : ℂ) * (d : ℂ) * (q₀ : ℂ) *
      (gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β * ((d : ℂ) * (ℓ : ℂ)) -
        Complex.I * (gaussM12 (B : ℝ) β / gaussM11 (A : ℝ) X β * (ξ_n : ℂ)))
    let d_t' : ℂ := -(Real.pi : ℂ) * gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β *
        ((d : ℂ) * (ℓ : ℂ)) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (gaussM12 (B : ℝ) β / gaussM11 (A : ℝ) X β * (ξ_n : ℂ)) *
        ((d : ℂ) * (ℓ : ℂ)) -
      (Real.pi : ℂ) * (ξ_n : ℂ) ^ 2 / gaussM11 (A : ℝ) X β
    have hterm_t : ∀ t : ℤ,
        Complex.exp ((-(Real.pi : ℂ) * gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) *
            ((d : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ)) ^ 2 +
          (2 * (Real.pi : ℂ) * Complex.I *
            (gaussM12 (B : ℝ) β / gaussM11 (A : ℝ) X β * (ξ_n : ℂ))) *
            ((d : ℂ) * (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ)) +
          (-(Real.pi : ℂ) * (ξ_n : ℂ) ^ 2 / gaussM11 (A : ℝ) X β)) =
        Complex.exp (b_t * (t : ℂ) ^ 2 + c_t' * (t : ℂ) + d_t') := by
      intro t; congr 1; simp only [b_t, c_t', d_t']; push_cast; ring
    simp_rw [hterm_t]
    rw [poisson_cexp_quadratic hb_t c_t' d_t']
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext m
    have hrew3 : ∀ s : ℝ,
        -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (s : ℂ) + b_t * (s : ℂ) ^ 2 +
          c_t' * (s : ℂ) + d_t' =
        b_t * (s : ℂ) ^ 2 + (c_t' - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (s : ℂ) +
          d_t' := by intro s; ring
    simp_rw [hrew3]
    rw [integral_cexp_quadratic hb_t, gaussQuadIntegral_closed_form (A : ℝ) (B : ℝ) (C : ℝ) hX]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq₀_ne : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hm11_ne : gaussM11 (A : ℝ) X β ≠ 0 := gaussM11_ne_zero (A : ℝ) hX β
    have hsch_ne : gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β ≠ 0 :=
      gaussSchur_ne_zero (A : ℝ) (B : ℝ) (C : ℝ) hX β
    have hmul_det : gaussM11 (A : ℝ) X β * gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β =
        gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β :=
      gaussM11_mul_gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) hX β
    have hpref2 :
        ((Real.pi : ℂ) / -b_t) ^ (1 / 2 : ℂ) =
        (1 / ((d : ℂ) * (q₀ : ℂ))) *
          ((1 : ℂ) / gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) ^ (1 / 2 : ℂ) := by
      have h1 : (Real.pi : ℂ) / -b_t =
          ((1 / ((d : ℝ) * (q₀ : ℝ)) ^ 2 : ℝ) : ℂ) *
            ((1 : ℂ) / gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) := by
        simp only [b_t]; push_cast; field_simp [hpi_ne, hd_ne, hq₀_ne, hsch_ne]
      rw [h1, cpow_ofReal_mul_pos (by positivity) (div_ne_zero one_ne_zero hsch_ne)]
      have h2 : ((1 / ((d : ℝ) * (q₀ : ℝ)) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
          (1 / ((d : ℂ) * (q₀ : ℂ))) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
          Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hdq₀_pos.le]
        push_cast; rfl
      rw [h2]
    rw [hpref2]
    simp only [addCharMod]
    -- Match prefactors and exponents
    have hcomb :
        (1 / ((d : ℂ) * (q₀ : ℂ))) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n * (k : ℤ) : ℤ) : ℂ) / (q₀ : ℂ)) *
          ((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ) *
          ((1 / ((d : ℂ) * (q₀ : ℂ))) *
            ((1 : ℂ) / gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) ^ (1 / 2 : ℂ) *
            Complex.exp (d_t' -
              (c_t' - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ 2 / (4 * b_t))) =
        (1 / ((d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2)) *
          ((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ) *
          ((1 : ℂ) / gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) ^ (1 / 2 : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n * (k : ℤ) : ℤ) : ℂ) / (q₀ : ℂ) +
            (d_t' - (c_t' - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ 2 / (4 * b_t))) := by
      rw [Complex.exp_add]; ring
    rw [hcomb]
    have hcomb2 :
        (1 / ((d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2)) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((n * (k : ℤ) + m * (ℓ : ℤ) : ℤ) : ℂ) / (q₀ : ℂ)) *
            (((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ) *
              ((1 : ℂ) / gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) ^ (1 / 2 : ℂ) *
              Complex.exp (-(Real.pi : ℂ) * (gaussM22 (C : ℝ) X β * (ξ_n : ℂ) ^ 2 -
                2 * gaussM12 (B : ℝ) β * (ξ_n : ℂ) *
                  (((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ) +
                gaussM11 (A : ℝ) X β *
                  (((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ) ^ 2) /
                gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β))) =
        (1 / ((d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2)) *
          ((1 : ℂ) / gaussM11 (A : ℝ) X β) ^ (1 / 2 : ℂ) *
          ((1 : ℂ) / gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β) ^ (1 / 2 : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((n * (k : ℤ) + m * (ℓ : ℤ) : ℤ) : ℂ) / (q₀ : ℂ) +
            (-(Real.pi : ℂ) * (gaussM22 (C : ℝ) X β * (ξ_n : ℂ) ^ 2 -
                2 * gaussM12 (B : ℝ) β * (ξ_n : ℂ) *
                  (((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ) +
                gaussM11 (A : ℝ) X β *
                  (((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)) : ℝ) : ℂ) ^ 2) /
                gaussDet (A : ℝ) (B : ℝ) (C : ℝ) X β)) := by
      rw [Complex.exp_add]; ring
    rw [hcomb2]
    congr 1; congr 1
    rw [← hmul_det]
    simp only [b_t, c_t', d_t', ξ_n]
    have hsch_eq : gaussM11 (A : ℝ) X β * gaussSchur (A : ℝ) (B : ℝ) (C : ℝ) X β +
        gaussM12 (B : ℝ) β ^ 2 = gaussM11 (A : ℝ) X β * gaussM22 (C : ℝ) X β := by
      rw [hmul_det, gaussDet]; ring
    push_cast
    field_simp [hpi_ne, hd_ne, hq₀_ne, hm11_ne, hsch_ne]
    ring_nf
    rw [Complex.I_sq]
    linear_combination -4 * (n : ℂ) ^ 2 * hsch_eq
  simp_rw [houter_n]
  rw [tsum_mul_left]

/-- **Exact 2D Gaussian Poisson Summation Identity (`eq:cRfuIs`, `Apoll19.tex:3704`)**:
for $A, B, C \in \mathbb{Z}$, $X > 0$, $d \ge 1$, $q \ge 1$, $r \in \mathbb{Z}$,
$\beta \in \mathbb{R}$, with $\tilde q = \gcd(d^2, q)$, $q_0 = q / \tilde q$, and
$u_0 = d^2 / \tilde q$,
$$\widehat{\mathcal{R}}^{\mathrm{gauss}}_{A, B, C, d}\!\left(X, \frac{r}{q} + \beta\right) =
  \frac{1}{d^2} \sum_{n \in \mathbb{Z}} \sum_{m \in \mathbb{Z}}
    \mathcal{J}^{\mathrm{gauss}}\!\left(A, B, C, X, \beta,
      \frac{n}{d q_0}, \frac{m}{d q_0}\right)
    \mathcal{S}_{A, B, C}(q_0, r u_0; n, m).$$ -/
theorem gaussQuadSum_poisson (A B C : ℤ) {X : ℝ} (hX : 0 < X)
    {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (r : ℤ) (β : ℝ) :
    let qtilde := Nat.gcd (d ^ 2) q
    let q₀ := q / qtilde
    let u₀ := d ^ 2 / qtilde
    gaussQuadSum A B C X d ((r : ℝ) / (q : ℝ) + β) =
      (1 / (d : ℂ) ^ 2) * ∑' n : ℤ, ∑' m : ℤ,
        gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
          ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) *
          expSumQuad A B C q₀ (r * (u₀ : ℤ)) n m := by
  intro qtilde q₀ u₀
  have hqt_pos : 0 < qtilde := Nat.gcd_pos_of_pos_right _ (by omega)
  have hqt_dvd_q : qtilde ∣ q := Nat.gcd_dvd_right _ _
  have hqt_dvd_d2 : qtilde ∣ d ^ 2 := Nat.gcd_dvd_left _ _
  have hq₀_pos : 1 ≤ q₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hqt_dvd_q) hqt_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
  have hdq₀_pos : (0 : ℝ) < (d : ℝ) * (q₀ : ℝ) := by positivity
  have hfrac_eq : ((d : ℤ) ^ 2 : ℂ) * ((r : ℂ) / (q : ℂ)) =
      ((r * (u₀ : ℤ) : ℤ) : ℂ) / (q₀ : ℂ) := by
    have hq_eq : (q : ℂ) = (qtilde : ℂ) * (q₀ : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hqt_dvd_q).symm
    have hd2_eq : ((d : ℤ) ^ 2 : ℂ) = (qtilde : ℂ) * (u₀ : ℂ) := by
      have : d ^ 2 = qtilde * u₀ := (Nat.mul_div_cancel' hqt_dvd_d2).symm
      exact_mod_cast this
    have hqt_ne : (qtilde : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqt_pos.ne'
    have hq₀_ne : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hq_eq, hd2_eq]
    push_cast
    field_simp [hqt_ne, hq₀_ne]
  -- Phase invariance modulo q₀
  have hphase_mod : ∀ (k ℓ : ℕ) (s t : ℤ),
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) / (q : ℝ) : ℝ) : ℂ) *
        (((d : ℤ) ^ 2 * (A * ((q₀ : ℤ) * s + (k : ℤ)) ^ 2 +
          2 * B * ((q₀ : ℤ) * s + (k : ℤ)) * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
          C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2) : ℤ) : ℂ)) =
      addCharMod q₀ (r * (u₀ : ℤ) * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
        C * (ℓ : ℤ) ^ 2)) := by
    intro k ℓ s t
    let Q1 : ℤ := A * ((q₀ : ℤ) * s + (k : ℤ)) ^ 2 +
      2 * B * ((q₀ : ℤ) * s + (k : ℤ)) * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
      C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2
    let Q0 : ℤ := A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) + C * (ℓ : ℤ) ^ 2
    have hdiff : ∃ K : ℤ, Q1 - Q0 = (q₀ : ℤ) * K := by
      refine ⟨A * ((q₀ : ℤ) * s ^ 2 + 2 * s * (k : ℤ)) +
        2 * B * ((q₀ : ℤ) * s * t + s * (ℓ : ℤ) + (k : ℤ) * t) +
        C * ((q₀ : ℤ) * t ^ 2 + 2 * t * (ℓ : ℤ)), ?_⟩
      dsimp only [Q1, Q0]; ring
    obtain ⟨K, hK⟩ := hdiff
    have hQ1 : Q1 = Q0 + (q₀ : ℤ) * K := by linarith
    have hq₀_ne : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) / (q : ℝ) : ℝ) : ℂ) *
        (((d : ℤ) ^ 2 * Q1 : ℤ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((r * (u₀ : ℤ) * Q0 : ℤ) : ℂ) / (q₀ : ℂ) +
        ((r * (u₀ : ℤ) * K : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hQ1]
      push_cast
      have hmul : ((r : ℂ) / (q : ℂ)) * ((d : ℂ) ^ 2) = ((r * (u₀ : ℤ) : ℤ) : ℂ) / (q₀ : ℂ) := by
        rw [mul_comm]; exact hfrac_eq
      calc 2 * (Real.pi : ℂ) * Complex.I * ((r : ℂ) / (q : ℂ)) *
            ((d : ℂ) ^ 2 * ((Q0 : ℂ) + (q₀ : ℂ) * (K : ℂ)))
          = 2 * (Real.pi : ℂ) * Complex.I * (((r : ℂ) / (q : ℂ)) * (d : ℂ) ^ 2) *
            ((Q0 : ℂ) + (q₀ : ℂ) * (K : ℂ)) := by ring
        _ = 2 * (Real.pi : ℂ) * Complex.I * (((r * (u₀ : ℤ) : ℤ) : ℂ) / (q₀ : ℂ)) *
            ((Q0 : ℂ) + (q₀ : ℂ) * (K : ℂ)) := by rw [hmul]
        _ = 2 * (Real.pi : ℂ) * Complex.I * ((r : ℂ) * (u₀ : ℂ) * (Q0 : ℂ)) / (q₀ : ℂ) +
            ((r : ℂ) * (u₀ : ℂ) * (K : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
            push_cast; field_simp [hq₀_ne]
    rw [show (((d : ℤ) ^ 2 * (A * ((q₀ : ℤ) * s + (k : ℤ)) ^ 2 +
        2 * B * ((q₀ : ℤ) * s + (k : ℤ)) * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
        C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2) : ℤ) : ℂ) = (((d : ℤ) ^ 2 * Q1 : ℤ) : ℂ) from rfl]
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rfl
  -- Step 1: Split both sums mod q₀ and factor out the modular phase
  have hsum_u : ∀ v : ℤ, Summable (fun u : ℤ ↦
      Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
          (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ))) := by
    intro v
    have hc : 0 < Real.pi * (d : ℝ) ^ 2 / X ^ 2 := by positivity
    refine Summable.of_norm_bounded (g := fun u : ℤ ↦
        Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (u : ℝ) ^ 2))
      (summable_exp_neg_sq hc) (fun u ↦ ?_)
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
          (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ)).re =
        -(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (u : ℝ) ^ 2 -
        (Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (v : ℝ) ^ 2 := by
      have h1 : (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) / (X : ℂ) ^ 2) =
          ((-(Real.pi * (d : ℝ) ^ 2 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) / X ^ 2) : ℝ) : ℂ) := by
        push_cast; ring
      have h2 : (2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
          (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ)).re = 0 := by
        have : 2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
            (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ) =
            ((2 * Real.pi * ((r : ℝ) / (q : ℝ) + β) *
              (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℝ) : ℝ) : ℂ) *
              Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [add_re, h1, Complex.ofReal_re, h2, add_zero]
      ring
    rw [hre]
    linarith [show 0 ≤ (Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (v : ℝ) ^ 2 by positivity]
  have hsum_v : Summable (fun v : ℤ ↦ ∑' u : ℤ,
      Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
          (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ))) := by
    have hc : 0 < Real.pi * (d : ℝ) ^ 2 / X ^ 2 := by positivity
    let C_u := ∑' u : ℤ, Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (u : ℝ) ^ 2)
    refine Summable.of_norm_bounded (g := fun v : ℤ ↦
        C_u * Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (v : ℝ) ^ 2))
      ((summable_exp_neg_sq hc).mul_left C_u) (fun v ↦ ?_)
    have hnorm_u : ∀ u : ℤ,
        ‖Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
            (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ))‖ =
        Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (u : ℝ) ^ 2) *
          Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (v : ℝ) ^ 2) := by
      intro u
      rw [Complex.norm_exp, ← Real.exp_add]
      congr 1
      have h1 : (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) / (X : ℂ) ^ 2) =
          ((-(Real.pi * (d : ℝ) ^ 2 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) / X ^ 2) : ℝ) : ℂ) := by
        push_cast; ring
      have h2 : (2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
          (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ)).re = 0 := by
        have : 2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
            (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ) =
            ((2 * Real.pi * ((r : ℝ) / (q : ℝ) + β) *
              (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℝ) : ℝ) : ℂ) *
              Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [add_re, h1, Complex.ofReal_re, h2, add_zero]
      ring
    calc ‖∑' u : ℤ, _‖
        ≤ ∑' u : ℤ, ‖Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) /
            (X : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
            (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ))‖ :=
          norm_tsum_le_tsum_norm (hsum_u v).norm
      _ = ∑' u : ℤ, Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (u : ℝ) ^ 2) *
            Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (v : ℝ) ^ 2) := by
          simp_rw [hnorm_u]
      _ = C_u * Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (v : ℝ) ^ 2) := by
          rw [tsum_mul_right]
  -- Core 2D Poisson identity on a fixed residue class (k, ℓ) mod q₀
  have hclass_poisson := gaussQuadSum_class_poisson A B C hX hd hq₀_pos β
  -- Assemble over k, ℓ ∈ Finset.range q₀
  unfold gaussQuadSum
  rw [tsum_int_split_mod hq₀_pos hsum_v]
  have hinner_split : ∀ ℓ ∈ Finset.range q₀,
      (∑' t : ℤ, ∑' u : ℤ,
        Complex.exp (-(Real.pi : ℂ) *
            ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ) ^ 2)) /
            (X : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
            (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
              C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2) : ℤ) : ℂ))) =
      ∑ k ∈ Finset.range q₀,
        addCharMod q₀ (r * (u₀ : ℤ) * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
          C * (ℓ : ℤ) ^ 2)) *
        ((1 / ((d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2)) * ∑' n : ℤ, ∑' m : ℤ,
          addCharMod q₀ (n * (k : ℤ) + m * (ℓ : ℤ)) *
            gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
              ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))) := by
    intro ℓ _
    have htsum_k : ∀ t : ℤ,
        (∑' u : ℤ,
          Complex.exp (-(Real.pi : ℂ) *
              ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ) ^ 2)) /
              (X : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
              (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
                C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2) : ℤ) : ℂ))) =
        ∑ k ∈ Finset.range q₀,
          addCharMod q₀ (r * (u₀ : ℤ) * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
            C * (ℓ : ℤ) ^ 2)) *
          ∑' s : ℤ,
            Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 *
                ((((q₀ : ℤ) * s + (k : ℤ) : ℤ) : ℂ) ^ 2 +
                  (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
                (((d : ℤ) ^ 2 * (A * ((q₀ : ℤ) * s + (k : ℤ)) ^ 2 +
                  2 * B * ((q₀ : ℤ) * s + (k : ℤ)) * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
                  C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2) : ℤ) : ℂ)) := by
      intro t
      rw [tsum_int_split_mod hq₀_pos (hsum_u ((q₀ : ℤ) * t + (ℓ : ℤ)))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← tsum_mul_left]
      congr 1; ext s
      rw [← hphase_mod k ℓ s t, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [htsum_k]
    have hsum_t_k : ∀ k ∈ Finset.range q₀, Summable (fun t : ℤ ↦
        addCharMod q₀ (r * (u₀ : ℤ) * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
          C * (ℓ : ℤ) ^ 2)) *
        ∑' s : ℤ,
          Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 *
              ((((q₀ : ℤ) * s + (k : ℤ) : ℤ) : ℂ) ^ 2 +
                (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
              (((d : ℤ) ^ 2 * (A * ((q₀ : ℤ) * s + (k : ℤ)) ^ 2 +
                2 * B * ((q₀ : ℤ) * s + (k : ℤ)) * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
                C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2) : ℤ) : ℂ))) := by
      intro k _
      have hc : 0 < Real.pi * (d : ℝ) ^ 2 / X ^ 2 := by positivity
      let C_s := ∑' u : ℤ, Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (u : ℝ) ^ 2)
      refine Summable.mul_left _ (Summable.of_norm_bounded (g := fun t : ℤ ↦
          C_s * Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) *
            (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ) ^ 2)) ?_ (fun t ↦ ?_))
      · have hcomp : Summable (fun t : ℤ ↦
            Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) *
              (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ) ^ 2)) :=
          (summable_exp_neg_sq hc).comp_injective (fun t₁ t₂ ht ↦ by
            have hq_ne : (q₀ : ℤ) ≠ 0 := by omega
            exact mul_left_cancel₀ hq_ne (add_right_cancel ht))
        exact hcomp.mul_left C_s
      · have hs_sum : Summable (fun s : ℤ ↦
            Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) *
              (((q₀ : ℤ) * s + (k : ℤ) : ℤ) : ℝ) ^ 2) *
            Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) *
              (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ) ^ 2)) :=
          ((summable_exp_neg_sq hc).comp_injective (fun s₁ s₂ hs ↦ by
            have hq_ne : (q₀ : ℤ) ≠ 0 := by omega
            exact mul_left_cancel₀ hq_ne (add_right_cancel hs))).mul_right _
        have hnorm_s : ∀ s : ℤ,
            ‖Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 *
                ((((q₀ : ℤ) * s + (k : ℤ) : ℤ) : ℂ) ^ 2 +
                  (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
                (((d : ℤ) ^ 2 * (A * ((q₀ : ℤ) * s + (k : ℤ)) ^ 2 +
                  2 * B * ((q₀ : ℤ) * s + (k : ℤ)) * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
                  C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2) : ℤ) : ℂ))‖ =
            Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) *
              (((q₀ : ℤ) * s + (k : ℤ) : ℤ) : ℝ) ^ 2) *
            Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) *
              (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ) ^ 2) := by
          intro s
          rw [Complex.norm_exp, ← Real.exp_add]
          congr 1
          have h1 : (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 *
              ((((q₀ : ℤ) * s + (k : ℤ) : ℤ) : ℂ) ^ 2 +
                (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℂ) ^ 2)) / (X : ℂ) ^ 2) =
              ((-(Real.pi * (d : ℝ) ^ 2 *
                ((((q₀ : ℤ) * s + (k : ℤ) : ℤ) : ℝ) ^ 2 +
                  (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ) ^ 2) / X ^ 2) : ℝ) : ℂ) := by
            push_cast; ring
          have h2 : (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
              (((d : ℤ) ^ 2 * (A * ((q₀ : ℤ) * s + (k : ℤ)) ^ 2 +
                2 * B * ((q₀ : ℤ) * s + (k : ℤ)) * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
                C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2) : ℤ) : ℂ)).re = 0 := by
            have : 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
                (((d : ℤ) ^ 2 * (A * ((q₀ : ℤ) * s + (k : ℤ)) ^ 2 +
                  2 * B * ((q₀ : ℤ) * s + (k : ℤ)) * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
                  C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2) : ℤ) : ℂ) =
                ((2 * Real.pi * β *
                  (((d : ℤ) ^ 2 * (A * ((q₀ : ℤ) * s + (k : ℤ)) ^ 2 +
                    2 * B * ((q₀ : ℤ) * s + (k : ℤ)) * ((q₀ : ℤ) * t + (ℓ : ℤ)) +
                    C * ((q₀ : ℤ) * t + (ℓ : ℤ)) ^ 2) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
          rw [add_re, h1, Complex.ofReal_re, h2, add_zero]; ring
        calc ‖∑' s : ℤ, _‖
            ≤ ∑' s : ℤ, Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) *
                (((q₀ : ℤ) * s + (k : ℤ) : ℤ) : ℝ) ^ 2) *
              Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) *
                (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ) ^ 2) := by
              have hle := norm_tsum_le_tsum_norm (hs_sum.congr fun s ↦ (hnorm_s s).symm)
              simpa only [hnorm_s] using hle
          _ = (∑' s : ℤ, Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) *
                (((q₀ : ℤ) * s + (k : ℤ) : ℤ) : ℝ) ^ 2)) *
              Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) *
                (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ) ^ 2) := tsum_mul_right
          _ ≤ C_s * Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) *
                (((q₀ : ℤ) * t + (ℓ : ℤ) : ℤ) : ℝ) ^ 2) := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
              exact Summable.tsum_le_tsum_of_inj
                (fun s ↦ (q₀ : ℤ) * s + (k : ℤ))
                (fun s₁ s₂ hs ↦ by
                  have hq_ne : (q₀ : ℤ) ≠ 0 := by omega
                  exact mul_left_cancel₀ hq_ne (add_right_cancel hs))
                (fun _ _ ↦ Real.exp_nonneg _)
                (fun _ ↦ le_rfl)
                ((summable_exp_neg_sq hc).comp_injective (fun s₁ s₂ hs ↦ by
                  have hq_ne : (q₀ : ℤ) ≠ 0 := by omega
                  exact mul_left_cancel₀ hq_ne (add_right_cancel hs)))
                (summable_exp_neg_sq hc)
    rw [Summable.tsum_finsetSum hsum_t_k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tsum_mul_left, hclass_poisson k ℓ]
  rw [Finset.sum_congr rfl hinner_split]
  -- Pull finite sums over ℓ, k inside the double tsum over n, m
  have hgauss_summable_nm : ∀ n : ℤ, Summable (fun m : ℤ ↦
      ‖gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
        ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖) :=
    summable_gaussQuadIntegral_m A B C hX hd hq₀_pos β
  have hgauss_summable_n : Summable (fun n : ℤ ↦ ∑' m : ℤ,
      ‖gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
        ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖) :=
    summable_gaussQuadIntegral_n A B C hX hd hq₀_pos β
  -- Helper: summability of any bounded-coefficient multiple of gaussQuadIntegral
  have hsum_m_bdd : ∀ (f : ℤ → ℤ → ℂ), (∀ n m, ‖f n m‖ ≤ 1) → ∀ n : ℤ,
      Summable (fun m : ℤ ↦ f n m * gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
        ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))) := by
    intro f hf n
    refine Summable.of_norm_bounded (hgauss_summable_nm n) (fun m ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf n m)
  have hsum_n_bdd : ∀ (f : ℤ → ℤ → ℂ), (∀ n m, ‖f n m‖ ≤ 1) →
      Summable (fun n : ℤ ↦ ∑' m : ℤ, f n m * gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
        ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))) := by
    intro f hf
    refine Summable.of_norm_bounded hgauss_summable_n (fun n ↦ ?_)
    calc ‖∑' m : ℤ, f n m * _‖
        ≤ ∑' m : ℤ, ‖f n m * gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
            ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ :=
          norm_tsum_le_tsum_norm (hsum_m_bdd f hf n).norm
      _ ≤ ∑' m : ℤ, ‖gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
            ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ := by
          refine Summable.tsum_le_tsum (fun m ↦ ?_) (hsum_m_bdd f hf n).norm
            (hgauss_summable_nm n)
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hf n m)
  have hadd_one : ∀ x : ℤ, ‖addCharMod q₀ x‖ = 1 := by
    intro x
    simp only [addCharMod, Complex.norm_exp]
    have : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (q₀ : ℂ)).re = 0 := by
      have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (q₀ : ℂ) =
          ((2 * Real.pi * (x : ℝ) / (q₀ : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [this, Real.exp_zero]
  -- Swap finite sums over ℓ, k with tsums over n, m
  have hpull_k : ∀ ℓ ∈ Finset.range q₀,
      ∑ k ∈ Finset.range q₀,
        addCharMod q₀ (r * (u₀ : ℤ) * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
          C * (ℓ : ℤ) ^ 2)) *
        ((1 / ((d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2)) * ∑' n : ℤ, ∑' m : ℤ,
          addCharMod q₀ (n * (k : ℤ) + m * (ℓ : ℤ)) *
            gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
              ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))) =
      (1 / ((d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2)) * ∑' n : ℤ, ∑' m : ℤ,
        (∑ k ∈ Finset.range q₀,
          addCharMod q₀ (r * (u₀ : ℤ) * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
            C * (ℓ : ℤ) ^ 2) + n * (k : ℤ) + m * (ℓ : ℤ))) *
          gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
            ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) := by
    intro ℓ _
    have h1 : ∀ k ∈ Finset.range q₀,
        addCharMod q₀ (r * (u₀ : ℤ) * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
          C * (ℓ : ℤ) ^ 2)) *
        ((1 / ((d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2)) * ∑' n : ℤ, ∑' m : ℤ,
          addCharMod q₀ (n * (k : ℤ) + m * (ℓ : ℤ)) *
            gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
              ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))) =
        (1 / ((d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2)) * ∑' n : ℤ, ∑' m : ℤ,
          addCharMod q₀ (r * (u₀ : ℤ) * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
            C * (ℓ : ℤ) ^ 2) + n * (k : ℤ) + m * (ℓ : ℤ)) *
            gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
              ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ))) := by
      intro k _
      rw [mul_left_comm, ← tsum_mul_left]
      congr 1; congr 1; ext n
      rw [← tsum_mul_left]
      congr 1; ext m
      rw [← mul_assoc]
      congr 1
      simp only [addCharMod, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    rw [← Summable.tsum_finsetSum (fun k _ ↦ hsum_n_bdd _ (fun n m ↦ (hadd_one _).le))]
    congr 1; ext n
    simp_rw [Finset.sum_mul]
    exact (Summable.tsum_finsetSum (s := Finset.range q₀) (fun (k : ℕ) _ ↦ hsum_m_bdd
      (fun n' m' ↦ addCharMod q₀ (r * (u₀ : ℤ) * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
        C * (ℓ : ℤ) ^ 2) + n' * (k : ℤ) + m' * (ℓ : ℤ)))
      (fun n' m' ↦ (hadd_one _).le) n)).symm
  rw [Finset.sum_congr rfl hpull_k, ← Finset.mul_sum]
  have hsum_ℓ_n : ∀ ℓ ∈ Finset.range q₀, Summable (fun n : ℤ ↦ ∑' m : ℤ,
      (∑ k ∈ Finset.range q₀,
        addCharMod q₀ (r * (u₀ : ℤ) * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
          C * (ℓ : ℤ) ^ 2) + n * (k : ℤ) + m * (ℓ : ℤ))) *
        gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
          ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))) := by
    intro ℓ _
    refine Summable.of_norm_bounded (hgauss_summable_n.mul_left (q₀ : ℝ)) (fun n ↦ ?_)
    have hm : Summable (fun m : ℤ ↦
          (∑ k ∈ Finset.range q₀,
            addCharMod q₀ (r * (u₀ : ℤ) * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
              C * (ℓ : ℤ) ^ 2) + n * (k : ℤ) + m * (ℓ : ℤ))) *
            gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
              ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))) := by
        refine Summable.of_norm_bounded ((hgauss_summable_nm n).mul_left (q₀ : ℝ)) (fun m ↦ ?_)
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc ‖∑ k ∈ Finset.range q₀, _‖
            ≤ ∑ k ∈ Finset.range q₀, ‖addCharMod q₀ _‖ := norm_sum_le _ _
          _ = (q₀ : ℝ) := by simp [hadd_one]
    calc ‖∑' m : ℤ, _‖
        ≤ ∑' m : ℤ, ‖(∑ k ∈ Finset.range q₀,
            addCharMod q₀ (r * (u₀ : ℤ) * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
              C * (ℓ : ℤ) ^ 2) + n * (k : ℤ) + m * (ℓ : ℤ))) *
            gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
              ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ :=
          norm_tsum_le_tsum_norm hm.norm
      _ ≤ ∑' m : ℤ, (q₀ : ℝ) * ‖gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
            ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ := by
          refine Summable.tsum_le_tsum (fun m ↦ ?_) hm.norm
            ((hgauss_summable_nm n).mul_left (q₀ : ℝ))
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          calc ‖∑ k ∈ Finset.range q₀, _‖
              ≤ ∑ k ∈ Finset.range q₀, ‖addCharMod q₀ _‖ := norm_sum_le _ _
            _ = (q₀ : ℝ) := by simp [hadd_one]
      _ = (q₀ : ℝ) * ∑' m : ℤ, ‖gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
            ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ :=
          tsum_mul_left
  rw [← Summable.tsum_finsetSum hsum_ℓ_n]
  have hrew_factor : (1 / ((d : ℂ) ^ 2 * (q₀ : ℂ) ^ 2)) =
      (1 / (d : ℂ) ^ 2) * (1 / (q₀ : ℂ) ^ 2) := by ring
  rw [hrew_factor, mul_assoc, ← tsum_mul_left]
  congr 1; congr 1; ext n
  have hsum_ℓ_m : ∀ ℓ ∈ Finset.range q₀, Summable (fun m : ℤ ↦
      (∑ k ∈ Finset.range q₀,
        addCharMod q₀ (r * (u₀ : ℤ) * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
          C * (ℓ : ℤ) ^ 2) + n * (k : ℤ) + m * (ℓ : ℤ))) *
        gaussQuadIntegral (A : ℝ) (B : ℝ) (C : ℝ) X β
          ((n : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((m : ℝ) / ((d : ℝ) * (q₀ : ℝ)))) := by
    intro ℓ _
    refine Summable.of_norm_bounded ((hgauss_summable_nm n).mul_left (q₀ : ℝ)) (fun m ↦ ?_)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc ‖∑ k ∈ Finset.range q₀, _‖
        ≤ ∑ k ∈ Finset.range q₀, ‖addCharMod q₀ _‖ := norm_sum_le _ _
      _ = (q₀ : ℝ) := by simp [hadd_one]
  rw [← Summable.tsum_finsetSum hsum_ℓ_m, ← tsum_mul_left]
  congr 1; ext m
  rw [← Finset.sum_mul, Finset.sum_comm]
  unfold expSumQuad
  ring

end Papers.arxiv_1205_4416
