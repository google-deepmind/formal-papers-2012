module

/- Source paper attribution (adapted work):
   Adapted from: Serkan Araci, Mehmet Acikgoz, Kyoung-Ho Park, and Hassan Jolany,
   "A unification of the multiple twisted Euler and Genocchi numbers and polynomials
   associated with p-adic q-integral on Z_p at q=-1", arXiv:1201.1315 (v1),
   https://arxiv.org/abs/1201.1315 (Bull. Malays. Math. Sci. Soc. 37(2) (2014) 543-554).
   Copyright (c) 2012 the authors, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
   (Sections 5-6, Disclaimer of Warranties and Limitation on Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.NumberTheory.LSeries.DirichletEta.SpecialValues
public import Papers.arxiv_1201_1315.AbelPolylog
public import Papers.arxiv_1201_1315.MellinPolylog
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Global Analytic Continuation of the Polylogarithm and `TauCeti.Polylog` Bridges

This module glues the Abel-regularized closed-disk continuation (`AbelPolylog.lean`) and the
contour-deformed Mellin analytic continuation (`MellinPolylog.lean`) via radial limits
$r \to 1^-$ and identity continuation, defining `polylogZeta z s` as an entire
function of $s \in \mathbb{C}$ for every $z \neq 1$ (and equal to `riemannZeta s` at $z = 1$).
It establishes the Dirichlet-series representations, exact negative-integer evaluations, and bridges
to `dirichletEta` and `TauCeti.Polylog.polylog` across the full complex plane including the
branch cut $(1, \infty)$.

## Main declarations

- Continuation bridge: `mellinPolylogPart_eq_abelPolylogPart`.
- Global polylogarithm: `polylogZeta`, `polylogZeta_def`,
  `polylogZeta_one`, `polylogZeta_eq_mellinPolylogPart`,
  `polylogZeta_eq_abelPolylogPart`, `differentiable_polylogZeta`.
- Dirichlet series and special values: `polylogZeta_eq_tsum_of_one_lt_re`,
  `polylogZeta_eq_tsum_of_norm_lt_one`,
  `hasSum_polylogZeta_of_norm_lt_one`,
  `polylogZeta_neg_one_eq_neg_dirichletEta`, `polylogZeta_neg_nat`.
- `TauCeti.Polylog.polylog` bridges: `polylogZeta_neg_nat_eq_tauCeti`,
  `polylogZeta_zero_weight`, `polylogZeta_zero_weight_eq_tauCeti`,
  `polylogZeta_neg_one`, `polylogZeta_neg_one_eq_tauCeti`,
  `polylogZeta_one_eq`, `polylogZeta_one_eq_tauCeti`,
  `polylogZeta_three_one_eq_tauCeti`, `polylogZeta_three_one_eq`.

## Source correspondence (`main.tex`, `arXiv:1201.1315v1`)

- Section 3 (`lines 1244–1285`): global polylogarithm continuation underlying the multiple twisted
  Ozden zeta function $\zeta_{\beta, w}^{(h)}(s : k, a, b)$ and `Theorem 12`.

## Formalization notes

None (see `ZetaInterpolation.lean` for Section 3 statement-discrepancy witnesses).
-/

public section

open Complex Filter Finset Set
open PaperLib.DirichletEta
open scoped fwdDiff NNReal Topology

namespace Papers.arxiv_1201_1315

section PolylogZeta

/-- Agreement of `mellinPolylogPart z s K₁` and `abelPolylogPart z s K₂` whenever
$\lVert z \rVert \le 1$, $z \ne 1$, $\mathrm{Re}(s) > -K_1$, and $\mathrm{Re}(s) > 1 - K_2$. -/
theorem mellinPolylogPart_eq_abelPolylogPart {z s : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    {K₁ K₂ : ℕ} (h₁ : -(K₁ : ℝ) < s.re) (h₂ : 1 - (K₂ : ℝ) < s.re) :
    mellinPolylogPart z s K₁ = abelPolylogPart z s K₂ := by
  let U : Set ℂ := {w : ℂ | ¬(w.im = 0 ∧ 1 ≤ w.re)}
  have hU_open : IsOpen U :=
    ((isClosed_eq continuous_im continuous_zero).inter
      (isClosed_le continuous_const continuous_re)).isOpen_compl
  have hzU : z ∈ U := fun ⟨hi, hr⟩ ↦ by
    have hle : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
    exact hz1 (Complex.ext (le_antisymm hle hr) hi)
  have hone_lt : ∀ w : ℂ, 1 < w.re →
      mellinPolylogPart z w 0 = ∑' m : ℕ, z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-w) := fun w hw ↦ by
    have hcont :=
      ((continuousOn_mellinPolylogPart_zero_cutCompl (lt_trans zero_lt_one hw)).continuousAt
        (hU_open.mem_nhds hzU)).tendsto
    have hrz : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
      simpa only [ofReal_one, one_mul] using
        ((continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))).mul_const z
    have hlim_lhs : Tendsto (fun r : ℝ ↦ mellinPolylogPart ((r : ℂ) * z) w 0) (𝓝[<] (1 : ℝ))
        (𝓝 (mellinPolylogPart z w 0)) := hcont.comp hrz
    have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one)) self_mem_nhdsWithin
    have hlim_sum : Tendsto
        (fun r : ℝ ↦ ∑' m : ℕ, ((r : ℂ) * z) ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-w))
        (𝓝[<] (1 : ℝ)) (𝓝 (mellinPolylogPart z w 0)) := by
      refine hlim_lhs.congr' ?_
      filter_upwards [hIoo_mem] with r hr
      have hrz_lt : ‖(r : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr.1.le
          _ = r := mul_one r
          _ < 1 := hr.2
      exact mellinPolylogPart_eq_tsum_of_norm_lt_one hrz_lt (lt_trans zero_lt_one hw)
    have hdom_sum : Summable (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-w.re)) := by
      have hr := Real.summable_nat_rpow.mpr (by linarith : -w.re < -1)
      rw [← summable_nat_add_iff (k := 1)] at hr
      exact hr.congr fun m ↦ by push_cast; rfl
    have hab : ∀ m : ℕ, Tendsto
        (fun r : ℝ ↦ ((r : ℂ) * z) ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-w))
        (𝓝[<] (1 : ℝ)) (𝓝 (z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-w))) := fun m ↦
      ((hrz.pow (m + 1)).mul_const _)
    have h_bound : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), ∀ m : ℕ,
        ‖((r : ℂ) * z) ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ (m + 1 : ℝ) ^ (-w.re) := by
      filter_upwards [hIoo_mem] with r hr m
      have hrz_le : ‖(r : ℂ) * z‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        calc r * ‖z‖ ≤ 1 * 1 := mul_le_mul hr.2.le hz (norm_nonneg z) zero_le_one
          _ = 1 := one_mul 1
      have hcp : ‖((m + 1 : ℕ) : ℂ) ^ (-w)‖ = (m + 1 : ℝ) ^ (-w.re) := by
        rw [show ((m + 1 : ℕ) : ℂ) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl,
          norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
      rw [norm_mul, norm_pow, hcp]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _)
        (pow_le_one₀ (norm_nonneg _) hrz_le)
    exact tendsto_nhds_unique hlim_sum (tendsto_tsum_of_dominated_convergence hdom_sum hab h_bound)
  let Ω : Set ℂ := {w : ℂ | max (-(K₁ : ℝ)) (1 - (K₂ : ℝ)) < w.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_re
  have hΩ_sub₁ : Ω ⊆ {w : ℂ | -(K₁ : ℝ) < w.re} := fun w hw ↦ by
    change max (-(K₁ : ℝ)) (1 - (K₂ : ℝ)) < w.re at hw
    exact lt_of_le_of_lt (le_max_left _ _) hw
  have hΩ_sub₂ : Ω ⊆ {w : ℂ | 1 - (K₂ : ℝ) < w.re} := fun w hw ↦ by
    change max (-(K₁ : ℝ)) (1 - (K₂ : ℝ)) < w.re at hw
    exact lt_of_le_of_lt (le_max_right _ _) hw
  have h2_mem : (2 : ℂ) ∈ Ω := by
    change max (-(K₁ : ℝ)) (1 - (K₂ : ℝ)) < (2 : ℂ).re
    rw [re_ofNat, max_lt_iff]
    constructor
    · linarith [(K₁.cast_nonneg : (0 : ℝ) ≤ K₁)]
    · linarith [(K₂.cast_nonneg : (0 : ℝ) ≤ K₂)]
  have hev : (fun w : ℂ ↦ mellinPolylogPart z w K₁) =ᶠ[𝓝 (2 : ℂ)]
      fun w : ℂ ↦ abelPolylogPart z w K₂ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by change 1 < (2 : ℂ).re; norm_num)] with w hw
    have hw1 : -(K₁ : ℝ) < w.re := by linarith [(K₁.cast_nonneg : (0 : ℝ) ≤ K₁)]
    have hw0 : -((0 : ℕ) : ℝ) < w.re := by simp only [Nat.cast_zero, neg_zero]; linarith
    rw [mellinPolylogPart_eq_mellinPolylogPart hz1 hw1 hw0, hone_lt w hw,
      abelPolylogPart_eq_tsum_of_one_lt_re hz hz1 hw K₂]
  exact ((differentiableOn_mellinPolylogPart hz1 K₁).mono hΩ_sub₁ |>.analyticOnNhd hΩ_open
    |>.eqOn_of_preconnected_of_eventuallyEq
      ((differentiableOn_abelPolylogPart hz K₂).mono hΩ_sub₂ |>.analyticOnNhd hΩ_open)
      (convex_halfSpace_gt Complex.reCLM.isLinear _).isPreconnected h2_mem hev)
    (max_lt_iff.mpr ⟨h₁, h₂⟩)

/-- The globally analytically continued polylogarithm zeta function $\mathrm{Li}_s(z)$ for all
$z \in \mathbb{C}$ and $s \in \mathbb{C}$, defined by `riemannZeta s` at $z = 1$ and by the
contour-deformed Mellin analytic continuation `mellinPolylogPart z s K` elsewhere. -/
@[expose] noncomputable def polylogZeta (z s : ℂ) : ℂ :=
  if z = 1 then riemannZeta s
  else mellinPolylogPart z s (Nat.ceil (max 0 (1 - s.re)))

/-- Explicit definitional formula for `polylogZeta`. -/
theorem polylogZeta_def (z s : ℂ) :
    polylogZeta z s =
      if z = 1 then riemannZeta s
      else mellinPolylogPart z s (Nat.ceil (max 0 (1 - s.re))) := rfl

/-- At $z = 1$, `polylogZeta 1 s = riemannZeta s`. -/
@[simp, grind =]
theorem polylogZeta_one (s : ℂ) : polylogZeta 1 s = riemannZeta s := by
  rw [polylogZeta_def, ite_eq_left rfl]

/-- Representation of `polylogZeta z s` via `mellinPolylogPart z s K` for any $z \ne 1$ and
valid regularization order $K$ with $-K < \mathrm{Re}(s)$. -/
theorem polylogZeta_eq_mellinPolylogPart {z s : ℂ} (hz1 : z ≠ 1) {K : ℕ}
    (hK : -(K : ℝ) < s.re) : polylogZeta z s = mellinPolylogPart z s K := by
  rw [polylogZeta_def, ite_eq_right hz1]
  have hK₀ : -((Nat.ceil (max 0 (1 - s.re)) : ℕ) : ℝ) < s.re := by
    linarith [(le_max_right (0 : ℝ) (1 - s.re)).trans (Nat.le_ceil _)]
  exact mellinPolylogPart_eq_mellinPolylogPart hz1 hK₀ hK

/-- Representation of `polylogZeta z s` via `abelPolylogPart z s K` when $\lVert z \rVert \le 1$,
$z \ne 1$, and $1 - K < \mathrm{Re}(s)$. -/
theorem polylogZeta_eq_abelPolylogPart {z s : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    {K : ℕ} (hK : 1 - (K : ℝ) < s.re) : polylogZeta z s = abelPolylogPart z s K := by
  have hKm : -((0 : ℕ) : ℝ) < (2 : ℂ).re := by simp
  have hKs : -((Nat.ceil (max 0 (1 - s.re)) : ℕ) : ℝ) < s.re := by
    linarith [(le_max_right (0 : ℝ) (1 - s.re)).trans (Nat.le_ceil _)]
  rw [polylogZeta_eq_mellinPolylogPart hz1 hKs]
  exact mellinPolylogPart_eq_abelPolylogPart hz hz1 hKs hK

/-- For every $z \ne 1$ (without any restriction on $\lVert z \rVert$), the map
$s \mapsto \mathrm{polylogZeta}\,z\,s$ is entire on $\mathbb{C}$. -/
theorem differentiable_polylogZeta {z : ℂ} (hz1 : z ≠ 1) :
    Differentiable ℂ (polylogZeta z) := fun s₀ ↦ by
  let K₀ : ℕ := Nat.ceil (max 0 (1 - s₀.re))
  have hK₀ : -(K₀ : ℝ) < s₀.re := by
    linarith [(le_max_right (0 : ℝ) (1 - s₀.re)).trans (Nat.le_ceil _)]
  have hopen : IsOpen {s : ℂ | -(K₀ : ℝ) < s.re} := isOpen_lt continuous_const continuous_re
  have hev : polylogZeta z =ᶠ[𝓝 s₀] fun s : ℂ ↦ mellinPolylogPart z s K₀ := by
    filter_upwards [hopen.mem_nhds hK₀] with s hs
    exact polylogZeta_eq_mellinPolylogPart hz1 hs
  exact ((differentiableOn_mellinPolylogPart hz1 K₀).differentiableAt
    (hopen.mem_nhds hK₀)).congr_of_eventuallyEq hev

/-- On $\mathrm{Re}(s) > 1$ (including $z = 1$), `polylogZeta z s` agrees with
$\sum_{m=0}^\infty z^{m+1} (m+1)^{-s}$ whenever $\lVert z \rVert \le 1$. -/
theorem polylogZeta_eq_tsum_of_one_lt_re {z s : ℂ} (hz : ‖z‖ ≤ 1) (hs : 1 < s.re) :
    polylogZeta z s = ∑' m : ℕ, z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-s) := by
  rcases eq_or_ne z 1 with rfl | hz1
  · rw [polylogZeta_one, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    exact tsum_congr fun m ↦ by rw [one_pow, one_mul, one_div, cpow_neg]; push_cast; rfl
  · rw [polylogZeta_eq_abelPolylogPart hz hz1 (K := 0) (by simpa using hs),
      abelPolylogPart_eq_tsum_of_one_lt_re hz hz1 hs 0]

private lemma summable_polylog_majorant_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ k) * ‖z‖ ^ (m + 1)) :=
  ((summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one k (r := ‖z‖) (by simpa using hz))).congr
      fun m ↦ by simp only [Nat.cast_add, Nat.cast_one]

private lemma norm_polylog_term_le {z w : ℂ} {k : ℕ} (hw : -w.re ≤ (k : ℝ)) (m : ℕ) :
    ‖z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ ((m + 1 : ℝ) ^ k) * ‖z‖ ^ (m + 1) := by
  have hnorm : ‖((m + 1 : ℕ) : ℂ) ^ (-w)‖ = ((m + 1 : ℝ) ^ (-w.re)) := by
    rw [show ((m + 1 : ℕ) : ℂ) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  have hrpow : (m + 1 : ℝ) ^ (-w.re) ≤ (m + 1 : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hw
  rw [norm_mul, norm_pow, hnorm, mul_comm ((m + 1 : ℝ) ^ k)]
  exact mul_le_mul_of_nonneg_left hrpow (pow_nonneg (norm_nonneg z) _)

/-- On $\lVert z \rVert < 1$, `polylogZeta z s` equals $\sum_{m=0}^\infty z^{m+1} (m+1)^{-s}$ for
all $s \in \mathbb{C}$. -/
theorem polylogZeta_eq_tsum_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) (s : ℂ) :
    polylogZeta z s = ∑' m : ℕ, z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-s) := by
  have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
  let f : ℂ → ℂ := fun w ↦ ∑' m : ℕ, z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-w)
  have hf_diff : Differentiable ℂ f := fun w₀ ↦ by
    let R : ℝ := ‖w₀‖ + 1
    let k : ℕ := Nat.ceil R
    have hdiff_m : ∀ m : ℕ, DifferentiableOn ℂ
        (fun w : ℂ ↦ z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-w)) (Metric.ball 0 R) := fun m ↦
      ((differentiable_id.neg).const_cpow (.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))))
        |>.const_mul _ |>.differentiableOn
    have hd_U := differentiableOn_tsum_of_summable_norm
      (summable_polylog_majorant_of_norm_lt_one hz k) hdiff_m Metric.isOpen_ball fun m w hw ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact norm_polylog_term_le
          ((neg_le_abs w.re).trans ((abs_re_le_norm w).trans (hw.le.trans (Nat.le_ceil R)))) m
    exact hd_U.differentiableAt (Metric.isOpen_ball.mem_nhds
      (by simp only [Metric.mem_ball, dist_zero_right, R]; linarith [norm_nonneg w₀]))
  have hev : polylogZeta z =ᶠ[𝓝 (2 : ℂ)] f := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by change 1 < (2 : ℂ).re; norm_num)] with w hw
    exact polylogZeta_eq_tsum_of_one_lt_re hz.le hw
  exact ((differentiable_polylogZeta hz1).differentiableOn.analyticOnNhd
    isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hf_diff.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ _) hev
    (Set.mem_univ s)

/-- `HasSum` version of `polylogZeta_eq_tsum_of_norm_lt_one` for $\lVert z \rVert < 1$. -/
theorem hasSum_polylogZeta_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) (s : ℂ) :
    HasSum (fun m : ℕ ↦ z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-s)) (polylogZeta z s) := by
  rw [polylogZeta_eq_tsum_of_norm_lt_one hz s]
  exact (Summable.of_norm_bounded (summable_polylog_majorant_of_norm_lt_one hz (Nat.ceil (-s.re)))
    fun m ↦ norm_polylog_term_le (Nat.le_ceil _) m).hasSum

/-- Exact bridge at $z = -1$: `polylogZeta (-1) s = -dirichletEta s` for all $s \in \mathbb{C}$. -/
theorem polylogZeta_neg_one_eq_neg_dirichletEta (s : ℂ) :
    polylogZeta (-1) s = -dirichletEta s := by
  have hev : polylogZeta (-1) =ᶠ[𝓝 (2 : ℂ)] fun w : ℂ ↦ -dirichletEta w := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by change 1 < (2 : ℂ).re; norm_num)] with w hw
    rw [polylogZeta_eq_tsum_of_one_lt_re (by simp) hw,
      ← LSeries_neg_one_pow_add_one_eq_dirichletEta hw, LSeries]
    have hlsum : LSeriesSummable (fun n ↦ (-1 : ℂ) ^ (n + 1)) w := by
      refine Summable.of_norm_bounded (Real.summable_nat_rpow.mpr (by linarith : -w.re < -1))
        fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simpa using Real.rpow_nonneg (le_refl (0 : ℝ)) (-w.re)
      · rw [LSeries.term_of_ne_zero hn, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div,
          ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)),
          ← Real.rpow_neg (Nat.cast_nonneg n)]
    rw [hlsum.tsum_eq_zero_add, LSeries.term_zero, zero_add, ← tsum_neg]
    exact tsum_congr fun m ↦ by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), cpow_neg, div_eq_mul_inv,
        pow_succ (-1 : ℂ) (m + 1)]; ring
  exact ((differentiable_polylogZeta (by norm_num)).differentiableOn.analyticOnNhd
    isOpen_univ).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_dirichletEta.neg
    isPreconnected_univ (Set.mem_univ _) hev (Set.mem_univ s)

private lemma iteratedDeriv_ozdenMellinKernel_eq_polylog (n : ℕ) :
    ∀ (z w : ℂ), z * Complex.exp (-w) ≠ 1 →
      (-1 : ℂ) ^ n * iteratedDeriv n (ozdenMellinKernel z) w =
        TauCeti.Polylog.polylog (-(n : ℤ)) (z * Complex.exp (-w)) := by
  induction n with
  | zero =>
    intro z w _
    simp only [pow_zero, one_mul, iteratedDeriv_zero, Nat.cast_zero, neg_zero,
      TauCeti.Polylog.polylog_zero_weight, ozdenMellinKernel_def]
  | succ n ih =>
    intro z w hz
    have hcont : Continuous (fun v : ℂ ↦ z * Complex.exp (-v)) := by fun_prop
    have hev : (fun v : ℂ ↦ (-1 : ℂ) ^ n * iteratedDeriv n (ozdenMellinKernel z) v) =ᶠ[𝓝 w]
        fun v : ℂ ↦ TauCeti.Polylog.polylog (-(n : ℤ)) (z * Complex.exp (-v)) := by
      filter_upwards [hcont.continuousAt.eventually_ne hz] with v hv
      exact ih z v hv
    have hderiv := hev.deriv_eq
    rw [deriv_const_mul_field, ← iteratedDeriv_succ] at hderiv
    have hdiff_g : DifferentiableAt ℂ (TauCeti.Polylog.polylog (-(n : ℤ)))
        (z * Complex.exp (-w)) :=
      (TauCeti.Polylog.analyticAt_polylog_neg_nat n hz).differentiableAt
    have hu : HasDerivAt (fun v : ℂ ↦ z * Complex.exp (-v)) (-(z * Complex.exp (-w))) w := by
      simpa only [Function.comp_def, Pi.neg_apply, id_eq, mul_neg, mul_one] using
        ((hasDerivAt_id' w).neg.cexp.const_mul z)
    have hcomp : deriv (fun v : ℂ ↦ TauCeti.Polylog.polylog (-(n : ℤ)) (z * Complex.exp (-v))) w =
        deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (z * Complex.exp (-w)) *
          -(z * Complex.exp (-w)) :=
      (hdiff_g.hasDerivAt.comp w hu).deriv
    rw [hcomp, mul_neg, mul_comm (deriv _ _), ← TauCeti.Polylog.polylog_neg_nat_succ n] at hderiv
    calc (-1 : ℂ) ^ (n + 1) * iteratedDeriv (n + 1) (ozdenMellinKernel z) w
        = -((-1 : ℂ) ^ n * iteratedDeriv (n + 1) (ozdenMellinKernel z) w) := by
          rw [pow_succ]; ring
      _ = TauCeti.Polylog.polylog (-((n + 1 : ℕ) : ℤ)) (z * Complex.exp (-w)) := by
          rw [hderiv, neg_neg]

/-- Exact agreement of `polylogZeta z (-n)` with `TauCeti.Polylog.polylog (-(n : ℤ)) z` for
every $z \ne 1$ and $n \in \mathbb{N}$ (including $\lVert z \rVert > 1$ and $(1, \infty)$). -/
theorem polylogZeta_neg_nat_eq_tauCeti {z : ℂ} (hz1 : z ≠ 1) (n : ℕ) :
    polylogZeta z (-(n : ℂ)) = TauCeti.Polylog.polylog (-(n : ℤ)) z := by
  have hK : -((n + 1 : ℕ) : ℝ) < (-(n : ℂ)).re := by simp
  rw [polylogZeta_eq_mellinPolylogPart hz1 hK,
    mellinPolylogPart_neg_nat_eq_iteratedDeriv z n (lt_add_one n)]
  simpa only [neg_zero, Complex.exp_zero, mul_one] using
    iteratedDeriv_ozdenMellinKernel_eq_polylog n z 0 (by simpa using hz1)

/-- Unified finite-sum evaluation of `polylogZeta z (-n)` for every $z \ne 1$ and
$n \in \mathbb{N}$ (including $\lVert z \rVert > 1$). -/
theorem polylogZeta_neg_nat {z : ℂ} (hz1 : z ≠ 1) (n : ℕ) :
    polylogZeta z (-(n : ℂ)) =
      ∑ j ∈ range (n + 1),
        (z / (1 - z)) ^ (j + 1) * Δ_[1]^[j] (fun r : ℂ ↦ (r + 1) ^ n) 0 := by
  rw [polylogZeta_neg_nat_eq_tauCeti hz1 n]
  have hr : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [← Nat.cast_one (R := Cardinal), ← Module.finrank_eq_rank, Complex.finrank_real_complex]
    exact Nat.one_lt_cast.mpr (by norm_num)
  have hvanish : ∀ k : ℕ, n + 1 ≤ k → ∀ y : ℂ, Δ_[1]^[k] (fun r : ℂ ↦ (r + 1) ^ n) y = 0 := by
    intro k hk y
    let P : Polynomial ℂ := (Polynomial.X + Polynomial.C 1) ^ n
    have hdeg : P.natDegree < k := by
      have hp := Polynomial.natDegree_pow_le (p := (Polynomial.X + Polynomial.C 1 : Polynomial ℂ))
        (n := n)
      rw [Polynomial.natDegree_X_add_C 1, mul_one] at hp
      exact hp.trans_lt (by omega)
    simpa [P] using congr_fun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) y
  have hrhs_diff : DifferentiableOn ℂ (fun w : ℂ ↦
      ∑ j ∈ range (n + 1), (w / (1 - w)) ^ (j + 1) * Δ_[1]^[j] (fun r : ℂ ↦ (r + 1) ^ n) 0)
      {w : ℂ | w ≠ 1} :=
    DifferentiableOn.fun_sum fun j _ ↦
      ((DifferentiableOn.div (by fun_prop) (by fun_prop) fun w hw ↦
        sub_ne_zero.mpr (Ne.symm hw)).pow (j + 1)).mul_const _
  have hev : TauCeti.Polylog.polylog (-(n : ℤ)) =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦
      ∑ j ∈ range (n + 1), (w / (1 - w)) ^ (j + 1) * Δ_[1]^[j] (fun r : ℂ ↦ (r + 1) ^ n) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
    have hK : 1 - ((n + 2 : ℕ) : ℝ) < (-(n : ℂ)).re := by
      simp only [neg_re, natCast_re, Nat.cast_add, Nat.cast_ofNat]; linarith
    rw [← polylogZeta_neg_nat_eq_tauCeti hw1 n, polylogZeta_eq_abelPolylogPart hw.le hw1 hK,
      abelPolylogPart_def]
    have hfn : (fun r : ℂ ↦ (r + 1) ^ (-(-(n : ℂ)))) = fun r : ℂ ↦ (r + 1) ^ n :=
      funext fun r ↦ by rw [neg_neg, cpow_natCast]
    simp_rw [hfn]
    have hzero : ∀ m : ℕ, w ^ (m + 1) * Δ_[1]^[n + 2] (fun r : ℂ ↦ (r + 1) ^ n) (m : ℂ) = 0 :=
      fun m ↦ by rw [hvanish (n + 2) (by omega) (m : ℂ), mul_zero]
    have htail : ∑' m : ℕ, w ^ (m + 1) * Δ_[1]^[n + 2] (fun r : ℂ ↦ (r + 1) ^ n) (m : ℂ) = 0 := by
      rw [tsum_congr hzero, tsum_zero]
    rw [htail, mul_zero, add_zero, sum_range_succ, hvanish (n + 1) le_rfl 0, mul_zero, add_zero]
  exact (TauCeti.Polylog.analyticOnNhd_polylog_neg_nat n).eqOn_of_preconnected_of_eventuallyEq
    (hrhs_diff.analyticOnNhd isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank hr (1 : ℂ)).isPreconnected
    (by simp) hev hz1

/-- Weight-$0$ evaluation: `polylogZeta z 0 = z / (1 - z)` for all $z \ne 1$. -/
theorem polylogZeta_zero_weight {z : ℂ} (hz1 : z ≠ 1) : polylogZeta z 0 = z / (1 - z) := by
  simpa using polylogZeta_neg_nat_eq_tauCeti hz1 0

/-- Weight-$0$ bridge to `TauCeti.Polylog.polylog`: `polylogZeta z 0 = polylog 0 z` for all
$z \ne 1$. -/
theorem polylogZeta_zero_weight_eq_tauCeti {z : ℂ} (hz1 : z ≠ 1) :
    polylogZeta z 0 = TauCeti.Polylog.polylog 0 z := by
  simpa using polylogZeta_neg_nat_eq_tauCeti hz1 0

/-- Weight-$(-1)$ evaluation: `polylogZeta z (-1) = z / (1 - z)^2` for all $z \ne 1$. -/
theorem polylogZeta_neg_one {z : ℂ} (hz1 : z ≠ 1) :
    polylogZeta z (-1) = z / (1 - z) ^ 2 := by
  have h := polylogZeta_neg_nat_eq_tauCeti hz1 1
  simp only [Nat.cast_one] at h
  rwa [TauCeti.Polylog.polylog_neg_one hz1] at h

/-- Weight-$(-1)$ bridge to `TauCeti.Polylog.polylog`: `polylogZeta z (-1) = polylog (-1) z` for
all $z \ne 1$. -/
theorem polylogZeta_neg_one_eq_tauCeti {z : ℂ} (hz1 : z ≠ 1) :
    polylogZeta z (-1) = TauCeti.Polylog.polylog (-1) z := by
  simpa using polylogZeta_neg_nat_eq_tauCeti hz1 1

/-- Weight-$1$ evaluation: `polylogZeta z 1 = -Complex.log (1 - z)` for all $z \ne 1$ (matching
the lower boundary convention on $(1, \infty)$). -/
theorem polylogZeta_one_eq {z : ℂ} (hz1 : z ≠ 1) :
    polylogZeta z 1 = -Complex.log (1 - z) := by
  have hK : -((0 : ℕ) : ℝ) < (1 : ℂ).re := by norm_num
  rw [polylogZeta_eq_mellinPolylogPart hz1 hK, mellinPolylogPart_one_eq_neg_log hz1]

/-- Weight-$1$ bridge to `TauCeti.Polylog.polylog`: `polylogZeta z 1 = polylog 1 z` for all
$z \ne 1$. -/
theorem polylogZeta_one_eq_tauCeti {z : ℂ} (hz1 : z ≠ 1) :
    polylogZeta z 1 = TauCeti.Polylog.polylog 1 z := by
  rw [polylogZeta_one_eq hz1, TauCeti.Polylog.polylog_one]

/-- Cut-branch bridge witness at $z = 3, s = 1$: `polylogZeta 3 1 = TauCeti.Polylog.polylog 1 3`. -/
theorem polylogZeta_three_one_eq_tauCeti :
    polylogZeta 3 1 = TauCeti.Polylog.polylog 1 3 :=
  polylogZeta_one_eq_tauCeti (by norm_num)

/-- Explicit cut value at $z = 3, s = 1$: `polylogZeta 3 1 = -(Real.log 2 : ℂ) - Real.pi * I`. -/
theorem polylogZeta_three_one_eq :
    polylogZeta 3 1 = -(Real.log 2 : ℂ) - Real.pi * Complex.I := by
  rw [polylogZeta_three_one_eq_tauCeti, TauCeti.Polylog.polylog_one_three]

end PolylogZeta

end Papers.arxiv_1201_1315
