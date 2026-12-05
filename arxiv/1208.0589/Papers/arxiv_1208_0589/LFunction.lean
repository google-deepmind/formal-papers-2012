module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Serkan Araci and Mehmet Acikgoz,
"Dirichlet's type of twisted Eulerian polynomials in connection with twisted Eulerian-L-function",
arXiv:1208.0589v1, https://arxiv.org/abs/1208.0589v1 (Maejo Int. J. Sci. Technol. 2015, 9(02),
246-254, DOI: 10.14456/mijst.2015.18). Original paper copyright (c) 2012 Serkan Araci and Mehmet
Acikgoz, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_1208_0589.TwistedSeries

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# Twisted Eulerian $\mathcal{L}$-Function, Mellin Representation, and Special-Value Interpolation

Complex-analytic construction, Mellin transform representation, entirety, and special-value
interpolation for *Dirichlet's type of twisted Eulerian polynomials in connection with twisted
Eulerian-$\mathcal{L}$-function* by Serkan Araci and Mehmet Acikgoz (`arXiv:1208.0589v1`):

* **Twisted Eulerian $\mathcal{L}$-function (`DirichletCharacter.twistedEulerianL`)**:
  defined for `q ζ s : ℂ` and `χ : DirichletCharacter ℂ d` as
  $\frac{q}{(1 + q)^{s - 1}} \sum_{m=1}^\infty \frac{(-1)^m \chi(m) \zeta^m}{q^m m^s}$.
  When $\lVert q \rVert > 1$ and $\lVert \zeta \rVert \le 1$, the defining series converges
  absolutely for all $s \in \mathbb{C}$ (`DirichletCharacter.summable_twistedEulerianL_term`,
  `DirichletCharacter.hasSum_twistedEulerianL`), and defines an entire holomorphic function of $s$
  (`DirichletCharacter.differentiable_twistedEulerianL`).
* **Mellin transform representation**:
  for odd $d > 1$, real $q > 1$, $\lVert \zeta \rVert \le 1$ (and for $\zeta \in \mathcal{T}_p$),
  and $\Re(s) > 0$, the Mellin integral of $\mathcal{G}_{q,\zeta}(t \mid \chi)$ converges
  (`DirichletCharacter.mellinConvergent_twistedEulerianGenFun`), equals
  $\Gamma(s) \mathcal{L}_{E,\zeta}(s, \chi)$ (`DirichletCharacter.mellin_twistedEulerianGenFun`),
  and yields the integral-ratio formula
  `DirichletCharacter.twistedEulerianL_eq_integral_div_integral`.
* **Interpolation at negative and nonpositive integers**:
  at negative integers $s = -n$ ($n \ge 1$), for all odd $d \ge 1$ and $\lVert q \rVert > 1$,
  `DirichletCharacter.twistedEulerianL q ζ (-n) χ` equals $(-1)^n \mathcal{A}_{n,\chi,\zeta}(-q)$
  (`DirichletCharacter.twistedEulerianL_neg_natCast_of_one_le`); this extends to $s = 0$ ($n = 0$)
  whenever $d > 1$ (`DirichletCharacter.twistedEulerianL_neg_natCast_of_one_lt`, unified in
  `DirichletCharacter.twistedEulerianL_neg_natCast` under $d \ne 1 \lor 1 \le n$, whereas for
  $d = 1$ at $n = 0$ the $m = 0$ term in the generating series is nonzero).
* **Divergence of the formal monomial integral**:
  the monomial kernel $t \mapsto t^\alpha$ (in particular $t \mapsto t^{s - n + 1}$) is not
  Lebesgue-integrable on $(0, \infty)$ for any $\alpha \in \mathbb{C}$
  (`DirichletCharacter.not_integrableOn_cpow_Ioi`,
  `DirichletCharacter.not_integrableOn_cpow_sub_nat_add_one_Ioi`).
* **Joint intended-domain non-vacuity**:
  `DirichletCharacter.exists_intended_domain_twistedEulerianL_witness` exhibits explicit
  parameters satisfying all hypotheses simultaneously and yielding a nonzero interpolated value.

## Main declarations

* `DirichletCharacter.twistedEulerianL`, `DirichletCharacter.twistedEulerianL_def`
* `DirichletCharacter.summable_twistedEulerianL_term`,
  `DirichletCharacter.summable_twistedEulerianL_term_of_mem_primePowRoots`,
  `DirichletCharacter.hasSum_twistedEulerianL`,
  `DirichletCharacter.differentiable_twistedEulerianL`
* `DirichletCharacter.mellinConvergent_twistedEulerianGenFun`,
  `DirichletCharacter.integrableOn_cpow_mul_exp_neg_Ioi`,
  `DirichletCharacter.integral_cpow_mul_exp_neg_Ioi_eq_gamma`,
  `DirichletCharacter.mellin_twistedEulerianGenFun`,
  `DirichletCharacter.twistedEulerianL_eq_integral_div_integral`,
  `DirichletCharacter.twistedEulerianL_eq_integral_div_integral_of_mem_primePowRoots`
* `DirichletCharacter.not_integrableOn_cpow_Ioi`,
  `DirichletCharacter.not_integrableOn_cpow_sub_nat_add_one_Ioi`
* `DirichletCharacter.twistedEulerianL_neg_natCast`,
  `DirichletCharacter.twistedEulerianL_neg_natCast_of_mem_primePowRoots`,
  `DirichletCharacter.twistedEulerianL_neg_natCast_of_one_le`,
  `DirichletCharacter.twistedEulerianL_neg_natCast_of_one_lt`
* `DirichletCharacter.exists_intended_domain_twistedEulerianL_witness`

## Source correspondence

References to `main.tex` (`arXiv:1208.0589v1`):
* Section 3, Definition 2 (lines 659–671): `DirichletCharacter.twistedEulerianL`,
  `DirichletCharacter.twistedEulerianL_def`,
  `DirichletCharacter.summable_twistedEulerianL_term`,
  `DirichletCharacter.summable_twistedEulerianL_term_of_mem_primePowRoots`,
  `DirichletCharacter.hasSum_twistedEulerianL`,
  `DirichletCharacter.differentiable_twistedEulerianL`.
* Section 3, Equation (19) (lines 634–648):
  `DirichletCharacter.mellinConvergent_twistedEulerianGenFun`,
  `DirichletCharacter.integrableOn_cpow_mul_exp_neg_Ioi`,
  `DirichletCharacter.integral_cpow_mul_exp_neg_Ioi_eq_gamma`,
  `DirichletCharacter.mellin_twistedEulerianGenFun`,
  `DirichletCharacter.twistedEulerianL_eq_integral_div_integral`,
  `DirichletCharacter.twistedEulerianL_eq_integral_div_integral_of_mem_primePowRoots`.
* Section 3, Equation (20) (lines 651–655):
  `DirichletCharacter.not_integrableOn_cpow_Ioi`,
  `DirichletCharacter.not_integrableOn_cpow_sub_nat_add_one_Ioi`.
* Section 3, Theorem 3.1 (lines 677–683):
  `DirichletCharacter.twistedEulerianL_neg_natCast`,
  `DirichletCharacter.twistedEulerianL_neg_natCast_of_mem_primePowRoots`,
  `DirichletCharacter.twistedEulerianL_neg_natCast_of_one_le`,
  `DirichletCharacter.twistedEulerianL_neg_natCast_of_one_lt`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_1208_0589

namespace DirichletCharacter

open _root_.DirichletCharacter

section NormHelpers

private lemma norm_dirichletChar_le_one_complex {d : ℕ} (χ : DirichletCharacter ℂ d)
    (m : ℕ) : ‖χ m‖ ≤ 1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · by_cases hunit : IsUnit (m : ZMod 0)
    · have hord : (χ (m : ZMod 0)) ^ 2 = 1 := by
        have h1 : (hunit.unit : ZMod 0) = 1 ∨ (hunit.unit : ZMod 0) = -1 :=
          (Int.units_eq_one_or hunit.unit).imp (congrArg Units.val) (congrArg Units.val)
        rw [IsUnit.unit_spec] at h1
        rcases h1 with h | h
        · rw [h, map_one, one_pow]
        · rw [h, ← map_pow, neg_one_sq, map_one]
      have h1 : ‖χ (m : ZMod 0)‖ ^ 2 = 1 := by rw [← norm_pow, hord, norm_one]
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).mp h1).le
    · rw [χ.map_nonunit hunit, norm_zero]; exact zero_le_one
  · have : NeZero d := ⟨hd0⟩
    by_cases hunit : IsUnit (m : ZMod d)
    · have hord : (χ (m : ZMod d)) ^ (Fintype.card (ZMod d)ˣ) = 1 := by
        rw [← IsUnit.unit_spec hunit, ← map_pow, ← Units.val_pow_eq_pow_val,
          show hunit.unit ^ Fintype.card (ZMod d)ˣ = 1 from pow_card_eq_one,
          Units.val_one, map_one]
      have h1 : ‖χ (m : ZMod d)‖ ^ (Fintype.card (ZMod d)ˣ) = 1 := by
        rw [← norm_pow, hord, norm_one]
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp h1).le
    · rw [χ.map_nonunit hunit, norm_zero]; exact zero_le_one

private lemma norm_cpow_nat_succ_inv_le {m : ℕ} {s : ℂ} {B : ℝ} (hs : B ≤ s.re) :
    ‖(((m + 1 : ℕ) : ℂ) ^ s)⁻¹‖ ≤ ((m + 1 : ℕ) : ℝ) ^ (-B) := by
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  rw [norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m), ← Real.rpow_neg hm_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos m) (neg_le_neg hs)

private lemma summable_norm_nat_succ_rpow_mul_inv_pow {q : ℂ} (hq : 1 < ‖q‖) (C : ℝ) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ C * ‖q‖⁻¹ ^ (m + 1)) := by
  have hqinv_pos : 0 ≤ ‖q‖⁻¹ := inv_nonneg.mpr (norm_nonneg q)
  have hqinv_lt : ‖q‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  obtain ⟨r, hqr, hr1⟩ := exists_between hqinv_lt
  have hr_pos : 0 < r := hqinv_pos.trans_lt hqr
  have hbound : ∀ᶠ m : ℕ in atTop,
      ‖((m + 1 : ℕ) : ℝ) ^ C * ‖q‖⁻¹ ^ (m + 1)‖ ≤ r ^ (m + 1) := by
    have hlim : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ C * (‖q‖⁻¹ / r) ^ (m + 1)) atTop
        (𝓝 0) := by
      let k : ℕ := Nat.ceil (max C 0)
      have hC_le : C ≤ k := (le_max_left C 0).trans (Nat.le_ceil _)
      have hratio_lt : ‖q‖⁻¹ / r < 1 := (div_lt_one hr_pos).mpr hqr
      have hratio_nn : 0 ≤ ‖q‖⁻¹ / r := div_nonneg hqinv_pos hr_pos.le
      have hpow_lim := tendsto_pow_const_mul_const_pow_of_lt_one k hratio_nn hratio_lt
      refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_)
        (hpow_lim.comp (tendsto_add_atTop_nat 1))
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      have hpow : ((m + 1 : ℕ) : ℝ) ^ C ≤ ((m + 1 : ℕ) : ℝ) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm1 hC_le
      rw [Real.rpow_natCast] at hpow
      exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hratio_nn _)
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with m hm
    rw [Real.norm_of_nonneg (by positivity)]
    have hdiv : ((m + 1 : ℕ) : ℝ) ^ C * (‖q‖⁻¹ / r) ^ (m + 1) =
        (((m + 1 : ℕ) : ℝ) ^ C * ‖q‖⁻¹ ^ (m + 1)) / r ^ (m + 1) := by
      rw [div_pow]; ring
    rw [hdiv, div_lt_one (pow_pos hr_pos _)] at hm
    exact hm.le
  exact Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one hr_pos.le hr1).comp_injective Nat.succ_injective) hbound

end NormHelpers

/-! ### 1. Twisted Eulerian $\mathcal{L}$-function (Definition 2) -/

section DefinitionTwo

/-- The twisted Eulerian $\mathcal{L}$-function
$\mathcal{L}_{E,\zeta}(s,\chi) = \frac{q}{(1 + q)^{s - 1}} \sum_{m=1}^\infty
\frac{(-1)^m \chi(m) \zeta^m}{q^m m^s}$. -/
noncomputable def twistedEulerianL {d : ℕ} (q ζ s : ℂ) (χ : DirichletCharacter ℂ d) : ℂ :=
  q / (1 + q) ^ (s - 1) *
    ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ζ ^ (m + 1) /
      (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s)

/-- Definitional unfolding of `DirichletCharacter.twistedEulerianL`. -/
theorem twistedEulerianL_def {d : ℕ} (q ζ s : ℂ) (χ : DirichletCharacter ℂ d) :
    twistedEulerianL q ζ s χ =
      q / (1 + q) ^ (s - 1) *
        ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ζ ^ (m + 1) /
          (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s) := rfl

/-- Absolute summability of the defining series of `twistedEulerianL` for every $s \in \mathbb{C}$
when $\lVert q \rVert > 1$ and $\lVert \zeta \rVert \le 1$. -/
theorem summable_twistedEulerianL_term {d : ℕ} (χ : DirichletCharacter ℂ d)
    {q ζ : ℂ} (hq : 1 < ‖q‖) (hζ : ‖ζ‖ ≤ 1) (s : ℂ) :
    Summable (fun m : ℕ ↦
      (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ζ ^ (m + 1) /
        (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s)) := by
  refine Summable.of_norm_bounded (summable_norm_nat_succ_rpow_mul_inv_pow hq (-s.re))
    fun m ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_pow, div_eq_mul_inv, mul_inv, mul_comm (‖q‖ ^ (m + 1))⁻¹, ← inv_pow]
  have hcpow : (‖(((m + 1 : ℕ) : ℂ) ^ s)‖)⁻¹ ≤ ((m + 1 : ℕ) : ℝ) ^ (-s.re) := by
    simpa only [norm_inv] using norm_cpow_nat_succ_inv_le (m := m) (s := s) (B := s.re) le_rfl
  calc ‖χ (m + 1 : ℕ)‖ * ‖ζ‖ ^ (m + 1) * ((‖(((m + 1 : ℕ) : ℂ) ^ s)‖)⁻¹ * ‖q‖⁻¹ ^ (m + 1))
    _ ≤ 1 * 1 * (((m + 1 : ℕ) : ℝ) ^ (-s.re) * ‖q‖⁻¹ ^ (m + 1)) := by
        gcongr
        · exact norm_dirichletChar_le_one_complex χ (m + 1)
        · exact pow_le_one₀ (norm_nonneg _) hζ
    _ = ((m + 1 : ℕ) : ℝ) ^ (-s.re) * ‖q‖⁻¹ ^ (m + 1) := by ring

/-- Absolute summability of the defining series of `twistedEulerianL` for
$\zeta \in \mathcal{T}_p$. -/
theorem summable_twistedEulerianL_term_of_mem_primePowRoots {p : ℕ} [Fact p.Prime] {d : ℕ}
    (χ : DirichletCharacter ℂ d) {q ζ : ℂ} (hq : 1 < ‖q‖)
    (hζ : ζ ∈ PadicInt.primePowRoots p ℂ) (s : ℂ) :
    Summable (fun m : ℕ ↦
      (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ζ ^ (m + 1) /
        (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s)) :=
  summable_twistedEulerianL_term χ hq
    (PadicInt.norm_eq_one_of_mem_primePowRoots_complex hζ).le s

/-- `HasSum` expansion for `twistedEulerianL` when $\lVert q \rVert > 1$ and
$\lVert \zeta \rVert \le 1$. -/
theorem hasSum_twistedEulerianL {d : ℕ} (χ : DirichletCharacter ℂ d)
    {q ζ : ℂ} (hq : 1 < ‖q‖) (hζ : ‖ζ‖ ≤ 1) (s : ℂ) :
    HasSum
      (fun m : ℕ ↦ q / (1 + q) ^ (s - 1) *
        ((-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ζ ^ (m + 1) /
          (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s)))
      (twistedEulerianL q ζ s χ) :=
  (summable_twistedEulerianL_term χ hq hζ s).hasSum.mul_left _

/-- Entire holomorphicity of $s \mapsto \mathcal{L}_{E,\zeta}(s, \chi)$ on $\mathbb{C}$ when
$\lVert q \rVert > 1$ and $\lVert \zeta \rVert \le 1$. -/
theorem differentiable_twistedEulerianL {d : ℕ} (χ : DirichletCharacter ℂ d)
    {q ζ : ℂ} (hq : 1 < ‖q‖) (hζ : ‖ζ‖ ≤ 1) :
    Differentiable ℂ (fun s ↦ twistedEulerianL q ζ s χ) := by
  have h1q : 1 + q ≠ 0 := PadicInt.one_add_ne_zero_of_one_lt_norm hq
  have hpre : Differentiable ℂ (fun s : ℂ ↦ q / (1 + q) ^ (s - 1)) := by
    refine (differentiable_const (𝕜 := ℂ) q).div ?_ fun s ↦ ?_
    · exact (differentiable_id.sub_const 1).const_cpow (Or.inl h1q)
    · rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, _⟩; exact h1q h
  have hsum : Differentiable ℂ (fun s : ℂ ↦
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ζ ^ (m + 1) /
        (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s)) := by
    intro s₀
    let R : ℝ := ‖s₀‖ + 1
    let g : ℕ → ℂ → ℂ := fun m s ↦
      (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ζ ^ (m + 1) /
        (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s)
    let g' : ℕ → ℂ → ℂ := fun m s ↦
      (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ζ ^ (m + 1) / q ^ (m + 1) *
        (-Complex.log ((m + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ (-s))
    let u : ℕ → ℝ := fun m ↦
      Real.log ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R * ‖q‖⁻¹ ^ (m + 1)
    have hu : Summable u := by
      have hdom := summable_norm_nat_succ_rpow_mul_inv_pow hq (R + 1)
      refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hdom
      have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hlog : Real.log ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
        (Real.log_le_sub_one_of_pos hm_pos).trans (by linarith)
      have hmul : Real.log ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R ≤
          ((m + 1 : ℕ) : ℝ) ^ (R + 1) := by
        have h1 : Real.log ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R ≤
            ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hm_pos.le R)
        refine h1.trans_eq ?_
        rw [Real.rpow_add hm_pos R 1, Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right hmul (by positivity)
    have hg_diff : ∀ m : ℕ, ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (g m) (g' m s) s := by
      intro m s _
      have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hrew : g m = fun z ↦
          ((-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ζ ^ (m + 1) / q ^ (m + 1)) *
            ((m + 1 : ℕ) : ℂ) ^ (-z) := by
        ext z; dsimp only [g]
        rw [Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      rw [hrew]
      have hd_neg : HasDerivAt (fun z : ℂ ↦ -z) (-1 : ℂ) s := (hasDerivAt_id s).neg
      have hd_cpow : HasDerivAt (fun z : ℂ ↦ ((m + 1 : ℕ) : ℂ) ^ (-z))
          (((m + 1 : ℕ) : ℂ) ^ (-s) * Complex.log ((m + 1 : ℕ) : ℂ) * (-1 : ℂ)) s :=
        hd_neg.const_cpow (Or.inl hm_ne)
      refine (hd_cpow.const_mul _).congr_deriv ?_
      dsimp only [g']; ring
    have hg'_bound : ∀ m : ℕ, ∀ s ∈ Metric.ball s₀ 1, ‖g' m s‖ ≤ u m := by
      intro m s hs
      have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hs_re : -s.re ≤ R := by
        have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
        have h2 : -s.re ≤ ‖s₀‖ + 1 := by
          linarith [(abs_le.mp (h1.trans hdist.le)).1, Complex.abs_re_le_norm s₀,
            neg_le_abs s₀.re]
        exact h2
      have hlog : ‖Complex.log ((m + 1 : ℕ) : ℂ)‖ = Real.log ((m + 1 : ℕ) : ℝ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hm_pos.le, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos m))]
      have hcpow_norm : ‖((m + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ((m + 1 : ℕ) : ℝ) ^ R := by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m), Complex.neg_re]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos m) hs_re
      dsimp only [g', u]
      rw [norm_mul, norm_mul, norm_neg, hlog, norm_div, norm_mul, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul, norm_pow, norm_pow, div_eq_mul_inv, ← inv_pow]
      calc (‖χ (m + 1 : ℕ)‖ * ‖ζ‖ ^ (m + 1) * ‖q‖⁻¹ ^ (m + 1)) *
            (Real.log ((m + 1 : ℕ) : ℝ) * ‖((m + 1 : ℕ) : ℂ) ^ (-s)‖)
        _ ≤ (1 * 1 * ‖q‖⁻¹ ^ (m + 1)) *
              (Real.log ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R) := by
            gcongr
            · exact norm_dirichletChar_le_one_complex χ (m + 1)
            · exact pow_le_one₀ (norm_nonneg _) hζ
        _ = Real.log ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R * ‖q‖⁻¹ ^ (m + 1) := by ring
    have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball s₀ 1).isPreconnected hg_diff hg'_bound (Metric.mem_ball_self zero_lt_one)
      (summable_twistedEulerianL_term χ hq hζ s₀) (Metric.mem_ball_self zero_lt_one)
    exact hderiv.differentiableAt
  exact Differentiable.mul hpre hsum

end DefinitionTwo

/-! ### 2. Mellin transform representation (Eq. (19)) -/

section EquationNineteen

/-- Integrability on $(0, \infty)$ of $t^{s - 1} e^{-t}$ for $\Re(s) > 0$. -/
theorem integrableOn_cpow_mul_exp_neg_Ioi {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))) (Ioi 0) := by
  refine (Complex.GammaIntegral_convergent hs).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp [Complex.ofReal_exp, mul_comm]

/-- Euler integral identity $\int_0^\infty t^{s - 1} e^{-t}\,dt = \Gamma(s)$ for $\Re(s) > 0$. -/
theorem integral_cpow_mul_exp_neg_Ioi_eq_gamma {s : ℂ} (hs : 0 < s.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ)) = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [Complex.ofReal_exp, mul_comm]

private lemma qInt_two_mul_term_eq {d : ℕ} (χ : DirichletCharacter ℂ d) {q : ℂ} (hq0 : q ≠ 0)
    (ζ : ℂ) (m : ℕ) :
    QAnalogue.qInt q 2 * ((-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) / q ^ m) =
      q * (1 + q) * ((-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ζ ^ (m + 1) / q ^ (m + 1)) := by
  have hqInt2 : QAnalogue.qInt q 2 = 1 + q := by
    rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one]
  rw [hqInt2, pow_succ]
  field_simp [hq0]
  ring

private lemma continuousOn_twistedEulerianGenFun_Ici {d : ℕ} (hd : _root_.Odd d)
    (χ : DirichletCharacter ℂ d) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {q : ℝ} (hq : 1 < q) :
    ContinuousOn (fun t : ℝ ↦ twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)) (Ici 0) := by
  have h1q_pos : 0 < 1 + q := by linarith
  have hq_norm : 1 < ‖(q : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hq
  have hnz : ∀ t ∈ Ici (0 : ℝ),
      ζ ^ d * Complex.exp (-(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ)) + (q : ℂ) ^ d ≠ 0 := by
    intro t ht h0
    have hre : 0 ≤ ((1 + (q : ℂ)) * (t : ℂ)).re := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg h1q_pos.le (mem_Ici.mp ht)
    have hexp : ‖Complex.exp (-(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ))‖ ≤ 1 := by
      rw [show -(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ) = -((d : ℂ) * ((1 + (q : ℂ)) * (t : ℂ)))
        by ring, Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
      have hmul : 0 ≤ ((d : ℂ) * ((1 + (q : ℂ)) * (t : ℂ))).re := by
        simpa [Complex.mul_re] using mul_nonneg (Nat.cast_nonneg d) hre
      linarith
    have hqd : (q : ℂ) ^ d = -(ζ ^ d * Complex.exp (-(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ))) :=
      eq_neg_of_add_eq_zero_right h0
    have h1 : 1 < ‖(q : ℂ) ^ d‖ := by rw [norm_pow]; exact one_lt_pow₀ hq_norm hd.pos.ne'
    have h2 : ‖-(ζ ^ d * Complex.exp (-(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ)))‖ ≤ 1 := by
      rw [norm_neg, norm_mul, norm_pow]
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hζ) hexp (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    linarith [hqd ▸ h1]
  have hsum_cont : ContinuousOn (fun t : ℝ ↦ ∑ l ∈ Finset.range d,
        (-1 : ℂ) ^ l * (q : ℂ) ^ (d - l + 1) * ζ ^ l * χ l *
          (Complex.exp (-(l : ℂ) * (1 + (q : ℂ)) * (t : ℂ)) /
            (ζ ^ d * Complex.exp (-(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ)) + (q : ℂ) ^ d)))
      (Ici 0) :=
    continuousOn_finsetSum (Finset.range d) fun l _ ↦
      ContinuousOn.mul continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) hnz)
  have hmul_cont : ContinuousOn (fun t : ℝ ↦ QAnalogue.qInt (q : ℂ) 2 *
        ∑ l ∈ Finset.range d,
          (-1 : ℂ) ^ l * (q : ℂ) ^ (d - l + 1) * ζ ^ l * χ l *
            (Complex.exp (-(l : ℂ) * (1 + (q : ℂ)) * (t : ℂ)) /
              (ζ ^ d * Complex.exp (-(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ)) + (q : ℂ) ^ d)))
      (Ici 0) :=
    continuousOn_const.mul hsum_cont
  simpa only [twistedEulerianGenFun_def] using hmul_cont

private lemma norm_twistedEulerianGenFun_le {d : ℕ} (hd : _root_.Odd d) (hd1 : 1 < d)
    (χ : DirichletCharacter ℂ d) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {q : ℝ} (hq : 1 < q)
    {t : ℝ} (ht0 : 0 ≤ t) :
    ‖twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)‖ ≤
      (‖QAnalogue.qInt (q : ℂ) 2‖ * (∑ l ∈ Finset.range d, q ^ (d - l + 1)) / (q ^ d - 1)) *
        Real.exp (-(1 + q) * t) := by
  have h1q_pos : 0 < 1 + q := by linarith
  have hqd_pos : 0 < q ^ d - 1 := by
    have : 1 < q ^ d := one_lt_pow₀ hq hd.pos.ne'
    linarith
  have hden_ge :
      q ^ d - 1 ≤ ‖ζ ^ d * Complex.exp (-(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ)) + (q : ℂ) ^ d‖ := by
    have hre : 0 ≤ ((1 + (q : ℂ)) * (t : ℂ)).re := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg h1q_pos.le ht0
    have hexp : ‖Complex.exp (-(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ))‖ ≤ 1 := by
      rw [show -(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ) = -((d : ℂ) * ((1 + (q : ℂ)) * (t : ℂ)))
        by ring, Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
      have hmul : 0 ≤ ((d : ℂ) * ((1 + (q : ℂ)) * (t : ℂ))).re := by
        simpa [Complex.mul_re] using mul_nonneg (Nat.cast_nonneg d) hre
      linarith
    have hnum : ‖ζ ^ d * Complex.exp (-(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ))‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hζ) hexp (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    have hqd_norm : ‖(q : ℂ) ^ d‖ = q ^ d := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hrev := norm_sub_norm_le ((q : ℂ) ^ d)
      (-(ζ ^ d * Complex.exp (-(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ))))
    rw [sub_neg_eq_add, add_comm ((q : ℂ) ^ d), hqd_norm, norm_neg] at hrev
    linarith
  have hnorm_sum :
      ‖twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)‖ ≤
        ‖QAnalogue.qInt (q : ℂ) 2‖ * ∑ l ∈ Finset.range d,
          ‖(-1 : ℂ) ^ l * (q : ℂ) ^ (d - l + 1) * ζ ^ l * χ l *
            (Complex.exp (-(l : ℂ) * (1 + (q : ℂ)) * (t : ℂ)) /
              (ζ ^ d * Complex.exp (-(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ)) + (q : ℂ) ^ d))‖ := by
    rw [twistedEulerianGenFun_def, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
  have hterm_le : ∀ l ∈ Finset.range d,
      ‖(-1 : ℂ) ^ l * (q : ℂ) ^ (d - l + 1) * ζ ^ l * χ l *
        (Complex.exp (-(l : ℂ) * (1 + (q : ℂ)) * (t : ℂ)) /
          (ζ ^ d * Complex.exp (-(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ)) + (q : ℂ) ^ d))‖ ≤
        q ^ (d - l + 1) * Real.exp (-(1 + q) * t) / (q ^ d - 1) := by
    intro l _
    rcases eq_or_ne l 0 with rfl | hl0
    · have hχ0 : χ (0 : ℕ) = 0 := by simp [χ.map_zero' hd1.ne']
      rw [hχ0, mul_zero, zero_mul, norm_zero]
      positivity
    · have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.pos_of_ne_zero hl0
      have hexp_le : ‖Complex.exp (-(l : ℂ) * (1 + (q : ℂ)) * (t : ℂ))‖ ≤
          Real.exp (-(1 + q) * t) := by
        have harg : -(l : ℂ) * (1 + (q : ℂ)) * (t : ℂ) =
            ((-(l : ℝ) * (1 + q) * t : ℝ) : ℂ) := by push_cast; ring
        rw [harg, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le,
          show -(1 + q) * t = (-1 : ℝ) * ((1 + q) * t) by ring,
          show -(l : ℝ) * (1 + q) * t = (-(l : ℝ)) * ((1 + q) * t) by ring]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h1q_pos.le ht0))
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow,
        norm_div]
      have h1_le : q ^ (d - l + 1) * ‖ζ‖ ^ l * ‖χ l‖ ≤ q ^ (d - l + 1) := by
        have hζl : ‖ζ‖ ^ l ≤ 1 := pow_le_one₀ (norm_nonneg _) hζ
        have hχl : ‖χ l‖ ≤ 1 := norm_dirichletChar_le_one_complex χ l
        have hprod : ‖ζ‖ ^ l * ‖χ l‖ ≤ 1 :=
          (mul_le_mul hζl hχl (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (mul_one _)
      have hdiv_le : ‖Complex.exp (-(l : ℂ) * (1 + (q : ℂ)) * (t : ℂ))‖ /
            ‖ζ ^ d * Complex.exp (-(d : ℂ) * (1 + (q : ℂ)) * (t : ℂ)) + (q : ℂ) ^ d‖ ≤
          Real.exp (-(1 + q) * t) / (q ^ d - 1) :=
        div_le_div₀ (Real.exp_pos _).le hexp_le hqd_pos hden_ge
      have hmul_le := mul_le_mul h1_le hdiv_le (by positivity) (by positivity)
      simpa only [mul_div_assoc] using hmul_le
  have h1 := hnorm_sum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le)
    (norm_nonneg _))
  have hrew : ‖QAnalogue.qInt (q : ℂ) 2‖ *
        ∑ l ∈ Finset.range d, q ^ (d - l + 1) * Real.exp (-(1 + q) * t) / (q ^ d - 1) =
        (‖QAnalogue.qInt (q : ℂ) 2‖ * (∑ l ∈ Finset.range d, q ^ (d - l + 1)) / (q ^ d - 1)) *
          Real.exp (-(1 + q) * t) := by
    simp_rw [← Finset.sum_div, ← Finset.sum_mul]
    ring
  exact hrew ▸ h1

/-- Convergence of the Mellin integral of `twistedEulerianGenFun (q : ℂ) ζ χ` on $(0, \infty)$ for
odd $d > 1$, real $q > 1$, $\lVert \zeta \rVert \le 1$, and $\Re(s) > 0$. -/
theorem mellinConvergent_twistedEulerianGenFun {d : ℕ} (hd : _root_.Odd d) (hd1 : 1 < d)
    (χ : DirichletCharacter ℂ d) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {q : ℝ} (hq : 1 < q)
    {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ ↦ twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)) s := by
  have h1q_pos : 0 < 1 + q := by linarith
  have hcont := continuousOn_twistedEulerianGenFun_Ici hd χ hζ hq
  have hloc : LocallyIntegrableOn (fun t : ℝ ↦ twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)) (Ioi 0) :=
    (hcont.mono Ioi_subset_Ici_self).locallyIntegrableOn measurableSet_Ioi
  have hbot : (fun t : ℝ ↦ twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)) =O[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ (-(0 : ℝ))) := by
    have hc : ContinuousWithinAt (fun t : ℝ ↦ twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ))
        (Ioi 0) 0 := (hcont 0 self_mem_Ici).mono Ioi_subset_Ici_self
    simpa [Real.rpow_zero] using (hc.tendsto.isBigO_one ℝ)
  have htop : (fun t : ℝ ↦ twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)) =O[atTop]
      fun t : ℝ ↦ Real.exp (-(1 + q) * t) := by
    let C : ℝ := ‖QAnalogue.qInt (q : ℂ) 2‖ *
        (∑ l ∈ Finset.range d, q ^ (d - l + 1)) / (q ^ d - 1)
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact norm_twistedEulerianGenFun_le hd hd1 χ hζ hq ht0
  exact mellinConvergent_of_isBigO_rpow_exp h1q_pos hloc htop hbot (by simpa using hs)

private lemma summable_mellin_twistedEulerian_coeff {d : ℕ} (χ : DirichletCharacter ℂ d)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {q : ℝ} (hq : 1 < q) (s : ℂ) :
    Summable (fun m : ℕ ↦
      ‖QAnalogue.qInt (q : ℂ) 2 *
          ((-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) / (q : ℂ) ^ m)‖ /
        (((m + 1 : ℕ) : ℝ) * (1 + q)) ^ s.re) := by
  have h1q_pos : 0 < 1 + q := by linarith
  have hq_norm : 1 < ‖(q : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hq
  have hconst : Summable (fun m : ℕ ↦
      (‖QAnalogue.qInt (q : ℂ) 2‖ * q / (1 + q) ^ s.re) *
        (((m + 1 : ℕ) : ℝ) ^ (-s.re) * ‖(q : ℂ)‖⁻¹ ^ (m + 1))) :=
    (summable_norm_nat_succ_rpow_mul_inv_pow hq_norm (-s.re)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hconst
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hp_eq : (((m + 1 : ℕ) : ℝ) * (1 + q)) ^ s.re =
      ((m + 1 : ℕ) : ℝ) ^ s.re * (1 + q) ^ s.re :=
    Real.mul_rpow hm_pos.le h1q_pos.le
  have hq_abs : ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have ha_le :
      ‖QAnalogue.qInt (q : ℂ) 2 *
          ((-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) / (q : ℂ) ^ m)‖ ≤
        ‖QAnalogue.qInt (q : ℂ) 2‖ * q * ‖(q : ℂ)‖⁻¹ ^ (m + 1) := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, norm_pow, hq_abs, div_eq_mul_inv]
    have hqm : (q ^ m)⁻¹ = q * q⁻¹ ^ (m + 1) := by
      rw [pow_succ, inv_pow]; field_simp [show q ≠ 0 by linarith]
    rw [hqm]
    have hprod : ‖ζ‖ ^ (m + 1) * ‖χ (m + 1 : ℕ)‖ ≤ 1 := by
      have h1 := pow_le_one₀ (norm_nonneg _) hζ (n := m + 1)
      have h2 := norm_dirichletChar_le_one_complex χ (m + 1)
      exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hmul_le : ‖ζ‖ ^ (m + 1) * ‖χ (m + 1 : ℕ)‖ * (q * q⁻¹ ^ (m + 1)) ≤
        1 * (q * q⁻¹ ^ (m + 1)) :=
      mul_le_mul_of_nonneg_right hprod (by positivity)
    rw [one_mul] at hmul_le
    calc ‖QAnalogue.qInt (q : ℂ) 2‖ * (‖ζ‖ ^ (m + 1) * ‖χ (m + 1 : ℕ)‖ * (q * q⁻¹ ^ (m + 1)))
      _ ≤ ‖QAnalogue.qInt (q : ℂ) 2‖ * (q * q⁻¹ ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hmul_le (norm_nonneg _)
      _ = ‖QAnalogue.qInt (q : ℂ) 2‖ * q * q⁻¹ ^ (m + 1) := by ring
  rw [hp_eq, div_eq_mul_inv, mul_inv]
  have hle' := mul_le_mul_of_nonneg_right ha_le
    (by positivity : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ s.re)⁻¹ * ((1 + q) ^ s.re)⁻¹)
  refine hle'.trans_eq ?_
  rw [Real.rpow_neg hm_pos.le, div_eq_mul_inv]
  ring

private lemma hasSum_mellin_twistedEulerianGenFun {d : ℕ} (hd : _root_.Odd d) (hd1 : 1 < d)
    (χ : DirichletCharacter ℂ d) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {q : ℝ} (hq : 1 < q)
    {s : ℂ} (hs : 0 < s.re) :
    HasSum
      (fun m : ℕ ↦ Complex.Gamma s *
        (QAnalogue.qInt (q : ℂ) 2 * ((-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) /
          (q : ℂ) ^ m)) /
          ((((m + 1 : ℕ) : ℝ) * (1 + q)) : ℝ) ^ s)
      (mellin (fun t : ℝ ↦ twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)) s) := by
  have h1q_pos : 0 < 1 + q := by linarith
  have hq_norm : 1 < ‖(q : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hq
  let a : ℕ → ℂ := fun m ↦
    QAnalogue.qInt (q : ℂ) 2 * ((-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) / (q : ℂ) ^ m)
  let p : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) * (1 + q)
  have hp : ∀ m : ℕ, a m = 0 ∨ 0 < p m := fun m ↦
    Or.inr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) h1q_pos)
  have hF : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun m : ℕ ↦ a m * Real.exp (-p m * t))
        (twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)) := by
    intro t ht
    have hre : 0 ≤ ((1 + (q : ℂ)) * (t : ℂ)).re := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg h1q_pos.le (mem_Ioi.mp ht).le
    have hgen := hasSum_twistedEulerianGenFun_succ hd hd1.ne' χ hq_norm hζ hre
    refine hgen.congr_fun fun m ↦ ?_
    have hexp : Complex.exp (-((m + 1 : ℕ) : ℂ) * (1 + (q : ℂ)) * (t : ℂ)) =
        (Real.exp (-p m * t) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1
      dsimp only [p]; push_cast; ring
    dsimp only [a]
    rw [hexp]; ring
  exact hasSum_mellin hp hs hF (summable_mellin_twistedEulerian_coeff χ hζ hq s)

/-- Mellin transform identity $\mathcal{M}(\mathcal{G}_{q,\zeta}(\cdot \mid \chi))(s) =
\Gamma(s) \mathcal{L}_{E,\zeta}(s, \chi)$ for odd $d > 1$, real $q > 1$,
$\lVert \zeta \rVert \le 1$, and $\Re(s) > 0$. -/
theorem mellin_twistedEulerianGenFun {d : ℕ} (hd : _root_.Odd d) (hd1 : 1 < d)
    (χ : DirichletCharacter ℂ d) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {q : ℝ} (hq : 1 < q)
    {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ ↦ twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)) s =
      Complex.Gamma s * twistedEulerianL (q : ℂ) ζ s χ := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h1q_pos : 0 < 1 + q := by linarith
  have h1q_ne : (1 + (q : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr h1q_pos.ne'
  have hq_norm : 1 < ‖(q : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hq
  have hm := hasSum_mellin_twistedEulerianGenFun hd hd1 χ hζ hq hs
  have hL := (hasSum_twistedEulerianL χ hq_norm hζ s).mul_left (Complex.Gamma s)
  have heq_fun : ∀ m : ℕ,
      Complex.Gamma s * (QAnalogue.qInt (q : ℂ) 2 *
        ((-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) / (q : ℂ) ^ m)) /
          ((((m + 1 : ℕ) : ℝ) * (1 + q) : ℝ) : ℂ) ^ s =
      Complex.Gamma s * ((q : ℂ) / (1 + (q : ℂ)) ^ (s - 1) *
        ((-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ζ ^ (m + 1) /
          ((q : ℂ) ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s))) := by
    intro m
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hpow_split : ((((m + 1 : ℕ) : ℝ) * (1 + q) : ℝ) : ℂ) ^ s =
        ((m + 1 : ℕ) : ℂ) ^ s * (1 + (q : ℂ)) ^ s := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hm_pos.le h1q_pos.le]
      simp [Complex.ofReal_add]
    have hpow_sub : (1 + (q : ℂ)) ^ s = (1 + (q : ℂ)) * (1 + (q : ℂ)) ^ (s - 1) := by
      nth_rw 2 [← Complex.cpow_one (1 + (q : ℂ))]
      rw [← Complex.cpow_add _ _ h1q_ne, add_sub_cancel]
    have hqInt2 := qInt_two_mul_term_eq χ hq0 ζ m
    have h1q_s_ne : (1 + (q : ℂ)) ^ (s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, _⟩; exact h1q_ne h
    have hm_s_ne : ((m + 1 : ℕ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      rintro ⟨h, _⟩
      exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) h
    rw [hpow_split, hpow_sub, hqInt2]
    field_simp [hq0, h1q_ne, h1q_s_ne, hm_s_ne]
  exact (hm.congr_fun fun m ↦ (heq_fun m).symm).unique hL

/-- Exact Mellin integral-ratio representation of `twistedEulerianL` for odd $d > 1$, real
$q > 1$, $\lVert \zeta \rVert \le 1$, and $\Re(s) > 0$. -/
theorem twistedEulerianL_eq_integral_div_integral {d : ℕ} (hd : _root_.Odd d) (hd1 : 1 < d)
    (χ : DirichletCharacter ℂ d) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {q : ℝ} (hq : 1 < q)
    {s : ℂ} (hs : 0 < s.re) :
    twistedEulerianL (q : ℂ) ζ s χ =
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)) /
        (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))) := by
  have hm := mellin_twistedEulerianGenFun hd hd1 χ hζ hq hs
  rw [mellin] at hm
  simp only [smul_eq_mul] at hm
  rw [integral_cpow_mul_exp_neg_Ioi_eq_gamma hs, hm, mul_div_cancel_left₀ _
    (Complex.Gamma_ne_zero_of_re_pos hs)]

/-- Exact Mellin integral-ratio representation of `twistedEulerianL` for
$\zeta \in \mathcal{T}_p$. -/
theorem twistedEulerianL_eq_integral_div_integral_of_mem_primePowRoots {p : ℕ} [Fact p.Prime]
    {d : ℕ} (hd : _root_.Odd d) (hd1 : 1 < d) (χ : DirichletCharacter ℂ d) {ζ : ℂ}
    (hζ : ζ ∈ PadicInt.primePowRoots p ℂ) {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    twistedEulerianL (q : ℂ) ζ s χ =
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)) /
        (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))) :=
  twistedEulerianL_eq_integral_div_integral hd hd1 χ
    (PadicInt.norm_eq_one_of_mem_primePowRoots_complex hζ).le hq hs

end EquationNineteen

/-! ### 3. Non-integrability of the monomial kernel on $(0, \infty)$ -/

section EquationTwenty

/-- For every $\alpha \in \mathbb{C}$, the monomial kernel $t \mapsto t^\alpha$ is not
Lebesgue-integrable on $(0, \infty)$. -/
theorem not_integrableOn_cpow_Ioi (α : ℂ) :
    ¬ MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ α) (Set.Ioi 0) :=
  not_integrableOn_Ioi_cpow α

/-- For every $s \in \mathbb{C}$ and $n \in \mathbb{N}$, the monomial kernel
$t \mapsto t^{s - n + 1}$ is not Lebesgue-integrable on $(0, \infty)$. -/
theorem not_integrableOn_cpow_sub_nat_add_one_Ioi (s : ℂ) (n : ℕ) :
    ¬ MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - (n : ℂ) + 1)) (Set.Ioi 0) :=
  not_integrableOn_cpow_Ioi _

end EquationTwenty

/-! ### 4. Interpolation at nonpositive integers (Theorem 3.1) -/

section TheoremThreeOne

/-- Interpolation of `twistedEulerianL` at nonpositive integers $s = -n$ ($n \in \mathbb{N}$):
$\mathcal{L}_{E,\zeta}(-n, \chi) = (-1)^n \mathcal{A}_{n,\chi,\zeta}(-q)$ whenever $d$ is odd,
$d \ne 1 \lor 1 \le n$, $\lVert q \rVert > 1$, and $\lVert \zeta \rVert \le 1$. -/
theorem twistedEulerianL_neg_natCast {d n : ℕ} (hd : _root_.Odd d) (hdn : d ≠ 1 ∨ 1 ≤ n)
    (χ : DirichletCharacter ℂ d) {q ζ : ℂ} (hq : 1 < ‖q‖) (hζ : ‖ζ‖ ≤ 1) :
    twistedEulerianL q ζ (-(n : ℂ)) χ = (-1 : ℂ) ^ n * twistedEulerian χ n ζ (-q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hq1 : 1 + q ≠ 0 := PadicInt.one_add_ne_zero_of_one_lt_norm hq
  rw [twistedEulerianL_def]
  have hexp_pre : (1 + q) ^ (-(n : ℂ) - 1) = ((1 + q) ^ (n + 1))⁻¹ := by
    have hcast : -(n : ℂ) - 1 = ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.cpow_intCast, zpow_neg, zpow_natCast]
  have htsum_eq :
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ζ ^ (m + 1) /
          (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-(n : ℂ))) =
        ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
          ((m + 1 : ℕ) : ℂ) ^ n / q ^ (m + 1) := by
    refine tsum_congr fun m ↦ ?_
    have hcp : ((m + 1 : ℕ) : ℂ) ^ (-(n : ℂ)) = (((m + 1 : ℕ) : ℂ) ^ n)⁻¹ := by
      have hcast : -(n : ℂ) = ((-(n : ℤ) : ℤ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.cpow_intCast, zpow_neg, zpow_natCast]
    have hm0 : (((m + 1 : ℕ) : ℂ) ^ n) ≠ 0 :=
      pow_ne_zero n (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    rw [hcp]
    field_simp [hq0, hm0]
  rw [hexp_pre, htsum_eq, ← twistedEulerian_div_eq_tsum hd hdn χ hq hζ]
  field_simp [hq0, hq1]

/-- Interpolation of `twistedEulerianL` at nonpositive integers $s = -n$ for
$\zeta \in \mathcal{T}_p$ and $d \ne 1 \lor 1 \le n$. -/
theorem twistedEulerianL_neg_natCast_of_mem_primePowRoots {p : ℕ} [Fact p.Prime] {d n : ℕ}
    (hd : _root_.Odd d) (hdn : d ≠ 1 ∨ 1 ≤ n) (χ : DirichletCharacter ℂ d) {q ζ : ℂ}
    (hq : 1 < ‖q‖) (hζ : ζ ∈ PadicInt.primePowRoots p ℂ) :
    twistedEulerianL q ζ (-(n : ℂ)) χ = (-1 : ℂ) ^ n * twistedEulerian χ n ζ (-q) :=
  twistedEulerianL_neg_natCast hd hdn χ hq
    (PadicInt.norm_eq_one_of_mem_primePowRoots_complex hζ).le

/-- Interpolation of `twistedEulerianL` at negative integers $s = -n$ ($n \ge 1$) for
$\zeta \in \mathcal{T}_p$ and every odd $d \ge 1$ (including $d = 1$). -/
theorem twistedEulerianL_neg_natCast_of_one_le {p : ℕ} [Fact p.Prime] {d n : ℕ}
    (hd : _root_.Odd d) (hn : 1 ≤ n) (χ : DirichletCharacter ℂ d) {q ζ : ℂ} (hq : 1 < ‖q‖)
    (hζ : ζ ∈ PadicInt.primePowRoots p ℂ) :
    twistedEulerianL q ζ (-(n : ℂ)) χ = (-1 : ℂ) ^ n * twistedEulerian χ n ζ (-q) :=
  twistedEulerianL_neg_natCast_of_mem_primePowRoots hd (Or.inr hn) χ hq hζ

/-- Interpolation of `twistedEulerianL` at nonpositive integers $s = -n$ ($n \in \mathbb{N}$,
including $s = 0$) for $\zeta \in \mathcal{T}_p$ and odd $d > 1$. -/
theorem twistedEulerianL_neg_natCast_of_one_lt {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : _root_.Odd d) (hd1 : 1 < d) (n : ℕ) (χ : DirichletCharacter ℂ d) {q ζ : ℂ}
    (hq : 1 < ‖q‖) (hζ : ζ ∈ PadicInt.primePowRoots p ℂ) :
    twistedEulerianL q ζ (-(n : ℂ)) χ = (-1 : ℂ) ^ n * twistedEulerian χ n ζ (-q) :=
  twistedEulerianL_neg_natCast_of_mem_primePowRoots hd (Or.inl hd1.ne') χ hq hζ

end TheoremThreeOne

/-! ### 5. Joint intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- Explicit witness on the full intended domain ($p = 5$, $d = 3$, $\chi = \chi_3$,
$\zeta = e^{2\pi i / 5}$, $q = 4$, $s = 2$, $n = 1$) satisfying all conditions simultaneously and
exhibiting a nonzero interpolated value $\mathcal{L}_{E,\zeta}(-1, \chi_3) \ne 0$. -/
theorem exists_intended_domain_twistedEulerianL_witness :
    let p : ℕ := 5
    let d : ℕ := 3
    let χ := quadraticCharModThree ℂ
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
    let q : ℝ := 4
    let s : ℂ := 2
    let n : ℕ := 1
    Nat.Prime p ∧ p ≠ 2 ∧ _root_.Odd d ∧ 1 < d ∧ Nat.Coprime d p ∧
      χ.IsPrimitive ∧ χ.conductor = d ∧ ζ ∈ PadicInt.primePowRoots p ℂ ∧ ζ ≠ 1 ∧
      1 < q ∧ 0 < s.re ∧
      MellinConvergent (fun t : ℝ ↦ twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)) s ∧
      twistedEulerianL (q : ℂ) ζ s χ =
        (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * twistedEulerianGenFun (q : ℂ) ζ χ (t : ℂ)) /
          (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))) ∧
      twistedEulerianL (q : ℂ) ζ (-(n : ℂ)) χ = (-1 : ℂ) ^ n * twistedEulerian χ n ζ (-(q : ℂ)) ∧
      twistedEulerianL (q : ℂ) ζ (-(n : ℂ)) χ ≠ 0 := by
  intro p d χ ζ q s n
  have hp5 : Fact p.Prime := ⟨by decide⟩
  have hζ : ζ ∈ PadicInt.primePowRoots p ℂ := by
    simpa [ζ] using PadicInt.exp_two_pi_I_div_pow_mem_primePowRoots 5 1
  have hζ_norm : ‖ζ‖ = 1 := PadicInt.norm_eq_one_of_mem_primePowRoots_complex hζ
  have hq_norm : 1 < ‖(q : ℂ)‖ := by norm_num [q]
  have hs_re : 0 < s.re := by norm_num [s]
  have hmc := mellinConvergent_twistedEulerianGenFun (by decide) (by decide) χ hζ_norm.le
    (by norm_num [q] : 1 < q) hs_re
  have hint := twistedEulerianL_eq_integral_div_integral_of_mem_primePowRoots (by decide)
    (by decide) χ hζ (by norm_num [q] : 1 < q) hs_re
  have hinterp := twistedEulerianL_neg_natCast_of_one_le (by decide) (le_refl 1) χ hq_norm hζ
  have hne0 : twistedEulerianL (q : ℂ) ζ (-(n : ℂ)) χ ≠ 0 := by
    rw [twistedEulerianL_def]
    have hpre0 : (q : ℂ) / (1 + (q : ℂ)) ^ (-(n : ℂ) - 1) ≠ 0 := by
      have hcast : -(n : ℂ) - 1 = ((-(n + 1 : ℤ) : ℤ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.cpow_intCast, zpow_neg]
      norm_num [q, n]
    refine mul_ne_zero hpre0 ?_
    let g : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ζ ^ (m + 1) /
      ((q : ℂ) ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-(n : ℂ)))
    have hg_summ : Summable g := summable_twistedEulerianL_term χ hq_norm hζ_norm.le (-(n : ℂ))
    have hnorm_le : ∀ m : ℕ, ‖g (m + 1)‖ ≤ ((m + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (m + 2) := fun m ↦ by
      have hcp : ((m + 2 : ℕ) : ℂ) ^ (-(n : ℂ)) = (((m + 2 : ℕ) : ℂ))⁻¹ := by
        have hn1 : (-(n : ℂ)) = ((-1 : ℤ) : ℂ) := by simp [n]
        rw [hn1, Complex.cpow_intCast, zpow_neg_one]
      dsimp only [g]
      rw [show (m + 1 + 1 : ℕ) = m + 2 from rfl, hcp, norm_div, norm_mul, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, norm_pow, hζ_norm, one_pow, mul_one, norm_mul,
        norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_natCast, show q = 4 from rfl, div_eq_mul_inv, mul_inv, inv_inv, ← inv_pow,
        ← one_div]
      calc ‖χ (m + 2 : ℕ)‖ * (((1 / 4 : ℝ) ^ (m + 2)) * ((m + 2 : ℕ) : ℝ))
        _ ≤ 1 * (((m + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (m + 2)) := by
            rw [mul_comm ((1 / 4 : ℝ) ^ (m + 2))]
            exact mul_le_mul_of_nonneg_right (norm_dirichletChar_le_one_complex χ (m + 2))
              (by positivity)
        _ = ((m + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (m + 2) := by ring
    have hmaj_sum : HasSum (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (m + 2)) (7 / 36) := by
      have hfull := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      rw [← hasSum_nat_add_iff' 2] at hfull
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
        Nat.cast_one, one_mul, pow_one] at hfull
      have hval : (1 / 4 : ℝ) / (1 - 1 / 4) ^ 2 - 1 / 4 = 7 / 36 := by norm_num
      rw [hval] at hfull
      exact hfull.congr_fun fun m ↦ by congr 1
    have hsumm_norm : Summable (fun m : ℕ ↦ ‖g (m + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hmaj_sum.summable
    have htail_le : ‖∑' m : ℕ, g (m + 1)‖ ≤ 7 / 36 :=
      (norm_tsum_le_tsum_norm hsumm_norm).trans <|
        (hsumm_norm.tsum_le_tsum hnorm_le hmaj_sum.summable).trans_eq hmaj_sum.tsum_eq
    have hg0 : g 0 = -ζ / 4 := by
      have hχ1 : χ (1 : ZMod 3) = 1 := by
        simp [χ, quadraticCharModThree_apply, show (1 : ZMod 3) ≠ 0 by decide]
      dsimp only [g]
      simp [hχ1, q]
    have hnorm0 : ‖g 0‖ = 1 / 4 := by
      rw [hg0, norm_div, norm_neg, hζ_norm]; norm_num
    intro hsum0
    rw [hg_summ.tsum_eq_zero_add] at hsum0
    have hneg : g 0 = -(∑' m : ℕ, g (m + 1)) := eq_neg_of_add_eq_zero_left hsum0
    have hcontr : (1 / 4 : ℝ) ≤ 7 / 36 := by
      calc (1 / 4 : ℝ) = ‖g 0‖ := hnorm0.symm
        _ = ‖∑' m : ℕ, g (m + 1)‖ := by rw [hneg, norm_neg]
        _ ≤ 7 / 36 := htail_le
    linarith
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    isPrimitive_quadraticCharModThree ℂ two_ne_zero,
    conductor_quadraticCharModThree ℂ two_ne_zero,
    hζ, PadicInt.exp_two_pi_I_div_prime_ne_one 5, by norm_num [q], hs_re,
    hmc, hint, hinterp, hne0⟩

end NonVacuityWitness

end DirichletCharacter

end Papers.arxiv_1208_0589
