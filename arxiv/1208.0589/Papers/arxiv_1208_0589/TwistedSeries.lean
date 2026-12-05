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

public import Papers.arxiv_1208_0589.Defs

import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall

/-!
# Twisted Eulerian Infinite Series, Limit Identities, and Disk-Sharpness Counterexamples

Complex-analytic series expansions, $p$-adic and archimedean limit identities, and explicit
counterexamples for *Dirichlet's type of twisted Eulerian polynomials in connection with twisted
Eulerian-$\mathcal{L}$-function* by Serkan Araci and Mehmet Acikgoz (`arXiv:1208.0589v1`):

* **Exponential-series expansion of $\mathcal{G}_{q,\zeta}(t \mid \chi)$**:
  for odd $d$, $\lVert q \rVert > 1$, $\lVert \zeta \rVert \le 1$, and $\Re((1 + q) t) \ge 0$, the
  generating function $\mathcal{G}_{q,\zeta}(t \mid \chi)$ expands as an absolutely convergent
  series over $m \ge 0$ (`DirichletCharacter.hasSum_twistedEulerianGenFun`), and over $m \ge 1$
  when $d \ne 1$.
* **Power-series expansion of twisted Eulerian polynomial values**:
  comparing Taylor series around $t = 0$ via Fubini summation on $\mathbb{N} \times \mathbb{N}$
  yields the convergent series for $(-1)^n \mathcal{A}_{n,\chi,\zeta}(-q) / (q (1 + q)^{n+1})$
  (`DirichletCharacter.hasSum_twistedEulerian_series_nat`,
  `DirichletCharacter.hasSum_twistedEulerian_series`).
* **Prime-power limit identity and counterexamples**:
  the archimedean prime-power truncation limit holds with coefficient $1$
  (`DirichletCharacter.tendsto_sum_pow_prime_twistedEulerian_series`), while the literal $2q^2$
  factor fails over $\mathbb{C}$
  (`DirichletCharacter.not_tendsto_sum_pow_five_two_mul_sq_tsum`,
  witnessed using `DirichletCharacter.quadraticCharModThree`) and both the infinite series and
  $p$-power partial sums diverge over $\mathbb{C}_5$ at $q = 6$
  (`DirichletCharacter.not_summable_twistedEulerian_series_padicComplex`,
  `DirichletCharacter.not_exists_tendsto_sum_pow_five_quadraticCharModThree`).
* **Analytic generating series for $E_{n,\zeta}$ and disk sharpness**:
  for $\zeta + 1 \ne 0$, the Taylor series of $2 / (\zeta \exp(z) + 1)$ converges on every open
  disk centered at $0$ avoiding zeros of $\zeta \exp(z) + 1$
  (`Polynomial.hasSum_twistedEulerNumber_div_factorial`), matching the odd-$d$ factorization and
  recovering $\lVert t \rVert < \pi / d$ at $\zeta = 1$, while for $d = 3$ and
  $\zeta = e^{4\pi i / 5}$ a pole at $\pi i / 5$ obstructs convergence at $t_1 = \pi / 4$
  (`Polynomial.not_summable_twistedEulerNumber_five_three_lt_pi_div`).

## Main declarations

* `DirichletCharacter.hasSum_twistedEulerianGenFun`,
  `DirichletCharacter.twistedEulerianGenFun_eq_tsum`,
  `DirichletCharacter.hasSum_twistedEulerianGenFun_of_mem_primePowRoots`,
  `DirichletCharacter.hasSum_twistedEulerianGenFun_succ`
* `DirichletCharacter.hasSum_twistedEulerian_series_nat`,
  `DirichletCharacter.hasSum_twistedEulerian_series`,
  `DirichletCharacter.twistedEulerian_div_eq_tsum`,
  `DirichletCharacter.tendsto_sum_pow_prime_twistedEulerian_series`
* `DirichletCharacter.not_tendsto_sum_pow_five_two_mul_sq_tsum`,
  `DirichletCharacter.not_summable_twistedEulerian_series_padicComplex`,
  `DirichletCharacter.not_exists_tendsto_sum_pow_five_quadraticCharModThree`
* `Polynomial.hasSum_twistedEulerNumber_div_factorial`,
  `Polynomial.hasSum_twistedEulerNumber_eq_odd_sum`,
  `Polynomial.hasSum_twistedEulerNumber_one_of_norm_lt_pi_div`,
  `Polynomial.not_summable_twistedEulerNumber_five_three_lt_pi_div`

## Source correspondence

References to `main.tex` (`arXiv:1208.0589v1`):
* Section 2, Theorem 2.3 (Equation (13), lines 437–463):
  `DirichletCharacter.hasSum_twistedEulerianGenFun`,
  `DirichletCharacter.twistedEulerianGenFun_eq_tsum`,
  `DirichletCharacter.hasSum_twistedEulerianGenFun_of_mem_primePowRoots`,
  `DirichletCharacter.twistedEulerianGenFun_eq_tsum_of_mem_primePowRoots`,
  `DirichletCharacter.hasSum_twistedEulerianGenFun_succ`.
* Section 2, Theorem 2.4 (Equation (14), lines 465–475):
  `DirichletCharacter.hasSum_twistedEulerian_series_nat`,
  `DirichletCharacter.hasSum_twistedEulerian_series`,
  `DirichletCharacter.twistedEulerian_div_eq_tsum`,
  `DirichletCharacter.hasSum_twistedEulerian_series_of_mem_primePowRoots`,
  `DirichletCharacter.twistedEulerian_div_eq_tsum_of_mem_primePowRoots`,
  `DirichletCharacter.hasSum_twistedEulerian_series_of_one_le`,
  `DirichletCharacter.hasSum_twistedEulerian_series_of_one_lt`.
* Section 2, Corollary 2.5 (lines 480–493):
  `DirichletCharacter.tendsto_sum_pow_prime_twistedEulerian_series`,
  `DirichletCharacter.not_tendsto_sum_pow_five_two_mul_sq_tsum`,
  `DirichletCharacter.not_summable_twistedEulerian_series_padicComplex`,
  `DirichletCharacter.not_exists_tendsto_sum_pow_five_quadraticCharModThree`.
* Section 2, Equation (18) (lines 588–592):
  `Polynomial.hasSum_twistedEulerNumber_div_factorial`,
  `Polynomial.hasSum_twistedEulerNumber_eq_odd_sum`,
  `Polynomial.hasSum_twistedEulerNumber_one_of_norm_lt_pi_div`,
  `Polynomial.not_summable_twistedEulerNumber_five_three_lt_pi_div`.
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_1208_0589

/-! ### 1. Twisted Eulerian generating series expansion (Theorem 2.3) -/

namespace DirichletCharacter

open _root_.DirichletCharacter

section NormHelpers

private lemma norm_dirichletChar_le_one {K : Type*} [NormedField K] {d : ℕ}
    (χ : DirichletCharacter K d) (m : ℕ) : ‖χ m‖ ≤ 1 := by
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

private lemma norm_exp_neg_of_re_nonneg {a : ℂ} (ha : 0 ≤ a.re) : ‖Complex.exp (-a)‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]; linarith

private lemma odd_neg_one_pow_add_mul {d : ℕ} (hd : _root_.Odd d) (l m : ℕ) :
    (-1 : ℂ) ^ (l + m * d) = (-1 : ℂ) ^ l * (-1 : ℂ) ^ m := by
  have h1 : (-1 : ℂ) ^ d = -1 := hd.neg_one_pow
  rw [pow_add, pow_mul, ← pow_mul (-1 : ℂ) m d, mul_comm m d, pow_mul (-1 : ℂ) d m, h1]

private lemma norm_ratio_lt_one {d : ℕ} (hd : _root_.Odd d) {q ζ t : ℂ} (hq : 1 < ‖q‖)
    (hζ : ‖ζ‖ ≤ 1) (ht : 0 ≤ ((1 + q) * t).re) :
    ‖-(ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t)) / q ^ d‖ < 1 := by
  have hexp : ‖Complex.exp (-(d : ℂ) * (1 + q) * t)‖ ≤ 1 := by
    rw [show -(d : ℂ) * (1 + q) * t = -((d : ℂ) * ((1 + q) * t)) by ring]
    exact norm_exp_neg_of_re_nonneg
      (by simpa [Complex.mul_re] using mul_nonneg (Nat.cast_nonneg d) ht)
  have hnum : ‖-(ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t))‖ ≤ 1 := by
    rw [norm_neg, norm_mul, norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hζ) hexp (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hden : 1 < ‖q ^ d‖ := by rw [norm_pow]; exact one_lt_pow₀ hq hd.pos.ne'
  rw [norm_div]
  exact (div_lt_one (zero_lt_one.trans hden)).mpr (hnum.trans_lt hden)

end NormHelpers

section TheoremTwoThree

/-- Exponential-series expansion of `twistedEulerianGenFun q ζ χ t` over $m \ge 0$ for odd $d$,
$\lVert q \rVert > 1$, $\lVert \zeta \rVert \le 1$, and $\Re((1 + q) t) \ge 0$. -/
theorem hasSum_twistedEulerianGenFun {d : ℕ} (hd : _root_.Odd d) (χ : DirichletCharacter ℂ d)
    {q ζ t : ℂ} (hq : 1 < ‖q‖) (hζ : ‖ζ‖ ≤ 1) (ht : 0 ≤ ((1 + q) * t).re) :
    HasSum
      (fun m : ℕ ↦ QAnalogue.qInt q 2 *
        ((-1 : ℂ) ^ m * ζ ^ m * χ m * Complex.exp (-(m : ℂ) * (1 + q) * t) /
          q ^ ((m : ℤ) - 1)))
      (twistedEulerianGenFun q ζ χ t) := by
  have hd_pos : 0 < d := hd.pos
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  let r : ℂ := -(ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t)) / q ^ d
  have hgeom : HasSum (fun k : ℕ ↦ r ^ k) (1 - r)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (norm_ratio_lt_one hd hq hζ ht)
  have hden_eq : ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d = q ^ d * (1 - r) := by
    have hqd0 : q ^ d ≠ 0 := pow_ne_zero d hq0
    simp only [r]; field_simp; ring
  have hinv_geom : HasSum (fun k : ℕ ↦ (q ^ d)⁻¹ * r ^ k)
      (ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d)⁻¹ := by
    rw [hden_eq, mul_inv]
    exact hgeom.mul_left (q ^ d)⁻¹
  let g : ℕ × Fin d → ℂ := fun ⟨k, l⟩ ↦ QAnalogue.qInt q 2 *
    ((-1 : ℂ) ^ (l : ℕ) * q ^ (d - (l : ℕ) + 1) * ζ ^ (l : ℕ) * χ (l : ℕ) *
      Complex.exp (-((l : ℕ) : ℂ) * (1 + q) * t) * ((q ^ d)⁻¹ * r ^ k))
  have hterm : ∀ k : ℕ, ∀ l : Fin d, g (k, l) = QAnalogue.qInt q 2 *
      ((-1 : ℂ) ^ ((l : ℕ) + k * d) * ζ ^ ((l : ℕ) + k * d) * χ ((l : ℕ) + k * d : ℕ) *
        Complex.exp (-(((l : ℕ) + k * d : ℕ) : ℂ) * (1 + q) * t) /
        q ^ ((((l : ℕ) + k * d : ℕ) : ℤ) - 1)) := fun k l ↦ by
    have hpow_l : (l : ℕ) ≤ d := l.isLt.le
    have hrk : r ^ k = (-1 : ℂ) ^ k * ζ ^ (k * d) *
        Complex.exp (-((k * d : ℕ) : ℂ) * (1 + q) * t) * (q ^ d)⁻¹ ^ k := by
      simp only [r, div_eq_mul_inv, mul_pow, neg_eq_neg_one_mul (ζ ^ d * _),
        ← Complex.exp_nat_mul]
      rw [← pow_mul ζ d k, mul_comm d k, Nat.cast_mul]
      congr 1; ring_nf
    have hq_exp : q ^ (d - (l : ℕ) + 1) * ((q ^ d)⁻¹ * (q ^ d)⁻¹ ^ k) =
        (q ^ ((((l : ℕ) + k * d : ℕ) : ℤ) - 1))⁻¹ := by
      have h1 : (q ^ d)⁻¹ = q ^ (-(d : ℤ)) := by rw [← zpow_natCast q d, zpow_neg]
      have h2 : (q ^ d)⁻¹ ^ k = q ^ (-((d : ℤ) * (k : ℤ))) := by
        rw [inv_pow, ← pow_mul, ← zpow_natCast q (d * k), ← zpow_neg, Nat.cast_mul]
      have hexp1 : ((d - (l : ℕ) + 1 : ℕ) : ℤ) + (-(d : ℤ) + -((d : ℤ) * (k : ℤ))) =
          -((((l : ℕ) + k * d : ℕ) : ℤ) - 1) := by
        rw [mul_comm (d : ℤ) (k : ℤ)]; omega
      rw [h2, h1, ← zpow_natCast q (d - (l : ℕ) + 1), ← zpow_add₀ hq0, ← zpow_add₀ hq0,
        hexp1, zpow_neg]
    have hexp_sum : Complex.exp (-((l : ℕ) : ℂ) * (1 + q) * t) *
        Complex.exp (-((k * d : ℕ) : ℂ) * (1 + q) * t) =
        Complex.exp (-(((l : ℕ) + k * d : ℕ) : ℂ) * (1 + q) * t) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hchi : χ (l : ℕ) = χ ((l : ℕ) + k * d : ℕ) :=
      congrArg χ (by simp [Nat.cast_add, Nat.cast_mul])
    dsimp only [g]
    rw [hrk, odd_neg_one_pow_add_mul hd (l : ℕ) k, pow_add ζ (l : ℕ) (k * d), ← hchi,
      div_eq_mul_inv, ← hq_exp]
    calc QAnalogue.qInt q 2 *
          ((-1 : ℂ) ^ (l : ℕ) * q ^ (d - (l : ℕ) + 1) * ζ ^ (l : ℕ) * χ (l : ℕ) *
            Complex.exp (-((l : ℕ) : ℂ) * (1 + q) * t) *
            ((q ^ d)⁻¹ * ((-1 : ℂ) ^ k * ζ ^ (k * d) *
              Complex.exp (-((k * d : ℕ) : ℂ) * (1 + q) * t) * (q ^ d)⁻¹ ^ k)))
        = QAnalogue.qInt q 2 *
            ((-1 : ℂ) ^ (l : ℕ) * (-1 : ℂ) ^ k * (ζ ^ (l : ℕ) * ζ ^ (k * d)) * χ (l : ℕ) *
              (Complex.exp (-((l : ℕ) : ℂ) * (1 + q) * t) *
                Complex.exp (-((k * d : ℕ) : ℂ) * (1 + q) * t)) *
              (q ^ (d - (l : ℕ) + 1) * ((q ^ d)⁻¹ * (q ^ d)⁻¹ ^ k))) := by ring
      _ = _ := by rw [hexp_sum]
  let f : ℕ → ℂ := fun m ↦ QAnalogue.qInt q 2 *
    ((-1 : ℂ) ^ m * ζ ^ m * χ m * Complex.exp (-(m : ℂ) * (1 + q) * t) / q ^ ((m : ℤ) - 1))
  have hf_norm : Summable (fun m : ℕ ↦ ‖f m‖) := by
    have hqinv : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg _) hqinv).mul_left
        (‖QAnalogue.qInt q 2‖ * ‖q‖))
    have hexp_le : ‖Complex.exp (-(m : ℂ) * (1 + q) * t)‖ ≤ 1 := by
      rw [show -(m : ℂ) * (1 + q) * t = -((m : ℂ) * ((1 + q) * t)) by ring]
      exact norm_exp_neg_of_re_nonneg
        (by simpa [Complex.mul_re] using mul_nonneg (Nat.cast_nonneg m) ht)
    have hpow_z : ‖q ^ ((m : ℤ) - 1)‖⁻¹ = ‖q‖ * ‖q⁻¹‖ ^ m := by
      have hz : q ^ ((m : ℤ) - 1) = q ^ m * q⁻¹ := by
        rw [zpow_sub₀ hq0, zpow_one, zpow_natCast, div_eq_mul_inv]
      rw [hz, norm_mul, norm_pow, norm_inv, mul_inv, inv_inv, mul_comm, inv_pow]
    dsimp only [f]
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_pow, div_eq_mul_inv, hpow_z]
    calc ‖QAnalogue.qInt q 2‖ * (‖ζ‖ ^ m * ‖χ m‖ * ‖Complex.exp (-(m : ℂ) * (1 + q) * t)‖ *
          (‖q‖ * ‖q⁻¹‖ ^ m))
      _ ≤ ‖QAnalogue.qInt q 2‖ * (1 * 1 * 1 * (‖q‖ * ‖q⁻¹‖ ^ m)) := by
          gcongr
          · exact pow_le_one₀ (norm_nonneg _) hζ
          · exact norm_dirichletChar_le_one χ m
      _ = ‖QAnalogue.qInt q 2‖ * ‖q‖ * ‖q⁻¹‖ ^ m := by ring
  let e : ℕ × Fin d ≃ ℕ :=
    { toFun := fun ⟨k, l⟩ ↦ (l : ℕ) + k * d
      invFun := fun m ↦ ⟨m / d, ⟨m % d, Nat.mod_lt m hd_pos⟩⟩
      left_inv := fun ⟨k, l⟩ ↦ by
        ext
        · simp [Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt l.isLt]
        · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.isLt]
      right_inv := fun m ↦ by dsimp; rw [add_comm, mul_comm, Nat.div_add_mod] }
  have hrow : ∀ l : Fin d, HasSum (fun k : ℕ ↦ g (k, l))
      (QAnalogue.qInt q 2 * ((-1 : ℂ) ^ (l : ℕ) * q ^ (d - (l : ℕ) + 1) * ζ ^ (l : ℕ) *
        χ (l : ℕ) * (Complex.exp (-((l : ℕ) : ℂ) * (1 + q) * t) /
          (ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d)))) := fun l ↦ by
    have hmul := (hinv_geom.mul_left
      ((-1 : ℂ) ^ (l : ℕ) * q ^ (d - (l : ℕ) + 1) * ζ ^ (l : ℕ) * χ (l : ℕ) *
        Complex.exp (-((l : ℕ) : ℂ) * (1 + q) * t))).mul_left (QAnalogue.qInt q 2)
    have hsum_eq : QAnalogue.qInt q 2 *
        ((-1 : ℂ) ^ (l : ℕ) * q ^ (d - (l : ℕ) + 1) * ζ ^ (l : ℕ) * χ (l : ℕ) *
          Complex.exp (-((l : ℕ) : ℂ) * (1 + q) * t) *
          (ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d)⁻¹) =
        QAnalogue.qInt q 2 * ((-1 : ℂ) ^ (l : ℕ) * q ^ (d - (l : ℕ) + 1) * ζ ^ (l : ℕ) *
          χ (l : ℕ) * (Complex.exp (-((l : ℕ) : ℂ) * (1 + q) * t) /
            (ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d))) := by ring
    rw [← hsum_eq]
    exact hmul.congr_fun fun k ↦ by dsimp only [g]
  have hsum_l : HasSum (fun l : Fin d ↦ ∑' k : ℕ, g (k, l)) (twistedEulerianGenFun q ζ χ t) := by
    have hfin : HasSum (fun l : Fin d ↦ QAnalogue.qInt q 2 *
          ((-1 : ℂ) ^ (l : ℕ) * q ^ (d - (l : ℕ) + 1) * ζ ^ (l : ℕ) * χ (l : ℕ) *
            (Complex.exp (-((l : ℕ) : ℂ) * (1 + q) * t) /
              (ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d))))
        (twistedEulerianGenFun q ζ χ t) := by
      convert hasSum_fintype _
      rw [twistedEulerianGenFun_def, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    exact hfin.congr_fun fun l ↦ (hrow l).tsum_eq
  have hsum_g : Summable g :=
    (e.summable_iff.mpr hf_norm.of_norm).congr fun ⟨k, l⟩ ↦ (hterm k l).symm
  have hsum_swap : HasSum (fun p : Fin d × ℕ ↦ g (p.2, p.1)) (twistedEulerianGenFun q ζ χ t) := by
    have hsumm_swap : Summable (fun p : Fin d × ℕ ↦ g (p.2, p.1)) := hsum_g.prod_symm
    have htsum_eq : ∑' p : Fin d × ℕ, g (p.2, p.1) = twistedEulerianGenFun q ζ χ t := by
      rw [hsumm_swap.tsum_prod' (fun l ↦ (hrow l).summable)]
      exact hsum_l.tsum_eq
    exact htsum_eq ▸ hsumm_swap.hasSum
  exact (e.hasSum_iff).mp <| ((Equiv.prodComm ℕ (Fin d)).hasSum_iff.mpr hsum_swap).congr_fun
    fun p ↦ (hterm p.1 p.2).symm

/-- `tsum` form of `hasSum_twistedEulerianGenFun`. -/
theorem twistedEulerianGenFun_eq_tsum {d : ℕ} (hd : _root_.Odd d) (χ : DirichletCharacter ℂ d)
    {q ζ t : ℂ} (hq : 1 < ‖q‖) (hζ : ‖ζ‖ ≤ 1) (ht : 0 ≤ ((1 + q) * t).re) :
    twistedEulerianGenFun q ζ χ t =
      ∑' m : ℕ, QAnalogue.qInt q 2 *
        ((-1 : ℂ) ^ m * ζ ^ m * χ m * Complex.exp (-(m : ℂ) * (1 + q) * t) /
          q ^ ((m : ℤ) - 1)) :=
  (hasSum_twistedEulerianGenFun hd χ hq hζ ht).tsum_eq.symm

/-- Exponential-series expansion of `twistedEulerianGenFun q ζ χ t` for
$\zeta \in \mathcal{T}_p$. -/
theorem hasSum_twistedEulerianGenFun_of_mem_primePowRoots {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : _root_.Odd d) (χ : DirichletCharacter ℂ d) {q ζ t : ℂ} (hq : 1 < ‖q‖)
    (hζ : ζ ∈ PadicInt.primePowRoots p ℂ) (ht : 0 ≤ ((1 + q) * t).re) :
    HasSum
      (fun m : ℕ ↦ QAnalogue.qInt q 2 *
        ((-1 : ℂ) ^ m * ζ ^ m * χ m * Complex.exp (-(m : ℂ) * (1 + q) * t) /
          q ^ ((m : ℤ) - 1)))
      (twistedEulerianGenFun q ζ χ t) :=
  hasSum_twistedEulerianGenFun hd χ hq
    (PadicInt.norm_eq_one_of_mem_primePowRoots_complex hζ).le ht

/-- `tsum` form of `hasSum_twistedEulerianGenFun_of_mem_primePowRoots`. -/
theorem twistedEulerianGenFun_eq_tsum_of_mem_primePowRoots {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : _root_.Odd d) (χ : DirichletCharacter ℂ d) {q ζ t : ℂ} (hq : 1 < ‖q‖)
    (hζ : ζ ∈ PadicInt.primePowRoots p ℂ) (ht : 0 ≤ ((1 + q) * t).re) :
    twistedEulerianGenFun q ζ χ t =
      ∑' m : ℕ, QAnalogue.qInt q 2 *
        ((-1 : ℂ) ^ m * ζ ^ m * χ m * Complex.exp (-(m : ℂ) * (1 + q) * t) /
          q ^ ((m : ℤ) - 1)) :=
  (hasSum_twistedEulerianGenFun_of_mem_primePowRoots hd χ hq hζ ht).tsum_eq.symm

/-- Positive-index exponential-series expansion of `twistedEulerianGenFun q ζ χ t` when
$d \ne 1$. -/
theorem hasSum_twistedEulerianGenFun_succ {d : ℕ} (hd : _root_.Odd d) (hd1 : d ≠ 1)
    (χ : DirichletCharacter ℂ d) {q ζ t : ℂ} (hq : 1 < ‖q‖) (hζ : ‖ζ‖ ≤ 1)
    (ht : 0 ≤ ((1 + q) * t).re) :
    HasSum
      (fun m : ℕ ↦ QAnalogue.qInt q 2 *
        ((-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
          Complex.exp (-((m + 1 : ℕ) : ℂ) * (1 + q) * t) / q ^ m))
      (twistedEulerianGenFun q ζ χ t) := by
  have hsum := hasSum_twistedEulerianGenFun hd χ hq hζ ht
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hsum
  have h0 : QAnalogue.qInt q 2 *
      ((-1 : ℂ) ^ 0 * ζ ^ 0 * χ (0 : ℕ) * Complex.exp (-((0 : ℕ) : ℂ) * (1 + q) * t) /
        q ^ (((0 : ℕ) : ℤ) - 1)) = 0 := by simp [χ.map_zero' hd1]
  rw [h0, sub_zero] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast]

end TheoremTwoThree

/-! ### 2. Coefficient series identity for $\mathcal{A}_{n,\chi,\zeta}(-q)$ (Theorem 2.4) -/

section TheoremTwoFour

private lemma summable_twistedEulerian_coeff_term {K : Type*} [NormedField K] [CompleteSpace K]
    {d : ℕ} (χ : DirichletCharacter K d) {q ζ : K} (hq : 1 < ‖q‖) (hζ : ‖ζ‖ ≤ 1) (n : ℕ) :
    Summable (fun m : ℕ ↦ (-1 : K) ^ m * ζ ^ m * χ m * (m : K) ^ n / q ^ m) := by
  have hinv_le : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  refine Summable.of_norm_bounded (g := fun m : ℕ ↦ ‖(m : K) ^ n * q⁻¹ ^ m‖)
    (summable_norm_pow_mul_geometric_of_norm_lt_one n hinv_le) fun m ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, div_eq_mul_inv, norm_pow, norm_mul, norm_pow]
  calc ‖ζ‖ ^ m * ‖χ m‖ * ‖(m : K)‖ ^ n * (‖q‖ ^ m)⁻¹
    _ ≤ 1 * 1 * ‖(m : K)‖ ^ n * (‖q‖ ^ m)⁻¹ := by
        gcongr
        · exact pow_le_one₀ (norm_nonneg _) hζ
        · exact norm_dirichletChar_le_one χ m
    _ = ‖(m : K)‖ ^ n * (‖q‖⁻¹) ^ m := by rw [inv_pow]; ring
    _ = ‖(m : K) ^ n‖ * ‖q⁻¹ ^ m‖ := by rw [norm_pow, norm_pow, norm_inv]

private lemma summable_twistedEulerian_coeff_mul {d : ℕ} (χ : DirichletCharacter ℂ d)
    {q ζ : ℂ} (hq : 1 < ‖q‖) (hζ : ‖ζ‖ ≤ 1) (k : ℕ) :
    Summable (fun m : ℕ ↦
      (-1 : ℂ) ^ m * ζ ^ m * χ m * (-(m : ℂ) * (1 + q)) ^ k / q ^ m) := by
  have hrew : (fun m : ℕ ↦ (-1 : ℂ) ^ m * ζ ^ m * χ m * (-(m : ℂ) * (1 + q)) ^ k / q ^ m) =
      fun m : ℕ ↦ (-(1 + q)) ^ k * ((-1 : ℂ) ^ m * ζ ^ m * χ m * (m : ℂ) ^ k / q ^ m) := by
    ext m; rw [show -(m : ℂ) * (1 + q) = (m : ℂ) * (-(1 + q)) by ring, mul_pow]; ring
  rw [hrew]
  exact (summable_twistedEulerian_coeff_term χ hq hζ k).mul_left _

private lemma hasSum_twistedEulerianGenFun_taylor_double {d : ℕ} (hd : _root_.Odd d)
    (χ : DirichletCharacter ℂ d) {q ζ t : ℂ} (hq : 1 < ‖q‖) (hζ : ‖ζ‖ ≤ 1)
    (ht0 : 0 ≤ ((1 + q) * t).re) (ht_small : Real.exp (‖1 + q‖ * ‖t‖) < ‖q‖) :
    HasSum
      (fun n : ℕ ↦ QAnalogue.qInt q 2 * q *
        (∑' m : ℕ, (-1 : ℂ) ^ m * ζ ^ m * χ m * (-(m : ℂ) * (1 + q)) ^ n / q ^ m) *
          (t ^ n / (n.factorial : ℂ)))
      (twistedEulerianGenFun q ζ χ t) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  let c : ℕ × ℕ → ℂ := fun ⟨m, n⟩ ↦ QAnalogue.qInt q 2 *
    ((-1 : ℂ) ^ m * ζ ^ m * χ m / q ^ ((m : ℤ) - 1)) *
      ((-(m : ℂ) * (1 + q) * t) ^ n / (n.factorial : ℂ))
  have hc_bound : ∀ m n : ℕ, ‖c ⟨m, n⟩‖ ≤ ‖QAnalogue.qInt q 2‖ * ‖q‖ *
      (‖q‖⁻¹ ^ m * ((m * ‖1 + q‖ * ‖t‖) ^ n / (n.factorial : ℝ))) := fun m n ↦ by
    have hq_norm : ‖q ^ ((m : ℤ) - 1)‖⁻¹ = ‖q‖ * ‖q‖⁻¹ ^ m := by
      have hz : q ^ ((m : ℤ) - 1) = q ^ m * q⁻¹ := by
        rw [zpow_sub₀ hq0, zpow_one, zpow_natCast, div_eq_mul_inv]
      rw [hz, norm_mul, norm_pow, norm_inv, mul_inv, inv_inv, mul_comm, inv_pow]
    dsimp only [c]
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_pow, div_eq_mul_inv, hq_norm, norm_div, norm_pow, norm_mul, norm_mul, norm_neg,
      Complex.norm_natCast, Complex.norm_natCast]
    calc ‖QAnalogue.qInt q 2‖ * (‖ζ‖ ^ m * ‖χ m‖ * (‖q‖ * ‖q‖⁻¹ ^ m)) *
          ((m * ‖1 + q‖ * ‖t‖) ^ n / (n.factorial : ℝ))
      _ ≤ ‖QAnalogue.qInt q 2‖ * (1 * 1 * (‖q‖ * ‖q‖⁻¹ ^ m)) *
          ((m * ‖1 + q‖ * ‖t‖) ^ n / (n.factorial : ℝ)) := by
          gcongr
          · exact pow_le_one₀ (norm_nonneg _) hζ
          · exact norm_dirichletChar_le_one χ m
      _ = _ := by ring
  have hc_summ : Summable c := by
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ ↦ ‖QAnalogue.qInt q 2‖ * ‖q‖ *
        (‖q‖⁻¹ ^ p.1 * ((p.1 * ‖1 + q‖ * ‖t‖) ^ p.2 / (p.2.factorial : ℝ)))) ?_ fun p ↦
      hc_bound p.1 p.2
    refine ((summable_prod_of_nonneg (fun p ↦ by positivity)).2 ⟨fun m ↦ ?_, ?_⟩).mul_left _
    · have hs := (Real.summable_pow_div_factorial (m * ‖1 + q‖ * ‖t‖)).mul_left (‖q‖⁻¹ ^ m)
      exact hs
    · have hrow : ∀ m : ℕ, ∑' n : ℕ, ‖q‖⁻¹ ^ m *
          ((m * ‖1 + q‖ * ‖t‖) ^ n / (n.factorial : ℝ)) =
          (Real.exp (‖1 + q‖ * ‖t‖) / ‖q‖) ^ m := fun m ↦ by
        have hsum_e : ∑' n : ℕ, (m * ‖1 + q‖ * ‖t‖) ^ n / (n.factorial : ℝ) =
            Real.exp (m * ‖1 + q‖ * ‖t‖) := by
          have hexp := (NormedSpace.expSeries_div_hasSum_exp (m * ‖1 + q‖ * ‖t‖)).tsum_eq
          rwa [← Real.exp_eq_exp_ℝ] at hexp
        rw [tsum_mul_left, hsum_e, show (m : ℝ) * ‖1 + q‖ * ‖t‖ = (m : ℝ) * (‖1 + q‖ * ‖t‖) by
          ring, Real.exp_nat_mul, div_pow, inv_pow, mul_comm, div_eq_mul_inv]
      simp_rw [hrow]
      exact summable_geometric_of_lt_one (by positivity)
        ((div_lt_one (zero_lt_one.trans hq)).mpr ht_small)
  have hrow_c : ∀ m : ℕ, HasSum (fun n : ℕ ↦ c (m, n))
      (QAnalogue.qInt q 2 * ((-1 : ℂ) ^ m * ζ ^ m * χ m *
        Complex.exp (-(m : ℂ) * (1 + q) * t) / q ^ ((m : ℤ) - 1))) := fun m ↦ by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (-(m : ℂ) * (1 + q) * t)
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    have hmul := hexp.mul_left
      (QAnalogue.qInt q 2 * ((-1 : ℂ) ^ m * ζ ^ m * χ m / q ^ ((m : ℤ) - 1)))
    have hsum_eq :
        QAnalogue.qInt q 2 * ((-1 : ℂ) ^ m * ζ ^ m * χ m / q ^ ((m : ℤ) - 1)) *
          Complex.exp (-(m : ℂ) * (1 + q) * t) =
        QAnalogue.qInt q 2 * ((-1 : ℂ) ^ m * ζ ^ m * χ m *
          Complex.exp (-(m : ℂ) * (1 + q) * t) / q ^ ((m : ℤ) - 1)) := by ring
    rw [← hsum_eq]
    exact hmul.congr_fun fun n ↦ by dsimp only [c]
  have hcol_c : ∀ n : ℕ, HasSum (fun m : ℕ ↦ c (m, n))
      (QAnalogue.qInt q 2 * q *
        (∑' m : ℕ, (-1 : ℂ) ^ m * ζ ^ m * χ m * (-(m : ℂ) * (1 + q)) ^ n / q ^ m) *
          (t ^ n / (n.factorial : ℂ))) := fun n ↦ by
    have hrewrite : ∀ m : ℕ, c (m, n) =
        (QAnalogue.qInt q 2 * q * (t ^ n / (n.factorial : ℂ))) *
          ((-1 : ℂ) ^ m * ζ ^ m * χ m * (-(m : ℂ) * (1 + q)) ^ n / q ^ m) := fun m ↦ by
      have hqm : q ^ ((m : ℤ) - 1) = q ^ m * q⁻¹ := by
        rw [zpow_sub₀ hq0, zpow_one, zpow_natCast, div_eq_mul_inv]
      dsimp only [c]; rw [hqm, mul_pow]
      field_simp [hq0, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    simp_rw [hrewrite]
    have hmul := (summable_twistedEulerian_coeff_mul χ hq hζ n).hasSum.mul_left
      (QAnalogue.qInt q 2 * q * (t ^ n / (n.factorial : ℂ)))
    convert hmul using 1; ring
  have htot : HasSum c (twistedEulerianGenFun q ζ χ t) := by
    have hsum_m : HasSum (fun m : ℕ ↦ ∑' n : ℕ, c (m, n)) (twistedEulerianGenFun q ζ χ t) :=
      (hasSum_twistedEulerianGenFun hd χ hq hζ ht0).congr_fun fun m ↦ (hrow_c m).tsum_eq
    have htsum_tot : ∑' p : ℕ × ℕ, c p = twistedEulerianGenFun q ζ χ t := by
      rw [hc_summ.tsum_prod' (fun m ↦ (hrow_c m).summable)]
      exact hsum_m.tsum_eq
    exact htsum_tot ▸ hc_summ.hasSum
  have he_swap : HasSum (fun p : ℕ × ℕ ↦ c p.swap) (twistedEulerianGenFun q ζ χ t) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr htot
  exact he_swap.prod_fiberwise hcol_c

/-- All-$m \ge 0$ series identity for $\mathcal{A}_{n,\chi,\zeta}(-q)$ valid for all odd $d$ and all
$n \in \mathbb{N}$ when $\lVert q \rVert > 1$ and $\lVert \zeta \rVert \le 1$. -/
theorem hasSum_twistedEulerian_series_nat {d : ℕ} (hd : _root_.Odd d)
    (χ : DirichletCharacter ℂ d) {q ζ : ℂ} (hq : 1 < ‖q‖) (hζ : ‖ζ‖ ≤ 1) (n : ℕ) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℂ) ^ m * ζ ^ m * χ m * (m : ℂ) ^ n / q ^ m)
      ((-1 : ℂ) ^ n / (q * (1 + q) ^ (n + 1)) * twistedEulerian χ n ζ (-q)) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hq1 : 1 + q ≠ 0 := PadicInt.one_add_ne_zero_of_one_lt_norm hq
  have h1q_pos : 0 < ‖1 + q‖ := norm_pos_iff.mpr hq1
  have hden : ζ ^ d + q ^ d ≠ 0 := fun h ↦ by
    have hqd : q ^ d = -(ζ ^ d) := eq_neg_of_add_eq_zero_right h
    have h1 : 1 < ‖q ^ d‖ := by rw [norm_pow]; exact one_lt_pow₀ hq hd.pos.ne'
    have h2 : ‖-(ζ ^ d)‖ ≤ 1 := by rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ
    linarith [hqd ▸ h1]
  let a : ℕ → ℂ := fun k ↦
    QAnalogue.qInt q 2 * q *
      (∑' m : ℕ, (-1 : ℂ) ^ m * ζ ^ m * χ m * (-(m : ℂ) * (1 + q)) ^ k / q ^ m) /
      (k.factorial : ℂ)
  let b : ℕ → ℂ := fun k ↦ twistedEulerian χ k ζ (-q) / (k.factorial : ℂ)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := exists_pos_hasSum_twistedEulerianGenFun χ hden
  have hlog : 0 < Real.log ‖q‖ := Real.log_pos hq
  let r₂ : ℝ := min (r₁ * ‖1 + q‖) (Real.log ‖q‖)
  have hr₂_pos : 0 < r₂ := lt_min (mul_pos hr₁_pos h1q_pos) hlog
  have hfps_a : HasFPowerSeriesAt
      (fun t : ℂ ↦ (FormalMultilinearSeries.ofScalars ℂ a).sum t)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    let r₂nn : ℝ≥0 := ⟨r₂ / (2 * ‖1 + q‖), div_nonneg hr₂_pos.le (by positivity)⟩
    have hrad : (r₂nn : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
      refine (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_tendsto (l := 0) ?_
      have hs_pos : 0 ≤ r₂ / 2 := (half_pos hr₂_pos).le
      have hs_lt : r₂ / 2 < r₂ := half_lt_self hr₂_pos
      have ht_small : Real.exp (‖1 + q‖ * ‖((r₂ / 2 : ℝ) : ℂ) / (1 + q)‖) < ‖q‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs_pos,
          mul_div_cancel₀ _ h1q_pos.ne']
        exact (Real.exp_lt_exp.mpr (hs_lt.trans_le (min_le_right _ _))).trans_eq
          (Real.exp_log (zero_lt_one.trans hq))
      have ht0 : 0 ≤ ((1 + q) * (((r₂ / 2 : ℝ) : ℂ) / (1 + q))).re := by
        rw [mul_div_cancel₀ _ hq1, Complex.ofReal_re]; exact hs_pos
      have hsumm := (hasSum_twistedEulerianGenFun_taylor_double hd χ hq hζ ht0 ht_small).summable
      have hlim := hsumm.tendsto_atTop_zero.norm
      rw [norm_zero] at hlim
      refine hlim.congr fun k ↦ ?_
      have hnorm_t : ‖((r₂ / 2 : ℝ) : ℂ) / (1 + q)‖ = r₂ / (2 * ‖1 + q‖) := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs_pos]
        ring
      rw [FormalMultilinearSeries.ofScalars_norm, show (r₂nn : ℝ) = r₂ / (2 * ‖1 + q‖) from rfl,
        ← hnorm_t, ← norm_pow, ← norm_mul]
      congr 1; dsimp only [a]; ring
    have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius :=
      (ENNReal.coe_pos.mpr (Subtype.mk_lt_mk.mpr (div_pos hr₂_pos (by positivity)))).trans_le hrad
    exact ⟨_, (FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall hpos⟩
  have hfps_b : HasFPowerSeriesAt (twistedEulerianGenFun q ζ χ)
      (FormalMultilinearSeries.ofScalars ℂ b) 0 := by
    refine ⟨ENNReal.ofReal r₁, ?_, ENNReal.ofReal_pos.mpr hr₁_pos, fun {y} hy ↦ ?_⟩
    · refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
      have hr'_lt : (r' : ℝ) < r₁ := by
        rw [← ENNReal.ofReal_lt_ofReal_iff hr₁_pos, ENNReal.ofReal_coe_nnreal]; exact hr'
      refine (FormalMultilinearSeries.ofScalars ℂ b).le_radius_of_tendsto (l := 0) ?_
      have hsumm := (hr₁ (r' : ℂ) (by
        simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r'.coe_nonneg] using hr'_lt)
        ).summable
      have hlim := hsumm.tendsto_atTop_zero.norm
      rw [norm_zero] at hlim
      refine hlim.congr fun k ↦ ?_
      have hnorm_r : ‖(r' : ℂ)‖ = (r' : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r'.coe_nonneg]
      rw [FormalMultilinearSeries.ofScalars_norm, ← hnorm_r, ← norm_pow, ← norm_mul]
      congr 1; dsimp only [b]; rw [hnorm_r]; ring
    · rw [zero_add]
      have hy_lt : ‖y‖ < r₁ := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy
        exact (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mp hy
      exact (hr₁ y hy_lt).congr_fun fun k ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; dsimp only [b]; ring
  have hseq : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (FormalMultilinearSeries.ofScalars ℂ a).sum ((s : ℂ) / (1 + q)) =
        twistedEulerianGenFun q ζ χ ((s : ℂ) / (1 + q)) := by
    have hmem1 : Set.Ioo (0 : ℝ) r₂ ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT hr₂_pos
    obtain ⟨r₃, hr₃_pos, hr₃_le⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hfps_a.radius_pos
    have hmem2 : Set.Ioo (0 : ℝ) ((r₃ : ℝ) * ‖1 + q‖) ∈ 𝓝[>] 0 :=
      Ioo_mem_nhdsGT (mul_pos (by exact_mod_cast hr₃_pos) h1q_pos)
    filter_upwards [hmem1, hmem2] with s hs2 hs3
    have hs0 : 0 ≤ s := hs2.1.le
    have hball_a : ((s : ℂ) / (1 + q)) ∈
        Metric.eball (0 : ℂ) (FormalMultilinearSeries.ofScalars ℂ a).radius := by
      rw [Metric.mem_eball, edist_zero_right]
      have hlt : ‖(s : ℂ) / (1 + q)‖ < (r₃ : ℝ) := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0, div_lt_iff₀ h1q_pos]
        exact hs3.2
      exact (eNorm_lt_coe.mpr hlt).trans hr₃_le
    have ht0 : 0 ≤ ((1 + q) * ((s : ℂ) / (1 + q))).re := by
      rw [mul_div_cancel₀ _ hq1, Complex.ofReal_re]; exact hs0
    have ht_small : Real.exp (‖1 + q‖ * ‖(s : ℂ) / (1 + q)‖) < ‖q‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0,
        mul_div_cancel₀ _ h1q_pos.ne']
      exact (Real.exp_lt_exp.mpr (hs2.2.trans_le (min_le_right _ _))).trans_eq
        (Real.exp_log (zero_lt_one.trans hq))
    have hsum_a := (FormalMultilinearSeries.ofScalars ℂ a).hasSum hball_a
    have hsum_d := hasSum_twistedEulerianGenFun_taylor_double hd χ hq hζ ht0 ht_small
    refine hsum_a.unique (hsum_d.congr_fun fun k ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    dsimp only [a]; ring
  have hfreq : ∃ᶠ t : ℂ in 𝓝[≠] 0,
      (FormalMultilinearSeries.ofScalars ℂ a).sum t = twistedEulerianGenFun q ζ χ t := by
    have htend : Tendsto (fun s : ℝ ↦ (s : ℂ) / (1 + q)) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun s : ℝ ↦ (s : ℂ) / (1 + q)) :=
          Complex.continuous_ofReal.div_const _
        have hc0 : Tendsto (fun s : ℝ ↦ (s : ℂ) / (1 + q)) (𝓝[>] 0) (𝓝 ((0 : ℂ) / (1 + q))) :=
          hc.continuousWithinAt.tendsto
        simpa only [Complex.ofReal_zero, zero_div] using hc0
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact div_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') hq1
    exact htend.frequently (hseq.frequently)
  have hev : (fun t : ℂ ↦ (FormalMultilinearSeries.ofScalars ℂ a).sum t) =ᶠ[𝓝 0]
      twistedEulerianGenFun q ζ χ :=
    (hfps_a.analyticAt.frequently_eq_iff_eventually_eq hfps_b.analyticAt).mp hfreq
  have huniq := (hfps_a.congr hev).eq_formalMultilinearSeries hfps_b
  have ha_eq_b : a n = b n := by
    have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ (1 : ℂ))) huniq
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] using hc
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have htsum_eq : QAnalogue.qInt q 2 * q *
      (∑' m : ℕ, (-1 : ℂ) ^ m * ζ ^ m * χ m * (-(m : ℂ) * (1 + q)) ^ n / q ^ m) =
      twistedEulerian χ n ζ (-q) := by
    dsimp only [a, b] at ha_eq_b; exact (div_left_inj₀ hfac).mp ha_eq_b
  have htsum_pull :
      QAnalogue.qInt q 2 * q * (-(1 + q)) ^ n *
        (∑' m : ℕ, (-1 : ℂ) ^ m * ζ ^ m * χ m * (m : ℂ) ^ n / q ^ m) =
      twistedEulerian χ n ζ (-q) := by
    rw [← htsum_eq, mul_assoc (QAnalogue.qInt q 2 * q),
      ← (summable_twistedEulerian_coeff_term χ hq hζ n).tsum_mul_left]
    congr 1; refine tsum_congr fun m ↦ ?_
    rw [show -(m : ℂ) * (1 + q) = (m : ℂ) * (-(1 + q)) by ring, mul_pow]; ring
  have hqInt2 : QAnalogue.qInt q 2 = 1 + q := by
    rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one]
  rw [hqInt2] at htsum_pull
  have hsum_val :
      (∑' m : ℕ, (-1 : ℂ) ^ m * ζ ^ m * χ m * (m : ℂ) ^ n / q ^ m) =
      (-1 : ℂ) ^ n / (q * (1 + q) ^ (n + 1)) * twistedEulerian χ n ζ (-q) := by
    have hcoeff0 : (1 + q) * q * (-(1 + q)) ^ n ≠ 0 :=
      mul_ne_zero (mul_ne_zero hq1 hq0) (pow_ne_zero n (neg_ne_zero.mpr hq1))
    apply mul_left_cancel₀ hcoeff0
    rw [htsum_pull, show (-(1 + q)) ^ n = (-1 : ℂ) ^ n * (1 + q) ^ n by
      rw [neg_eq_neg_one_mul, mul_pow], pow_succ]
    have hneg1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hcancel : (1 + q) * q * ((-1 : ℂ) ^ n * (1 + q) ^ n) *
          ((-1 : ℂ) ^ n / (q * ((1 + q) ^ n * (1 + q))) * twistedEulerian χ n ζ (-q)) =
        ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * twistedEulerian χ n ζ (-q) := by
      field_simp [hq0, hq1]
    rw [hcancel, hneg1, one_mul]
  rw [← hsum_val]
  exact (summable_twistedEulerian_coeff_term χ hq hζ n).hasSum

/-- Exact positive-index series identity for $\mathcal{A}_{n,\chi,\zeta}(-q)$ whenever
$d \ne 1 \lor 1 \le n$, $\lVert q \rVert > 1$, and $\lVert \zeta \rVert \le 1$. -/
theorem hasSum_twistedEulerian_series {d n : ℕ} (hd : _root_.Odd d) (hdn : d ≠ 1 ∨ 1 ≤ n)
    (χ : DirichletCharacter ℂ d) {q ζ : ℂ} (hq : 1 < ‖q‖) (hζ : ‖ζ‖ ≤ 1) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
        ((m + 1 : ℕ) : ℂ) ^ n / q ^ (m + 1))
      ((-1 : ℂ) ^ n / (q * (1 + q) ^ (n + 1)) * twistedEulerian χ n ζ (-q)) := by
  have hsum := hasSum_twistedEulerian_series_nat hd χ hq hζ n
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hsum
  have h0 : (-1 : ℂ) ^ 0 * ζ ^ 0 * χ (0 : ℕ) * ((0 : ℕ) : ℂ) ^ n / q ^ 0 = 0 := by
    rcases hdn with hd1 | hn1
    · simp [χ.map_zero' hd1]
    · simp [zero_pow (by omega : n ≠ 0)]
  simpa only [h0, sub_zero] using hsum

/-- `tsum` form of `hasSum_twistedEulerian_series`. -/
theorem twistedEulerian_div_eq_tsum {d n : ℕ} (hd : _root_.Odd d) (hdn : d ≠ 1 ∨ 1 ≤ n)
    (χ : DirichletCharacter ℂ d) {q ζ : ℂ} (hq : 1 < ‖q‖) (hζ : ‖ζ‖ ≤ 1) :
    (-1 : ℂ) ^ n / (q * (1 + q) ^ (n + 1)) * twistedEulerian χ n ζ (-q) =
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
        ((m + 1 : ℕ) : ℂ) ^ n / q ^ (m + 1) :=
  (hasSum_twistedEulerian_series hd hdn χ hq hζ).tsum_eq.symm

/-- Exact positive-index series identity for $\zeta \in \mathcal{T}_p$ and
$d \ne 1 \lor 1 \le n$. -/
theorem hasSum_twistedEulerian_series_of_mem_primePowRoots {p : ℕ} [Fact p.Prime] {d n : ℕ}
    (hd : _root_.Odd d) (hdn : d ≠ 1 ∨ 1 ≤ n) (χ : DirichletCharacter ℂ d) {q ζ : ℂ} (hq : 1 < ‖q‖)
    (hζ : ζ ∈ PadicInt.primePowRoots p ℂ) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
        ((m + 1 : ℕ) : ℂ) ^ n / q ^ (m + 1))
      ((-1 : ℂ) ^ n / (q * (1 + q) ^ (n + 1)) * twistedEulerian χ n ζ (-q)) :=
  hasSum_twistedEulerian_series hd hdn χ hq
    (PadicInt.norm_eq_one_of_mem_primePowRoots_complex hζ).le

/-- `tsum` form of `hasSum_twistedEulerian_series_of_mem_primePowRoots`. -/
theorem twistedEulerian_div_eq_tsum_of_mem_primePowRoots {p : ℕ} [Fact p.Prime] {d n : ℕ}
    (hd : _root_.Odd d) (hdn : d ≠ 1 ∨ 1 ≤ n) (χ : DirichletCharacter ℂ d) {q ζ : ℂ} (hq : 1 < ‖q‖)
    (hζ : ζ ∈ PadicInt.primePowRoots p ℂ) :
    (-1 : ℂ) ^ n / (q * (1 + q) ^ (n + 1)) * twistedEulerian χ n ζ (-q) =
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
        ((m + 1 : ℕ) : ℂ) ^ n / q ^ (m + 1) :=
  (hasSum_twistedEulerian_series_of_mem_primePowRoots hd hdn χ hq hζ).tsum_eq.symm

/-- Positive-index series identity under $1 \le n$ alone (allowing $d = 1$). -/
theorem hasSum_twistedEulerian_series_of_one_le {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : _root_.Odd d) {n : ℕ} (hn : 1 ≤ n) (χ : DirichletCharacter ℂ d) {q ζ : ℂ} (hq : 1 < ‖q‖)
    (hζ : ζ ∈ PadicInt.primePowRoots p ℂ) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
        ((m + 1 : ℕ) : ℂ) ^ n / q ^ (m + 1))
      ((-1 : ℂ) ^ n / (q * (1 + q) ^ (n + 1)) * twistedEulerian χ n ζ (-q)) :=
  hasSum_twistedEulerian_series_of_mem_primePowRoots hd (Or.inr hn) χ hq hζ

/-- Positive-index series identity under $1 < d$ alone (allowing $n = 0$). -/
theorem hasSum_twistedEulerian_series_of_one_lt {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : _root_.Odd d) (hd1 : 1 < d) (n : ℕ) (χ : DirichletCharacter ℂ d) {q ζ : ℂ} (hq : 1 < ‖q‖)
    (hζ : ζ ∈ PadicInt.primePowRoots p ℂ) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
        ((m + 1 : ℕ) : ℂ) ^ n / q ^ (m + 1))
      ((-1 : ℂ) ^ n / (q * (1 + q) ^ (n + 1)) * twistedEulerian χ n ζ (-q)) :=
  hasSum_twistedEulerian_series_of_mem_primePowRoots hd (Or.inl hd1.ne') χ hq hζ

end TheoremTwoFour

/-! ### 3. Repaired prime-power limit identity and counterexamples (Corollary 2.5) -/

section CorollaryTwoFive

/-- Archimedean prime-power truncation limit (with coefficient $1$) for $\lVert q \rVert > 1$,
$\zeta \in \mathcal{T}_p$, and $n \ge 1$. -/
theorem tendsto_sum_pow_prime_twistedEulerian_series {p : ℕ} [hp : Fact p.Prime] {d : ℕ}
    (χ : DirichletCharacter ℂ d) {ζ q : ℂ} (hζ : ζ ∈ PadicInt.primePowRoots p ℂ)
    (hq : 1 < ‖q‖) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun k : ℕ ↦ ∑ x ∈ Finset.range (p ^ k),
        (-1 : ℂ) ^ x * ζ ^ x * χ x * (x : ℂ) ^ n / q ^ x)
      atTop
      (𝓝 (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
        ((m + 1 : ℕ) : ℂ) ^ n / q ^ (m + 1))) := by
  let f : ℕ → ℂ := fun x ↦ (-1 : ℂ) ^ x * ζ ^ x * χ x * (x : ℂ) ^ n / q ^ x
  have hζ_le : ‖ζ‖ ≤ 1 := (PadicInt.norm_eq_one_of_mem_primePowRoots_complex hζ).le
  have hsumm : Summable f := summable_twistedEulerian_coeff_term χ hq hζ_le n
  have hp_tend : Tendsto (fun k : ℕ ↦ p ^ k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦
      le_trans hk (Nat.le_of_lt (Nat.lt_pow_self hp.out.one_lt))⟩
  have hlim : Tendsto (fun k : ℕ ↦ ∑ x ∈ Finset.range (p ^ k), f x) atTop (𝓝 (∑' x : ℕ, f x)) :=
    hsumm.hasSum.tendsto_sum_nat.comp hp_tend
  have htsum : ∑' x : ℕ, f x = ∑' m : ℕ, f (m + 1) := by
    rw [hsumm.tsum_eq_zero_add]
    have h0 : f 0 = 0 := by simp [f, zero_pow (by omega : n ≠ 0)]
    rw [h0, zero_add]
  simpa only [f, htsum] using hlim

/-- Over $\mathbb{C}$ at $p = 5$, $d = 3$, $\chi = \chi_3$, $\zeta = e^{2\pi i / 5}$, $q = 4$,
$n = 1$, the prime-power partial sums do not converge to $2 q^2$ times the infinite series. -/
theorem not_tendsto_sum_pow_five_two_mul_sq_tsum :
    let p : ℕ := 5
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
    let q : ℂ := 4
    let χ := quadraticCharModThree ℂ
    _root_.Odd 3 ∧ Nat.Coprime 3 p ∧ χ.IsPrimitive ∧ ζ ∈ PadicInt.primePowRoots p ℂ ∧ ζ ≠ 1 ∧
      1 < ‖q‖ ∧
      ¬ Tendsto (fun k : ℕ ↦ ∑ x ∈ Finset.range (p ^ k),
          (-1 : ℂ) ^ x * ζ ^ x * χ x * (x : ℂ) ^ 1 / q ^ x)
        atTop
        (𝓝 (2 * q ^ 2 * ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
          ((m + 1 : ℕ) : ℂ) ^ 1 / q ^ (m + 1))) := by
  intro p ζ q χ
  have hp5 : Fact p.Prime := ⟨by decide⟩
  refine ⟨by decide, by decide, isPrimitive_quadraticCharModThree ℂ two_ne_zero,
    by simpa using PadicInt.exp_two_pi_I_div_pow_mem_primePowRoots 5 1,
    PadicInt.exp_two_pi_I_div_prime_ne_one 5, by simp [q], fun hbad ↦ ?_⟩
  have hζ : ζ ∈ PadicInt.primePowRoots p ℂ := by
    simpa using PadicInt.exp_two_pi_I_div_pow_mem_primePowRoots 5 1
  have hgood := tendsto_sum_pow_prime_twistedEulerian_series χ hζ (q := q) (by simp [q])
    (n := 1) (le_refl 1)
  have heq : (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
      ((m + 1 : ℕ) : ℂ) ^ 1 / q ^ (m + 1)) =
      2 * q ^ 2 * ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
        ((m + 1 : ℕ) : ℂ) ^ 1 / q ^ (m + 1) := tendsto_nhds_unique hgood hbad
  let g : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
    ((m + 1 : ℕ) : ℂ) ^ 1 / q ^ (m + 1)
  have hS_eq : ∑' m : ℕ, g m = 2 * q ^ 2 * ∑' m : ℕ, g m := by
    simpa only [g, mul_div_assoc] using heq
  have hS_zero : ∑' m : ℕ, g m = 0 := by
    have h31 : (1 - 2 * q ^ 2 : ℂ) ≠ 0 := by norm_num [q]
    exact mul_left_cancel₀ h31 (by rw [mul_zero]; linear_combination hS_eq)
  have hζ_norm : ‖ζ‖ = 1 := PadicInt.norm_eq_one_of_mem_primePowRoots_complex hζ
  have hg_summ : Summable g := by
    have hsumm0 : Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m * ζ ^ m * χ m * (m : ℂ) ^ 1 / q ^ m) :=
      summable_twistedEulerian_coeff_term χ (by simp [q]) hζ_norm.le 1
    simpa only [g] using (summable_nat_add_iff 1).mpr hsumm0
  have htail_norm : ‖∑' m : ℕ, g (m + 1)‖ < 1 / 4 := by
    have hnorm_le : ∀ m : ℕ, ‖g (m + 1)‖ ≤ ((m + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (m + 2) := fun m ↦ by
      dsimp only [g]
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, hζ_norm, one_pow, one_mul, pow_one, Complex.norm_natCast, norm_pow]
      have hq4 : ‖q‖ = 4 := by norm_num [q]
      rw [hq4, div_eq_mul_inv, show (4 : ℝ) ^ (m + 1 + 1) = (4 : ℝ) ^ (m + 2) from rfl,
        ← inv_pow, ← one_div]
      calc ‖χ ((m + 1 + 1 : ℕ) : ZMod 3)‖ * ((m + 1 + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (m + 2)
        _ ≤ 1 * ((m + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (m + 2) := by
            gcongr; exact norm_dirichletChar_le_one χ (m + 1 + 1)
        _ = _ := by ring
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
    have hle : ‖∑' m : ℕ, g (m + 1)‖ ≤ 7 / 36 :=
      (norm_tsum_le_tsum_norm hsumm_norm).trans <|
        (hsumm_norm.tsum_le_tsum hnorm_le hmaj_sum.summable).trans_eq hmaj_sum.tsum_eq
    linarith
  have hg0 : g 0 = -ζ / 4 := by
    have hχ1 : χ (1 : ZMod 3) = 1 := by
      simp [χ, quadraticCharModThree_apply, show (1 : ZMod 3) ≠ 0 by decide]
    dsimp only [g]; simp [hχ1, q]
  rw [hg_summ.tsum_eq_zero_add, hg0] at hS_zero
  have hnorm0 : ‖-ζ / 4‖ = 1 / 4 := by rw [norm_div, norm_neg, hζ_norm]; norm_num
  have hneg : ∑' m : ℕ, g (m + 1) = -(-ζ / 4) := eq_neg_of_add_eq_zero_right hS_zero
  rw [hneg, norm_neg, hnorm0] at htail_norm
  linarith

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over $\mathbb{C}_5$ at $p = 5$, $d = 3$, $\chi = \chi_3$, $q = 6$ ($\lVert q - 1 \rVert_5 < 1$),
and $n = 1$, the series $\sum_{m=1}^\infty (-1)^m \zeta^m \chi_3(m) m / q^m$ diverges for every
$\zeta \in \mathcal{T}_5(\mathbb{C}_5)$. -/
theorem not_summable_twistedEulerian_series_padicComplex :
    let p : ℕ := 5
    let q : ℂ_[5] := 6
    let χ := quadraticCharModThree ℂ_[5]
    _root_.Odd 3 ∧ Nat.Coprime 3 p ∧ χ.IsPrimitive ∧ ‖q - 1‖ < 1 ∧
      ∀ ζ ∈ PadicInt.primePowRoots p ℂ_[5],
        ¬ Summable (fun m : ℕ ↦ (-1 : ℂ_[5]) ^ (m + 1) * ζ ^ (m + 1) * χ (m + 1 : ℕ) *
          ((m + 1 : ℕ) : ℂ_[5]) ^ 1 / q ^ (m + 1)) := by
  let q : ℂ_[5] := 6
  let χ := quadraticCharModThree ℂ_[5]
  have hq5 : ‖q - 1‖ < 1 := by
    rw [show q - 1 = ((5 : ℕ) : ℂ_[5]) by norm_num [q],
      TauCeti.norm_natCast_eq_norm_padic (p := 5), Padic.norm_p]
    norm_num
  refine ⟨by decide, by decide, isPrimitive_quadraticCharModThree ℂ_[5] two_ne_zero, hq5,
    fun ζ hζ hsumm ↦ ?_⟩
  have hζ_norm : ‖ζ‖ = 1 := PadicInt.norm_eq_one_of_mem_primePowRoots hζ
  have hq_norm : ‖q‖ = 1 := PadicInt.norm_eq_one_of_norm_sub_one_lt_one hq5
  have htend := hsumm.tendsto_atTop_zero.norm
  rw [norm_zero] at htend
  have hsub : Tendsto (fun k : ℕ ↦ ‖(-1 : ℂ_[5]) ^ (30 * k + 1) * ζ ^ (30 * k + 1) *
      χ ((30 * k + 1 : ℕ)) * ((30 * k + 1 : ℕ) : ℂ_[5]) ^ 1 / q ^ (30 * k + 1)‖)
      atTop (𝓝 0) :=
    htend.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩ :
      Tendsto (fun k : ℕ ↦ 30 * k) atTop atTop)
  have hconst : ∀ k : ℕ, ‖(-1 : ℂ_[5]) ^ (30 * k + 1) * ζ ^ (30 * k + 1) *
      χ ((30 * k + 1 : ℕ)) * ((30 * k + 1 : ℕ) : ℂ_[5]) ^ 1 / q ^ (30 * k + 1)‖ = 1 := by
    intro k
    have hχ1 : χ ((30 * k + 1 : ℕ)) = 1 := by
      have hm3 : ((30 * k + 1 : ℕ) : ZMod 3) = 1 := by
        rw [Nat.cast_add, Nat.cast_mul, show ((30 : ℕ) : ZMod 3) = 0 by decide, zero_mul,
          zero_add, Nat.cast_one]
      rw [hm3, quadraticCharModThree_apply]
      simp [show (1 : ZMod 3) ≠ 0 by decide]
    have hm5_norm : ‖((30 * k + 1 : ℕ) : ℂ_[5])‖ = 1 := by
      rw [TauCeti.norm_natCast_eq_norm_padic (p := 5), Padic.norm_natCast_eq_one_iff]
      exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, hζ_norm, one_pow, one_mul, hχ1, norm_one, one_mul, pow_one, hm5_norm, norm_pow,
      hq_norm, one_pow, div_one]
  simp_rw [hconst] at hsub
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsub)

/-- Over $\mathbb{C}_5$ at $p = 5$, $d = 3$, $\chi = \chi_3$, $\zeta = 1$, $q = 1$, and $n = 1$,
the partial sums up to $5^k - 1$ converge to $-1$ along even $k$ and equal $1$ for every odd $k$,
and hence do not converge. -/
theorem not_exists_tendsto_sum_pow_five_quadraticCharModThree :
    ¬ ∃ L : ℂ_[5], Tendsto (fun k : ℕ ↦ ∑ x ∈ Finset.range (5 ^ k),
        (-1 : ℂ_[5]) ^ x * quadraticCharModThree ℂ_[5] x * (x : ℂ_[5]) ^ 1)
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let term : ℕ → ℂ_[5] := fun x ↦
    (-1 : ℂ_[5]) ^ x * quadraticCharModThree ℂ_[5] x * (x : ℂ_[5]) ^ 1
  have hterm : ∀ m : ℕ,
      term (6 * m + 0) = 0 ∧
      term (6 * m + 1) = -((6 * m + 1 : ℕ) : ℂ_[5]) ∧
      term (6 * m + 2) = -((6 * m + 2 : ℕ) : ℂ_[5]) ∧
      term (6 * m + 3) = 0 ∧
      term (6 * m + 4) = ((6 * m + 4 : ℕ) : ℂ_[5]) ∧
      term (6 * m + 5) = ((6 * m + 5 : ℕ) : ℂ_[5]) := fun m ↦ by
    have hm_even : _root_.Even (6 * m) := ⟨3 * m, by ring⟩
    have hm3 : ((6 * m : ℕ) : ZMod 3) = 0 := by
      rw [Nat.cast_mul, show ((6 : ℕ) : ZMod 3) = 0 by decide, zero_mul]
    have h0 : term (6 * m + 0) = 0 := by simp [term, hm3]
    have h1 : term (6 * m + 1) = -((6 * m + 1 : ℕ) : ℂ_[5]) := by
      dsimp only [term]
      rw [pow_add, hm_even.neg_one_pow, one_mul, pow_one, pow_one,
        show ((6 * m + 1 : ℕ) : ZMod 3) = 1 by rw [Nat.cast_add, hm3, zero_add, Nat.cast_one]]
      simp [show (1 : ZMod 3) ≠ 0 by decide]
    have h2 : term (6 * m + 2) = -((6 * m + 2 : ℕ) : ℂ_[5]) := by
      dsimp only [term]
      rw [pow_add, hm_even.neg_one_pow, one_mul, neg_one_sq, one_mul, pow_one,
        show ((6 * m + 2 : ℕ) : ZMod 3) = 2 by rw [Nat.cast_add, hm3, zero_add]; decide]
      simp [show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
    have h3 : term (6 * m + 3) = 0 := by
      have h30 : ((6 * m + 3 : ℕ) : ZMod 3) = 0 := by rw [Nat.cast_add, hm3, zero_add]; decide
      simp [term, h30]
    have h4 : term (6 * m + 4) = ((6 * m + 4 : ℕ) : ℂ_[5]) := by
      dsimp only [term]
      rw [pow_add, hm_even.neg_one_pow, one_mul, show (-1 : ℂ_[5]) ^ 4 = 1 by norm_num, one_mul,
        pow_one, show ((6 * m + 4 : ℕ) : ZMod 3) = 1 by rw [Nat.cast_add, hm3, zero_add]; decide]
      simp [show (1 : ZMod 3) ≠ 0 by decide]
    have h5 : term (6 * m + 5) = ((6 * m + 5 : ℕ) : ℂ_[5]) := by
      dsimp only [term]
      rw [pow_add, hm_even.neg_one_pow, one_mul, show (-1 : ℂ_[5]) ^ 5 = -1 by norm_num, pow_one,
        show ((6 * m + 5 : ℕ) : ZMod 3) = 2 by rw [Nat.cast_add, hm3, zero_add]; decide]
      simp [show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  have hmod6 : ∀ m : ℕ, (∑ x ∈ Finset.range (6 * m), term x) = ((6 * m : ℕ) : ℂ_[5]) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hterm m
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5]
      push_cast; ring
  have heven : ∀ j : ℕ, (∑ x ∈ Finset.range (5 ^ (2 * j)), term x) =
      (5 : ℂ_[5]) ^ (2 * j) - 1 := fun j ↦ by
    have hdvd : 6 ∣ 5 ^ (2 * j) - 1 := by
      have hmod : 5 ^ (2 * j) % 6 = 1 := by
        rw [pow_mul, show (5 ^ 2 : ℕ) = 25 by norm_num, Nat.pow_mod]; norm_num
      omega
    obtain ⟨m, hm⟩ := hdvd
    have hpos : 1 ≤ 5 ^ (2 * j) := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 5 ^ (2 * j) = 6 * m + 1 := by omega
    rw [hpow, Finset.sum_range_succ, hmod6, show 6 * m = 6 * m + 0 from rfl, (hterm m).1, add_zero]
    have hcast : ((5 ^ (2 * j) : ℕ) : ℂ_[5]) = ((6 * m : ℕ) : ℂ_[5]) + 1 := by
      exact_mod_cast hpow
    rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
    linear_combination -hcast
  have hodd : ∀ j : ℕ, (∑ x ∈ Finset.range (5 ^ (2 * j + 1)), term x) = 1 := fun j ↦ by
    have hdvd : 6 ∣ 5 ^ (2 * j + 1) - 5 := by
      have hmod : 5 ^ (2 * j + 1) % 6 = 5 := by
        rw [pow_succ, pow_mul, show (5 ^ 2 : ℕ) = 25 by norm_num, Nat.mul_mod, Nat.pow_mod]
        norm_num
      omega
    obtain ⟨m, hm⟩ := hdvd
    have h5 : 5 ≤ 5 ^ (2 * j + 1) := by
      calc 5 = 5 ^ 1 := (pow_one 5).symm
        _ ≤ 5 ^ (2 * j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨h0, h1, h2, h3, h4, _⟩ := hterm m
    rw [show 5 ^ (2 * j + 1) = 6 * m + 5 by omega, Finset.sum_range_add, hmod6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4]
    push_cast; ring
  have hLeven : L = -1 := by
    have hev_inj : Tendsto (fun j : ℕ ↦ 2 * j) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun j hj ↦ by omega⟩
    have hsub : Tendsto (fun j : ℕ ↦ ∑ x ∈ Finset.range (5 ^ (2 * j)), term x)
        atTop (𝓝 L) := hL.comp hev_inj
    simp_rw [heven] at hsub
    have h5_lt : ‖(5 : ℂ_[5])‖ < 1 := by
      rw [show (5 : ℂ_[5]) = ((5 : ℕ) : ℂ_[5]) by norm_num,
        TauCeti.norm_natCast_eq_norm_padic (p := 5), Padic.norm_p]
      norm_num
    have hpow0 : Tendsto (fun j : ℕ ↦ (5 : ℂ_[5]) ^ (2 * j)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h5_lt).comp hev_inj
    have htend : Tendsto (fun j : ℕ ↦ (5 : ℂ_[5]) ^ (2 * j) - 1) atTop (𝓝 (-1)) := by
      simpa using hpow0.sub tendsto_const_nhds
    exact tendsto_nhds_unique hsub htend
  have hLodd : L = 1 := by
    have hodd_inj : Tendsto (fun j : ℕ ↦ 2 * j + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun j hj ↦ by omega⟩
    have hsub : Tendsto (fun j : ℕ ↦ ∑ x ∈ Finset.range (5 ^ (2 * j + 1)), term x)
        atTop (𝓝 L) := hL.comp hodd_inj
    simp_rw [hodd] at hsub
    exact tendsto_nhds_unique hsub tendsto_const_nhds
  have h2 : (2 : ℂ_[5]) = 0 := by linear_combination -hLodd + hLeven
  exact (two_ne_zero : (2 : ℂ_[5]) ≠ 0) h2

end CorollaryTwoFive

end DirichletCharacter

/-! ### 4. Analytic generating series of $E_{n,\zeta}$ and disk sharpness (Eq. (18)) -/

namespace Polynomial

open _root_.Polynomial

section TwistedEulerAnalytic

private lemma iteratedDeriv_twistedEulerKernel_zero {ζ : ℂ} (hζ : ζ + 1 ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ 2 / (ζ * Complex.exp z + 1)) 0 = twistedEulerNumber ζ n := by
  let f : ℂ → ℂ := fun z ↦ 2 / (ζ * Complex.exp z + 1)
  let D : ℂ → ℂ := fun z ↦ ζ * Complex.exp z + 1
  have hD0 : D 0 ≠ 0 := by simpa [D] using hζ
  have hU : {z : ℂ | D z ≠ 0} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hD0
  have hev : (fun z ↦ f z * D z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 2 :=
    Filter.eventually_of_mem hU fun z hz ↦ div_mul_cancel₀ 2 hz
  have hf_an : AnalyticAt ℂ f 0 := by
    have hU_open : IsOpen {z : ℂ | D z ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    have hd_on : DifferentiableOn ℂ f {z : ℂ | D z ≠ 0} := fun z hz ↦
      (DifferentiableAt.div (differentiableAt_const _)
        ((differentiableAt_id.cexp.const_mul ζ).add_const 1) hz).differentiableWithinAt
    exact hd_on.analyticOnNhd hU_open 0 hD0
  have hD_der : ∀ k : ℕ, iteratedDeriv k D 0 = (k.factorial : ℂ) *
      PowerSeries.coeff k (PowerSeries.C ζ * PowerSeries.exp ℂ + 1) := fun k ↦ by
    let f1 : ℂ → ℂ := fun z ↦ ζ * Complex.exp z
    let f2 : ℂ → ℂ := fun _ ↦ 1
    have hd1 : ContDiff ℂ (k : WithTop ℕ∞) f1 := by dsimp [f1]; fun_prop
    change iteratedDeriv k (f1 + f2) 0 = _
    rw [iteratedDeriv_add hd1.contDiffAt contDiff_const.contDiffAt]
    dsimp only [f1, f2]
    have hcexp : iteratedDeriv k (fun z : ℂ ↦ Complex.exp z) 0 = 1 := by
      rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero]
    rw [iteratedDeriv_const_mul_field, hcexp, mul_one, iteratedDeriv_const, map_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_exp, PowerSeries.coeff_one,
      Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, mul_add]
    have hfac : (k.factorial : ℂ) * (ζ * (1 / (k.factorial : ℂ))) = ζ := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    rw [hfac]
    cases k <;> simp
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcd1 : ContDiffAt ℂ (n : WithTop ℕ∞) f 0 := hf_an.contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ (n : WithTop ℕ∞) D 0 := by dsimp [D]; fun_prop
    have hleib := hev.iteratedDeriv_eq n
    rw [← Pi.mul_def, iteratedDeriv_mul hcd1 hcd2, iteratedDeriv_const] at hleib
    have hser := congrArg (fun g ↦ (n.factorial : ℂ) * PowerSeries.coeff n g)
      (twistedEulerNumberSeries_mul_denom hζ)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.mul_sum, PowerSeries.coeff_C] at hser
    have hser' : ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * twistedEulerNumber ζ i * iteratedDeriv (n - i) D 0 =
        if n = 0 then 2 else 0 := by
      have hsplit : ∑ i ∈ Finset.range (n + 1),
          (n.factorial : ℂ) * (PowerSeries.coeff i (twistedEulerNumberSeries ζ) *
            PowerSeries.coeff (n - i) (PowerSeries.C ζ * PowerSeries.exp ℂ + 1)) =
          ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℂ) * twistedEulerNumber ζ i * iteratedDeriv (n - i) D 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hfac : (n.factorial : ℂ) =
            (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) := by
          exact_mod_cast (Nat.choose_mul_factorial_mul_factorial
            (Finset.mem_range_succ_iff.mp hi)).symm
        rw [hD_der (n - i), coeff_twistedEulerNumberSeries, hfac]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))]
      rw [← hsplit, hser]
      cases n <;> simp
    have heq := hleib.trans hser'.symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at heq
    have hprefix : (∑ i ∈ Finset.range n,
          (n.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (n - i) D 0) =
        ∑ i ∈ Finset.range n,
          (n.choose i : ℂ) * twistedEulerNumber ζ i * iteratedDeriv (n - i) D 0 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
    rw [hprefix] at heq
    have htop := add_left_cancel heq
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero] at htop
    have hD_val : D 0 = ζ + 1 := by simp [D]
    rw [hD_val] at htop
    exact mul_right_cancel₀ hζ htop

/-- Convergent Taylor expansion of $\frac{2}{\zeta e^t + 1}$ on every open disk
$\lVert t \rVert < r$ on which $\zeta e^z + 1$ has no zeros. -/
theorem hasSum_twistedEulerNumber_div_factorial {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hnonvan : ∀ z ∈ Metric.ball (0 : ℂ) r, ζ * Complex.exp z + 1 ≠ 0) {t : ℂ} (ht : ‖t‖ < r) :
    HasSum (fun n : ℕ ↦ twistedEulerNumber ζ n * (t ^ n / (n.factorial : ℂ)))
      (2 / (ζ * Complex.exp t + 1)) := by
  have hζ : ζ + 1 ≠ 0 := by simpa using hnonvan 0 (Metric.mem_ball_self hr)
  let f : ℂ → ℂ := fun z ↦ 2 / (ζ * Complex.exp z + 1)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r) := fun z hz ↦
    (DifferentiableAt.div (differentiableAt_const _)
      ((differentiableAt_id.cexp.const_mul ζ).add_const 1) (hnonvan z hz)).differentiableWithinAt
  have hf_an_nhd : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) r) :=
    hf_diff.analyticOnNhd Metric.isOpen_ball
  have hf_an : AnalyticOn ℂ f (Metric.eball (0 : ℂ) (ENNReal.ofReal r)) := by
    rw [show Metric.eball (0 : ℂ) (ENNReal.ofReal r) = Metric.ball (0 : ℂ) r by
      ext z
      rw [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr]]
    exact hf_an_nhd.analyticOn
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)
  have hrad : ENNReal.ofReal r ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
    have hr'_lt : (r' : ℝ) < r := by
      rw [← ENNReal.ofReal_lt_ofReal_iff hr, ENNReal.ofReal_coe_nnreal]; exact hr'
    rcases eq_or_lt_of_le r'.coe_nonneg with h0 | hr'pos
    · have hr'0 : r' = 0 := by exact_mod_cast h0.symm
      subst hr'0; simp
    · have hcb : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r') :=
        hf_diff.mono fun z hz ↦ (Metric.mem_closedBall.mp hz).trans_lt hr'_lt
      have hfps := hcb.hasFPowerSeriesOnBall hr'pos
      have hfps0 : HasFPowerSeriesAt f p 0 :=
        (hf_an_nhd 0 (Metric.mem_ball_self hr)).hasFPowerSeriesAt
      have huniq : cauchyPowerSeries f 0 r' = p :=
        hfps.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps0
      rw [← huniq]; exact hfps.r_le
  have hball_fps := hf_an.hasFPowerSeriesOnSubball (ENNReal.ofReal_pos.mpr hr) hrad
  have ht_mem : t ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr ht
  have hsum := hball_fps.hasSum ht_mem
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    iteratedDeriv_twistedEulerKernel_zero hζ n]
  ring

/-- Odd-$d$ rational-exponential form of `hasSum_twistedEulerNumber_div_factorial`. -/
theorem hasSum_twistedEulerNumber_eq_odd_sum {ζ : ℂ} {d : ℕ} (hd : _root_.Odd d) {r : ℝ}
    (hr : 0 < r) (hnonvan : ∀ z ∈ Metric.ball (0 : ℂ) r, ζ * Complex.exp z + 1 ≠ 0) {t : ℂ}
    (ht : ‖t‖ < r) (htd : ζ ^ d * Complex.exp ((d : ℂ) * t) + 1 ≠ 0) :
    HasSum (fun n : ℕ ↦ twistedEulerNumber ζ n * (t ^ n / (n.factorial : ℂ)))
      (2 * (∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * ζ ^ l * Complex.exp ((l : ℂ) * t)) /
        (ζ ^ d * Complex.exp ((d : ℂ) * t) + 1)) := by
  have hsum := hasSum_twistedEulerNumber_div_factorial hr hnonvan ht
  have ht1 : ζ * Complex.exp t + 1 ≠ 0 :=
    hnonvan t (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  let u : ℂ := ζ * Complex.exp t
  have hu_pow : ∀ l : ℕ, u ^ l = ζ ^ l * Complex.exp ((l : ℂ) * t) := fun l ↦ by
    rw [mul_pow, ← Complex.exp_nat_mul]
  have hgeom : (u + 1) * (∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * u ^ l) = u ^ d + 1 := by
    have htel : ∑ l ∈ Finset.range d, ((-u) ^ l - (-u) ^ (l + 1)) = 1 + u ^ d := by
      rw [Finset.sum_range_sub' (fun l ↦ (-u) ^ l) d, pow_zero, hd.neg_pow, sub_neg_eq_add]
    rw [add_comm u 1, add_comm (u ^ d) 1, ← htel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [neg_eq_neg_one_mul u, mul_pow, pow_succ']; ring
  have hval : 2 / (ζ * Complex.exp t + 1) =
      2 * (∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * ζ ^ l * Complex.exp ((l : ℂ) * t)) /
        (ζ ^ d * Complex.exp ((d : ℂ) * t) + 1) := by
    have hsum_eq : ∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * ζ ^ l * Complex.exp ((l : ℂ) * t) =
        ∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * u ^ l :=
      Finset.sum_congr rfl fun l _ ↦ by rw [hu_pow l]; ring
    have hden_eq : ζ ^ d * Complex.exp ((d : ℂ) * t) + 1 = u ^ d + 1 := by
      rw [hu_pow d]
    have htd' : u ^ d + 1 ≠ 0 := hden_eq ▸ htd
    rw [hsum_eq, hden_eq, div_eq_div_iff ht1 htd']
    dsimp only [u] at hgeom
    calc 2 * (u ^ d + 1) = 2 * ((u + 1) * ∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * u ^ l) := by
          rw [hgeom]
      _ = 2 * (∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * u ^ l) * (ζ * Complex.exp t + 1) := by
          dsimp only [u]; ring
  rwa [← hval]

/-- At $\zeta = 1$, the generating series of `twistedEulerNumber` converges on the disk
$\lVert t \rVert < \pi / d$ for every odd $d \ge 1$. -/
theorem hasSum_twistedEulerNumber_one_of_norm_lt_pi_div {d : ℕ} (hd : _root_.Odd d) {t : ℂ}
    (ht : ‖t‖ < Real.pi / d) :
    HasSum (fun n : ℕ ↦ twistedEulerNumber (1 : ℂ) n * (t ^ n / (n.factorial : ℂ)))
      (2 * (∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * Complex.exp ((l : ℂ) * t)) /
        (Complex.exp ((d : ℂ) * t) + 1)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
  have hr : 0 < Real.pi / d := div_pos Real.pi_pos hd_pos
  have hnonvan : ∀ z ∈ Metric.ball (0 : ℂ) (Real.pi / d), (1 : ℂ) * Complex.exp z + 1 ≠ 0 := by
    intro z hz
    rw [one_mul]
    have hz_lt : ‖z‖ < Real.pi := by
      have hz' : ‖z‖ < Real.pi / d := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.pos
      exact hz'.trans_le (div_le_self Real.pi_pos.le hd1)
    exact Complex.exp_add_one_ne_zero_of_norm_lt_pi hz_lt
  have htd : (1 : ℂ) ^ d * Complex.exp ((d : ℂ) * t) + 1 ≠ 0 := by
    rw [one_pow, one_mul]
    have hdt_lt : ‖(d : ℂ) * t‖ < Real.pi := by
      rw [norm_mul, Complex.norm_natCast]
      exact (mul_lt_mul_of_pos_left ht hd_pos).trans_eq (mul_div_cancel₀ _ hd_pos.ne')
    exact Complex.exp_add_one_ne_zero_of_norm_lt_pi hdt_lt
  simpa only [one_pow, mul_one, one_mul] using
    hasSum_twistedEulerNumber_eq_odd_sum hd hr hnonvan ht htd

/-- Sharpness counterexample for the odd-$d$ twisted Euler Taylor convergence disk: at $p = 5$,
$d = 3$, and $\zeta = \exp(4\pi i / 5) \in \mathcal{T}_5(\mathbb{C})$, the denominator
$\zeta^3 e^{3t} + 1$ vanishes at $t_0 = \pi i / 5$ ($\lVert t_0 \rVert < \pi / 3$) while the
numerator equals $6 \ne 0$, and the series $\sum_{n=0}^\infty E_{n,\zeta} t_1^n / n!$ diverges at
$t_1 = \pi / 4$ ($\lVert t_1 \rVert < \pi / 3$). -/
theorem not_summable_twistedEulerNumber_five_three_lt_pi_div :
    let p : ℕ := 5
    let d : ℕ := 3
    let ζ : ℂ := Complex.exp (4 * Real.pi * Complex.I / 5)
    let t₀ : ℂ := Real.pi * Complex.I / 5
    let t₁ : ℂ := Real.pi / 4
    _root_.Odd d ∧ Nat.Coprime d p ∧ ζ ∈ PadicInt.primePowRoots p ℂ ∧ ζ ≠ 1 ∧
      ‖t₀‖ < Real.pi / d ∧
      ζ ^ d * Complex.exp ((d : ℂ) * t₀) + 1 = 0 ∧
      2 * (∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * ζ ^ l * Complex.exp ((l : ℂ) * t₀)) = 6 ∧
      ‖t₁‖ < Real.pi / d ∧
      ¬ Summable (fun n : ℕ ↦ twistedEulerNumber ζ n * (t₁ ^ n / (n.factorial : ℂ))) := by
  intro p d ζ t₀ t₁
  have : Fact p.Prime := ⟨by decide⟩
  have hζ_mem : ζ ∈ PadicInt.primePowRoots p ℂ := by
    refine PadicInt.mem_primePowRoots_iff.mpr ⟨1, ?_⟩
    rw [pow_one, show ζ = (Complex.exp (2 * Real.pi * Complex.I / 5)) ^ 2 by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring]
    rw [← pow_mul, mul_comm 2 5, pow_mul]
    have hroot : (Complex.exp (2 * Real.pi * Complex.I / 5)) ^ 5 = 1 := by
      rw [← Complex.exp_nat_mul, show ((5 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) =
        2 * Real.pi * Complex.I by ring, Complex.exp_two_pi_mul_I]
    rw [hroot, one_pow]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    have hmul : (2 : ℂ) * Real.pi * Complex.I * 2 =
        (2 : ℂ) * Real.pi * Complex.I * ((n : ℂ) * 5) := by
      linear_combination (div_eq_iff (by norm_num : (5 : ℂ) ≠ 0)).mp hn
    have hcast : ((2 : ℤ) : ℂ) = ((n * 5 : ℤ) : ℂ) := by
      push_cast; exact mul_left_cancel₀ h2pi hmul
    have hdvd : (5 : ℤ) ∣ 2 := ⟨n, by linarith [Int.cast_injective hcast]⟩
    have hle := Int.le_of_dvd (by norm_num) hdvd
    omega
  have ht₀_norm : ‖t₀‖ = Real.pi / 5 := by
    dsimp only [t₀]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_I, mul_one, Complex.norm_ofNat]
  have ht₀_lt : ‖t₀‖ < Real.pi / d := by
    rw [ht₀_norm]; change Real.pi / 5 < Real.pi / 3; linarith [Real.pi_pos]
  have ht₁_norm : ‖t₁‖ = Real.pi / 4 := by
    dsimp only [t₁]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  have ht₁_lt : ‖t₁‖ < Real.pi / d := by
    rw [ht₁_norm]; change Real.pi / 4 < Real.pi / 3; linarith [Real.pi_pos]
  have hprod_t₀ : ζ * Complex.exp t₀ = -1 := by
    dsimp only [ζ, t₀]
    rw [← Complex.exp_add, show 4 * (Real.pi : ℂ) * Complex.I / 5 + Real.pi * Complex.I / 5 =
      Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  have hden_t₀ : ζ ^ d * Complex.exp ((d : ℂ) * t₀) + 1 = 0 := by
    have hexp_d : ζ ^ d * Complex.exp ((d : ℂ) * t₀) = (ζ * Complex.exp t₀) ^ d := by
      rw [mul_pow, Complex.exp_nat_mul t₀ d]
    rw [hexp_d, hprod_t₀]; norm_num [d]
  have hnum_t₀ : 2 * (∑ l ∈ Finset.range d,
      (-1 : ℂ) ^ l * ζ ^ l * Complex.exp ((l : ℂ) * t₀)) = 6 := by
    have hterm_l : ∀ l : ℕ, (-1 : ℂ) ^ l * ζ ^ l * Complex.exp ((l : ℂ) * t₀) = 1 := fun l ↦ by
      have hexp_l : ζ ^ l * Complex.exp ((l : ℂ) * t₀) = (ζ * Complex.exp t₀) ^ l := by
        rw [mul_pow, Complex.exp_nat_mul t₀ l]
      rw [mul_assoc, hexp_l, hprod_t₀, ← mul_pow, neg_mul_neg, one_mul, one_pow]
    simp only [d, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hterm_l 0, hterm_l 1, hterm_l 2]; norm_num
  refine ⟨by decide, by decide, hζ_mem, hζ_ne1, ht₀_lt, hden_t₀, hnum_t₀, ht₁_lt, fun hsumm ↦ ?_⟩
  let c : ℕ → ℂ := fun n ↦ twistedEulerNumber ζ n / (n.factorial : ℂ)
  let q := FormalMultilinearSeries.ofScalars ℂ c
  let pi4nn : ℝ≥0 := ⟨Real.pi / 4, div_nonneg Real.pi_pos.le (by norm_num)⟩
  have hrad : (pi4nn : ENNReal) ≤ q.radius := by
    refine q.le_radius_of_tendsto (l := 0) ?_
    have hlim := hsumm.tendsto_atTop_zero.norm
    rw [norm_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, show (pi4nn : ℝ) = Real.pi / 4 from rfl,
      ← ht₁_norm, ← norm_pow, ← norm_mul]
    congr 1; dsimp only [c]; ring
  have hq_an : AnalyticOnNhd ℂ q.sum (Metric.ball (0 : ℂ) (Real.pi / 4)) := by
    refine q.analyticOnNhd.mono fun z hz ↦ ?_
    have hz_lt : ‖z‖ < Real.pi / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hlt : ENNReal.ofReal ‖z‖ < ENNReal.ofReal (Real.pi / 4) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hz_lt
    have hrad' : ENNReal.ofReal (Real.pi / 4) ≤ q.radius := by
      rw [ENNReal.ofReal_eq_coe_nnreal]; exact hrad
    simpa [Metric.mem_eball, edist_zero_right, ofReal_norm] using hlt.trans_le hrad'
  let g : ℂ → ℂ := fun z ↦ (ζ * Complex.exp z + 1) * q.sum z - 2
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (Real.pi / 4)) := by
    intro z hz
    have hcexp : AnalyticAt ℂ (fun w : ℂ ↦ ζ * Complex.exp w + 1) z := by fun_prop
    exact (hcexp.mul (hq_an z hz)).sub analyticAt_const
  have hζ1 : ζ + 1 ≠ 0 := by
    intro h
    have hζ_neg : ζ = -1 := eq_neg_of_add_eq_zero_left h
    exact PadicInt.neg_one_not_mem_primePowRoots (p := 5) (by decide) (R := ℂ) (hζ_neg ▸ hζ_mem)
  have hopen : IsOpen {z : ℂ | ζ * Complex.exp z + 1 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa using hζ1)
  have hev_zero : g =ᶠ[𝓝 (0 : ℂ)] 0 := by
    let r' : ℝ := min δ (Real.pi / 4)
    have hr'_pos : 0 < r' := lt_min hδ_pos (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr'_pos] with z hz
    have hzδ : z ∈ Metric.ball (0 : ℂ) δ := Metric.ball_subset_ball (min_le_left _ _) hz
    have hzpi : z ∈ Metric.ball (0 : ℂ) (Real.pi / 4) :=
      Metric.ball_subset_ball (min_le_right _ _) hz
    have hz_ball : z ∈ Metric.eball (0 : ℂ) q.radius := by
      have hz_lt : ‖z‖ < Real.pi / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hzpi
      have hlt : ENNReal.ofReal ‖z‖ < ENNReal.ofReal (Real.pi / 4) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hz_lt
      have hrad' : ENNReal.ofReal (Real.pi / 4) ≤ q.radius := by
        rw [ENNReal.ofReal_eq_coe_nnreal]; exact hrad
      simpa [Metric.mem_eball, edist_zero_right, ofReal_norm] using hlt.trans_le hrad'
    have hsum_q : HasSum (fun n : ℕ ↦ twistedEulerNumber ζ n * (z ^ n / (n.factorial : ℂ)))
        (q.sum z) := by
      refine (q.hasSum hz_ball).congr_fun fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; dsimp only [c]; ring
    have hsum_f := hasSum_twistedEulerNumber_div_factorial hδ_pos
      (fun w hw ↦ hδ_sub hw) (by simpa [Metric.mem_ball, dist_zero_right] using hzδ)
    have hval := hsum_q.unique hsum_f
    have hnz : ζ * Complex.exp z + 1 ≠ 0 := hδ_sub hzδ
    dsimp only [g, Pi.zero_apply]
    rw [hval, mul_div_cancel₀ _ hnz, sub_self]
  have hzero_on : Set.EqOn g 0 (Metric.ball (0 : ℂ) (Real.pi / 4)) :=
    hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) (Real.pi / 4)).isPreconnected
      (Metric.mem_ball_self (by positivity)) hev_zero
  have ht₀_ball : t₀ ∈ Metric.ball (0 : ℂ) (Real.pi / 4) := by
    rw [Metric.mem_ball, dist_zero_right, ht₀_norm]
    linarith [Real.pi_pos]
  have h0_val := hzero_on ht₀_ball
  dsimp only [g, Pi.zero_apply] at h0_val
  rw [hprod_t₀, neg_add_cancel, zero_mul, zero_sub, neg_eq_zero] at h0_val
  exact two_ne_zero h0_val

end TwistedEulerAnalytic

end Polynomial

end Papers.arxiv_1208_0589
