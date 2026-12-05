module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Ming Zhu, "A note on a generalized
   circular summation formula of theta functions", arXiv:1202.1869 (v1),
   https://arxiv.org/abs/1202.1869. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1202_1869.CircularSummation

/-!
# Generalized Cubic Theta Functions and Imaginary Transformations (`arXiv:1202.1869v1`, Section 3)

Two-variable generalized cubic theta functions $a(x, y \mid \tau)$, $b(x, y \mid \tau)$, and
$c(x, y \mid \tau)$, their shift and quasi-periodicity relations, their exact connection
$G_{1,3}(y_1, y_2, -y_1 - y_2 \mid \tau) = 3\,a(y_1, y_2 \mid \tau)$, the repaired imaginary
transformation formulae under $(x, y, \tau) \mapsto (x/\tau, y/\tau, -1/\tau)$, and
standing-assumption-compliant counterexamples at $(\tau, x, y) = (i, 0, 0)$ for the factor-of-$3$
omission in the preprint.

## Main declarations

- `Papers.arxiv_1202_1869.cubicOmega`: primitive cube root of unity $\omega = e^{2\pi i / 3}$.
- `Papers.arxiv_1202_1869.cubicA`, `Papers.arxiv_1202_1869.cubicB`,
  `Papers.arxiv_1202_1869.cubicC`: the generalized cubic theta functions $a(x, y \mid \tau)$,
  $b(x, y \mid \tau)$, and $c(x, y \mid \tau)$ (Section 3, Definition 3.2).
- `Papers.arxiv_1202_1869.chanLiuG_one_three_neg_inv_eq`: three-term cubic decomposition of
  $G_{1,3}(y_1/\tau, y_2/\tau, (-y_1-y_2)/\tau \mid -1/\tau)$ (Section 3, Eq. (3.2)).
- `Papers.arxiv_1202_1869.cubicB_eq_cubicA`, `Papers.arxiv_1202_1869.cubicC_eq_cubicA`:
  argument-shift identities relating $b$ and $c$ to $a$.
- `Papers.arxiv_1202_1869.chanLiuG_one_three_eq_three_mul_cubicA`: repaired identity
  $G_{1,3}(y_1, y_2, -y_1 - y_2 \mid \tau) = 3\,a(y_1, y_2 \mid \tau)$.
- `Papers.arxiv_1202_1869.cubicA_neg_inv_eq`, `Papers.arxiv_1202_1869.cubicC_neg_inv_eq`:
  repaired imaginary transformation formulae for $a$ and $c$ (Section 3, Proposition 3.3).
- `Papers.arxiv_1202_1869.chanLiuG_one_three_zero_ne_cubicA`,
  `Papers.arxiv_1202_1869.cubicA_neg_inv_zero_ne_unadjusted`,
  `Papers.arxiv_1202_1869.cubicC_neg_inv_zero_ne_unadjusted`: concrete counterexamples at
  $(\tau, x, y) = (i, 0, 0)$ documenting the omitted factor of $3$ (see
  `Papers/arxiv-1202.1869/README.md`, section `## Formalization Notes`).

## Source correspondence

- `main.tex` (`arXiv:1202.1869v1`):
  - Section 3, Eq. (3.2) (lines 314–325): `chanLiuG_one_three_neg_inv_eq`.
  - Section 3, Definition 3.2 (Eqs. (3.3)–(3.5), lines 326–340):
    `cubicOmega`, `cubicA`, `cubicB`, `cubicC`.
  - Section 3, lines 345–350: `cubicB_eq_cubicA`, `cubicC_eq_cubicA`.
  - Section 3, lines 356–359 (repaired) & Proposition 3.3, lines 370–392 (repaired):
    `chanLiuG_one_three_eq_three_mul_cubicA`, `cubicA_neg_inv_eq`, `cubicC_neg_inv_eq`, and
    counterexamples `chanLiuG_one_three_zero_ne_cubicA`,
    `cubicA_neg_inv_zero_ne_unadjusted`, `cubicC_neg_inv_zero_ne_unadjusted`.

## Implementation notes

See `Papers/arxiv-1202.1869/README.md` (`## Formalization Notes`) for details on the missing
factor of $3$ between $G_{1,3}(y_1, y_2, -y_1 - y_2 \mid \tau) = 3\,a(y_1, y_2 \mid \tau)$ and the
prefactor of Proposition 3.3 in `arXiv:1202.1869v1`.
-/

@[expose] public section

open Complex Real Filter Topology

namespace Papers.arxiv_1202_1869

section Definitions

/-- Primitive cube root of unity $\omega = e^{2\pi i / 3}$. -/
noncomputable def cubicOmega : ℂ :=
  cexp (2 * π * I / 3)

/-- Definitional unfolding of `cubicOmega`. -/
theorem cubicOmega_def : cubicOmega = cexp (2 * π * I / 3) :=
  rfl

/-- Generalized two-variable cubic theta function
\[
  a(x, y \mid \tau) := \sum_{m, n \in \mathbb{Z}}
    q^{m^2 + n^2 + mn} e^{2im(2x + y) + 2in(x + 2y)},
\]
where $q = e^{2\pi i \tau}$. -/
noncomputable def cubicA (x y τ : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ,
    cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * τ +
      2 * I * (p.1 : ℂ) * (2 * x + y) + 2 * I * (p.2 : ℂ) * (x + 2 * y))

/-- Definitional unfolding of `cubicA`. -/
theorem cubicA_def (x y τ : ℂ) :
    cubicA x y τ =
      ∑' p : ℤ × ℤ,
        cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * τ +
          2 * I * (p.1 : ℂ) * (2 * x + y) + 2 * I * (p.2 : ℂ) * (x + 2 * y)) :=
  rfl

/-- Generalized two-variable cubic theta function
\[
  b(x, y \mid \tau) := \sum_{m, n \in \mathbb{Z}}
    \omega^{m - n} q^{m^2 + n^2 + mn} e^{2im(2x + y) + 2in(x + 2y)},
\]
where $\omega = e^{2\pi i / 3}$ and $q = e^{2\pi i \tau}$. -/
noncomputable def cubicB (x y τ : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ,
    cubicOmega ^ (p.1 - p.2) *
      cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * τ +
        2 * I * (p.1 : ℂ) * (2 * x + y) + 2 * I * (p.2 : ℂ) * (x + 2 * y))

/-- Definitional unfolding of `cubicB`. -/
theorem cubicB_def (x y τ : ℂ) :
    cubicB x y τ =
      ∑' p : ℤ × ℤ,
        cubicOmega ^ (p.1 - p.2) *
          cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * τ +
            2 * I * (p.1 : ℂ) * (2 * x + y) + 2 * I * (p.2 : ℂ) * (x + 2 * y)) :=
  rfl

/-- Generalized two-variable cubic theta function
\[
  c(x, y \mid \tau) := \sum_{m, n \in \mathbb{Z}}
    q^{m^2 + n^2 + mn + m + n + 1/3} e^{2im(2x + y) + 2in(x + 2y)},
\]
where $q = e^{2\pi i \tau}$. -/
noncomputable def cubicC (x y τ : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ,
    cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ) +
        (p.1 : ℂ) + (p.2 : ℂ) + 1 / 3) * τ +
      2 * I * (p.1 : ℂ) * (2 * x + y) + 2 * I * (p.2 : ℂ) * (x + 2 * y))

/-- Definitional unfolding of `cubicC`. -/
theorem cubicC_def (x y τ : ℂ) :
    cubicC x y τ =
      ∑' p : ℤ × ℤ,
        cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ) +
            (p.1 : ℂ) + (p.2 : ℂ) + 1 / 3) * τ +
          2 * I * (p.1 : ℂ) * (2 * x + y) + 2 * I * (p.2 : ℂ) * (x + 2 * y)) :=
  rfl

end Definitions

section OmegaAndSummability

/-- Cube identity $\omega^3 = 1$. -/
@[simp]
theorem cubicOmega_cube : cubicOmega ^ 3 = 1 := by
  rw [cubicOmega_def, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  ring

/-- Cyclotomic relation $1 + \omega + \omega^2 = 0$. -/
theorem one_add_cubicOmega_add_sq : 1 + cubicOmega + cubicOmega ^ 2 = 0 := by
  have h1 : cubicOmega ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have h2pi : (2 * π * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hk3 : (3 * k : ℤ) = 1 := by
      have hc : ((3 * k : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
        apply mul_left_cancel₀ h2pi
        push_cast
        linear_combination -3 * hk
      exact Int.cast_injective hc
    omega
  have hfac : (cubicOmega - 1) * (1 + cubicOmega + cubicOmega ^ 2) = cubicOmega ^ 3 - 1 := by ring
  rw [cubicOmega_cube, sub_self, mul_eq_zero] at hfac
  exact hfac.resolve_left (sub_ne_zero.mpr h1)

/-- Nonvanishing $\omega \neq 0$. -/
theorem cubicOmega_ne_zero : cubicOmega ≠ 0 :=
  Complex.exp_ne_zero _

/-- Quadratic lower bound $m^2 + n^2 + mn \ge \frac{1}{2}(m^2 + n^2)$ over $\mathbb{R}$. -/
private lemma real_cubic_quad_ge_half (m n : ℝ) :
    (m ^ 2 + n ^ 2) / 2 ≤ m ^ 2 + n ^ 2 + m * n := by
  nlinarith [sq_nonneg (m + n)]

/-- Absolute summability of the double series defining `cubicA x y τ` for
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_cubicA_term (x y : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun p : ℤ × ℤ ↦
      cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * τ +
        2 * I * (p.1 : ℂ) * (2 * x + y) + 2 * I * (p.2 : ℂ) * (x + 2 * y))) := by
  have h1 := (summable_theta3_term (2 * x + y) hτ).norm
  have h2 := (summable_theta3_term (x + 2 * y) hτ).norm
  have hprod : Summable (fun p : ℤ × ℤ ↦
      ‖cexp (π * I * (p.1 : ℂ) ^ 2 * τ + 2 * (p.1 : ℂ) * I * (2 * x + y))‖ *
        ‖cexp (π * I * (p.2 : ℂ) ^ 2 * τ + 2 * (p.2 : ℂ) * I * (x + 2 * y))‖) :=
    h1.mul_of_nonneg h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  refine hprod.of_norm_bounded fun p ↦ ?_
  rw [← norm_mul, ← Complex.exp_add, Complex.norm_exp, Complex.norm_exp, Real.exp_le_exp]
  have hre1 : (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * τ +
      2 * I * (p.1 : ℂ) * (2 * x + y) + 2 * I * (p.2 : ℂ) * (x + 2 * y)).re =
      -2 * π * τ.im * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ)) -
        2 * (2 * x + y).im * (p.1 : ℝ) - 2 * (x + 2 * y).im * (p.2 : ℝ) := by
    simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hre2 : ((π * I * (p.1 : ℂ) ^ 2 * τ + 2 * (p.1 : ℂ) * I * (2 * x + y)) +
      (π * I * (p.2 : ℂ) ^ 2 * τ + 2 * (p.2 : ℂ) * I * (x + 2 * y))).re =
      -2 * π * τ.im * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 2) -
        2 * (2 * x + y).im * (p.1 : ℝ) - 2 * (x + 2 * y).im * (p.2 : ℝ) := by
    simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hre1, hre2]
  have hq := real_cubic_quad_ge_half (p.1 : ℝ) (p.2 : ℝ)
  have hpi : 0 < 2 * π * τ.im := by positivity
  linarith [mul_le_mul_of_nonneg_left hq hpi.le]

/-- Absolute summability of the double series defining `cubicB x y τ` for
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_cubicB_term (x y : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun p : ℤ × ℤ ↦
      cubicOmega ^ (p.1 - p.2) *
        cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * τ +
          2 * I * (p.1 : ℂ) * (2 * x + y) + 2 * I * (p.2 : ℂ) * (x + 2 * y))) := by
  refine (summable_cubicA_term x y hτ).norm.of_norm_bounded fun p ↦ ?_
  rw [norm_mul, cubicOmega_def, ← Complex.exp_int_mul, Complex.norm_exp]
  have hre : ((p.1 - p.2 : ℤ) * (2 * (π : ℂ) * I / 3)).re = 0 := by
    simp [Complex.mul_re, Complex.div_ofNat]
  rw [hre, Real.exp_zero, one_mul]

/-- Termwise identity relating the summands of `cubicC x y τ` and `cubicA`. -/
private lemma cubicC_summand_eq (x y τ : ℂ) (p : ℤ × ℤ) :
    cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ) +
        (p.1 : ℂ) + (p.2 : ℂ) + 1 / 3) * τ +
      2 * I * (p.1 : ℂ) * (2 * x + y) + 2 * I * (p.2 : ℂ) * (x + 2 * y)) =
    cexp (2 * π * I * τ / 3) *
      cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * τ +
        2 * I * (p.1 : ℂ) * (2 * (x + π * τ / 3) + (y + π * τ / 3)) +
        2 * I * (p.2 : ℂ) * ((x + π * τ / 3) + 2 * (y + π * τ / 3))) := by
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Absolute summability of the double series defining `cubicC x y τ` for
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_cubicC_term (x y : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun p : ℤ × ℤ ↦
      cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ) +
          (p.1 : ℂ) + (p.2 : ℂ) + 1 / 3) * τ +
        2 * I * (p.1 : ℂ) * (2 * x + y) + 2 * I * (p.2 : ℂ) * (x + 2 * y))) := by
  have hs := (summable_cubicA_term (x + π * τ / 3) (y + π * τ / 3) hτ).mul_left
    (cexp (2 * π * I * τ / 3))
  exact hs.congr fun p ↦ (cubicC_summand_eq x y τ p).symm

end OmegaAndSummability

section ShiftAndCubicIdentities

/-- Argument-shift identity $b(x, y \mid \tau) = a(x, y + \pi/3 \mid \tau)$. -/
theorem cubicB_eq_cubicA (x y τ : ℂ) :
    cubicB x y τ = cubicA x (y + π / 3) τ := by
  rw [cubicB_def, cubicA_def]
  refine tsum_congr fun p ↦ ?_
  rw [cubicOmega_def, ← Complex.exp_int_mul, ← Complex.exp_add]
  have h1 : (((p.1 - p.2 : ℤ) : ℂ) * (2 * π * I / 3) +
      (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * τ +
        2 * I * (p.1 : ℂ) * (2 * x + y) + 2 * I * (p.2 : ℂ) * (x + 2 * y))) =
      (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * τ +
        2 * I * (p.1 : ℂ) * (2 * x + (y + π / 3)) +
        2 * I * (p.2 : ℂ) * (x + 2 * (y + π / 3))) +
        ((-p.2 : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

/-- Quasi-periodic shift identity
$c(x, y \mid \tau) = q^{1/3} a(x + \pi\tau/3, y + \pi\tau/3 \mid \tau)$. -/
theorem cubicC_eq_cubicA (x y τ : ℂ) :
    cubicC x y τ =
      cexp (2 * π * I * τ / 3) * cubicA (x + π * τ / 3) (y + π * τ / 3) τ := by
  rw [cubicC_def, cubicA_def, ← tsum_mul_left]
  exact tsum_congr (cubicC_summand_eq x y τ)

private def finThreeSumEquiv (k : ℤ) :
    ℤ × ℤ ≃ {r : Fin 3 → ℤ // ∑ j, r j = k} where
  toFun p := ⟨![p.1, p.2, k - p.1 - p.2], by simp [Fin.sum_univ_three]⟩
  invFun r := (r.1 0, r.1 1)
  left_inv p := by ext <;> rfl
  right_inv r := by
    ext j
    fin_cases j
    · rfl
    · rfl
    · have hsum := r.2
      rw [Fin.sum_univ_three] at hsum
      change k - r.1 0 - r.1 1 = r.1 2
      linear_combination -hsum

/-- **Evaluation of $G_{1,3}(y_1, y_2, -y_1 - y_2 \mid \tau)$ in terms of $a(y_1, y_2 \mid \tau)$.**
For $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$ and $y_1, y_2 \in \mathbb{C}$,
\[
  G_{1,3}(y_1, y_2, -y_1 - y_2 \mid \tau) = 3\,a(y_1, y_2 \mid \tau).
\]
(Because $G_{m,n}$ carries the leading factor $mn$, specializing $(m, n) = (1, 3)$ produces
$3\,a(y_1, y_2 \mid \tau)$; see `Papers/arxiv-1202.1869/README.md` (`## Formalization Notes`).) -/
theorem chanLiuG_one_three_eq_three_mul_cubicA {τ : ℂ} (hτ : 0 < τ.im) (y₁ y₂ : ℂ) :
    chanLiuG 1 3 ![y₁, y₂, -y₁ - y₂] τ = 3 * cubicA y₁ y₂ τ := by
  rw [chanLiuG_def, cubicA_def]
  have ha := (summable_cubicA_term y₁ y₂ hτ).hasSum
  have hr : HasSum (fun r : {r : Fin 3 → ℤ // ∑ j, r j = 0} ↦
      cexp (π * I * τ * ∑ j, (r.1 j : ℂ) ^ 2 +
        2 * I * ∑ j, (r.1 j : ℂ) * ![y₁, y₂, -y₁ - y₂] j))
      (∑' p : ℤ × ℤ,
        cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * τ +
          2 * I * (p.1 : ℂ) * (2 * y₁ + y₂) + 2 * I * (p.2 : ℂ) * (y₁ + 2 * y₂))) := by
    rw [← (finThreeSumEquiv 0).hasSum_iff]
    refine ha.congr_fun fun p ↦ ?_
    dsimp only [finThreeSumEquiv, Equiv.coe_fn_mk, Function.comp_def]
    congr 1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    push_cast
    ring
  rw [hr.tsum_eq]
  norm_num

/-- **Three-term cubic decomposition of
$G_{1,3}(y_1/\tau, y_2/\tau, (-y_1-y_2)/\tau \mid -1/\tau)$.**
For $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$ and $y_1, y_2 \in \mathbb{C}$,
\[
  G_{1,3}\!\left(\frac{y_1}{\tau}, \frac{y_2}{\tau}, \frac{-y_1 - y_2}{\tau}
    \Big| -\frac{1}{\tau}\right)
  = -\sqrt{3}\,i\,\tau\, \exp\!\left(\frac{2i(y_1^2 + y_2^2 + y_1 y_2)}{\pi\tau}\right)
    \bigl[a(y_1, y_2 \mid \tau) + e^{2i(y_1+y_2)} c(y_1, y_2 \mid \tau)
      + e^{-2i(y_1+y_2)} c(-y_1, -y_2 \mid \tau)\bigr].
\] -/
theorem chanLiuG_one_three_neg_inv_eq {τ : ℂ} (hτ : 0 < τ.im) (y₁ y₂ : ℂ) :
    chanLiuG 1 3 ![y₁ / τ, y₂ / τ, (-y₁ - y₂) / τ] (-1 / τ) =
    -(Real.sqrt 3 : ℂ) * I * τ *
      cexp (2 * I * (y₁ ^ 2 + y₂ ^ 2 + y₁ * y₂) / (π * τ)) *
      (cubicA y₁ y₂ τ + cexp (2 * I * (y₁ + y₂)) * cubicC y₁ y₂ τ +
        cexp (-2 * I * (y₁ + y₂)) * cubicC (-y₁) (-y₂) τ) := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ3 : 0 < (τ / 3).im := by
    rw [show τ / 3 = ((1 / 3 : ℝ) : ℂ) * τ by push_cast; ring, Complex.im_ofReal_mul]
    positivity
  set y : Fin 3 → ℂ := ![y₁, y₂, -y₁ - y₂]
  have hy : ∑ j, y j = 0 := by
    simp only [y, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hcor := chanLiuG_neg_inv_eq 1 3 zero_lt_one (by decide) hτ3 y hy
  have hG_arg1 : (fun j : Fin 3 ↦ y j / (((1 : ℕ) : ℂ) ^ 2 * ((3 : ℕ) : ℂ) * (τ / 3))) =
      ![y₁ / τ, y₂ / τ, (-y₁ - y₂) / τ] := by
    ext j
    fin_cases j <;> dsimp [y] <;> field_simp <;> ring
  have hG_arg2 : -1 / (((1 : ℕ) : ℂ) ^ 2 * ((3 : ℕ) : ℂ) * (τ / 3)) = -1 / τ := by
    push_cast
    ring
  rw [hG_arg1, hG_arg2] at hcor
  have hpref : (((1 : ℕ) : ℂ) ^ 2 * ((3 : ℕ) : ℂ)) ^ (((3 : ℕ) : ℂ) / 2) /
      (-I * (τ / 3)) ^ ((1 - ((3 : ℕ) : ℂ)) / 2) =
      -(Real.sqrt 3 : ℂ) * I * τ := by
    have hnum : (((1 : ℕ) : ℂ) ^ 2 * ((3 : ℕ) : ℂ)) ^ (((3 : ℕ) : ℂ) / 2) =
        3 * (Real.sqrt 3 : ℂ) := by
      have h3r : (((1 : ℕ) : ℂ) ^ 2 * ((3 : ℕ) : ℂ)) = ((3 : ℝ) : ℂ) := by norm_num
      have hre_eq : (((3 : ℕ) : ℂ) / 2) = ((1 + 1 / 2 : ℝ) : ℂ) := by norm_num
      rw [h3r, hre_eq, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3),
        Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, Real.sqrt_eq_rpow]
      push_cast
      rfl
    have hden : (-I * (τ / 3)) ^ ((1 - ((3 : ℕ) : ℂ)) / 2) = 3 * I / τ := by
      rw [show (1 - ((3 : ℕ) : ℂ)) / 2 = (-1 : ℂ) by norm_num, Complex.cpow_neg_one]
      field_simp
      rw [I_sq]
    rw [hnum, hden]
    field_simp
    rw [I_sq]
    ring
  have hexp : cexp ((∑ j, y j ^ 2) * I / (((1 : ℕ) : ℂ) ^ 2 * ((3 : ℕ) : ℂ) * π * (τ / 3))) =
      cexp (2 * I * (y₁ ^ 2 + y₂ ^ 2 + y₁ * y₂) / (π * τ)) := by
    congr 1
    have hsum : ∑ j, y j ^ 2 = 2 * (y₁ ^ 2 + y₂ ^ 2 + y₁ * y₂) := by
      simp only [y, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ring
    rw [hsum]
    push_cast
    ring
  rw [hcor, hpref, hexp]
  congr 1
  rw [chanLiuFSeries_def, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  let negPair : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (-p.1, -p.2)
      invFun := fun p ↦ (-p.1, -p.2)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun ⟨a, b⟩ ↦ by simp }
  let shiftPair : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + 1, p.2 + 1)
      invFun := fun p ↦ (p.1 - 1, p.2 - 1)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun ⟨a, b⟩ ↦ by simp }
  have hk0 :
      cexp (-π * I * ((1 : ℕ) : ℂ) ^ 2 * ((0 : ℕ) : ℂ) ^ 2 * (τ / 3)) *
        ∑' r : {r : Fin 3 → ℤ // ∑ j, r j = ((0 : ℕ) : ℤ)},
          cexp (π * I * ((1 : ℕ) : ℂ) ^ 2 * ((3 : ℕ) : ℂ) * (τ / 3) * ∑ j, (r.1 j : ℂ) ^ 2 -
            2 * I * ∑ j, (r.1 j : ℂ) * y j) =
      cubicA y₁ y₂ τ := by
    rw [show cexp (-π * I * ((1 : ℕ) : ℂ) ^ 2 * ((0 : ℕ) : ℂ) ^ 2 * (τ / 3)) = 1 by simp, one_mul]
    have he0 := (finThreeSumEquiv ((0 : ℕ) : ℤ)).tsum_eq
      (f := fun r : {r : Fin 3 → ℤ // ∑ j, r j = ((0 : ℕ) : ℤ)} ↦
        cexp (π * I * ((1 : ℕ) : ℂ) ^ 2 * ((3 : ℕ) : ℂ) * (τ / 3) * ∑ j, (r.1 j : ℂ) ^ 2 -
          2 * I * ∑ j, (r.1 j : ℂ) * y j))
    rw [← he0, cubicA_def, ← negPair.tsum_eq]
    apply tsum_congr
    intro p
    dsimp only [finThreeSumEquiv, negPair, Equiv.coe_fn_mk]
    congr 1
    simp only [y, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    push_cast
    ring
  have hk1 :
      cexp (-π * I * ((1 : ℕ) : ℂ) ^ 2 * ((1 : ℕ) : ℂ) ^ 2 * (τ / 3)) *
        ∑' r : {r : Fin 3 → ℤ // ∑ j, r j = ((1 : ℕ) : ℤ)},
          cexp (π * I * ((1 : ℕ) : ℂ) ^ 2 * ((3 : ℕ) : ℂ) * (τ / 3) * ∑ j, (r.1 j : ℂ) ^ 2 -
            2 * I * ∑ j, (r.1 j : ℂ) * y j) =
      cexp (2 * I * (y₁ + y₂)) * cubicC y₁ y₂ τ := by
    have he1 := (finThreeSumEquiv ((1 : ℕ) : ℤ)).tsum_eq
      (f := fun r : {r : Fin 3 → ℤ // ∑ j, r j = ((1 : ℕ) : ℤ)} ↦
        cexp (π * I * ((1 : ℕ) : ℂ) ^ 2 * ((3 : ℕ) : ℂ) * (τ / 3) * ∑ j, (r.1 j : ℂ) ^ 2 -
          2 * I * ∑ j, (r.1 j : ℂ) * y j))
    rw [← he1, ← tsum_mul_left, cubicC_def, ← tsum_mul_left, ← negPair.tsum_eq]
    apply tsum_congr
    intro p
    dsimp only [finThreeSumEquiv, negPair, Equiv.coe_fn_mk]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [y, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    push_cast
    ring
  have hk2 :
      cexp (-π * I * ((1 : ℕ) : ℂ) ^ 2 * ((2 : ℕ) : ℂ) ^ 2 * (τ / 3)) *
        ∑' r : {r : Fin 3 → ℤ // ∑ j, r j = ((2 : ℕ) : ℤ)},
          cexp (π * I * ((1 : ℕ) : ℂ) ^ 2 * ((3 : ℕ) : ℂ) * (τ / 3) * ∑ j, (r.1 j : ℂ) ^ 2 -
            2 * I * ∑ j, (r.1 j : ℂ) * y j) =
      cexp (-2 * I * (y₁ + y₂)) * cubicC (-y₁) (-y₂) τ := by
    have he2 := (finThreeSumEquiv ((2 : ℕ) : ℤ)).tsum_eq
      (f := fun r : {r : Fin 3 → ℤ // ∑ j, r j = ((2 : ℕ) : ℤ)} ↦
        cexp (π * I * ((1 : ℕ) : ℂ) ^ 2 * ((3 : ℕ) : ℂ) * (τ / 3) * ∑ j, (r.1 j : ℂ) ^ 2 -
          2 * I * ∑ j, (r.1 j : ℂ) * y j))
    rw [← he2, ← tsum_mul_left, cubicC_def, ← tsum_mul_left, ← shiftPair.tsum_eq]
    apply tsum_congr
    intro p
    dsimp only [finThreeSumEquiv, shiftPair, Equiv.coe_fn_mk]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [y, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    push_cast
    ring
  rw [hk0, hk1, hk2]

end ShiftAndCubicIdentities

section Proposition33AndWitnesses

private lemma cubicA_sub_pi_div_three (x y τ : ℂ) :
    cubicA (x - π / 3) (y - π / 3) τ = cubicA x y τ := by
  rw [cubicA_def, cubicA_def]
  refine tsum_congr fun p ↦ ?_
  have hexp :
      2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * τ +
        2 * I * (p.1 : ℂ) * (2 * (x - π / 3) + (y - π / 3)) +
        2 * I * (p.2 : ℂ) * ((x - π / 3) + 2 * (y - π / 3)) =
      (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * τ +
        2 * I * (p.1 : ℂ) * (2 * x + y) + 2 * I * (p.2 : ℂ) * (x + 2 * y)) +
        ((-(p.1 + p.2) : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma cubicC_sub_pi_div_three (x y τ : ℂ) :
    cubicC (x - π / 3) (y - π / 3) τ = cubicC x y τ := by
  rw [cubicC_eq_cubicA, cubicC_eq_cubicA]
  congr 1
  rw [show x - π / 3 + π * τ / 3 = (x + π * τ / 3) - π / 3 by ring,
    show y - π / 3 + π * τ / 3 = (y + π * τ / 3) - π / 3 by ring]
  exact cubicA_sub_pi_div_three (x + π * τ / 3) (y + π * τ / 3) τ

private lemma cubicC_add_pi_div_three (x y τ : ℂ) :
    cubicC (x + π / 3) (y + π / 3) τ = cubicC x y τ := by
  simpa using (cubicC_sub_pi_div_three (x + π / 3) (y + π / 3) τ).symm

/-- **Imaginary transformation formula for $a(x, y \mid \tau)$.**
For $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$ and $x, y \in \mathbb{C}$,
\[
  a\!\left(\frac{x}{\tau}, \frac{y}{\tau} \Big| -\frac{1}{\tau}\right)
  = -\frac{\sqrt{3}}{3}\,i\,\tau\,
    \exp\!\left(\frac{2i(x^2 + y^2 + xy)}{\pi\tau}\right)
    \bigl[a(x, y \mid \tau) + e^{2i(x+y)} c(x, y \mid \tau)
      + e^{-2i(x+y)} c(-x, -y \mid \tau)\bigr].
\]
(Because $G_{1,3}(y_1, y_2, -y_1 - y_2 \mid \tau) = 3\,a(y_1, y_2 \mid \tau)$, the prefactor is
$-\frac{\sqrt{3}}{3}\,i\,\tau$; see `Papers/arxiv-1202.1869/README.md`, section
`## Formalization Notes`.) -/
theorem cubicA_neg_inv_eq {τ : ℂ} (hτ : 0 < τ.im) (x y : ℂ) :
    cubicA (x / τ) (y / τ) (-1 / τ) =
    -(Real.sqrt 3 : ℂ) / 3 * I * τ *
      cexp (2 * I * (x ^ 2 + y ^ 2 + x * y) / (π * τ)) *
      (cubicA x y τ + cexp (2 * I * (x + y)) * cubicC x y τ +
        cexp (-2 * I * (x + y)) * cubicC (-x) (-y) τ) := by
  have hG3 := chanLiuG_one_three_eq_three_mul_cubicA (im_neg_one_div_pos hτ) (x / τ) (y / τ)
  have hGinv := chanLiuG_one_three_neg_inv_eq hτ x y
  have hvec : (![x / τ, y / τ, -(x / τ) - (y / τ)] : Fin 3 → ℂ) =
      ![x / τ, y / τ, (-x - y) / τ] := by
    ext j
    fin_cases j <;> simp [sub_div, neg_div]
  rw [hvec, hGinv] at hG3
  apply mul_left_cancel₀ (three_ne_zero : (3 : ℂ) ≠ 0)
  rw [← hG3]
  ring

/-- **Imaginary transformation formula for $c(x, y \mid \tau)$.**
For $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$ and $x, y \in \mathbb{C}$,
\[
  c\!\left(\frac{x}{\tau}, \frac{y}{\tau} \Big| -\frac{1}{\tau}\right)
  = -\frac{\sqrt{3}}{3}\,i\,\tau\,
    \exp\!\left(\frac{2i(x^2 + y^2 + xy)}{\pi\tau} - \frac{2i(x+y)}{\tau}\right)
    \bigl[a(x, y \mid \tau) + \omega e^{2i(x+y)} c(x, y \mid \tau)
      + \omega^2 e^{-2i(x+y)} c(-x, -y \mid \tau)\bigr].
\]
(As in `cubicA_neg_inv_eq`, the exact prefactor carries $\frac{\sqrt{3}}{3}$ rather than
$\sqrt{3}$; see `Papers/arxiv-1202.1869/README.md` (`## Formalization Notes`).) -/
theorem cubicC_neg_inv_eq {τ : ℂ} (hτ : 0 < τ.im) (x y : ℂ) :
    cubicC (x / τ) (y / τ) (-1 / τ) =
    -(Real.sqrt 3 : ℂ) / 3 * I * τ *
      cexp (2 * I * (x ^ 2 + y ^ 2 + x * y) / (π * τ) - 2 * I * (x + y) / τ) *
      (cubicA x y τ + cubicOmega * cexp (2 * I * (x + y)) * cubicC x y τ +
        cubicOmega ^ 2 * cexp (-2 * I * (x + y)) * cubicC (-x) (-y) τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [cubicC_eq_cubicA (x / τ) (y / τ) (-1 / τ)]
  have hx' : x / τ + π * (-1 / τ) / 3 = (x - π / 3) / τ := by
    field_simp
    ring
  have hy' : y / τ + π * (-1 / τ) / 3 = (y - π / 3) / τ := by
    field_simp
    ring
  rw [hx', hy', cubicA_neg_inv_eq hτ (x - π / 3) (y - π / 3),
    cubicA_sub_pi_div_three, cubicC_sub_pi_div_three,
    show -(x - π / 3) = -x + π / 3 by ring,
    show -(y - π / 3) = -y + π / 3 by ring,
    cubicC_add_pi_div_three]
  have hexp1 :
      cexp (2 * π * I * (-1 / τ) / 3) *
        cexp (2 * I * ((x - π / 3) ^ 2 + (y - π / 3) ^ 2 + (x - π / 3) * (y - π / 3)) /
          (π * τ)) =
      cexp (2 * I * (x ^ 2 + y ^ 2 + x * y) / (π * τ) - 2 * I * (x + y) / τ) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  have hexp2 : cexp (2 * I * ((x - π / 3) + (y - π / 3))) =
      cubicOmega * cexp (2 * I * (x + y)) := by
    rw [cubicOmega_def, ← Complex.exp_add]
    have hdiff :
        (2 * (π : ℂ) * I / 3 + 2 * I * (x + y)) - 2 * I * ((x - π / 3) + (y - π / 3)) =
          (1 : ℤ) * (2 * π * I) := by
      push_cast
      ring
    rw [show 2 * (π : ℂ) * I / 3 + 2 * I * (x + y) =
        2 * I * ((x - π / 3) + (y - π / 3)) + ((1 : ℤ) : ℂ) * (2 * π * I) by
      linear_combination hdiff,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  have hexp3 : cexp (-2 * I * ((x - π / 3) + (y - π / 3))) =
      cubicOmega ^ 2 * cexp (-2 * I * (x + y)) := by
    rw [cubicOmega_def, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp2, hexp3]
  calc
    cexp (2 * π * I * (-1 / τ) / 3) *
        (-(Real.sqrt 3 : ℂ) / 3 * I * τ *
          cexp (2 * I * ((x - π / 3) ^ 2 + (y - π / 3) ^ 2 + (x - π / 3) * (y - π / 3)) /
            (π * τ)) *
          (cubicA x y τ + cubicOmega * cexp (2 * I * (x + y)) * cubicC x y τ +
            cubicOmega ^ 2 * cexp (-2 * I * (x + y)) * cubicC (-x) (-y) τ))
      = -(Real.sqrt 3 : ℂ) / 3 * I * τ *
          (cexp (2 * π * I * (-1 / τ) / 3) *
            cexp (2 * I * ((x - π / 3) ^ 2 + (y - π / 3) ^ 2 + (x - π / 3) * (y - π / 3)) /
              (π * τ))) *
          (cubicA x y τ + cubicOmega * cexp (2 * I * (x + y)) * cubicC x y τ +
            cubicOmega ^ 2 * cexp (-2 * I * (x + y)) * cubicC (-x) (-y) τ) := by
          ring
    _ = _ := by rw [hexp1]

/-- Strict positivity of `cubicA 0 0 I` along the imaginary axis ($\tau = i, x = y = 0$). -/
theorem cubicA_zero_I_re_pos : 0 < (cubicA 0 0 I).re := by
  let f : ℤ × ℤ → ℝ := fun p ↦
    Real.exp (-2 * π * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ)))
  have hterm : ∀ p : ℤ × ℤ,
      cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * I +
        2 * I * (p.1 : ℂ) * (2 * 0 + 0) + 2 * I * (p.2 : ℂ) * (0 + 2 * 0)) = (f p : ℂ) := by
    intro p
    dsimp only [f]
    rw [Complex.ofReal_exp]
    congr 1
    have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
    push_cast
    linear_combination
      2 * (π : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ)) * hI2
  have hs : Summable f := by
    have ha := (summable_cubicA_term 0 0 (by simp : 0 < I.im)).norm
    refine ha.congr fun p ↦ ?_
    rw [hterm p, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hval : cubicA 0 0 I = ((∑' p : ℤ × ℤ, f p : ℝ) : ℂ) := by
    rw [cubicA_def]
    simp_rw [hterm]
    rw [Complex.ofReal_tsum]
  rw [hval, Complex.ofReal_re]
  have h00 : f (0, 0) = 1 := by simp [f]
  have hle : f (0, 0) ≤ ∑' p : ℤ × ℤ, f p :=
    hs.le_tsum (0, 0) fun p _ ↦ (Real.exp_pos _).le
  linarith

/-- Nonvanishing of `cubicA 0 0 I`. -/
theorem cubicA_zero_I_ne_zero : cubicA 0 0 I ≠ 0 := fun h ↦ by
  have hre := cubicA_zero_I_re_pos
  rw [h, zero_re] at hre
  exact lt_irrefl 0 hre

/-- Strict positivity of `cubicC 0 0 I` along the imaginary axis ($\tau = i, x = y = 0$). -/
theorem cubicC_zero_I_re_pos : 0 < (cubicC 0 0 I).re := by
  let f : ℤ × ℤ → ℝ := fun p ↦
    Real.exp (-2 * π * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) +
      (p.1 : ℝ) + (p.2 : ℝ) + 1 / 3))
  have hterm : ∀ p : ℤ × ℤ,
      cexp (2 * π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ) +
          (p.1 : ℂ) + (p.2 : ℂ) + 1 / 3) * I +
        2 * I * (p.1 : ℂ) * (2 * 0 + 0) + 2 * I * (p.2 : ℂ) * (0 + 2 * 0)) = (f p : ℂ) := by
    intro p
    dsimp only [f]
    rw [Complex.ofReal_exp]
    congr 1
    have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
    push_cast
    linear_combination 2 * (π : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 + (p.1 : ℂ) * (p.2 : ℂ) +
      (p.1 : ℂ) + (p.2 : ℂ) + 1 / 3) * hI2
  have hs : Summable f := by
    have hc := (summable_cubicC_term 0 0 (by simp : 0 < I.im)).norm
    refine hc.congr fun p ↦ ?_
    rw [hterm p, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hval : cubicC 0 0 I = ((∑' p : ℤ × ℤ, f p : ℝ) : ℂ) := by
    rw [cubicC_def]
    simp_rw [hterm]
    rw [Complex.ofReal_tsum]
  rw [hval, Complex.ofReal_re]
  have h00 : 0 < f (0, 0) := Real.exp_pos _
  have hle : f (0, 0) ≤ ∑' p : ℤ × ℤ, f p :=
    hs.le_tsum (0, 0) fun p _ ↦ (Real.exp_pos _).le
  exact h00.trans_le hle

/-- Nonvanishing of `cubicC 0 0 I`. -/
theorem cubicC_zero_I_ne_zero : cubicC 0 0 I ≠ 0 := fun h ↦ by
  have hre := cubicC_zero_I_re_pos
  rw [h, zero_re] at hre
  exact lt_irrefl 0 hre

/-- Counterexample at $(\tau, y_1, y_2) = (i, 0, 0)$ showing that
$G_{1,3}(y_1, y_2, -y_1 - y_2 \mid \tau) = a(y_1, y_2 \mid \tau)$ fails. -/
theorem chanLiuG_one_three_zero_ne_cubicA :
    chanLiuG 1 3 ![(0 : ℂ), 0, -0 - 0] I ≠ cubicA 0 0 I := by
  rw [chanLiuG_one_three_eq_three_mul_cubicA (by simp : 0 < I.im) 0 0]
  intro h
  have h2 : (2 : ℂ) * cubicA 0 0 I = 0 := by linear_combination h
  exact mul_ne_zero two_ne_zero cubicA_zero_I_ne_zero h2

/-- Counterexample at $(\tau, x, y) = (i, 0, 0)$ showing that the imaginary transformation for
$a(x, y \mid \tau)$ with prefactor $-\sqrt{3}\,i\,\tau$ instead of $-\frac{\sqrt{3}}{3}\,i\,\tau$
fails. -/
theorem cubicA_neg_inv_zero_ne_unadjusted :
    cubicA ((0 : ℂ) / I) ((0 : ℂ) / I) (-1 / I) ≠
    -(Real.sqrt 3 : ℂ) * I * I * cexp (2 * I * ((0 : ℂ) ^ 2 + 0 ^ 2 + 0 * 0) / (π * I)) *
      (cubicA 0 0 I + cexp (2 * I * ((0 : ℂ) + 0)) * cubicC 0 0 I +
        cexp (-2 * I * ((0 : ℂ) + 0)) * cubicC (-0) (-0) I) := by
  have hrep := cubicA_neg_inv_eq (by simp : 0 < I.im) 0 0
  have hrhs_eq :
      -(Real.sqrt 3 : ℂ) * I * I * cexp (2 * I * ((0 : ℂ) ^ 2 + 0 ^ 2 + 0 * 0) / (π * I)) *
        (cubicA 0 0 I + cexp (2 * I * ((0 : ℂ) + 0)) * cubicC 0 0 I +
          cexp (-2 * I * ((0 : ℂ) + 0)) * cubicC (-0) (-0) I) =
      3 * cubicA ((0 : ℂ) / I) ((0 : ℂ) / I) (-1 / I) := by
    rw [hrep]
    ring
  intro h
  have hinv : (-1 : ℂ) / I = I := by
    have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
    field_simp
    linear_combination -hI2
  have hne : cubicA ((0 : ℂ) / I) ((0 : ℂ) / I) (-1 / I) ≠ 0 := by
    simpa [hinv] using cubicA_zero_I_ne_zero
  rw [hrhs_eq] at h
  have h2 : (2 : ℂ) * cubicA ((0 : ℂ) / I) ((0 : ℂ) / I) (-1 / I) = 0 := by linear_combination -h
  exact mul_ne_zero two_ne_zero hne h2

/-- Counterexample at $(\tau, x, y) = (i, 0, 0)$ showing that the imaginary transformation for
$c(x, y \mid \tau)$ with prefactor $-\sqrt{3}\,i\,\tau$ instead of $-\frac{\sqrt{3}}{3}\,i\,\tau$
fails. -/
theorem cubicC_neg_inv_zero_ne_unadjusted :
    cubicC ((0 : ℂ) / I) ((0 : ℂ) / I) (-1 / I) ≠
    -(Real.sqrt 3 : ℂ) * I * I *
      cexp (2 * I * ((0 : ℂ) ^ 2 + 0 ^ 2 + 0 * 0) / (π * I) - 2 * I * ((0 : ℂ) + 0) / I) *
      (cubicA 0 0 I + cubicOmega * cexp (2 * I * ((0 : ℂ) + 0)) * cubicC 0 0 I +
        cubicOmega ^ 2 * cexp (-2 * I * ((0 : ℂ) + 0)) * cubicC (-0) (-0) I) := by
  have hrep := cubicC_neg_inv_eq (by simp : 0 < I.im) 0 0
  have hrhs_eq :
      -(Real.sqrt 3 : ℂ) * I * I *
        cexp (2 * I * ((0 : ℂ) ^ 2 + 0 ^ 2 + 0 * 0) / (π * I) - 2 * I * ((0 : ℂ) + 0) / I) *
        (cubicA 0 0 I + cubicOmega * cexp (2 * I * ((0 : ℂ) + 0)) * cubicC 0 0 I +
          cubicOmega ^ 2 * cexp (-2 * I * ((0 : ℂ) + 0)) * cubicC (-0) (-0) I) =
      3 * cubicC ((0 : ℂ) / I) ((0 : ℂ) / I) (-1 / I) := by
    rw [hrep]
    ring
  intro h
  have hinv : (-1 : ℂ) / I = I := by
    have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
    field_simp
    linear_combination -hI2
  have hne : cubicC ((0 : ℂ) / I) ((0 : ℂ) / I) (-1 / I) ≠ 0 := by
    simpa [hinv] using cubicC_zero_I_ne_zero
  rw [hrhs_eq] at h
  have h2 : (2 : ℂ) * cubicC ((0 : ℂ) / I) ((0 : ℂ) / I) (-1 / I) = 0 := by linear_combination -h
  exact mul_ne_zero two_ne_zero hne h2

/-- Intended-domain joint non-vacuity witness showing that all standing assumptions ($m, n \ge 1$,
$\mathrm{Im}\,\tau > 0$, $\sum_{j=1}^n y_j = 0$, $x, y, z \in \mathbb{C}$) are simultaneously
satisfied on a non-degenerate point $\tau = 1 + 2i \in \mathbb{H}$ with $(m, n) = (2, 3)$, where
every main identity of the paper holds jointly and nontrivially. -/
theorem intended_domain_joint_witness :
    let τ : ℂ := 1 + 2 * I
    let z : ℂ := 1 / 5 - I / 7
    let x : ℂ := 1 / 3 + I / 5
    let y : ℂ := -1 / 4 + I / 6
    let yvec : Fin 3 → ℂ := ![x, y, -x - y]
    0 < τ.im ∧ (∑ j : Fin 3, yvec j = 0) ∧
      (∑ k ∈ Finset.range (2 * 3),
        ∏ j : Fin 3, theta3 (z + yvec j + (k : ℂ) * π / ((2 : ℂ) * (3 : ℂ))) τ =
          chanLiuG 2 3 yvec τ * theta3 ((2 : ℂ) * (3 : ℂ) * z) ((2 : ℂ) ^ 2 * (3 : ℂ) * τ)) ∧
      chanLiuF 2 3 yvec τ = chanLiuFSeries 2 3 yvec τ ∧
      chanLiuG 1 3 yvec τ = 3 * cubicA x y τ := by
  intro τ z x y yvec
  have hτ : 0 < τ.im := by simp [τ]
  have hy : ∑ j : Fin 3, yvec j = 0 := by
    simp only [yvec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  refine ⟨hτ, hy, ?_, ?_, ?_⟩
  · exact chan_liu_circular_summation 2 3 (by decide) (by decide) hτ z yvec hy
  · exact chanLiuF_eq_chanLiuFSeries 2 3 (by decide) (by decide) hτ yvec hy
  · exact chanLiuG_one_three_eq_three_mul_cubicA hτ x y

end Proposition33AndWitnesses

end Papers.arxiv_1202_1869

end
