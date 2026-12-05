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

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Jacobi Theta Functions and Multivariate Theta Series (`arXiv:1202.1869v1`, Section 1)

Classical Jacobi theta functions $\theta_k(z \mid \tau)$ ($k \in \{1, 2, 3, 4\}$) with parameter
$q = e^{2\pi i \tau}$ ($\mathrm{Im}\,\tau > 0$), bridging $\theta_3(z \mid \tau)$ directly to
Mathlib's `jacobiTheta₂`, together with periodicity, quasi-periodicity, Jacobi's imaginary
transformation, the $2$-dissection identity
$\theta_3(z \mid \tau) = \theta_3(2z \mid 4\tau) + \theta_2(2z \mid 4\tau)$, multivariate product
expansions, and constant-mode Fourier extraction on $[0, \pi]$.

## Main declarations

- `Papers.arxiv_1202_1869.theta1`, `Papers.arxiv_1202_1869.theta2`,
  `Papers.arxiv_1202_1869.theta3`, `Papers.arxiv_1202_1869.theta4`: the four classical Jacobi
  theta functions.
- `Papers.arxiv_1202_1869.theta3_eq_tsum`, `Papers.arxiv_1202_1869.hasSum_theta3`,
  `Papers.arxiv_1202_1869.summable_theta3_term`: bilateral series representation and absolute
  convergence of $\theta_3$.
- `Papers.arxiv_1202_1869.theta3_add_pi`, `Papers.arxiv_1202_1869.theta3_add_pi_mul_tau`,
  `Papers.arxiv_1202_1869.theta3_neg`, `Papers.arxiv_1202_1869.theta3_zero_ne_zero`,
  `Papers.arxiv_1202_1869.theta3_jacobi_imaginary`: elliptic and modular transformation laws
  for $\theta_3$.
- `Papers.arxiv_1202_1869.theta3_eq_theta3_add_theta2`: the $2$-dissection identity
  $\theta_3(z \mid \tau) = \theta_3(2z \mid 4\tau) + \theta_2(2z \mid 4\tau)$ used in Section 1 to
  refute Chan–Liu Eq. (1.10).
- `Papers.arxiv_1202_1869.prod_theta3_eq_tsum`,
  `Papers.arxiv_1202_1869.summable_multi_theta3`,
  `Papers.arxiv_1202_1869.integral_zero_pi_cexp_two_mul_int`,
  `Papers.arxiv_1202_1869.intervalIntegral_zero_pi_tsum_const_norm`,
  `Papers.arxiv_1202_1869.integral_zero_pi_theta3`: multivariate theta product expansion and
  Fourier constant-mode extraction on $[0, \pi]$.

## Source correspondence

- `main.tex` (`arXiv:1202.1869v1`):
  - Section 1, lines 86–110: definitions of $\theta_1, \theta_2, \theta_3, \theta_4$.
  - Section 1, lines 167–172: $2$-dissection identity for $\theta_3$.
-/

@[expose] public section

open Complex Real Filter Topology

namespace Papers.arxiv_1202_1869

section Definitions

/-- First classical Jacobi theta function
$\theta_1(z \mid \tau) = -i q^{1/8} \sum_{n \in \mathbb{Z}} (-1)^n q^{n(n+1)/2} e^{(2n+1)iz}$
where $q = e^{2\pi i \tau}$. -/
noncomputable def theta1 (z τ : ℂ) : ℂ :=
  -I * cexp (π * I * τ / 4) *
    ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1)) * τ +
      (2 * (n : ℂ) + 1) * I * z)

/-- Second classical Jacobi theta function
$\theta_2(z \mid \tau) = q^{1/8} \sum_{n \in \mathbb{Z}} q^{n(n+1)/2} e^{(2n+1)iz}$
where $q = e^{2\pi i \tau}$. -/
noncomputable def theta2 (z τ : ℂ) : ℂ :=
  cexp (π * I * τ / 4) *
    ∑' n : ℤ, cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1)) * τ + (2 * (n : ℂ) + 1) * I * z)

/-- Third classical Jacobi theta function
$\theta_3(z \mid \tau) = \sum_{n \in \mathbb{Z}} q^{n^2/2} e^{2niz}$
where $q = e^{2\pi i \tau}$, bridged directly to Mathlib's `jacobiTheta₂ (z / π) τ`. -/
noncomputable def theta3 (z τ : ℂ) : ℂ :=
  jacobiTheta₂ (z / π) τ

/-- Fourth classical Jacobi theta function
$\theta_4(z \mid \tau) = \sum_{n \in \mathbb{Z}} (-1)^n q^{n^2/2} e^{2niz}$
where $q = e^{2\pi i \tau}$. -/
noncomputable def theta4 (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * I * z)

/-- Definitional unfolding of `theta1`. -/
theorem theta1_def (z τ : ℂ) :
    theta1 z τ =
      -I * cexp (π * I * τ / 4) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1)) * τ +
          (2 * (n : ℂ) + 1) * I * z) :=
  rfl

/-- Definitional unfolding of `theta2`. -/
theorem theta2_def (z τ : ℂ) :
    theta2 z τ =
      cexp (π * I * τ / 4) *
        ∑' n : ℤ, cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1)) * τ + (2 * (n : ℂ) + 1) * I * z) :=
  rfl

/-- Definitional unfolding of `theta3`. -/
theorem theta3_def (z τ : ℂ) : theta3 z τ = jacobiTheta₂ (z / π) τ :=
  rfl

/-- Definitional unfolding of `theta4`. -/
theorem theta4_def (z τ : ℂ) :
    theta4 z τ =
      ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * I * z) :=
  rfl

end Definitions

section UpperHalfPlaneHelpers

/-- Scaling `τ` with `0 < τ.im` by positive natural numbers preserves `0 < im`. -/
theorem im_nat_sq_mul_nat_mul_pos (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (((m : ℂ) ^ 2 * (n : ℂ)) * τ).im := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show ((m : ℂ) ^ 2 * (n : ℂ)) * τ = (((m : ℝ) ^ 2 * (n : ℝ) : ℝ) : ℂ) * τ by
    push_cast; ring, Complex.im_ofReal_mul]
  positivity

/-- Modular inversion `τ ↦ -1 / τ` preserves the upper half-plane `0 < im`. -/
theorem im_neg_one_div_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hns : 0 < Complex.normSq τ := Complex.normSq_pos.mpr hτ0
  rw [neg_div, neg_im, one_div, inv_im, ← neg_div, neg_neg]
  exact div_pos hτ hns

/-- The real part of `-I * τ` equals `τ.im`. -/
private theorem neg_I_mul_re (τ : ℂ) : (-I * τ).re = τ.im := by
  simp

/-- When `0 < τ.im`, the quantity `-I * τ` is nonzero. -/
theorem neg_I_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : -I * τ ≠ 0 := by
  intro h
  have hre : (-I * τ).re = 0 := by rw [h, zero_re]
  rw [neg_I_mul_re] at hre
  linarith

end UpperHalfPlaneHelpers

section SeriesAndIdentities

private theorem pi_complex_ne_zero : (π : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

private theorem theta3_summand_eq (z τ : ℂ) (n : ℤ) :
    jacobiTheta₂_term n (z / π) τ =
      cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * I * z) := by
  rw [jacobiTheta₂_term]
  congr 1
  have hpi := pi_complex_ne_zero
  field_simp
  ring

private theorem theta2_inner_summand_eq (z τ : ℂ) (n : ℤ) :
    jacobiTheta₂_term n (z / π + τ / 2) τ =
      cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1)) * τ + 2 * (n : ℂ) * I * z) := by
  rw [jacobiTheta₂_term]
  congr 1
  have hpi := pi_complex_ne_zero
  field_simp
  ring

private theorem neg_one_pow_int_eq_cexp (n : ℤ) :
    (-1 : ℂ) ^ n = cexp (π * I * (n : ℂ)) := by
  rw [show π * I * (n : ℂ) = (n : ℂ) * (π * I) by ring, Complex.exp_int_mul,
    Complex.exp_pi_mul_I]

private theorem theta4_summand_eq (z τ : ℂ) (n : ℤ) :
    (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * I * z) =
      jacobiTheta₂_term n (z / π + 1 / 2) τ := by
  rw [neg_one_pow_int_eq_cexp, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  have hpi := pi_complex_ne_zero
  field_simp
  ring

/-- Series representation of $\theta_3(z \mid \tau) = \sum_{n \in \mathbb{Z}} q^{n^2/2} e^{2niz}$.
-/
theorem theta3_eq_tsum (z τ : ℂ) :
    theta3 z τ =
      ∑' n : ℤ, cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * I * z) := by
  rw [theta3_def, jacobiTheta₂]
  exact tsum_congr (theta3_summand_eq z τ)

/-- Absolute summability of the series defining $\theta_3(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_theta3_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ ↦ cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * I * z)) := by
  simpa only [← theta3_summand_eq z τ] using (summable_jacobiTheta₂_term_iff (z / π) τ).2 hτ

/-- `HasSum` witness for $\theta_3(z \mid \tau)$ when $\mathrm{Im}\,\tau > 0$. -/
theorem hasSum_theta3 (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * I * z))
      (theta3 z τ) := by
  rw [theta3_eq_tsum]
  exact (summable_theta3_term z hτ).hasSum

/-- Absolute summability of the series inside $\theta_2(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_theta2_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ ↦
      cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1)) * τ + (2 * (n : ℂ) + 1) * I * z)) := by
  have hs :=
    ((summable_jacobiTheta₂_term_iff (z / π + τ / 2) τ).2 hτ).mul_left (cexp (I * z))
  refine hs.congr fun n ↦ ?_
  rw [theta2_inner_summand_eq, ← Complex.exp_add]
  congr 1
  ring

/-- Absolute summability of the series defining $\theta_4(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_theta4_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ ↦
      (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * I * z)) := by
  simpa only [theta4_summand_eq z τ] using
    (summable_jacobiTheta₂_term_iff (z / π + 1 / 2) τ).2 hτ

/-- Relation
$\theta_2(z \mid \tau) = e^{\pi i \tau / 4 + iz} \theta_3(z + \pi\tau / 2 \mid \tau)$. -/
theorem theta2_eq_theta3 (z τ : ℂ) :
    theta2 z τ = cexp (π * I * τ / 4 + I * z) * theta3 (z + π * τ / 2) τ := by
  rw [theta2_def, theta3_def, jacobiTheta₂, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hpi := pi_complex_ne_zero
  field_simp
  ring

/-- Relation $\theta_4(z \mid \tau) = \theta_3(z + \pi / 2 \mid \tau)$. -/
theorem theta4_eq_theta3 (z τ : ℂ) : theta4 z τ = theta3 (z + π / 2) τ := by
  rw [theta4_def, theta3_def, jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  rw [theta4_summand_eq, jacobiTheta₂_term, jacobiTheta₂_term]
  congr 1
  have hpi := pi_complex_ne_zero
  field_simp

/-- Periodicity $\theta_3(z + \pi \mid \tau) = \theta_3(z \mid \tau)$. -/
@[simp]
theorem theta3_add_pi (z τ : ℂ) : theta3 (z + π) τ = theta3 z τ := by
  rw [theta3_def, theta3_def, add_div, div_self pi_complex_ne_zero, jacobiTheta₂_add_left]

/-- Quasi-periodicity
$\theta_3(z + \pi\tau \mid \tau) = e^{-\pi i \tau - 2iz} \theta_3(z \mid \tau)$. -/
theorem theta3_add_pi_mul_tau (z τ : ℂ) :
    theta3 (z + π * τ) τ = cexp (-π * I * τ - 2 * I * z) * theta3 z τ := by
  rw [theta3_def, theta3_def, add_div, mul_div_cancel_left₀ _ pi_complex_ne_zero,
    jacobiTheta₂_add_left']
  congr 2
  have hpi := pi_complex_ne_zero
  field_simp
  ring

/-- Evenness $\theta_3(-z \mid \tau) = \theta_3(z \mid \tau)$. -/
@[simp]
theorem theta3_neg (z τ : ℂ) : theta3 (-z) τ = theta3 z τ := by
  rw [theta3_def, theta3_def, neg_div, jacobiTheta₂_neg_left]

/-- At $z = 0$, $\theta_3(0 \mid \tau) = \theta(\tau)$ equals Mathlib's `jacobiTheta`. -/
theorem theta3_zero_eq_jacobiTheta (τ : ℂ) : theta3 0 τ = jacobiTheta τ := by
  rw [theta3_def, zero_div, jacobiTheta_eq_jacobiTheta₂]

/-- Nonvanishing of $\theta_3(0 \mid \tau)$ for every $\tau$ in the upper half-plane. -/
theorem theta3_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : theta3 0 τ ≠ 0 := by
  rw [theta3_zero_eq_jacobiTheta]
  exact jacobiTheta_ne_zero hτ

/-- Jacobi's imaginary transformation for $\theta_3$:
$\theta_3(z \mid \tau)
  = (-i\tau)^{-1/2} e^{-\frac{iz^2}{\pi\tau}} \theta_3(z/\tau \mid -1/\tau)$. -/
theorem theta3_jacobi_imaginary (z τ : ℂ) :
    theta3 z τ =
      1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (-I * z ^ 2 / (π * τ)) *
        theta3 (z / τ) (-1 / τ) := by
  rw [theta3_def, theta3_def, jacobiTheta₂_functional_equation (z / π) τ]
  congr 1
  · congr 2
    have hpi := pi_complex_ne_zero
    field_simp
  · congr 1
    ring

private def boolProdIntEquiv : Bool × ℤ ≃ ℤ where
  toFun p := if p.1 then 2 * p.2 else 2 * p.2 + 1
  invFun n := (decide (n % 2 = 0), n / 2)
  left_inv
    | (true, q) => by simp
    | (false, q) => by
      dsimp only
      have hmod : decide ((2 * q + 1) % 2 = 0) = false := decide_eq_false (by omega)
      simp only [hmod, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
      omega
  right_inv n := by
    dsimp only
    by_cases h : n % 2 = 0
    · simp only [h, decide_true, ↓reduceIte]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

/-- The $2$-dissection identity
$\theta_3(z \mid \tau) = \theta_3(2z \mid 4\tau) + \theta_2(2z \mid 4\tau)$ for
$\mathrm{Im}\,\tau > 0$ and $z \in \mathbb{C}$. -/
theorem theta3_eq_theta3_add_theta2 (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 z τ = theta3 (2 * z) (4 * τ) + theta2 (2 * z) (4 * τ) := by
  rw [theta3_eq_tsum]
  let f : ℤ → ℂ := fun n ↦ cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * I * z)
  have hf_sum : Summable f := summable_theta3_term z hτ
  have hsum : Summable (fun p : Bool × ℤ ↦ f (boolProdIntEquiv p)) :=
    boolProdIntEquiv.summable_iff.mpr hf_sum
  change ∑' n : ℤ, f n = _
  rw [← boolProdIntEquiv.tsum_eq, hsum.tsum_prod, tsum_fintype, Fintype.sum_bool]
  congr 1
  · rw [theta3_eq_tsum]
    refine tsum_congr fun q ↦ ?_
    dsimp [f, boolProdIntEquiv]
    congr 1
    push_cast
    ring
  · rw [theta2_def, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    dsimp [f, boolProdIntEquiv]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

end SeriesAndIdentities

section MultivariateAndFourier

private lemma summable_pi_fintype_of_nonneg :
    ∀ {n : ℕ} {f : Fin n → ℤ → ℝ}, (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable (fun r : Fin n → ℤ ↦ ∏ j, f j (r j))
  | 0, _, _, _ => Summable.of_finite
  | n + 1, f, hnn, hsum => by
    have ih := summable_pi_fintype_of_nonneg (n := n) (f := fun j : Fin n ↦ f j.succ)
      (fun j k ↦ hnn j.succ k) (fun j ↦ hsum j.succ)
    have hprod :
        Summable (fun p : ℤ × (Fin n → ℤ) ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) :=
      summable_prod_of_nonneg
        (fun ⟨k, r⟩ ↦ mul_nonneg (hnn 0 k) (Finset.prod_nonneg fun j _ ↦ hnn j.succ (r j))) |>.mpr
        ⟨fun k ↦ ih.mul_left (f 0 k), by simp_rw [tsum_mul_left]; exact (hsum 0).mul_right _⟩
    exact (((Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)).symm.summable_iff.mpr hprod).congr fun r ↦
      by simp [Fin.prod_univ_succ, Fin.consEquiv, Fin.tail])

private lemma prod_tsum_pi_fintype :
    ∀ {n : ℕ} {f : Fin n → ℤ → ℂ}, (∀ j, Summable fun k ↦ ‖f j k‖) →
      (∏ j : Fin n, ∑' k : ℤ, f j k) = ∑' r : Fin n → ℤ, ∏ j : Fin n, f j (r j)
  | 0, _, _ => by simp
  | n + 1, f, hsum => by
    have ih :=
      prod_tsum_pi_fintype (n := n) (f := fun j : Fin n ↦ f j.succ) (fun j ↦ hsum j.succ)
    have hpi : Summable (fun r : Fin n → ℤ ↦ ‖∏ j : Fin n, f j.succ (r j)‖) := by
      simp_rw [norm_prod]
      exact summable_pi_fintype_of_nonneg (n := n) (f := fun j k ↦ ‖f j.succ k‖)
        (fun _ _ ↦ norm_nonneg _) (fun j ↦ hsum j.succ)
    rw [Fin.prod_univ_succ, ih, tsum_mul_tsum_of_summable_norm (hsum 0) hpi]
    symm
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)).symm.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]

private lemma multi_theta3_exponent_eq {n : ℕ} (w : Fin n → ℂ) (A : ℂ) (r : Fin n → ℤ) :
    (∑ j : Fin n, (π * I * A * (r j : ℂ) ^ 2 + 2 * (r j : ℂ) * I * w j)) =
      π * I * A * ∑ j, (r j : ℂ) ^ 2 + 2 * I * ∑ j, w j * (r j : ℂ) := by
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Absolute summability of the multivariate quadratic exponential series over `Fin n → ℤ`
when `0 < A.im`. -/
theorem summable_multi_theta3 {n : ℕ} (w : Fin n → ℂ) {A : ℂ} (hA : 0 < A.im) :
    Summable (fun r : Fin n → ℤ ↦
      cexp (π * I * A * ∑ j, (r j : ℂ) ^ 2 + 2 * I * ∑ j, w j * (r j : ℂ))) := by
  have hpi : Summable (fun r : Fin n → ℤ ↦ ∏ j : Fin n,
      ‖cexp (π * I * A * (r j : ℂ) ^ 2 + 2 * (r j : ℂ) * I * w j)‖) :=
    summable_pi_fintype_of_nonneg (n := n)
      (f := fun j (k : ℤ) ↦ ‖cexp (π * I * A * (k : ℂ) ^ 2 + 2 * (k : ℂ) * I * w j)‖)
      (fun _ _ ↦ norm_nonneg _)
      (fun j ↦ (summable_theta3_term (w j) hA).norm.congr fun k ↦ by
        congr 2
        ring)
  refine hpi.of_norm_bounded fun r ↦ ?_
  rw [← norm_prod, ← Complex.exp_sum, multi_theta3_exponent_eq]

/-- Product of `n` values of $\theta_3(w_j \mid A)$ expanded as a multivariate lattice sum over
`Fin n → ℤ`. -/
theorem prod_theta3_eq_tsum {n : ℕ} (w : Fin n → ℂ) {A : ℂ} (hA : 0 < A.im) :
    (∏ j : Fin n, theta3 (w j) A) =
      ∑' r : Fin n → ℤ,
        cexp (π * I * A * ∑ j, (r j : ℂ) ^ 2 + 2 * I * ∑ j, w j * (r j : ℂ)) := by
  have hterm : ∀ j : Fin n, theta3 (w j) A =
      ∑' k : ℤ, cexp (π * I * A * (k : ℂ) ^ 2 + 2 * (k : ℂ) * I * w j) := by
    intro j
    rw [theta3_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    congr 1
    ring
  simp_rw [hterm]
  rw [prod_tsum_pi_fintype
      (f := fun j (k : ℤ) ↦ cexp (π * I * A * (k : ℂ) ^ 2 + 2 * (k : ℂ) * I * w j))
      (fun j ↦ (summable_theta3_term (w j) hA).norm.congr fun k ↦ by
        congr 2
        ring)]
  refine tsum_congr fun r ↦ ?_
  rw [← Complex.exp_sum, multi_theta3_exponent_eq]

/-- Orthogonality of $e^{2iMx}$ ($M \in \mathbb{Z}$) integrated over $x \in [0, \pi]$. -/
theorem integral_zero_pi_cexp_two_mul_int (M : ℤ) :
    ∫ x in (0 : ℝ)..π, cexp (2 * (M : ℂ) * I * (x : ℂ)) =
      if M = 0 then (π : ℂ) else 0 := by
  split_ifs with hM
  · subst hM
    simp
  · have hM0 : (2 * (M : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hM)) I_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) π,
        HasDerivAt (fun t : ℝ ↦ cexp (2 * (M : ℂ) * I * (t : ℂ)) / (2 * (M : ℂ) * I))
          (cexp (2 * (M : ℂ) * I * (x : ℂ))) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (M : ℂ) * I * (t : ℂ))
          (2 * (M : ℂ) * I) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * (M : ℂ) * I)
      convert (hlin.cexp).div_const (2 * (M : ℂ) * I) using 1
      field_simp
    have hint : IntervalIntegrable (fun t : ℝ ↦ cexp (2 * (M : ℂ) * I * (t : ℂ)))
        MeasureTheory.volume 0 π :=
      Continuous.intervalIntegrable (by fun_prop) 0 π
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hpi : cexp (2 * (M : ℂ) * I * (π : ℂ)) = 1 := by
      rw [show 2 * (M : ℂ) * I * (π : ℂ) = (M : ℂ) * (2 * π * I) by ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp [hpi]

/-- Interchanging `∫ x in (0 : ℝ)..π` with a countable `tsum` whose summand norms are independent
of `x`. -/
theorem intervalIntegral_zero_pi_tsum_const_norm {ι : Type*} [Countable ι] (f : ι → ℝ → ℂ)
    (hf_cont : ∀ i, Continuous (f i)) (u : ι → ℝ) (hu : Summable u)
    (hnorm : ∀ i x, ‖f i x‖ = u i) :
    ∫ x in (0 : ℝ)..π, ∑' i : ι, f i x = ∑' i : ι, ∫ x in (0 : ℝ)..π, f i x := by
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 π)
  have hfin : MeasureTheory.volume (Set.Ioc (0 : ℝ) π) < ⊤ := by simp
  have hint : ∀ i : ι, MeasureTheory.Integrable (f i) μ := by
    intro i
    refine (MeasureTheory.integrableOn_const (hs := hfin.ne) (C := u i)).mono'
      (hf_cont i).aestronglyMeasurable ?_
    filter_upwards with x
    exact (hnorm i x).le
  have hsum : Summable (fun i : ι ↦ ∫ x, ‖f i x‖ ∂μ) := by
    simp_rw [hnorm, MeasureTheory.integral_const, smul_eq_mul]
    exact hu.mul_left _
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum).symm

/-- Integral of $\theta_3(x \mid \tau)$ over one period $x \in [0, \pi]$ equals $\pi$. -/
theorem integral_zero_pi_theta3 {τ : ℂ} (hτ : 0 < τ.im) :
    ∫ x in (0 : ℝ)..π, theta3 (x : ℂ) τ = π := by
  have hf : (fun x : ℝ ↦ theta3 (x : ℂ) τ) =
      fun x : ℝ ↦ ∑' n : ℤ, cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * I * (x : ℂ)) := by
    ext x
    exact theta3_eq_tsum (x : ℂ) τ
  rw [hf]
  let f : ℤ → ℝ → ℂ := fun n x ↦
    cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * I * (x : ℂ))
  let u : ℤ → ℝ := fun n ↦ Real.exp (-π * τ.im * (n : ℝ) ^ 2)
  have hu : Summable u := by
    refine (summable_theta3_term 0 hτ).norm.congr fun n ↦ ?_
    rw [← theta3_summand_eq 0 τ n, norm_jacobiTheta₂_term, zero_div, zero_im, mul_zero, sub_zero]
    congr 1
    ring
  have hnorm : ∀ (n : ℤ) (x : ℝ), ‖f n x‖ = u n := fun n x ↦ by
    dsimp only [f, u]
    rw [← theta3_summand_eq (x : ℂ) τ n, norm_jacobiTheta₂_term]
    have hre : ((x : ℂ) / (π : ℂ)).im = 0 := by
      rw [← Complex.ofReal_div, Complex.ofReal_im]
    rw [hre, mul_zero, sub_zero]
    congr 1
    ring
  rw [intervalIntegral_zero_pi_tsum_const_norm f (fun n ↦ by fun_prop) u hu hnorm]
  have hterm : ∀ n : ℤ,
      (∫ x in (0 : ℝ)..π, f n x) = if n = 0 then (π : ℂ) else 0 := fun n ↦ by
    dsimp only [f]
    simp_rw [Complex.exp_add]
    rw [intervalIntegral.integral_const_mul, integral_zero_pi_cexp_two_mul_int]
    split_ifs with hn
    · subst hn; simp
    · simp
  simp_rw [hterm]
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn
    simp [hn]

end MultivariateAndFourier

end Papers.arxiv_1202_1869

end
