/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# $\theta(\hat{x}, \hat{p})$ Parameters, $q$-Heisenberg Equivalence, and Uncertainty Bounds

Formalization of Section 1 and the algebraic/parameter core of Section 2 of M. N. Hounkonnou,
D. Ousmane Samary, E. Baloïtcha, and S. Arjika, *$\theta(\hat{x}, \hat{p})$-deformation of the
harmonic oscillator in a $2D$-phase space* (`arXiv:1211.0308v1`,
`main.tex`, lines 207–280 and 336–356).

## Main declarations

* `Papers.arxiv_1211_0308.qParam`, `Papers.arxiv_1211_0308.mAlpha`,
  `Papers.arxiv_1211_0308.mBeta`: $q(\alpha, \beta)$ and rescaling factors $m_\alpha, m_\beta$,
  positivity/range lemmas on $\alpha, \beta > 0, \alpha\beta < 1$, boundary collapse at
  $\alpha\beta = 1$, and disproofs for $\alpha\beta > 1$ (`erratum1_witness_two_two`).
* `Papers.arxiv_1211_0308.bOfXP`, `Papers.arxiv_1211_0308.bDagOfXP`,
  `Papers.arxiv_1211_0308.xOfB`, `Papers.arxiv_1211_0308.pOfB`,
  `Papers.arxiv_1211_0308.qHeisenberg_iff_thetaComm`,
  `Papers.arxiv_1211_0308.thetaComm_xOfB_pOfB_iff`: exact equivalence between
  $[\hat{x}, \hat{p}] = i(1 + \alpha\hat{x}^2 + \beta\hat{p}^2)$ and
  $\hat{b}\hat{b}^\dagger - q\hat{b}^\dagger\hat{b} = 1$ in any associative $\mathbb{C}$-algebra.
* `Papers.arxiv_1211_0308.theta_uncertainty_strong`,
  `Papers.arxiv_1211_0308.theta_uncertainty`, `Papers.arxiv_1211_0308.kempf_uncertainty`,
  `Papers.arxiv_1211_0308.theta_min_pos_uncertainty`,
  `Papers.arxiv_1211_0308.theta_min_mom_uncertainty`,
  `Papers.arxiv_1211_0308.kempf_min_pos_uncertainty`,
  `Papers.arxiv_1211_0308.not_theta_uncertainty_of_one_le_mul`: $\theta$-deformed and Kempf
  uncertainty inequalities, minimal uncertainties, and impossibility at $\alpha\beta \ge 1$ built
  on `QuantumInformation.{stdDev, expectationValue, IsNormalizedState,
  heisenberg_stdDev_uncertainty}` and `LinearMap.IsSymmetric`.

## Source correspondence

Corresponds to `main.tex`:
* `\label{sos0}` (lines 209–217): `qHeisenberg_iff_thetaComm`.
* `\label{sosb}` (lines 218–222): `theta_uncertainty`, `theta_min_pos_uncertainty`,
  `theta_min_mom_uncertainty`, `not_theta_uncertainty_of_one_le_mul`.
* `\label{conard}` / `\label{ucr}` (lines 227–234): `kempf_uncertainty`,
  `kempf_min_pos_uncertainty`.
* `\label{comr}` (lines 341–356): `qParam`, `mAlpha`, `mBeta`, `bOfXP`, `bDagOfXP`,
  `xOfB`, `pOfB`, `qHeisenberg_iff_thetaComm`, `thetaComm_xOfB_pOfB_iff`.

## Formalization Notes

1. **Omitted parameter constraint $\alpha\beta < 1$ (Sections 1 and 2, lines 217–222, 349–356)**:
   At $\alpha\beta = 1$, $1 - \sqrt{\alpha\beta} = 0$ and $m_\alpha = m_\beta = 0$; for
   $\alpha\beta > 1$ (e.g. $\alpha = \beta = 2$), $q < -1 < 1$ and the radicands of $m_\alpha$,
   $m_\beta$ are strictly negative (`qParam_lt_neg_one_of_one_lt_mul`,
   `mAlpha_radicand_neg_of_one_lt_mul`, `erratum1_witness_two_two`); for all $\alpha, \beta > 0$
   with $\alpha\beta \ge 1$, no nonnegative $(\Delta\hat{x}, \Delta\hat{p})$ satisfies
   `\label{sosb}` (`not_theta_uncertainty_of_one_le_mul`).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_1211_0308

/-! ### Section 1: Deformation parameters $q$, $m_\alpha$, and $m_\beta$ -/

section Parameters

/-- The $q$-deformation parameter $q(\alpha, \beta) = (1 + \sqrt{\alpha\beta}) /
(1 - \sqrt{\alpha\beta})$. -/
def qParam (α β : ℝ) : ℝ := (1 + Real.sqrt (α * β)) / (1 - Real.sqrt (α * β))

lemma qParam_def (α β : ℝ) :
    qParam α β = (1 + Real.sqrt (α * β)) / (1 - Real.sqrt (α * β)) := by rfl

/-- The position rescaling factor $m_\alpha(\alpha, \beta) =
\sqrt{2\alpha (1 / \sqrt{\alpha\beta} - 1)}$. -/
def mAlpha (α β : ℝ) : ℝ := Real.sqrt (2 * α * (1 / Real.sqrt (α * β) - 1))

lemma mAlpha_def (α β : ℝ) :
    mAlpha α β = Real.sqrt (2 * α * (1 / Real.sqrt (α * β) - 1)) := by rfl

/-- The momentum rescaling factor $m_\beta(\alpha, \beta) =
\sqrt{2\beta (1 / \sqrt{\alpha\beta} - 1)}$. -/
def mBeta (α β : ℝ) : ℝ := Real.sqrt (2 * β * (1 / Real.sqrt (α * β) - 1))

lemma mBeta_def (α β : ℝ) :
    mBeta α β = Real.sqrt (2 * β * (1 / Real.sqrt (α * β) - 1)) := by rfl

private lemma one_sub_sqrt_mul_pos {α β : ℝ} (hαβ : α * β < 1) :
    0 < 1 - Real.sqrt (α * β) :=
  sub_pos.mpr (by rw [Real.sqrt_lt' zero_lt_one]; simpa using hαβ)

private lemma inv_sqrt_mul_sub_one_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    0 < 1 / Real.sqrt (α * β) - 1 := by
  rw [sub_pos, lt_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hα hβ)), one_mul,
    Real.sqrt_lt' zero_lt_one]
  simpa using hαβ

/-- On $\alpha > 0$, $\beta > 0$, $\alpha\beta < 1$, we have $q(\alpha, \beta) > 1$. -/
theorem one_lt_qParam {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    1 < qParam α β := by
  rw [qParam_def, one_lt_div (one_sub_sqrt_mul_pos hαβ)]
  linarith [Real.sqrt_pos.mpr (mul_pos hα hβ)]

/-- On $\alpha > 0$, $\beta > 0$, $\alpha\beta < 1$, we have $q(\alpha, \beta) > 0$. -/
theorem qParam_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    0 < qParam α β := zero_lt_one.trans (one_lt_qParam hα hβ hαβ)

/-- On $\alpha > 0$, $\beta > 0$, $\alpha\beta < 1$, we have $q(\alpha, \beta) \ne 1$. -/
theorem qParam_ne_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    qParam α β ≠ 1 := (one_lt_qParam hα hβ hαβ).ne'

/-- Explicit formula $q - 1 = 2\sqrt{\alpha\beta} / (1 - \sqrt{\alpha\beta})$. -/
lemma qParam_sub_one {α β : ℝ} (hαβ : α * β < 1) :
    qParam α β - 1 = 2 * Real.sqrt (α * β) / (1 - Real.sqrt (α * β)) := by
  have hden : 1 - Real.sqrt (α * β) ≠ 0 := (one_sub_sqrt_mul_pos hαβ).ne'
  rw [qParam_def]; field_simp [hden]; ring

/-- Explicit formula $q + 1 = 2 / (1 - \sqrt{\alpha\beta})$. -/
lemma qParam_add_one {α β : ℝ} (hαβ : α * β < 1) :
    qParam α β + 1 = 2 / (1 - Real.sqrt (α * β)) := by
  have hden : 1 - Real.sqrt (α * β) ≠ 0 := (one_sub_sqrt_mul_pos hαβ).ne'
  rw [qParam_def]; field_simp [hden]; ring

/-- Inverse parameter relation $(q - 1) / (q + 1) = \sqrt{\alpha\beta}$ on $\alpha\beta < 1$. -/
theorem qParam_sub_one_div_add_one {α β : ℝ} (hαβ : α * β < 1) :
    (qParam α β - 1) / (qParam α β + 1) = Real.sqrt (α * β) := by
  have hden : 1 - Real.sqrt (α * β) ≠ 0 := (one_sub_sqrt_mul_pos hαβ).ne'
  rw [qParam_sub_one hαβ, qParam_add_one hαβ]; field_simp [hden]

/-- Positivity $m_\alpha(\alpha, \beta) > 0$ on $\alpha > 0$, $\beta > 0$, $\alpha\beta < 1$. -/
theorem mAlpha_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    0 < mAlpha α β := by
  rw [mAlpha_def]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hα) (inv_sqrt_mul_sub_one_pos hα hβ hαβ))

/-- Positivity $m_\beta(\alpha, \beta) > 0$ on $\alpha > 0$, $\beta > 0$, $\alpha\beta < 1$. -/
theorem mBeta_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    0 < mBeta α β := by
  rw [mBeta_def]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hβ) (inv_sqrt_mul_sub_one_pos hα hβ hαβ))

/-- Square formula $m_\alpha^2 = 2\alpha(1 / \sqrt{\alpha\beta} - 1)$. -/
theorem mAlpha_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    mAlpha α β ^ 2 = 2 * α * (1 / Real.sqrt (α * β) - 1) := by
  rw [mAlpha_def]
  exact Real.sq_sqrt (mul_pos (mul_pos two_pos hα) (inv_sqrt_mul_sub_one_pos hα hβ hαβ)).le

/-- Square formula $m_\beta^2 = 2\beta(1 / \sqrt{\alpha\beta} - 1)$. -/
theorem mBeta_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    mBeta α β ^ 2 = 2 * β * (1 / Real.sqrt (α * β) - 1) := by
  rw [mBeta_def]
  exact Real.sq_sqrt (mul_pos (mul_pos two_pos hβ) (inv_sqrt_mul_sub_one_pos hα hβ hαβ)).le

/-- Product formula $m_\alpha m_\beta = 2(1 - \sqrt{\alpha\beta})$ on the admissible domain. -/
theorem mAlpha_mul_mBeta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    mAlpha α β * mBeta α β = 2 * (1 - Real.sqrt (α * β)) := by
  have hs : Real.sqrt (α * β) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hα hβ)).ne'
  have hsq : (mAlpha α β * mBeta α β) ^ 2 = (2 * (1 - Real.sqrt (α * β))) ^ 2 := by
    rw [mul_pow, mAlpha_sq hα hβ hαβ, mBeta_sq hα hβ hαβ]
    have hαβ_sq : Real.sqrt (α * β) ^ 2 = α * β := Real.sq_sqrt (mul_pos hα hβ).le
    field_simp [hs]; nlinarith [hαβ_sq]
  have h1 : 0 ≤ mAlpha α β * mBeta α β :=
    (mul_pos (mAlpha_pos hα hβ hαβ) (mBeta_pos hα hβ hαβ)).le
  have h2 : 0 ≤ 2 * (1 - Real.sqrt (α * β)) := (mul_pos two_pos (one_sub_sqrt_mul_pos hαβ)).le
  nlinarith [sq_abs (mAlpha α β * mBeta α β), sq_abs (2 * (1 - Real.sqrt (α * β)))]

/-- Ratio identity $m_\alpha^2 / m_\beta^2 = \alpha / \beta$ on the admissible domain. -/
theorem mAlpha_sq_div_mBeta_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    mAlpha α β ^ 2 / mBeta α β ^ 2 = α / β := by
  rw [mAlpha_sq hα hβ hαβ, mBeta_sq hα hβ hαβ]
  have hne : 1 / Real.sqrt (α * β) - 1 ≠ 0 := (inv_sqrt_mul_sub_one_pos hα hβ hαβ).ne'
  have h1s : 1 - Real.sqrt (α * β) ≠ 0 := (one_sub_sqrt_mul_pos hαβ).ne'
  field_simp [hne, h1s, hβ.ne']

/-- Parameter identity $m_\alpha^2 = 4\alpha / (q - 1)$ on the admissible domain. -/
theorem mAlpha_sq_eq_four_mul_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    mAlpha α β ^ 2 = 4 * α / (qParam α β - 1) := by
  have hs : Real.sqrt (α * β) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hα hβ)).ne'
  have h1s : 1 - Real.sqrt (α * β) ≠ 0 := (one_sub_sqrt_mul_pos hαβ).ne'
  rw [mAlpha_sq hα hβ hαβ, qParam_sub_one hαβ]; field_simp [hs, h1s]; ring

/-- Parameter identity $m_\beta^2 = 4\beta / (q - 1)$ on the admissible domain. -/
theorem mBeta_sq_eq_four_mul_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    mBeta α β ^ 2 = 4 * β / (qParam α β - 1) := by
  have hs : Real.sqrt (α * β) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hα hβ)).ne'
  have h1s : 1 - Real.sqrt (α * β) ≠ 0 := (one_sub_sqrt_mul_pos hαβ).ne'
  rw [mBeta_sq hα hβ hαβ, qParam_sub_one hαβ]; field_simp [hs, h1s]; ring

/-- Coefficient identity $(1 - q) m_\alpha^2 / 4 = -\alpha$ on the admissible domain. -/
theorem one_sub_qParam_mul_mAlpha_sq_div_four {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) : (1 - qParam α β) * mAlpha α β ^ 2 / 4 = -α := by
  have hq : qParam α β - 1 ≠ 0 := sub_ne_zero.mpr (qParam_ne_one hα hβ hαβ)
  rw [mAlpha_sq_eq_four_mul_div hα hβ hαβ]; field_simp [hq]; ring

/-- Coefficient identity $(1 - q) m_\beta^2 / 4 = -\beta$ on the admissible domain. -/
theorem one_sub_qParam_mul_mBeta_sq_div_four {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) : (1 - qParam α β) * mBeta α β ^ 2 / 4 = -β := by
  have hq : qParam α β - 1 ≠ 0 := sub_ne_zero.mpr (qParam_ne_one hα hβ hαβ)
  rw [mBeta_sq_eq_four_mul_div hα hβ hαβ]; field_simp [hq]; ring

/-- Coefficient identity $(1 + q) m_\alpha m_\beta / 4 = 1$ on the admissible domain. -/
theorem one_add_qParam_mul_mAlpha_mul_mBeta_div_four {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) : (1 + qParam α β) * (mAlpha α β * mBeta α β) / 4 = 1 := by
  have h1s : 1 - Real.sqrt (α * β) ≠ 0 := (one_sub_sqrt_mul_pos hαβ).ne'
  rw [add_comm 1 (qParam α β), qParam_add_one hαβ, mAlpha_mul_mBeta hα hβ hαβ]
  field_simp [h1s]; ring

/-- Boundary degeneracy at $\alpha\beta = 1$: $1 - \sqrt{\alpha\beta} = 0$ and
$m_\alpha = m_\beta = 0$. -/
theorem boundary_collapse_of_mul_eq_one {α β : ℝ} (hαβ : α * β = 1) :
    1 - Real.sqrt (α * β) = 0 ∧ mAlpha α β = 0 ∧ mBeta α β = 0 := by
  have hs : Real.sqrt (α * β) = 1 := by rw [hαβ, Real.sqrt_one]
  refine ⟨by rw [hs, sub_self], ?_, ?_⟩
  · rw [mAlpha_def, hs, div_one, sub_self, mul_zero, Real.sqrt_zero]
  · rw [mBeta_def, hs, div_one, sub_self, mul_zero, Real.sqrt_zero]

/-- When $\alpha\beta > 1$, the deformation parameter satisfies $q(\alpha, \beta) < -1$. -/
theorem qParam_lt_neg_one_of_one_lt_mul {α β : ℝ} (hαβ : 1 < α * β) :
    qParam α β < -1 := by
  have hs : 1 < Real.sqrt (α * β) := by rw [Real.lt_sqrt zero_le_one]; simpa using hαβ
  rw [qParam_def, div_lt_iff_of_neg (sub_neg.mpr hs)]; linarith

/-- When $\alpha\beta > 1$, we have $q(\alpha, \beta) < 1$. -/
theorem qParam_lt_one_of_one_lt_mul {α β : ℝ} (hαβ : 1 < α * β) :
    qParam α β < 1 := (qParam_lt_neg_one_of_one_lt_mul hαβ).trans (by norm_num)

/-- When $\alpha > 0$ and $\alpha\beta > 1$, the radicand of $m_\alpha$ is strictly negative. -/
theorem mAlpha_radicand_neg_of_one_lt_mul {α β : ℝ} (hα : 0 < α) (hαβ : 1 < α * β) :
    2 * α * (1 / Real.sqrt (α * β) - 1) < 0 := by
  have hs : 1 < Real.sqrt (α * β) := by rw [Real.lt_sqrt zero_le_one]; simpa using hαβ
  exact mul_neg_of_pos_of_neg (mul_pos two_pos hα)
    (sub_neg.mpr ((div_lt_one (zero_lt_one.trans hs)).mpr hs))

/-- When $\beta > 0$ and $\alpha\beta > 1$, the radicand of $m_\beta$ is strictly negative. -/
theorem mBeta_radicand_neg_of_one_lt_mul {α β : ℝ} (hβ : 0 < β) (hαβ : 1 < α * β) :
    2 * β * (1 / Real.sqrt (α * β) - 1) < 0 := by
  have hs : 1 < Real.sqrt (α * β) := by rw [Real.lt_sqrt zero_le_one]; simpa using hαβ
  exact mul_neg_of_pos_of_neg (mul_pos two_pos hβ)
    (sub_neg.mpr ((div_lt_one (zero_lt_one.trans hs)).mpr hs))

/-- Concrete witness at $\alpha = \beta = 2$: $q(2, 2) = -3 < 1$ and radicand $-2 < 0$ without
division by zero. -/
theorem erratum1_witness_two_two :
    (0 : ℝ) < 2 ∧ qParam 2 2 = -3 ∧ qParam 2 2 < 1 ∧
      2 * (2 : ℝ) * (1 / Real.sqrt (2 * 2) - 1) = -2 ∧
      2 * (2 : ℝ) * (1 / Real.sqrt (2 * 2) - 1) < 0 := by
  have hsqrt : Real.sqrt ((2 : ℝ) * 2) = 2 := by
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq : qParam 2 2 = -3 := by rw [qParam_def, hsqrt]; norm_num
  have hrad : 2 * (2 : ℝ) * (1 / Real.sqrt (2 * 2) - 1) = -2 := by rw [hsqrt]; norm_num
  exact ⟨by norm_num, hq, by linarith, hrad, by linarith⟩

end Parameters

/-! ### Section 2: Operator-algebraic reformulation in an associative $\mathbb{C}$-algebra -/

section AlgebraEquivalence

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The deformed annihilation element $\hat{b} = \frac{1}{2}(m_\alpha \hat{x} + i m_\beta \hat{p})$
in an associative $\mathbb{C}$-algebra `A`. -/
def bOfXP (α β : ℝ) (x p : A) : A :=
  (1 / 2 : ℂ) • ((mAlpha α β : ℂ) • x + Complex.I • ((mBeta α β : ℂ) • p))

lemma bOfXP_def (α β : ℝ) (x p : A) :
    bOfXP α β x p =
      (1 / 2 : ℂ) • ((mAlpha α β : ℂ) • x + Complex.I • ((mBeta α β : ℂ) • p)) := by rfl

/-- The deformed creation element $\hat{b}^\dagger =
\frac{1}{2}(m_\alpha \hat{x} - i m_\beta \hat{p})$ in an associative $\mathbb{C}$-algebra `A`. -/
def bDagOfXP (α β : ℝ) (x p : A) : A :=
  (1 / 2 : ℂ) • ((mAlpha α β : ℂ) • x - Complex.I • ((mBeta α β : ℂ) • p))

lemma bDagOfXP_def (α β : ℝ) (x p : A) :
    bDagOfXP α β x p =
      (1 / 2 : ℂ) • ((mAlpha α β : ℂ) • x - Complex.I • ((mBeta α β : ℂ) • p)) := by rfl

/-- Position element $\hat{x} = m_\alpha^{-1}(\hat{b}^\dagger + \hat{b})$. -/
def xOfB (α β : ℝ) (b bDag : A) : A := (mAlpha α β : ℂ)⁻¹ • (bDag + b)

lemma xOfB_def (α β : ℝ) (b bDag : A) :
    xOfB α β b bDag = (mAlpha α β : ℂ)⁻¹ • (bDag + b) := by rfl

/-- Momentum element $\hat{p} = i m_\beta^{-1}(\hat{b}^\dagger - \hat{b})$. -/
def pOfB (α β : ℝ) (b bDag : A) : A := (Complex.I * (mBeta α β : ℂ)⁻¹) • (bDag - b)

lemma pOfB_def (α β : ℝ) (b bDag : A) :
    pOfB α β b bDag = (Complex.I * (mBeta α β : ℂ)⁻¹) • (bDag - b) := by rfl

/-- Inverse recovery of $\hat{x}$: $m_\alpha^{-1}(\hat{b}^\dagger + \hat{b}) = \hat{x}$. -/
theorem x_eq_bDag_add_b {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (x p : A) :
    xOfB α β (bOfXP α β x p) (bDagOfXP α β x p) = x := by
  have hmα : (mAlpha α β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mAlpha_pos hα hβ hαβ).ne'
  rw [xOfB_def, bDagOfXP_def, bOfXP_def]
  have hc : (mAlpha α β : ℂ)⁻¹ * (1 / 2 : ℂ) * (mAlpha α β : ℂ) * 2 = 1 := by field_simp [hmα]
  calc
    (mAlpha α β : ℂ)⁻¹ •
        ((1 / 2 : ℂ) • ((mAlpha α β : ℂ) • x - Complex.I • (mBeta α β : ℂ) • p) +
          (1 / 2 : ℂ) • ((mAlpha α β : ℂ) • x + Complex.I • (mBeta α β : ℂ) • p))
        = ((mAlpha α β : ℂ)⁻¹ * (1 / 2 : ℂ) * (mAlpha α β : ℂ) * 2) • x := by module
    _ = x := by rw [hc, one_smul]

/-- Inverse recovery of $\hat{p}$: $i m_\beta^{-1}(\hat{b}^\dagger - \hat{b}) = \hat{p}$. -/
theorem p_eq_I_mul_bDag_sub_b {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (x p : A) : pOfB α β (bOfXP α β x p) (bDagOfXP α β x p) = p := by
  have hmβ : (mBeta α β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mBeta_pos hα hβ hαβ).ne'
  rw [pOfB_def, bDagOfXP_def, bOfXP_def]
  have hc :
      -((Complex.I * (mBeta α β : ℂ)⁻¹) * (1 / 2 : ℂ) * Complex.I * (mBeta α β : ℂ) * 2) = 1 := by
    calc _ = -(Complex.I * Complex.I) * ((mBeta α β : ℂ)⁻¹ * (mBeta α β : ℂ)) := by ring
      _ = 1 := by rw [Complex.I_mul_I, inv_mul_cancel₀ hmβ]; ring
  calc
    (Complex.I * (mBeta α β : ℂ)⁻¹) •
        ((1 / 2 : ℂ) • ((mAlpha α β : ℂ) • x - Complex.I • (mBeta α β : ℂ) • p) -
          (1 / 2 : ℂ) • ((mAlpha α β : ℂ) • x + Complex.I • (mBeta α β : ℂ) • p))
        = (-((Complex.I * (mBeta α β : ℂ)⁻¹) * (1 / 2 : ℂ) * Complex.I *
            (mBeta α β : ℂ) * 2)) • p := by module
    _ = p := by rw [hc, one_smul]

private lemma I_mul_mBeta_mul_I_mul_inv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    Complex.I * (mBeta α β : ℂ) * Complex.I * (mBeta α β : ℂ)⁻¹ = -1 := by
  have hmβ : (mBeta α β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mBeta_pos hα hβ hαβ).ne'
  calc _ = (Complex.I * Complex.I) * ((mBeta α β : ℂ) * (mBeta α β : ℂ)⁻¹) := by ring
    _ = -1 := by rw [Complex.I_mul_I, mul_inv_cancel₀ hmβ]; ring

/-- Forward recovery of $\hat{b}$ after applying `xOfB` and `pOfB`. -/
theorem bOfXP_xOfB_pOfB {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (b bDag : A) :
    bOfXP α β (xOfB α β b bDag) (pOfB α β b bDag) = b := by
  have hmα : (mAlpha α β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mAlpha_pos hα hβ hαβ).ne'
  rw [bOfXP_def, xOfB_def, pOfB_def, smul_smul, mul_inv_cancel₀ hmα, one_smul,
    smul_smul, smul_smul, ← mul_assoc, I_mul_mBeta_mul_I_mul_inv hα hβ hαβ]
  module

/-- Forward recovery of $\hat{b}^\dagger$ after applying `xOfB` and `pOfB`. -/
theorem bDagOfXP_xOfB_pOfB {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (b bDag : A) : bDagOfXP α β (xOfB α β b bDag) (pOfB α β b bDag) = bDag := by
  have hmα : (mAlpha α β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mAlpha_pos hα hβ hαβ).ne'
  rw [bDagOfXP_def, xOfB_def, pOfB_def, smul_smul, mul_inv_cancel₀ hmα, one_smul,
    smul_smul, smul_smul, ← mul_assoc, I_mul_mBeta_mul_I_mul_inv hα hβ hαβ]
  module

private lemma mul_add_sub_smul (a c : ℂ) (x p : A) :
    (a • x + c • p) * (a • x - c • p) =
      (a * a) • x ^ 2 - (c * c) • p ^ 2 - (a * c) • (x * p - p * x) := by
  simp only [add_mul, mul_sub, smul_mul_smul_comm, smul_sub, sq, mul_comm c a]; abel

private lemma mul_sub_add_smul (a c : ℂ) (x p : A) :
    (a • x - c • p) * (a • x + c • p) =
      (a * a) • x ^ 2 - (c * c) • p ^ 2 + (a * c) • (x * p - p * x) := by
  simp only [sub_mul, mul_add, smul_mul_smul_comm, smul_sub, sq, mul_comm c a]; abel

/-- Exact noncommutative expansion of $\hat{b}\hat{b}^\dagger - q\hat{b}^\dagger\hat{b}$ in terms
of $\hat{x}^2$, $\hat{p}^2$, and $[\hat{x}, \hat{p}]$ in an associative $\mathbb{C}$-algebra. -/
theorem bOfXP_mul_bDagOfXP_sub_qParam_smul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) (x p : A) :
    bOfXP α β x p * bDagOfXP α β x p -
        (qParam α β : ℂ) • (bDagOfXP α β x p * bOfXP α β x p) =
      -((α : ℂ) • x ^ 2) - (β : ℂ) • p ^ 2 - Complex.I • (x * p - p * x) := by
  let ma : ℂ := (mAlpha α β : ℂ)
  let mb : ℂ := (mBeta α β : ℂ)
  let q : ℂ := (qParam α β : ℂ)
  have hI2 : (Complex.I * mb) * (Complex.I * mb) = -(mb * mb) := by
    calc _ = (Complex.I * Complex.I) * (mb * mb) := by ring
      _ = -(mb * mb) := by rw [Complex.I_mul_I]; ring
  have h4 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
  have hcα : (1 / 4 : ℂ) * (1 - q) * (ma * ma) = -(α : ℂ) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (one_sub_qParam_mul_mAlpha_sq_div_four hα hβ hαβ)
    push_cast at h; calc _ = (1 - q) * ma ^ 2 / 4 := by ring
      _ = -(α : ℂ) := h
  have hcβ : (1 / 4 : ℂ) * (1 - q) * (mb * mb) = -(β : ℂ) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (one_sub_qParam_mul_mBeta_sq_div_four hα hβ hαβ)
    push_cast at h; calc _ = (1 - q) * mb ^ 2 / 4 := by ring
      _ = -(β : ℂ) := h
  have hcI : -((1 / 4 : ℂ) * (1 + q) * (ma * (Complex.I * mb))) = -Complex.I := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ))
      (one_add_qParam_mul_mAlpha_mul_mBeta_div_four hα hβ hαβ)
    push_cast at h; calc _ = -Complex.I * ((1 + q) * (ma * mb) / 4) := by ring
      _ = -Complex.I := by rw [h]; ring
  rw [bOfXP_def, bDagOfXP_def, smul_smul, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_add_sub_smul, mul_sub_add_smul, hI2, h4, neg_smul, sub_neg_eq_add]
  calc
    (1 / 4 : ℂ) • ((ma * ma) • x ^ 2 + (mb * mb) • p ^ 2 -
          (ma * (Complex.I * mb)) • (x * p - p * x)) -
        q • (1 / 4 : ℂ) • ((ma * ma) • x ^ 2 + (mb * mb) • p ^ 2 +
          (ma * (Complex.I * mb)) • (x * p - p * x))
        = ((1 / 4 : ℂ) * (1 - q) * (ma * ma)) • x ^ 2 +
          ((1 / 4 : ℂ) * (1 - q) * (mb * mb)) • p ^ 2 +
          (-((1 / 4 : ℂ) * (1 + q) * (ma * (Complex.I * mb)))) • (x * p - p * x) := by module
    _ = -((α : ℂ) • x ^ 2) - (β : ℂ) • p ^ 2 - Complex.I • (x * p - p * x) := by
      rw [hcα, hcβ, hcI]; module

/-- **Operator-algebraic equivalence.** In an associative $\mathbb{C}$-algebra `A`, for
$\alpha > 0, \beta > 0, \alpha\beta < 1$, $\hat{b}\hat{b}^\dagger - q\hat{b}^\dagger\hat{b} = 1$
holds if and only if $[\hat{x}, \hat{p}] = i(1 + \alpha \hat{x}^2 + \beta \hat{p}^2)$. -/
theorem qHeisenberg_iff_thetaComm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (x p : A) :
    bOfXP α β x p * bDagOfXP α β x p -
        (qParam α β : ℂ) • (bDagOfXP α β x p * bOfXP α β x p) = 1 ↔
      x * p - p * x = Complex.I • (1 + (α : ℂ) • x ^ 2 + (β : ℂ) • p ^ 2) := by
  rw [bOfXP_mul_bDagOfXP_sub_qParam_smul hα hβ hαβ]
  constructor
  · intro h
    have h1 : -(Complex.I • (x * p - p * x)) = 1 + (α : ℂ) • x ^ 2 + (β : ℂ) • p ^ 2 := by
      have h2 := congrArg (fun t : A ↦ t + (α : ℂ) • x ^ 2 + (β : ℂ) • p ^ 2) h
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h2
    have h3 := congrArg (fun t : A ↦ Complex.I • t) h1
    rwa [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at h3
  · intro h; rw [h, smul_smul, Complex.I_mul_I, neg_one_smul]; abel

/-- Dual form of `qHeisenberg_iff_thetaComm` in terms of `xOfB` and `pOfB`. -/
theorem thetaComm_xOfB_pOfB_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (b bDag : A) :
    xOfB α β b bDag * pOfB α β b bDag - pOfB α β b bDag * xOfB α β b bDag =
        Complex.I • (1 + (α : ℂ) • xOfB α β b bDag ^ 2 + (β : ℂ) • pOfB α β b bDag ^ 2) ↔
      b * bDag - (qParam α β : ℂ) • (bDag * b) = 1 := by
  have h := (qHeisenberg_iff_thetaComm hα hβ hαβ (xOfB α β b bDag) (pOfB α β b bDag)).symm
  rwa [bOfXP_xOfB_pOfB hα hβ hαβ, bDagOfXP_xOfB_pOfB hα hβ hαβ] at h

end AlgebraEquivalence

/-! ### Section 3: Deformed uncertainty relation and minimal uncertainties -/

section Uncertainty

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Strong deformed uncertainty inequality retaining $\langle X \rangle^2$ and
$\langle P \rangle^2$. -/
theorem theta_uncertainty_strong {X P : H →ₗ[ℂ] H} {α β : ℝ}
    (hX : X.IsSymmetric) (hP : P.IsSymmetric)
    {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    (hcomm : X (P ψ) - P (X ψ) =
      Complex.I • (ψ + (α : ℂ) • X (X ψ) + (β : ℂ) • P (P ψ))) :
    (1 / 2 : ℝ) *
        (1 + α * (QuantumInformation.stdDev X ψ ^ 2 +
            QuantumInformation.expectationValue X ψ ^ 2) +
          β * (QuantumInformation.stdDev P ψ ^ 2 +
            QuantumInformation.expectationValue P ψ ^ 2)) ≤
      QuantumInformation.stdDev X ψ * QuantumInformation.stdDev P ψ := by
  have hnorm1 : ⟪ψ, ψ⟫_ℂ = 1 := hψ.inner_self_eq_one
  have hEX2 :
      ⟪ψ, X (X ψ)⟫_ℂ = (QuantumInformation.expectationValue (X ∘ₗ X) ψ : ℂ) := by
    simpa [sq, mul_apply_eq_comp, LinearMap.comp_apply] using
      (QuantumInformation.coe_expectationValue_of_isSymmetric (hX.pow 2) ψ).symm
  have hEP2 :
      ⟪ψ, P (P ψ)⟫_ℂ = (QuantumInformation.expectationValue (P ∘ₗ P) ψ : ℂ) := by
    simpa [sq, mul_apply_eq_comp, LinearMap.comp_apply] using
      (QuantumInformation.coe_expectationValue_of_isSymmetric (hP.pow 2) ψ).symm
  have him :
      (⟪ψ, QuantumInformation.commutatorOp X P ψ⟫_ℂ).im =
        1 + α * QuantumInformation.expectationValue (X ∘ₗ X) ψ +
          β * QuantumInformation.expectationValue (P ∘ₗ P) ψ := by
    rw [QuantumInformation.commutatorOp_apply, hcomm, inner_smul_right, inner_add_right,
      inner_add_right, inner_smul_right, inner_smul_right, hnorm1, hEX2, hEP2]
    simp
  have hvX : QuantumInformation.expectationValue (X ∘ₗ X) ψ =
      QuantumInformation.stdDev X ψ ^ 2 + QuantumInformation.expectationValue X ψ ^ 2 := by
    have hv := hψ.variance_eq_expectationValue_comp_self_sub_sq hX
    rw [← QuantumInformation.stdDev_sq] at hv; linarith
  have hvP : QuantumInformation.expectationValue (P ∘ₗ P) ψ =
      QuantumInformation.stdDev P ψ ^ 2 + QuantumInformation.expectationValue P ψ ^ 2 := by
    have hv := hψ.variance_eq_expectationValue_comp_self_sub_sq hP
    rw [← QuantumInformation.stdDev_sq] at hv; linarith
  have hrob := QuantumInformation.heisenberg_stdDev_uncertainty (ψ := ψ) hX hP
  have hle : (⟪ψ, QuantumInformation.commutatorOp X P ψ⟫_ℂ).im ≤
      ‖⟪ψ, QuantumInformation.commutatorOp X P ψ⟫_ℂ‖ :=
    (le_abs_self _).trans (Complex.abs_im_le_norm _)
  rw [him, hvX, hvP] at hle; linarith

/-- **Deformed uncertainty relation**: for symmetric `X, P` satisfying
$[X, P]\psi = i(1 + \alpha X^2 + \beta P^2)\psi$ with $\alpha, \beta \ge 0$ on unit `ψ`,
$\Delta X \cdot \Delta P \ge \frac{1}{2}(1 + \alpha (\Delta X)^2 + \beta (\Delta P)^2)$. -/
theorem theta_uncertainty {X P : H →ₗ[ℂ] H} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hX : X.IsSymmetric) (hP : P.IsSymmetric)
    {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    (hcomm : X (P ψ) - P (X ψ) =
      Complex.I • (ψ + (α : ℂ) • X (X ψ) + (β : ℂ) • P (P ψ))) :
    (1 / 2 : ℝ) *
        (1 + α * QuantumInformation.stdDev X ψ ^ 2 + β * QuantumInformation.stdDev P ψ ^ 2) ≤
      QuantumInformation.stdDev X ψ * QuantumInformation.stdDev P ψ := by
  have hstrong := theta_uncertainty_strong hX hP hψ hcomm
  linarith [mul_nonneg hα (sq_nonneg (QuantumInformation.expectationValue X ψ)),
    mul_nonneg hβ (sq_nonneg (QuantumInformation.expectationValue P ψ))]

/-- **Kempf uncertainty relation** ($\alpha = 0$):
$\Delta X \cdot \Delta P \ge \frac{1}{2}(1 + \beta (\Delta P)^2)$. -/
theorem kempf_uncertainty {X P : H →ₗ[ℂ] H} {β : ℝ} (hβ : 0 ≤ β)
    (hX : X.IsSymmetric) (hP : P.IsSymmetric)
    {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    (hcomm : X (P ψ) - P (X ψ) = Complex.I • (ψ + (β : ℂ) • P (P ψ))) :
    (1 / 2 : ℝ) * (1 + β * QuantumInformation.stdDev P ψ ^ 2) ≤
      QuantumInformation.stdDev X ψ * QuantumInformation.stdDev P ψ := by
  have hcomm' : X (P ψ) - P (X ψ) =
      Complex.I • (ψ + ((0 : ℝ) : ℂ) • X (X ψ) + (β : ℂ) • P (P ψ)) := by simpa using hcomm
  simpa using theta_uncertainty le_rfl hβ hX hP hψ hcomm'

/-- Real-algebraic minimal position uncertainty: $\sqrt{\beta / (1 - \alpha\beta)} \le dx$. -/
theorem min_pos_uncertainty_of_theta_uncertainty {α β dx dp : ℝ} (hβ : 0 < β)
    (hαβ : α * β < 1) (hdx : 0 ≤ dx)
    (hunc : (1 / 2 : ℝ) * (1 + α * dx ^ 2 + β * dp ^ 2) ≤ dx * dp) :
    Real.sqrt (β / (1 - α * β)) ≤ dx := by
  have hsq : β ≤ (1 - α * β) * dx ^ 2 := by
    have hid : 2 * β * ((1 / 2 : ℝ) * (1 + α * dx ^ 2 + β * dp ^ 2) - dx * dp) =
        (β * dp - dx) ^ 2 + β - (1 - α * β) * dx ^ 2 := by ring
    have hle : 2 * β * ((1 / 2 : ℝ) * (1 + α * dx ^ 2 + β * dp ^ 2) - dx * dp) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos hβ).le (sub_nonpos.mpr hunc)
    nlinarith [sq_nonneg (β * dp - dx), hid]
  calc Real.sqrt (β / (1 - α * β)) ≤ Real.sqrt (dx ^ 2) :=
        Real.sqrt_le_sqrt ((div_le_iff₀' (sub_pos.mpr hαβ)).mpr hsq)
    _ = dx := Real.sqrt_sq hdx

/-- Real-algebraic minimal momentum uncertainty: $\sqrt{\alpha / (1 - \alpha\beta)} \le dp$. -/
theorem min_mom_uncertainty_of_theta_uncertainty {α β dx dp : ℝ} (hα : 0 < α)
    (hαβ : α * β < 1) (hdp : 0 ≤ dp)
    (hunc : (1 / 2 : ℝ) * (1 + α * dx ^ 2 + β * dp ^ 2) ≤ dx * dp) :
    Real.sqrt (α / (1 - α * β)) ≤ dp := by
  have hunc' : (1 / 2 : ℝ) * (1 + β * dp ^ 2 + α * dx ^ 2) ≤ dp * dx := by linarith
  simpa [mul_comm β α] using
    min_pos_uncertainty_of_theta_uncertainty hα (by rwa [mul_comm]) hdp hunc'

/-- Minimal position uncertainty $\Delta X \ge \sqrt{\beta / (1 - \alpha\beta)}$. -/
theorem theta_min_pos_uncertainty {X P : H →ₗ[ℂ] H} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α * β < 1)
    (hX : X.IsSymmetric) (hP : P.IsSymmetric)
    {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    (hcomm : X (P ψ) - P (X ψ) =
      Complex.I • (ψ + (α : ℂ) • X (X ψ) + (β : ℂ) • P (P ψ))) :
    Real.sqrt (β / (1 - α * β)) ≤ QuantumInformation.stdDev X ψ :=
  min_pos_uncertainty_of_theta_uncertainty hβ hαβ (QuantumInformation.stdDev_nonneg X ψ)
    (theta_uncertainty hα hβ.le hX hP hψ hcomm)

/-- Minimal momentum uncertainty $\Delta P \ge \sqrt{\alpha / (1 - \alpha\beta)}$. -/
theorem theta_min_mom_uncertainty {X P : H →ₗ[ℂ] H} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hαβ : α * β < 1)
    (hX : X.IsSymmetric) (hP : P.IsSymmetric)
    {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    (hcomm : X (P ψ) - P (X ψ) =
      Complex.I • (ψ + (α : ℂ) • X (X ψ) + (β : ℂ) • P (P ψ))) :
    Real.sqrt (α / (1 - α * β)) ≤ QuantumInformation.stdDev P ψ :=
  min_mom_uncertainty_of_theta_uncertainty hα hαβ (QuantumInformation.stdDev_nonneg P ψ)
    (theta_uncertainty hα.le hβ hX hP hψ hcomm)

/-- Minimal position uncertainty $\Delta X \ge \sqrt{\beta}$ in Kempf's $\alpha = 0$ model. -/
theorem kempf_min_pos_uncertainty {X P : H →ₗ[ℂ] H} {β : ℝ} (hβ : 0 < β)
    (hX : X.IsSymmetric) (hP : P.IsSymmetric)
    {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    (hcomm : X (P ψ) - P (X ψ) = Complex.I • (ψ + (β : ℂ) • P (P ψ))) :
    Real.sqrt β ≤ QuantumInformation.stdDev X ψ := by
  have hcomm' : X (P ψ) - P (X ψ) =
      Complex.I • (ψ + ((0 : ℝ) : ℂ) • X (X ψ) + (β : ℂ) • P (P ψ)) := by simpa using hcomm
  simpa using theta_min_pos_uncertainty le_rfl hβ (by norm_num) hX hP hψ hcomm'

/-- **Impossibility beyond $\alpha\beta < 1$**: when $\alpha, \beta > 0$ and $\alpha\beta \ge 1$,
no $dx, dp \ge 0$ satisfy $\frac{1}{2}(1 + \alpha\, dx^2 + \beta\, dp^2) \le dx\, dp$. -/
theorem not_theta_uncertainty_of_one_le_mul {α β dx dp : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : 1 ≤ α * β) (hdx : 0 ≤ dx) (hdp : 0 ≤ dp) :
    ¬ ((1 / 2 : ℝ) * (1 + α * dx ^ 2 + β * dp ^ 2) ≤ dx * dp) := by
  intro hunc
  have hsαβ : 1 ≤ Real.sqrt (α * β) := by
    rw [Real.le_sqrt zero_le_one (mul_pos hα hβ).le]; simpa using hαβ
  have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  have hid :
      (1 / 2 : ℝ) * (1 + α * dx ^ 2 + β * dp ^ 2) - dx * dp =
        1 / 2 + (1 / 2) * (Real.sqrt α * dx - Real.sqrt β * dp) ^ 2 +
          (Real.sqrt (α * β) - 1) * (dx * dp) := by
    rw [Real.sqrt_mul hα.le β]
    linear_combination (-(1 / 2) * dx ^ 2) * hsqα + (-(1 / 2) * dp ^ 2) * hsqβ
  have h1 : 0 ≤ (1 / 2 : ℝ) * (Real.sqrt α * dx - Real.sqrt β * dp) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have h2 : 0 ≤ (Real.sqrt (α * β) - 1) * (dx * dp) :=
    mul_nonneg (sub_nonneg.mpr hsαβ) (mul_nonneg hdx hdp)
  linarith

end Uncertainty

end Papers.arxiv_1211_0308

end

end
