module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serkan Araci, Mehmet Acikgoz, and Jong Jin Seo, "A new family of q-analogue of Genocchi numbers
and polynomials of higher order", arXiv:1205.2854 (v1), https://arxiv.org/abs/1205.2854.
Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1205_2854.HigherOrderGenocchi
public import Papers.arxiv_1205_2854.HigherOrderQGenocchi
public import Papers.arxiv_1205_2854.MeromorphicGamma
public import Papers.arxiv_1205_2854.QCalculusFoundations

import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Analytic Bridges, Full $q$-Gamma Decomposition, and $q$-Hurwitz-Zeta Interpolation Extensions

This module completes the cross-module analytic and algebraic bridges for the formalization of
Serkan Araci, Mehmet Acikgoz, and Jong Jin Seo, *"A new family of $q$-analogue of Genocchi numbers
and polynomials of higher order"* (`arXiv:1205.2854v1`):

1. **Exact $q = 1$ and $q \to 1^-$ bridges for higher-order $q$-Genocchi families and
   Corollary 2.8**: identifies `qGenocchiGenSeries 1 α` with `higherGenocchiSeries α 0`,
   `higherQGenocchiNumber 1 α n` with `higherGenocchiNumber α n`, and
   `higherQGenocchiEval 1 α n x` with `Polynomial.aeval x (higherGenocchiPoly α n)`, yielding both
   $\lim_{q \to 1^-} G_{n,q}^{(\alpha)}(x) = G_n^{(\alpha)}(x)$ and the exact Rubin-operator limit
   $\lim_{q \to 1^-} \partial_q G_{n,q}^{(\alpha)}(x) = n G_{n-1}^{(\alpha)}(x)$ (`Corollary 2.8`).
2. **Analytic generating-series convergence for Eqs. (9) and (11)**: proves analyticity of
   $z \mapsto e_q(z c)$ on $\{\lVert (1 - q) z c \rVert < 1\}$, identifies the Taylor series of the
   generating kernels $([2]_q z / (e_q(z) + 1))^\alpha$ and
   $([2]_q z / (e_q(z) + 1))^\alpha e_q(z x)$ at $z = 0$ with `qGenocchiGenSeries q α` and
   `qGenocchiPolyGenSeries q α x`, and establishes absolute convergence on an open disk of positive
   radius around $0$ for every $\lVert q \rVert < 1$.
3. **Full meromorphic decomposition of $\Gamma_q(z)$ (Theorem 2.10)**: connects
   `QCalculusFoundations` and `MeromorphicGamma` by proving that the upper tail
   $z \mapsto \int_1^\infty t^{z-1} E_q(-q t)\,d_q t$ is entire whenever $0 < q < 1$ and
   $1 - q = q^k$ ($k \in \mathbb{Z}$), and that on $\{\mathrm{Re}(z) > 0\}$,
   $\Gamma_q(z) = \int_1^\infty t^{z-1} E_q(-q t)\,d_q t + \sum_{j=0}^\infty
   \frac{(-1)^j q^{\binom{j+1}{2}}}{[j]_q!} \frac{1}{[z + j]_q}$.
4. **Full-$n \in \mathbb{N}$ interpolation for `altHurwitzZeta`, `altMultipleHurwitzZeta`, and
   `qHurwitzZeta` (Definition 1 and Theorem 2.11)**: evaluates $\eta_H(0, x) = 1/2$ for every
   $x > 0$ via analytic continuation of the paired alternating Dirichlet series and a telescoping
   second-difference bound as $\sigma \to 0^+$, extending the negative-integer interpolation
   formulas to all $n \in \mathbb{N}$ (including $n = 0$).
5. **Counterexamples to the printed negative-integer $q$-Hurwitz-Zeta formula (Theorem 2.11) and
   classical $q \to 1^-$ recovery**: provides concrete counterexamples at
   $(q, x, \alpha) = (1/2, 1, 1)$ for $n = 1$ and $n = 2$, witnesses failure of
   $e_q(z_1 + z_2) = e_q(z_1) e_q(z_2)$ for commuting complex scalars at $q = 1/2$, and proves that
   both $\Im_q(-n, x : \alpha)$ and the printed right-hand side converge as $q \to 1^-$ to the same
   classical limit $G_{n+\alpha}^{(\alpha)}(x) / (\alpha! \binom{n+\alpha}{\alpha})$.

## Main declarations

- `Papers.arxiv_1205_2854.qGenocchiGenSeries_one_eq_higherGenocchiSeries`,
  `Papers.arxiv_1205_2854.higherQGenocchiNumber_one_left`,
  `Papers.arxiv_1205_2854.higherQGenocchiEval_one_left`,
  `Papers.arxiv_1205_2854.tendsto_higherQGenocchiEval_aeval_nhdsLT_one`,
  `Papers.arxiv_1205_2854.tendsto_rubinQDeriv_higherQGenocchiEval_eq_higherGenocchiPoly`.
- `Papers.arxiv_1205_2854.analyticOnNhd_qExp_mul`,
  `Papers.arxiv_1205_2854.exists_pos_radius_hasSum_higherQGenocchiNumber`,
  `Papers.arxiv_1205_2854.exists_pos_radius_hasSum_higherQGenocchiEval`.
- `Papers.arxiv_1205_2854.differentiable_jacksonIntegralFromOne_qExp₂`,
  `Papers.arxiv_1205_2854.qGamma_eq_jacksonIntegralFromOne_add_qMilicicSeries`.
- `Papers.arxiv_1205_2854.altHurwitzZeta_zero`,
  `Papers.arxiv_1205_2854.altHurwitzZeta_neg_nat_all`,
  `Papers.arxiv_1205_2854.altMultipleHurwitzZeta_neg_nat_all`,
  `Papers.arxiv_1205_2854.qHurwitzZeta_neg_nat_all`.
- `Papers.arxiv_1205_2854.not_qExp_add_comm_witness`,
  `Papers.arxiv_1205_2854.erratum_thm211_neg_one_counterexample`,
  `Papers.arxiv_1205_2854.higherQGenocchiEval_half_one_three_one_ne_zero`,
  `Papers.arxiv_1205_2854.erratum_thm211_neg_two_counterexample`,
  `Papers.arxiv_1205_2854.tendsto_qHurwitzZeta_neg_nat_nhdsLT_one`,
  `Papers.arxiv_1205_2854.tendsto_thm211_rhs_nhdsLT_one`,
  `Papers.arxiv_1205_2854.tendsto_qHurwitzZeta_sub_rhs_nhdsLT_one`.

## Source correspondence

- `main.tex` (`arXiv:1205.2854v1`, Section 2):
  - Eqs. (9) and (11) (lines 197--200, 231--247):
    `Papers.arxiv_1205_2854.analyticOnNhd_qExp_mul`,
    `Papers.arxiv_1205_2854.exists_pos_radius_hasSum_higherQGenocchiNumber`,
    `Papers.arxiv_1205_2854.exists_pos_radius_hasSum_higherQGenocchiEval`,
    `Papers.arxiv_1205_2854.qGenocchiGenSeries_one_eq_higherGenocchiSeries`,
    `Papers.arxiv_1205_2854.higherQGenocchiNumber_one_left`,
    `Papers.arxiv_1205_2854.higherQGenocchiEval_one_left`,
    `Papers.arxiv_1205_2854.tendsto_higherQGenocchiEval_aeval_nhdsLT_one`.
  - Corollary 2.8 (classical limit of Rubin's $q$-derivative, lines 507--526):
    `Papers.arxiv_1205_2854.tendsto_rubinQDeriv_higherQGenocchiEval_eq_higherGenocchiPoly`.
  - Theorem 2.10 (meromorphic decomposition of $\Gamma_q(z)$, lines 620--658):
    `Papers.arxiv_1205_2854.differentiable_jacksonIntegralFromOne_qExp₂`,
    `Papers.arxiv_1205_2854.qGamma_eq_jacksonIntegralFromOne_add_qMilicicSeries`.
  - Definition 1 and Theorem 2.11 ($q$-Hurwitz-Zeta negative-integer interpolation, $n = 0$
    extension, counterexamples, and classical $q \to 1^-$ recovery, lines 683--724):
    `Papers.arxiv_1205_2854.altHurwitzZeta_zero`,
    `Papers.arxiv_1205_2854.altHurwitzZeta_neg_nat_all`,
    `Papers.arxiv_1205_2854.altMultipleHurwitzZeta_neg_nat_all`,
    `Papers.arxiv_1205_2854.qHurwitzZeta_neg_nat_all`,
    `Papers.arxiv_1205_2854.not_qExp_add_comm_witness`,
    `Papers.arxiv_1205_2854.erratum_thm211_neg_one_counterexample`,
    `Papers.arxiv_1205_2854.higherQGenocchiEval_half_one_three_one_ne_zero`,
    `Papers.arxiv_1205_2854.erratum_thm211_neg_two_counterexample`,
    `Papers.arxiv_1205_2854.tendsto_qHurwitzZeta_neg_nat_nhdsLT_one`,
    `Papers.arxiv_1205_2854.tendsto_thm211_rhs_nhdsLT_one`,
    `Papers.arxiv_1205_2854.tendsto_qHurwitzZeta_sub_rhs_nhdsLT_one`.

## Implementation notes

- **`main.tex` (`arXiv:1205.2854v1`), Section 2, Definition 1 and Theorem 2.11 (lines 683--724)**:
  In the $q$-Mellin derivation on line 689, the expansion applies the addition identity
  $e_q(a + b) = e_q(a) e_q(b)$ to commuting scalar arguments, which fails for $q \ne 1$
  (`Papers.arxiv_1205_2854.not_qExp_add_comm_witness` at $q = 1/2$, $z_1 = z_2 = 1/2$). In the
  resulting negative-integer evaluation of Theorem 2.11 (lines 717--724), the printed formula
  $\Im_q(-n, x : \alpha) = q^{-n} G_{n+\alpha, q}^{(\alpha)}(x) / ([\alpha]_q!
  \binom{n+\alpha}{\alpha}_q)$ differs from the actual continuation
  $([2]_q / 2)^\alpha q^n G_{n+\alpha}^{(\alpha)}(x) / (\alpha! \binom{n+\alpha}{\alpha})$
  (which holds for all $n \in \mathbb{N}$ by `Papers.arxiv_1205_2854.qHurwitzZeta_neg_nat_all`)
  both in the sign of the exponent of $q$ (witnessed at $q = 1/2, x = 1, \alpha = 1, n = 1$ by
  `Papers.arxiv_1205_2854.erratum_thm211_neg_one_counterexample`) and in the polynomial factor
  itself: at $q = 1/2, x = 1, \alpha = 1, n = 2$, $\Im_{1/2}(-2, 1 : 1) = 0$ while
  $G_{3, 1/2}^{(1)}(1) \ne 0$ (`higherQGenocchiEval_half_one_three_one_ne_zero`,
  `Papers.arxiv_1205_2854.erratum_thm211_neg_two_counterexample`). Both sides converge to the same
  classical limit as $q \to 1^-$ (`Papers.arxiv_1205_2854.tendsto_qHurwitzZeta_sub_rhs_nhdsLT_one`).
-/

public section

namespace Papers.arxiv_1205_2854

open Filter Finset
open scoped Topology

/-! ### 1. Exact $q = 1$ and $q \to 1^-$ bridges to classical higher-order Genocchi polynomials -/

section ClassicalBridges

/-- At $q = 1$ over any field `K` with `[Algebra ℚ K]`, the higher-order $q$-Genocchi number
generating series `qGenocchiGenSeries 1 α` equals `higherGenocchiSeries α 0`. -/
theorem qGenocchiGenSeries_one_eq_higherGenocchiSeries {K : Type*} [Field K] [Algebra ℚ K]
    (α : ℕ) :
    qGenocchiGenSeries (1 : K) α = higherGenocchiSeries α (0 : K) := by
  have hinv : (formalQExp (1 : K) + 1)⁻¹ = expAddOneInv K := by
    apply (isUnit_exp_add_one K).mul_left_cancel
    rw [exp_add_one_mul_expAddOneInv, ← formalQExp_one_left, PowerSeries.mul_inv_cancel]
    rw [map_add, constantCoeff_formalQExp, map_one, one_add_one_eq_two]
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_zero (algebraMap ℚ K)]
    exact (algebraMap ℚ K).injective.ne (by norm_num : (2 : ℚ) ≠ 0)
  rw [qGenocchiGenSeries_def, higherGenocchiSeries_def, QAnalogue.qInt_one_left, Nat.cast_ofNat,
    hinv, PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one, mul_one,
    two_smul, map_ofNat, two_mul]

/-- At $q = 1$ over any field `K` with `[Algebra ℚ K]`, the higher-order $q$-Genocchi number
`higherQGenocchiNumber 1 α n` equals `algebraMap ℚ K (higherGenocchiNumber α n)`. -/
theorem higherQGenocchiNumber_one_left {K : Type*} [Field K] [Algebra ℚ K] (α n : ℕ) :
    higherQGenocchiNumber (1 : K) α n = algebraMap ℚ K (higherGenocchiNumber α n) := by
  rw [higherQGenocchiNumber_def, QAnalogue.qFactorial_one_left,
    qGenocchiGenSeries_one_eq_higherGenocchiSeries, coeff_higherGenocchiSeries,
    aeval_higherGenocchiPoly_zero, Algebra.smul_def, ← map_natCast (algebraMap ℚ K),
    ← mul_assoc, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    map_one, one_mul]

/-- At $q = 1$ over any field `K` with `[Algebra ℚ K]`, `higherQGenocchiEval 1 α n x` equals
`Polynomial.aeval x (higherGenocchiPoly α n)`. -/
theorem higherQGenocchiEval_one_left {K : Type*} [Field K] [Algebra ℚ K] (α n : ℕ) (x : K) :
    higherQGenocchiEval (1 : K) α n x = Polynomial.aeval x (higherGenocchiPoly α n) := by
  have hfac : ∀ k ≤ n, QAnalogue.qFactorial (1 : K) k ≠ 0 := fun k _ ↦ by
    rw [QAnalogue.qFactorial_one_left, ← map_natCast (algebraMap ℚ K), ← map_zero (algebraMap ℚ K)]
    exact (algebraMap ℚ K).injective.ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [higherQGenocchiEval_eq_sum hfac α x, aeval_higherGenocchiPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [QAnalogue.qBinom_one_left, higherQGenocchiNumber_one_left]
  ring

/-- Classical $q \to 1^-$ limit for higher-order $q$-Genocchi polynomials of any order $\alpha$:
$\lim_{q \to 1^-} G_{n,q}^{(\alpha)}(x) = G_n^{(\alpha)}(x)$. -/
theorem tendsto_higherQGenocchiEval_aeval_nhdsLT_one (α n : ℕ) (x : ℂ) :
    Tendsto (fun q : ℝ ↦ higherQGenocchiEval (q : ℂ) α n x)
      (𝓝[<] 1) (𝓝 (Polynomial.aeval x (higherGenocchiPoly α n))) := by
  simpa only [higherQGenocchiEval_one_left] using tendsto_higherQGenocchiEval_nhdsLT_one α n x

/-- Classical $q \to 1^-$ limit of Rubin's $q$-derivative on $G_{n,q}^{(\alpha)}(x)$ in terms of
the classical higher-order Genocchi polynomial: for any $\alpha, n \in \mathbb{N}$ and $x \ne 0$,
$\lim_{q \to 1^-} \partial_q G_{n,q}^{(\alpha)}(x) = n G_{n - 1}^{(\alpha)}(x)$. -/
theorem tendsto_rubinQDeriv_higherQGenocchiEval_eq_higherGenocchiPoly (α n : ℕ) {x : ℂ}
    (hx : x ≠ 0) :
    Tendsto (fun q : ℝ ↦ rubinQDeriv (q : ℂ) (fun t ↦ higherQGenocchiEval (q : ℂ) α n t) x)
      (𝓝[<] 1) (𝓝 ((n : ℂ) * Polynomial.aeval x (higherGenocchiPoly α (n - 1)))) := by
  simpa only [higherQGenocchiEval_one_left] using
    tendsto_rubinQDeriv_higherQGenocchiEval_nhdsLT_one α n hx

end ClassicalBridges

/-! ### 2. Analytic convergence of the higher-order $q$-Genocchi generating series -/

section AnalyticGeneratingSeries

/-- For $\lVert q \rVert < 1$ and $c \in \mathbb{C}$, the scaled Jackson $q$-exponential
$z \mapsto e_q(z c)$ is complex analytic on the open disk $\{z : \lVert (1 - q) (z c) \rVert < 1\}$.
-/
theorem analyticOnNhd_qExp_mul {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ qExp q (z * c)) {z : ℂ | ‖(1 - q) * (z * c)‖ < 1} := by
  have hopen : IsOpen {z : ℂ | ‖(1 - q) * (z * c)‖ < 1} :=
    isOpen_lt (continuous_norm.comp ((continuous_const.mul (continuous_id.mul continuous_const))))
      continuous_const
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro z hz
  have hev : (fun w : ℂ ↦ qExp q (w * c)) =ᶠ[𝓝 z]
      fun w : ℂ ↦ 1 / TauCeti.qPochhammerInf ((1 - q) * (w * c)) q := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact qExp_eq_inv_qPochhammerInf hq hw
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
  have hlin : Differentiable ℂ (fun w : ℂ ↦ (1 - q) * (w * c)) :=
    (differentiable_id.mul_const c).const_mul (1 - q)
  have hd : Differentiable ℂ (fun w : ℂ ↦ TauCeti.qPochhammerInf ((1 - q) * (w * c)) q) :=
    (TauCeti.differentiable_qPochhammerInf_left hq).comp hlin
  exact (differentiableAt_const 1).div (hd z)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz)

private lemma taylorSeries_qExp_mul_zero {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) :
    TauCeti.taylorSeries (fun z : ℂ ↦ qExp q (z * c)) 0 =
      PowerSeries.rescale c (formalQExp q) := by
  have h1q : 0 < ‖1 - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by simp [← h] at hq)
  let R : ℝ := (2 * ‖1 - q‖ * (‖c‖ + 1))⁻¹
  have hR_pos : 0 < R := by positivity
  have hbound : ∀ w : ℂ, ‖w‖ < R → ‖(1 - q) * (w * c)‖ < 1 := fun w hw ↦ by
    rw [norm_mul, norm_mul]
    have h1 : ‖w‖ * ‖c‖ ≤ R * (‖c‖ + 1) :=
      mul_le_mul hw.le (by linarith) (norm_nonneg c) hR_pos.le
    have h2 : ‖1 - q‖ * (‖w‖ * ‖c‖) ≤ ‖1 - q‖ * (R * (‖c‖ + 1)) :=
      mul_le_mul_of_nonneg_left h1 h1q.le
    have h3 : ‖1 - q‖ * (R * (‖c‖ + 1)) = 1 / 2 := by
      dsimp only [R]; field_simp [h1q.ne']
    linarith
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ c ^ n * (QAnalogue.qFactorial q n)⁻¹
  have hp : HasFPowerSeriesOnBall (fun z : ℂ ↦ qExp q (z * c)) p 0 (ENNReal.ofReal R) := by
    have hrad : ENNReal.ofReal R ≤ p.radius := by
      refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
      have hr_lt : (r : ℝ) < R :=
        (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp (ENNReal.ofReal_coe_nnreal ▸ hr)
      have hrc : ‖(1 - q) * ((r : ℂ) * c)‖ < 1 :=
        hbound (r : ℂ) (by rwa [Complex.norm_of_nonneg r.coe_nonneg])
      refine p.le_radius_of_summable_norm ((summable_norm_qExp_term hq hrc).congr fun n ↦ ?_)
      dsimp only [p]
      rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_pow, norm_mul, norm_mul,
        norm_pow, norm_inv, Complex.norm_of_nonneg r.coe_nonneg, mul_pow, div_eq_mul_inv]
      ring
    refine ⟨hrad, ENNReal.ofReal_pos.mpr hR_pos, fun {y} hy ↦ ?_⟩
    rw [zero_add]
    have hy_lt : ‖y‖ < R := by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff hR_pos] at hy
    have hyc : ‖(1 - q) * (y * c)‖ < 1 := hbound y hy_lt
    have hqexp := hasSum_qExp hq hyc
    rw [← qExp_eq_inv_qPochhammerInf hq hyc] at hqexp
    exact hqexp.congr_fun fun n ↦ by
      dsimp only [p]
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow, div_eq_mul_inv]
      ring
  ext n
  rw [hp.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    PowerSeries.coeff_rescale, coeff_formalQExp]

private lemma taylorSeries_qExp_zero {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.taylorSeries (qExp q) 0 = formalQExp q := by
  simpa only [mul_one, PowerSeries.rescale_one, RingHom.id_apply] using
    taylorSeries_qExp_mul_zero hq 1

private lemma analyticAt_qExp_zero {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ (qExp q) 0 := by
  have h := analyticOnNhd_qExp_mul hq 1 0 (by simp)
  simpa only [mul_one] using h

private lemma analyticAt_qGenocchiKernel_zero {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (QAnalogue.qInt q 2 * z / (qExp q z + 1)) ^ α) 0 := by
  have hden : AnalyticAt ℂ (fun z : ℂ ↦ qExp q z + 1) 0 :=
    (analyticAt_qExp_zero hq).add analyticAt_const
  have hden0 : qExp q 0 + 1 ≠ 0 := by rw [qExp_zero]; norm_num
  have hnum : AnalyticAt ℂ (fun z : ℂ ↦ QAnalogue.qInt q 2 * z) 0 :=
    analyticAt_const.mul analyticAt_id
  exact (hnum.div hden hden0).pow α

private lemma taylorSeries_qGenocchiKernel_zero {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) :
    TauCeti.taylorSeries (fun z : ℂ ↦ (QAnalogue.qInt q 2 * z / (qExp q z + 1)) ^ α) 0 =
      qGenocchiGenSeries q α := by
  have hden : AnalyticAt ℂ (fun z : ℂ ↦ qExp q z + 1) 0 :=
    (analyticAt_qExp_zero hq).add analyticAt_const
  have hden0 : qExp q 0 + 1 ≠ 0 := by rw [qExp_zero]; norm_num
  have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (qExp q z + 1)⁻¹) 0 := hden.inv hden0
  have hnum_an : AnalyticAt ℂ (fun z : ℂ ↦ QAnalogue.qInt q 2 * z) 0 :=
    analyticAt_const.mul analyticAt_id
  have hden_ts : TauCeti.taylorSeries (fun z : ℂ ↦ qExp q z + 1) 0 = formalQExp q + 1 := by
    change TauCeti.taylorSeries (qExp q + fun _ ↦ (1 : ℂ)) 0 = _
    rw [TauCeti.taylorSeries_add (analyticAt_qExp_zero hq) analyticAt_const,
      taylorSeries_qExp_zero hq, TauCeti.taylorSeries_const, map_one]
  have hinv_ts : TauCeti.taylorSeries (fun z : ℂ ↦ (qExp q z + 1)⁻¹) 0 = (formalQExp q + 1)⁻¹ := by
    apply (isUnit_formalQExp_add_one_of_charZero q).mul_left_cancel
    rw [← hden_ts, ← TauCeti.taylorSeries_mul hden hinv_an]
    have hev : ((fun z : ℂ ↦ qExp q z + 1) * (fun z : ℂ ↦ (qExp q z + 1)⁻¹)) =ᶠ[𝓝 (0 : ℂ)]
        fun _ ↦ (1 : ℂ) := by
      filter_upwards [hden.continuousAt.eventually_ne hden0] with z hz
      exact mul_inv_cancel₀ hz
    rw [TauCeti.taylorSeries_congr hev, TauCeti.taylorSeries_const, map_one, hden_ts,
      PowerSeries.mul_inv_cancel]
    rw [map_add, constantCoeff_formalQExp, map_one, one_add_one_eq_two]
    exact two_ne_zero
  have hnum_ts : TauCeti.taylorSeries (fun z : ℂ ↦ QAnalogue.qInt q 2 * z) 0 =
      PowerSeries.C (QAnalogue.qInt q 2) * PowerSeries.X := by
    have hfun : (fun z : ℂ ↦ QAnalogue.qInt q 2 * z) =
        (fun _ ↦ QAnalogue.qInt q 2) * (fun z : ℂ ↦ z - 0) :=
      funext fun z ↦ by simp
    have hsub : AnalyticAt ℂ (fun z : ℂ ↦ z - (0 : ℂ)) 0 := analyticAt_id.sub analyticAt_const
    rw [hfun, TauCeti.taylorSeries_mul analyticAt_const hsub, TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_sub_const]
  have hbase_ts : TauCeti.taylorSeries (fun z : ℂ ↦ QAnalogue.qInt q 2 * z / (qExp q z + 1)) 0 =
      PowerSeries.C (QAnalogue.qInt q 2) * PowerSeries.X * (formalQExp q + 1)⁻¹ := by
    have hfun : (fun z : ℂ ↦ QAnalogue.qInt q 2 * z / (qExp q z + 1)) =
        (fun z : ℂ ↦ QAnalogue.qInt q 2 * z) * (fun z : ℂ ↦ (qExp q z + 1)⁻¹) :=
      funext fun z ↦ div_eq_mul_inv _ _
    rw [hfun, TauCeti.taylorSeries_mul hnum_an hinv_an, hnum_ts, hinv_ts]
  have hbase_an : AnalyticAt ℂ (fun z : ℂ ↦ QAnalogue.qInt q 2 * z / (qExp q z + 1)) 0 :=
    hnum_an.div hden hden0
  have hpow_fun : (fun z : ℂ ↦ (QAnalogue.qInt q 2 * z / (qExp q z + 1)) ^ α) =
      (fun z : ℂ ↦ QAnalogue.qInt q 2 * z / (qExp q z + 1)) ^ α := rfl
  rw [hpow_fun, TauCeti.taylorSeries_pow hbase_an α, hbase_ts, qGenocchiGenSeries_def]

private lemma exists_pos_radius_hasSum_taylorSeries {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ r > (0 : ℝ), ∀ {z : ℂ}, ‖z‖ < r →
      HasSum (fun n : ℕ ↦ z ^ n * PowerSeries.coeff n (TauCeti.taylorSeries f 0)) (f z) := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal R ≤ r := by
    rcases eq_top_or_lt_top r with rfl | hlt
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨r.toReal, ENNReal.toReal_pos hp.r_pos.ne' hlt.ne, ?_⟩
      rw [ENNReal.ofReal_toReal hlt.ne]
  refine ⟨R, hR0, fun {z} hz ↦ ?_⟩
  have hmem : z ∈ Metric.eball (0 : ℂ) r := by
    refine Metric.eball_subset_eball hR ?_
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR0]
  have hsum := hp.hasSum hmem
  rw [zero_add] at hsum
  exact hsum.congr_fun fun n ↦ by
    rw [hp.hasFPowerSeriesAt.coeff_taylorSeries, p.apply_eq_pow_smul_coeff, smul_eq_mul]

/-- Analytic generating-series convergence for higher-order $q$-Genocchi numbers: for $\lVert q
\rVert < 1$ and $\alpha \in \mathbb{N}$, there exists $r > 0$ such that for all $\lVert t \rVert <
r$, $\sum_{n = 0}^\infty \frac{t^n}{[n]_q!} G_{n,q}^{(\alpha)} = \bigl(\frac{[2]_q t}{e_q(t) + 1}
\bigr)^\alpha$. -/
theorem exists_pos_radius_hasSum_higherQGenocchiNumber {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) :
    ∃ r > (0 : ℝ), ∀ {t : ℂ}, ‖t‖ < r →
      HasSum (fun n : ℕ ↦ t ^ n / QAnalogue.qFactorial q n * higherQGenocchiNumber q α n)
        ((QAnalogue.qInt q 2 * t / (qExp q t + 1)) ^ α) := by
  obtain ⟨r, hr0, hr⟩ :=
    exists_pos_radius_hasSum_taylorSeries (analyticAt_qGenocchiKernel_zero hq α)
  refine ⟨r, hr0, fun {t} ht ↦ ?_⟩
  refine (hr ht).congr_fun fun n ↦ ?_
  rw [taylorSeries_qGenocchiKernel_zero hq α, higherQGenocchiNumber_def]
  have hfn : QAnalogue.qFactorial q n ≠ 0 := QCalculus.qFactorial_ne_zero_of_norm_lt_one hq n
  field_simp [hfn]

/-- Analytic generating-series convergence for higher-order $q$-Genocchi polynomials: for
$\lVert q \rVert < 1$, $\alpha \in \mathbb{N}$, and $x \in \mathbb{C}$, there exists $r > 0$ such
that for all $\lVert z \rVert < r$, $\sum_{n = 0}^\infty \frac{z^n}{[n]_q!} G_{n,q}^{(\alpha)}(x) =
\bigl(\frac{[2]_q z}{e_q(z) + 1}\bigr)^\alpha e_q(z x)$. -/
theorem exists_pos_radius_hasSum_higherQGenocchiEval {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (x : ℂ) :
    ∃ r > (0 : ℝ), ∀ {z : ℂ}, ‖z‖ < r →
      HasSum (fun n : ℕ ↦ z ^ n / QAnalogue.qFactorial q n * higherQGenocchiEval q α n x)
        ((QAnalogue.qInt q 2 * z / (qExp q z + 1)) ^ α * qExp q (z * x)) := by
  have hk : AnalyticAt ℂ (fun z : ℂ ↦ (QAnalogue.qInt q 2 * z / (qExp q z + 1)) ^ α) 0 :=
    analyticAt_qGenocchiKernel_zero hq α
  have he : AnalyticAt ℂ (fun z : ℂ ↦ qExp q (z * x)) 0 :=
    analyticOnNhd_qExp_mul hq x 0 (by simp)
  have hprod_an : AnalyticAt ℂ
      (fun z : ℂ ↦ (QAnalogue.qInt q 2 * z / (qExp q z + 1)) ^ α * qExp q (z * x)) 0 :=
    hk.mul he
  have hts : TauCeti.taylorSeries
      (fun z : ℂ ↦ (QAnalogue.qInt q 2 * z / (qExp q z + 1)) ^ α * qExp q (z * x)) 0 =
      qGenocchiPolyGenSeries q α x := by
    change TauCeti.taylorSeries
      ((fun z : ℂ ↦ (QAnalogue.qInt q 2 * z / (qExp q z + 1)) ^ α) *
        (fun z : ℂ ↦ qExp q (z * x))) 0 = _
    rw [TauCeti.taylorSeries_mul hk he, taylorSeries_qGenocchiKernel_zero hq α,
      taylorSeries_qExp_mul_zero hq x, qGenocchiPolyGenSeries_def]
  obtain ⟨r, hr0, hr⟩ := exists_pos_radius_hasSum_taylorSeries hprod_an
  refine ⟨r, hr0, fun {z} hz ↦ ?_⟩
  refine (hr hz).congr_fun fun n ↦ ?_
  rw [hts, higherQGenocchiEval_def]
  have hfn : QAnalogue.qFactorial q n ≠ 0 := QCalculus.qFactorial_ne_zero_of_norm_lt_one hq n
  field_simp [hfn]

end AnalyticGeneratingSeries

/-! ### 3. Full meromorphic decomposition of $\Gamma_q(z)$ -/

section MeromorphicGammaDecomposition

/-- For $0 < q < 1$ and $k \in \mathbb{Z}$ with $\frac{\log(1 - q)}{\log q} = k$, the upper tail
$z \mapsto \int_1^\infty t^{z - 1} E_q(-q t)\,d_q t$ is entire on $\mathbb{C}$. -/
theorem differentiable_jacksonIntegralFromOne_qExp₂ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℤ}
    (hk : Real.log (1 - q) / Real.log q = k) :
    Differentiable ℂ (fun z : ℂ ↦
      jacksonIntegralFromOne q
        (fun t ↦ (t : ℂ) ^ (z - 1) * qExp₂ (q : ℂ) (-(q : ℂ) * (t : ℂ)))) := by
  have hk_pow : 1 - q = q ^ k := (one_sub_eq_zpow_iff_log_div_log_eq hq0 hq1 k).mp hk
  have hfun : (fun z : ℂ ↦
      jacksonIntegralFromOne q
        (fun t ↦ (t : ℂ) ^ (z - 1) * qExp₂ (q : ℂ) (-(q : ℂ) * (t : ℂ)))) =
      fun z : ℂ ↦ ((1 - q : ℝ) : ℂ) *
        ∑ m ∈ range k.toNat,
          (q : ℂ) ^ (-(m + 1 : ℤ)) *
            ((((q ^ (-(m + 1 : ℤ)) : ℝ) : ℂ) ^ (z - 1)) *
              qExp₂ (q : ℂ) (-(q : ℂ) * ((q ^ (-(m + 1 : ℤ)) : ℝ) : ℂ))) :=
    funext (jacksonIntegralFromOne_qExp₂_eq_finset_sum hq0 hq1 hk_pow)
  rw [hfun]
  intro z
  refine (DifferentiableAt.fun_sum fun m _ ↦ ?_).const_mul _
  have hbase_ne : ((q ^ (-(m + 1 : ℤ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zpow_pos hq0 _).ne'
  have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ ((q ^ (-(m + 1 : ℤ)) : ℝ) : ℂ) ^ (w - 1)) z :=
    (differentiableAt_id.sub_const 1).const_cpow (Or.inl hbase_ne)
  exact (hcpow.mul_const _).const_mul _

/-- Full meromorphic decomposition of $\Gamma_q(z)$ on $\{\mathrm{Re}(z) > 0\}$ when $0 < q < 1$
and $\frac{\log(1 - q)}{\log q} = k \in \mathbb{Z}$:
$$\Gamma_q(z) = \int_1^\infty t^{z - 1} E_q(-q t)\,d_q t +
\sum_{j = 0}^\infty \frac{(-1)^j q^{\binom{j + 1}{2}}}{[j]_q!} \frac{1}{[z + j]_q}.$$ -/
theorem qGamma_eq_jacksonIntegralFromOne_add_qMilicicSeries {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k : ℤ} (hk : Real.log (1 - q) / Real.log q = k) {z : ℂ} (hz : 0 < z.re) :
    QCalculus.qGamma q z =
      jacksonIntegralFromOne q
        (fun t ↦ (t : ℂ) ^ (z - 1) * qExp₂ (q : ℂ) (-(q : ℂ) * (t : ℂ))) +
      qMilicicSeries (q : ℂ)
        (fun j ↦ (-1 : ℂ) ^ j * (q : ℂ) ^ ((j + 1).choose 2) / QAnalogue.qFactorial (q : ℂ) j)
        z := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hk_pow : 1 - q = q ^ k := (one_sub_eq_zpow_iff_log_div_log_eq hq0 hq1 k).mp hk
  have hqz_lt : ‖(q : ℂ) ^ z‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    exact Real.rpow_lt_one hq0.le hq1 hz
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (z - 1) * qExp₂ (q : ℂ) (-(q : ℂ) * (t : ℂ))
  have hs_nat : Summable fun n : ℕ ↦ ((q : ℂ) ^ (n : ℤ)) * f (q ^ (n : ℤ)) := by
    have hcont : ContinuousOn (fun w : ℂ ↦ qExp₂ (q : ℂ) (-(q : ℂ) * w))
        (Metric.closedBall 0 1) := by
      have hdiff : Differentiable ℂ (fun w : ℂ ↦ qExp₂ (q : ℂ) (-(q : ℂ) * w)) := by
        have heq : (fun w : ℂ ↦ qExp₂ (q : ℂ) (-(q : ℂ) * w)) =
            fun w : ℂ ↦ TauCeti.qPochhammerInf (-(1 - (q : ℂ)) * (-(q : ℂ) * w)) (q : ℂ) :=
          funext fun w ↦ qExp₂_eq_qPochhammerInf hq_norm _
        rw [heq]
        exact (TauCeti.differentiable_qPochhammerInf_left hq_norm).comp
          ((differentiable_id.const_mul (-(q : ℂ))).const_mul (-(1 - (q : ℂ))))
      exact hdiff.continuous.continuousOn
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hqz_lt).mul_right (max M 0)) fun n ↦ ?_
    dsimp only [f]
    rw [zpow_natCast, zpow_natCast, Complex.ofReal_pow, norm_mul, norm_mul]
    have hpow : (q : ℂ) ^ n * ((q : ℂ) ^ n) ^ (z - 1) = ((q : ℂ) ^ z) ^ n := by
      have harg : (q : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hq0.le
      rw [← Complex.cpow_nat_mul' (by simp [harg, Real.pi_pos])
        (by simp [harg, Real.pi_pos.le]), mul_comm (n : ℂ) (z - 1), Complex.cpow_mul_nat,
        ← mul_pow]
      congr 1
      calc (q : ℂ) * (q : ℂ) ^ (z - 1)
          = (q : ℂ) ^ (1 : ℂ) * (q : ℂ) ^ (z - 1) := by rw [Complex.cpow_one]
        _ = (q : ℂ) ^ (1 + (z - 1)) := (Complex.cpow_add 1 (z - 1) hq_ne).symm
        _ = (q : ℂ) ^ z := by rw [add_sub_cancel]
    have hnorm_pow : ‖(q : ℂ) ^ n‖ * ‖((q : ℂ) ^ n) ^ (z - 1)‖ = ‖(q : ℂ) ^ z‖ ^ n := by
      rw [← norm_mul, hpow, norm_pow]
    have hmem : (q : ℂ) ^ n ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hq_norm.le
    rw [← mul_assoc, hnorm_pow]
    exact mul_le_mul_of_nonneg_left ((hM _ hmem).trans (le_max_left M 0))
      (pow_nonneg (norm_nonneg _) n)
  have hs_neg : Summable fun m : ℕ ↦ ((q : ℂ) ^ (-(m + 1 : ℤ))) * f (q ^ (-(m + 1 : ℤ))) := by
    refine summable_of_ne_finset_zero (s := range k.toNat) fun m hm ↦ ?_
    have hm_ge : k.toNat ≤ m := not_lt.mp (hm ∘ mem_range.mpr)
    have hk_pos : 1 ≤ k := by
      by_contra hlt
      push Not at hlt
      have hge1 : 1 ≤ q ^ k := one_le_zpow_of_nonpos₀ hq0 hq1.le (by omega)
      linarith
    have harg_zero : qExp₂ (q : ℂ) (-(q : ℂ) * ((q ^ (-(m + 1 : ℤ)) : ℝ) : ℂ)) = 0 := by
      rw [qExp₂_eq_qPochhammerInf hq_norm]
      have harg : -(1 - (q : ℂ)) * (-(q : ℂ) * ((q ^ (-(m + 1 : ℤ)) : ℝ) : ℂ)) =
          (q : ℂ) ^ (k + -(m + 1 : ℤ) + 1) := by
        have hreal : (1 - q) * (q * q ^ (-(m + 1 : ℤ))) = q ^ (k + -(m + 1 : ℤ) + 1) := by
          calc (1 - q) * (q * q ^ (-(m + 1 : ℤ)))
              = q ^ k * q ^ (1 : ℤ) * q ^ (-(m + 1 : ℤ)) := by rw [hk_pow, zpow_one]; ring
            _ = q ^ (k + -(m + 1 : ℤ) + 1) := by
                  rw [← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']; congr 1; omega
        calc -(1 - (q : ℂ)) * (-(q : ℂ) * ((q ^ (-(m + 1 : ℤ)) : ℝ) : ℂ))
            = (((1 - q) * (q * q ^ (-(m + 1 : ℤ))) : ℝ) : ℂ) := by push_cast; ring
          _ = (((q ^ (k + -(m + 1 : ℤ) + 1) : ℝ) : ℂ)) := by rw [hreal]
          _ = (q : ℂ) ^ (k + -(m + 1 : ℤ) + 1) := Complex.ofReal_zpow q _
      obtain ⟨r, hr⟩ : ∃ r : ℕ, k + -(m + 1 : ℤ) + 1 = -(r : ℤ) :=
        ⟨(-(k + -(m + 1 : ℤ) + 1)).toNat, by omega⟩
      rw [harg, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm _ (r + 1)]
      refine mul_eq_zero_of_left ?_ _
      rw [TauCeti.qPochhammer_eq_zero_iff]
      refine ⟨r, Nat.lt_succ_self r, ?_⟩
      rw [← zpow_natCast (q : ℂ) r, ← zpow_add₀ hq_ne,
        show k + -(m + 1 : ℤ) + 1 + (r : ℤ) = 0 by omega, zpow_zero]
    dsimp only [f]
    rw [harg_zero, mul_zero, mul_zero]
  have hs_int : Summable fun n : ℤ ↦ ((q : ℂ) ^ n) * f (q ^ n) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hs_nat, ?_⟩
    rw [← summable_nat_add_iff 1]
    exact hs_neg.congr fun m ↦ by simp only [Nat.cast_add, Nat.cast_one]
  rw [qGamma_eq_jacksonIntegralInf hq0 hq1 hk hz, qMellin_def,
    jacksonIntegralInf_eq_add hs_int, add_comm]
  congr 1
  rw [← jacksonIntegral_unit_qGamma_eq_qMilicicSeries hq0 hq1 hz, QCalculus.jacksonIntegral_def,
    mul_one, show ((1 - q : ℝ) : ℂ) = 1 - (q : ℂ) by push_cast; rfl]
  congr 1
  refine tsum_congr fun n ↦ ?_
  dsimp only [f]
  rw [Complex.ofReal_pow, one_mul, qExp₂_eq_qPochhammerInf hq_norm]
  congr 2
  exact congrArg (fun w ↦ TauCeti.qPochhammerInf w (q : ℂ)) (by ring)

end MeromorphicGammaDecomposition

/-! ### 4. Extension of alternating and $q$-Hurwitz zeta interpolation to all $n \in \mathbb{N}$ -/

section ZeroEvaluationAndFullInterpolation

open Complex Real Set

private lemma rpow_neg_second_diff_nonneg {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    0 ≤ t ^ (-σ) - 2 * (t + 1) ^ (-σ) + (t + 2) ^ (-σ) := by
  have hint : ∀ a : ℝ, 0 < a →
      a ^ (-σ) - (a + 1) ^ (-σ) = σ * ∫ u : ℝ in a..(a + 1), u ^ (-(σ + 1)) := fun a ha ↦ by
    have h0 : (0 : ℝ) ∉ uIcc a (a + 1) := by
      rw [Set.uIcc_of_le (by linarith)]; intro hm; linarith [hm.1]
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show -(σ + 1) + 1 = -σ by ring]
    field_simp [hσ.ne']; ring
  have h1 : t ^ (-σ) - (t + 1) ^ (-σ) = σ * ∫ u : ℝ in t..(t + 1), u ^ (-(σ + 1)) := hint t ht
  have h2 : (t + 1) ^ (-σ) - (t + 2) ^ (-σ) =
      σ * ∫ u : ℝ in (t + 1)..(t + 2), u ^ (-(σ + 1)) := by
    simpa only [show t + 1 + 1 = t + 2 by ring] using hint (t + 1) (by linarith)
  have hshift : (∫ u : ℝ in (t + 1)..(t + 2), u ^ (-(σ + 1))) =
      ∫ u : ℝ in t..(t + 1), (u + 1) ^ (-(σ + 1)) := by
    simpa only [show t + 1 + 1 = t + 2 by ring] using
      (intervalIntegral.integral_comp_add_right (f := fun u : ℝ ↦ u ^ (-(σ + 1))) 1
        (a := t) (b := t + 1)).symm
  have hmono : (∫ u : ℝ in t..(t + 1), (u + 1) ^ (-(σ + 1))) ≤
      ∫ u : ℝ in t..(t + 1), u ^ (-(σ + 1)) := by
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun u hu ↦ ?_
    · refine ((continuousOn_id.add continuousOn_const).rpow_const
        fun u hu ↦ Or.inl ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)] at hu
      change u + 1 ≠ 0; linarith [hu.1]
    · refine (continuousOn_id.rpow_const fun u hu ↦ Or.inl ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)] at hu
      change u ≠ 0; linarith [hu.1]
    · have hu_pos : 0 < u := lt_of_lt_of_le ht hu.1
      rw [Real.rpow_neg (by linarith : 0 ≤ u + 1), Real.rpow_neg hu_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos _)
        (Real.rpow_le_rpow hu_pos.le (by linarith) (by linarith))
  have hdiff : (t + 1) ^ (-σ) - (t + 2) ^ (-σ) ≤ t ^ (-σ) - (t + 1) ^ (-σ) := by
    rw [h1, h2, hshift]
    exact mul_le_mul_of_nonneg_left hmono hσ.le
  linarith

private lemma norm_ofReal_cpow_neg_sub_add_one_bound {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-(s.re + 1)) := by
  have hint : (x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s) =
      s * ∫ u : ℝ in x..(x + 1), (u : ℂ) ^ (-(s + 1)) := by
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
    have h0 : (0 : ℝ) ∉ uIcc x (x + 1) := by
      rw [Set.uIcc_of_le (by linarith)]; intro hm; linarith [hm.1]
    rw [integral_cpow (Or.inr ⟨fun h ↦ hs0 (by linear_combination -h), h0⟩),
      show -(s + 1) + 1 = -s by ring]
    field_simp [hs0]; ring
  rw [hint, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  have hle : x ≤ x + 1 := by linarith
  have h1 : ‖∫ u : ℝ in x..(x + 1), (u : ℂ) ^ (-(s + 1))‖ ≤
      ∫ u : ℝ in x..(x + 1), ‖(u : ℂ) ^ (-(s + 1))‖ :=
    intervalIntegral.norm_integral_le_integral_norm hle
  have hcont : ContinuousOn (fun u : ℝ ↦ ‖(u : ℂ) ^ (-(s + 1))‖) (uIcc x (x + 1)) := by
    refine (continuousOn_id.rpow_const (p := -(s.re + 1)) fun u hu ↦ Or.inl ?_).congr
      fun u hu ↦ ?_
    · rw [Set.uIcc_of_le hle] at hu; exact (hx.trans_le hu.1).ne'
    · rw [Set.uIcc_of_le hle] at hu; rw [norm_cpow_eq_rpow_re_of_pos (hx.trans_le hu.1)]; simp
  have h2 : (∫ u : ℝ in x..(x + 1), ‖(u : ℂ) ^ (-(s + 1))‖) ≤
      ∫ _ : ℝ in x..(x + 1), x ^ (-(s.re + 1)) := by
    refine intervalIntegral.integral_mono_on hle hcont.intervalIntegrable intervalIntegrable_const
      fun u hu ↦ ?_
    have hu_pos : 0 < u := hx.trans_le hu.1
    rw [norm_cpow_eq_rpow_re_of_pos hu_pos, show (-(s + 1)).re = -(s.re + 1) by simp,
      Real.rpow_neg hu_pos.le, Real.rpow_neg hx.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hu.1 (by linarith))
  exact h1.trans (h2.trans (by simp))

private lemma summable_rpow_neg_add_pos {x σ : ℝ} (hx : 0 < x) (hσ : 0 < σ) :
    Summable fun m : ℕ ↦ ((2 * m : ℝ) + x) ^ (-(σ + 1)) := by
  have h1 : Summable fun m : ℕ ↦ 1 / (m : ℝ) ^ (σ + 1) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le
    (fun m ↦ Real.rpow_nonneg (by positivity) _) (fun m ↦ ?_) ((summable_nat_add_iff 1).mpr h1))
  have hpos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  rw [Real.rpow_neg (by positivity), one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos _)
    (Real.rpow_le_rpow hpos.le (by push_cast; linarith) (by linarith))

private lemma altHurwitzZeta_eq_paired_tsum {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    altHurwitzZeta s x =
      ∑' m : ℕ, ((((2 * m : ℝ) + x : ℝ) : ℂ) ^ (-s) -
        (((2 * m + 1 : ℝ) + x : ℝ) : ℂ) ^ (-s)) := by
  let P : ℂ → ℂ := fun w ↦
    ∑' m : ℕ, ((((2 * m : ℝ) + x : ℝ) : ℂ) ^ (-w) -
      (((2 * m + 1 : ℝ) + x : ℝ) : ℂ) ^ (-w))
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
  have hP_diff : DifferentiableOn ℂ P U := by
    intro s₀ hs₀
    have hs₀' : 0 < s₀.re := hs₀
    let σ₀ : ℝ := s₀.re / 2
    let σ₁ : ℝ := s₀.re + 1
    let B : ℝ := |s₀.im| + 1
    let V : Set ℂ := {w : ℂ | σ₀ < w.re ∧ w.re < σ₁ ∧ |w.im| < B}
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hs₀V : s₀ ∈ V := ⟨by dsimp only [σ₀]; linarith, by dsimp only [σ₁]; linarith,
      by dsimp only [B]; linarith⟩
    have hσ₀ : 0 < σ₀ := by dsimp only [σ₀]; linarith
    have hσ₁ : 0 < σ₁ := by dsimp only [σ₁]; linarith
    let u : ℕ → ℝ := fun m ↦ (σ₁ + B) *
      max (((2 * m : ℝ) + x) ^ (-(σ₀ + 1))) (((2 * m : ℝ) + x) ^ (-(σ₁ + 1)))
    have hu : Summable u :=
      ((summable_rpow_neg_add_pos hx hσ₀).add (summable_rpow_neg_add_pos hx hσ₁)).of_nonneg_of_le
        (fun m ↦ le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _))
        (fun m ↦ max_le_add_of_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (by positivity) _))
      |> Summable.mul_left (σ₁ + B)
    have hdiffV : DifferentiableOn ℂ P V := by
      dsimp only [P]
      refine Complex.differentiableOn_tsum_of_summable_norm hu (fun m ↦ ?_) hV_open
        (fun m w hw ↦ ?_)
      · have h1 : Differentiable ℂ (fun w : ℂ ↦ (((2 * m : ℝ) + x : ℝ) : ℂ) ^ (-w)) := by
          have hpos : 0 < (2 * m : ℝ) + x := by positivity
          exact fun w ↦ (differentiableAt_id.neg.const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne')))
        have h2 : Differentiable ℂ (fun w : ℂ ↦ (((2 * m + 1 : ℝ) + x : ℝ) : ℂ) ^ (-w)) := by
          have hpos : 0 < (2 * m + 1 : ℝ) + x := by positivity
          exact fun w ↦ (differentiableAt_id.neg.const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne')))
        exact (h1.sub h2).differentiableOn
      · have hw_re : 0 < w.re := hσ₀.trans hw.1
        have hwnorm : ‖w‖ ≤ σ₁ + B := by
          calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
            _ = w.re + |w.im| := by rw [abs_of_pos hw_re]
            _ ≤ σ₁ + B := by linarith [hw.2.1, hw.2.2]
        have hbase_pos : 0 < (2 * m : ℝ) + x := by positivity
        have hstep : ‖(((2 * m : ℝ) + x : ℝ) : ℂ) ^ (-w) -
            (((2 * m + 1 : ℝ) + x : ℝ) : ℂ) ^ (-w)‖ ≤
            ‖w‖ * ((2 * m : ℝ) + x) ^ (-(w.re + 1)) := by
          rw [show (2 * m + 1 : ℝ) + x = ((2 * m : ℝ) + x) + 1 by ring]
          exact norm_ofReal_cpow_neg_sub_add_one_bound hbase_pos hw_re
        have hpow_le : ((2 * m : ℝ) + x) ^ (-(w.re + 1)) ≤
            max (((2 * m : ℝ) + x) ^ (-(σ₀ + 1))) (((2 * m : ℝ) + x) ^ (-(σ₁ + 1))) := by
          rcases le_or_gt 1 ((2 * m : ℝ) + x) with hge | hlt
          · exact (Real.rpow_le_rpow_of_exponent_le hge (by linarith [hw.1])).trans
              (le_max_left _ _)
          · exact (Real.rpow_le_rpow_of_exponent_ge hbase_pos hlt.le (by linarith [hw.2.1])).trans
              (le_max_right _ _)
        refine hstep.trans ?_
        dsimp only [u]
        exact mul_le_mul hwnorm hpow_le (Real.rpow_nonneg hbase_pos.le _) (by positivity)
    exact (hdiffV.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt
  have ha1 : AnalyticOnNhd ℂ (fun w ↦ altHurwitzZeta w x) U :=
    (differentiable_altHurwitzZeta x).differentiableOn.analyticOnNhd hU_open
  have ha2 : AnalyticOnNhd ℂ P U := hP_diff.analyticOnNhd hU_open
  have hev : (fun w ↦ altHurwitzZeta w x) =ᶠ[𝓝 (2 : ℂ)] P := by
    have hopen1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    rw [altHurwitzZeta_eq_tsum hw hx]
    have hs_full := summable_altHurwitzZeta_term hw hx
    let f : ℕ → ℂ := fun l ↦ (-1 : ℂ) ^ l / ((l : ℂ) + (x : ℂ)) ^ w
    have hs_even : Summable fun m : ℕ ↦ f (2 * m) :=
      hs_full.comp_injective (fun a b h ↦ by omega)
    have hs_odd : Summable fun m : ℕ ↦ f (2 * m + 1) :=
      hs_full.comp_injective (fun a b h ↦ by omega)
    have hsplit : ∑' l : ℕ, f l = ∑' m : ℕ, (f (2 * m) + f (2 * m + 1)) := by
      rw [← tsum_even_add_odd hs_even hs_odd, ← hs_even.tsum_add hs_odd]
    change ∑' l : ℕ, f l = P w
    rw [hsplit]
    dsimp only [P, f]
    refine tsum_congr fun m ↦ ?_
    have he : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have ho : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring
    have h1 : (((2 * m : ℕ) : ℂ) + (x : ℂ)) = (((2 * m : ℝ) + x : ℝ) : ℂ) := by push_cast; rfl
    have h2 : (((2 * m + 1 : ℕ) : ℂ) + (x : ℂ)) = (((2 * m + 1 : ℝ) + x : ℝ) : ℂ) := by
      push_cast; rfl
    rw [he, ho, h1, h2, one_div, neg_div, one_div, ← cpow_neg, ← cpow_neg, sub_eq_add_neg]
  have h2U : (2 : ℂ) ∈ U := by simp [U]
  exact ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hU_conn h2U hev hs

private lemma altHurwitzZeta_ofReal_pos_eq_real_tsum {x σ : ℝ} (hx : 0 < x) (hσ : 0 < σ) :
    altHurwitzZeta (σ : ℂ) x =
      ((∑' m : ℕ, (((2 * m : ℝ) + x) ^ (-σ) - ((2 * m + 1 : ℝ) + x) ^ (-σ)) : ℝ) : ℂ) := by
  rw [altHurwitzZeta_eq_paired_tsum hx (by simpa using hσ), Complex.ofReal_tsum]
  refine tsum_congr fun m ↦ ?_
  have h1 : 0 ≤ (2 * m : ℝ) + x := by positivity
  have h2 : 0 ≤ (2 * m + 1 : ℝ) + x := by positivity
  rw [Complex.ofReal_sub, Complex.ofReal_cpow h1, Complex.ofReal_cpow h2, Complex.ofReal_neg]

private lemma abs_four_mul_paired_tsum_sub_le {x σ : ℝ} (hx : 0 < x) (hσ : 0 < σ) :
    |4 * (∑' m : ℕ, (((2 * m : ℝ) + x) ^ (-σ) - ((2 * m + 1 : ℝ) + x) ^ (-σ))) -
        (3 * x ^ (-σ) - (x + 1) ^ (-σ))| ≤ x ^ (-σ) - (x + 1) ^ (-σ) := by
  let u : ℕ → ℝ := fun l ↦ ((l : ℝ) + x) ^ (-σ)
  let d : ℕ → ℝ := fun l ↦ u l - u (l + 1)
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hσ).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    have h := hu_lim.sub (hu_lim.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at h
    exact h
  have hd2_nonneg : ∀ l : ℕ, 0 ≤ d l - d (l + 1) := fun l ↦ by
    dsimp only [d, u]
    have hpos : 0 < (l : ℝ) + x := by positivity
    have hconv := rpow_neg_second_diff_nonneg hσ hpos
    have h1 : ((l + 1 : ℕ) : ℝ) + x = ((l : ℝ) + x) + 1 := by push_cast; ring
    have h2 : ((l + 1 + 1 : ℕ) : ℝ) + x = ((l : ℝ) + x) + 2 := by push_cast; ring
    rw [h1, h2]; linarith
  have htele_sum : ∀ N : ℕ, ∑ l ∈ range N, (d l - d (l + 1)) = d 0 - d N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hhs_d2 : HasSum (fun l : ℕ ↦ d l - d (l + 1)) (d 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hd2_nonneg]
    simp_rw [htele_sum]
    simpa only [sub_zero] using tendsto_const_nhds.sub hd_lim
  have hs_alt : Summable fun l : ℕ ↦ (-1 : ℝ) ^ l * (d l - d (l + 1)) := by
    refine Summable.of_norm_bounded hhs_d2.summable fun l ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (hd2_nonneg l)]
  have hs_pair : Summable fun m : ℕ ↦ d (2 * m) := by
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
      ((summable_rpow_neg_add_pos hx hσ).mul_left σ)
    · dsimp only [d, u]
      have hpos' : 0 < ((2 * m : ℕ) : ℝ) + x := by positivity
      have hlt : ((2 * m : ℕ) : ℝ) + x ≤ ((2 * m + 1 : ℕ) : ℝ) + x := by push_cast; linarith
      rw [Real.rpow_neg hpos'.le, Real.rpow_neg (by positivity)]
      exact sub_nonneg.mpr (inv_anti₀ (Real.rpow_pos_of_pos hpos' _)
        (Real.rpow_le_rpow hpos'.le hlt hσ.le))
    · have hnorm := norm_ofReal_cpow_neg_sub_add_one_bound (x := (2 * m : ℝ) + x)
        (by positivity) (s := (σ : ℂ)) (by simpa using hσ)
      have hcast1 : (((2 * m : ℝ) + x : ℝ) : ℂ) ^ (-(σ : ℂ)) -
          ((((2 * m : ℝ) + x) + 1 : ℝ) : ℂ) ^ (-(σ : ℂ)) = ((d (2 * m) : ℝ) : ℂ) := by
        dsimp only [d, u]
        rw [Complex.ofReal_sub, Complex.ofReal_cpow (by positivity),
          Complex.ofReal_cpow (by positivity), Complex.ofReal_neg]
        congr 2 <;> push_cast <;> ring
      rw [hcast1, Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg hσ.le,
        Complex.ofReal_re] at hnorm
      exact (le_abs_self _).trans hnorm
  have hpart_id : ∀ N : ℕ,
      4 * (∑ m ∈ range N, d (2 * m)) - (3 * u 0 - u 1) -
        (∑ l ∈ range (2 * N), (-1 : ℝ) ^ l * (d l - d (l + 1))) =
      -(2 * u (2 * N) + d (2 * N)) := fun N ↦ by
    induction N with
    | zero => dsimp only [d]; ring
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have he : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      have ho : (-1 : ℝ) ^ (2 * N + 1) = -1 := by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring
      rw [he, ho]
      have h2N2 : 2 * N + 1 + 1 = 2 * (N + 1) := by omega
      rw [h2N2]
      have hd_e : d (2 * N) = u (2 * N) - u (2 * N + 1) := rfl
      have hd_o : d (2 * N + 1) = u (2 * N + 1) - u (2 * (N + 1)) := by
        dsimp only [d]; rw [h2N2]
      linear_combination ih + 2 * hd_e + 2 * hd_o
  have hS_eq : 4 * (∑' m : ℕ, d (2 * m)) - (3 * u 0 - u 1) =
      ∑' l : ℕ, (-1 : ℝ) ^ l * (d l - d (l + 1)) := by
    have hL : Tendsto (fun N : ℕ ↦ 4 * (∑ m ∈ range N, d (2 * m)) - (3 * u 0 - u 1) -
        ∑ l ∈ range (2 * N), (-1 : ℝ) ^ l * (d l - d (l + 1))) atTop
        (𝓝 (4 * (∑' m : ℕ, d (2 * m)) - (3 * u 0 - u 1) -
          ∑' l : ℕ, (-1 : ℝ) ^ l * (d l - d (l + 1)))) := by
      refine ((tendsto_const_nhds.mul hs_pair.hasSum.tendsto_sum_nat).sub tendsto_const_nhds).sub ?_
      exact hs_alt.hasSum.tendsto_sum_nat.comp
        (tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n two_pos) tendsto_id)
    have hR : Tendsto (fun N : ℕ ↦ -(2 * u (2 * N) + d (2 * N))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
        tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n two_pos) tendsto_id
      have h1 : Tendsto (fun N : ℕ ↦ 2 * u (2 * N) + d (2 * N)) atTop (𝓝 (2 * 0 + 0)) :=
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (hu_lim.comp h2)).add (hd_lim.comp h2)
      simpa only [mul_zero, add_zero, neg_zero] using h1.neg
    have h0 := tendsto_nhds_unique hL (hR.congr fun N ↦ (hpart_id N).symm)
    linarith
  have hrew : (∑' m : ℕ, (((2 * m : ℝ) + x) ^ (-σ) - ((2 * m + 1 : ℝ) + x) ^ (-σ))) =
      ∑' m : ℕ, d (2 * m) := tsum_congr fun m ↦ by dsimp only [d, u]; push_cast; rfl
  have hu0 : u 0 = x ^ (-σ) := by dsimp only [u]; simp
  have hu1 : u 1 = (x + 1) ^ (-σ) := by dsimp only [u]; simp [add_comm]
  have hd0 : u 0 - u 1 = d 0 := rfl
  rw [hrew, ← hu0, ← hu1, hS_eq, hd0, ← hhs_d2.tsum_eq]
  have hnorm_sum : Summable fun l : ℕ ↦ ‖(-1 : ℝ) ^ l * (d l - d (l + 1))‖ :=
    hhs_d2.summable.congr fun l ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (hd2_nonneg l)]
  have hle := norm_tsum_le_tsum_norm hnorm_sum
  rw [Real.norm_eq_abs] at hle
  refine hle.trans_eq (tsum_congr fun l ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (hd2_nonneg l)]

/-- Zero evaluation of `altHurwitzZeta`: for every $x > 0$, $\eta_H(0, x) = 1 / 2$. -/
@[simp, grind =]
theorem altHurwitzZeta_zero {x : ℝ} (hx : 0 < x) : altHurwitzZeta 0 x = 1 / 2 := by
  have hcont : Continuous (fun σ : ℝ ↦ altHurwitzZeta (σ : ℂ) x) :=
    (differentiable_altHurwitzZeta x).continuous.comp Complex.continuous_ofReal
  have hlim_zero : Tendsto (fun σ : ℝ ↦ altHurwitzZeta (σ : ℂ) x) (𝓝[>] 0)
      (𝓝 (altHurwitzZeta 0 x)) := by
    simpa only [Complex.ofReal_zero] using
      (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  let S : ℝ → ℝ := fun σ ↦
    ∑' m : ℕ, (((2 * m : ℝ) + x) ^ (-σ) - ((2 * m + 1 : ℝ) + x) ^ (-σ))
  have hx0 : Tendsto (fun σ : ℝ ↦ x ^ (-σ)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    have hc : Continuous (fun σ : ℝ ↦ x ^ (-σ)) :=
      continuous_const.rpow continuous_neg fun _ ↦ Or.inl hx.ne'
    simpa only [neg_zero, Real.rpow_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hx1 : Tendsto (fun σ : ℝ ↦ (x + 1) ^ (-σ)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    have hc : Continuous (fun σ : ℝ ↦ (x + 1) ^ (-σ)) :=
      continuous_const.rpow continuous_neg fun _ ↦ Or.inl (by linarith)
    simpa only [neg_zero, Real.rpow_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hdiff_zero : Tendsto (fun σ : ℝ ↦ x ^ (-σ) - (x + 1) ^ (-σ)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using hx0.sub hx1
  have h4S : Tendsto (fun σ : ℝ ↦ 4 * S σ - (3 * x ^ (-σ) - (x + 1) ^ (-σ))) (𝓝[>] 0)
      (𝓝 (0 : ℝ)) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdiff_zero)
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [Real.norm_eq_abs]
    exact abs_four_mul_paired_tsum_sub_le hx hσ
  have hS_lim : Tendsto S (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
    have hsum : Tendsto (fun σ : ℝ ↦
        (4 * S σ - (3 * x ^ (-σ) - (x + 1) ^ (-σ))) + (3 * x ^ (-σ) - (x + 1) ^ (-σ)))
        (𝓝[>] 0) (𝓝 (0 + (3 * 1 - 1))) :=
      h4S.add (((tendsto_const_nhds (x := (3 : ℝ))).mul hx0).sub hx1)
    have h4 : Tendsto (fun σ : ℝ ↦ 4 * S σ) (𝓝[>] 0) (𝓝 (2 : ℝ)) := by
      rw [show (0 : ℝ) + (3 * 1 - 1) = 2 by norm_num] at hsum
      exact hsum.congr fun σ ↦ by ring
    have h1 : Tendsto (fun σ : ℝ ↦ (1 / 4 : ℝ) * (4 * S σ)) (𝓝[>] 0) (𝓝 ((1 / 4 : ℝ) * 2)) :=
      (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul h4
    rw [show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num] at h1
    exact h1.congr fun σ ↦ by ring
  have hlim_half : Tendsto (fun σ : ℝ ↦ altHurwitzZeta (σ : ℂ) x) (𝓝[>] 0) (𝓝 (1 / 2 : ℂ)) := by
    have hc : Tendsto (fun σ : ℝ ↦ ((S σ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (1 / 2 : ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp hS_lim
      simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat] using h
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (altHurwitzZeta_ofReal_pos_eq_real_tsum hx hσ).symm
  exact tendsto_nhds_unique hlim_zero hlim_half

/-- Full nonpositive-integer interpolation of `altHurwitzZeta`: for all $x > 0$ and every
$n \in \mathbb{N}$ (including $n = 0$), $\eta_H(-n, x) = \frac{1}{2} E_n(x)$. -/
theorem altHurwitzZeta_neg_nat_all (n : ℕ) {x : ℝ} (hx : 0 < x) :
    altHurwitzZeta (-(n : ℂ)) x =
      (1 / 2 : ℂ) * Polynomial.aeval (x : ℂ) (Polynomial.euler n) := by
  cases n with
  | zero =>
    simp [altHurwitzZeta_zero hx]
  | succ m =>
    exact altHurwitzZeta_neg_nat (Nat.succ_pos m) hx

/-- Full nonpositive-integer interpolation of `altMultipleHurwitzZeta`: for all $\alpha \ge 1$,
$x > 0$, and every $n \in \mathbb{N}$ (including $n = 0$),
$\zeta_E^{(\alpha)}(-n, x) = 2^{-\alpha} E_n^{(\alpha)}(x)$. -/
theorem altMultipleHurwitzZeta_neg_nat_all {α : ℕ} (hα : 1 ≤ α) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    altMultipleHurwitzZeta α (-(n : ℂ)) x =
      (1 / 2 : ℂ) ^ α * Polynomial.aeval (x : ℂ) (higherEulerPoly α n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hα
  clear hα
  induction k generalizing n with
  | zero =>
    simp only [zero_add, pow_one, altMultipleHurwitzZeta_one, higherEulerPoly_one]
    exact altHurwitzZeta_neg_nat_all n hx
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hsub : -(n : ℂ) - 1 = -((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [altMultipleHurwitzZeta_succ hk1, hsub, ih (n + 1), ih n]
    have hrec := congr_arg (Polynomial.aeval (x : ℂ)) (higherEulerPoly_succ_order (k + 1) n)
    rw [map_smul, map_smul, map_add, map_mul, map_sub, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.smul_def, Algebra.smul_def, map_natCast, map_ofNat] at hrec
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := mod_cast Nat.succ_ne_zero k
    rw [pow_succ (1 / 2 : ℂ) (k + 1)]
    apply mul_left_cancel₀ hk_ne
    rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
    linear_combination -((1 / 2 : ℂ) ^ (k + 1) * (1 / 2 : ℂ)) * hrec

/-- Full nonpositive-integer interpolation of `qHurwitzZeta` for all $n \in \mathbb{N}$ (including
$n = 0$): for all $q \in \mathbb{R}$, $x > 0$, $\alpha \ge 1$, and $n \in \mathbb{N}$,
$$\Im_q(-n, x : \alpha) = \left(\frac{[2]_q}{2}\right)^\alpha q^n
\frac{G_{n+\alpha}^{(\alpha)}(x)}{\alpha! \binom{n+\alpha}{\alpha}}.$$ -/
theorem qHurwitzZeta_neg_nat_all (q : ℝ) {x : ℝ} (hx : 0 < x) {α : ℕ} (hα : 1 ≤ α) (n : ℕ) :
    qHurwitzZeta q (-(n : ℂ)) x α =
      (QAnalogue.qInt (q : ℂ) 2 / 2) ^ α * (q : ℂ) ^ n *
        Polynomial.aeval (x : ℂ) (higherGenocchiPoly α (n + α)) /
          ((α.factorial : ℂ) * ((n + α).choose α : ℂ)) := by
  rw [qHurwitzZeta_def, neg_neg, Complex.cpow_natCast, altMultipleHurwitzZeta_neg_nat_all hα n hx,
    higherGenocchiPoly_add, map_smul, Algebra.smul_def, map_natCast, Nat.cast_mul]
  have hfac_ne : (α.factorial : ℂ) ≠ 0 := mod_cast Nat.factorial_ne_zero α
  have hch_ne : ((n + α).choose α : ℂ) ≠ 0 :=
    mod_cast (Nat.choose_pos (Nat.le_add_left α n)).ne'
  have h2pow : (QAnalogue.qInt (q : ℂ) 2 / 2) ^ α =
      QAnalogue.qInt (q : ℂ) 2 ^ α * (1 / 2 : ℂ) ^ α := by
    rw [div_eq_mul_one_div, mul_pow]
  rw [h2pow]
  field_simp [hfac_ne, hch_ne]

end ZeroEvaluationAndFullInterpolation

/-! ### 5. Counterexamples and classical $q \to 1^-$ recovery for `qHurwitzZeta` -/

section QHurwitzZetaErrataAndLimit

/-- Witness showing that the $q$-exponential addition law fails for commuting complex numbers when
$q \ne 1$: at $q = 1 / 2$ and $z_1 = z_2 = 1 / 2$,
$e_{1/2}(z_1 + z_2) \ne e_{1/2}(z_1) e_{1/2}(z_2)$. -/
theorem not_qExp_add_comm_witness :
    qExp (1 / 2 : ℂ) ((1 / 2 : ℂ) + (1 / 2 : ℂ)) ≠
      qExp (1 / 2 : ℂ) (1 / 2 : ℂ) * qExp (1 / 2 : ℂ) (1 / 2 : ℂ) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h1 : ‖(1 - (1 / 2 : ℂ)) * ((1 / 2 : ℂ) + (1 / 2 : ℂ))‖ < 1 := by norm_num
  have h2 : ‖(1 - (1 / 2 : ℂ)) * (1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [qExp_eq_inv_qPochhammerInf hq h1, qExp_eq_inv_qPochhammerInf hq h2]
  have hp1_ne : TauCeti.qPochhammerInf ((1 - (1 / 2 : ℂ)) * ((1 / 2 : ℂ) + (1 / 2 : ℂ)))
      (1 / 2 : ℂ) ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq h1
  have hp2_ne : TauCeti.qPochhammerInf ((1 - (1 / 2 : ℂ)) * (1 / 2 : ℂ)) (1 / 2 : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq h2
  have harg1 : (1 - (1 / 2 : ℂ)) * ((1 / 2 : ℂ) + (1 / 2 : ℂ)) = (1 / 2 : ℂ) := by ring
  have harg2 : (1 - (1 / 2 : ℂ)) * (1 / 2 : ℂ) = (1 / 2 : ℂ) * (1 / 2 : ℂ) := by ring
  rw [harg1] at hp1_ne ⊢
  rw [harg2] at hp2_ne ⊢
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (1 / 2 : ℂ)
  intro heq
  have hsq : TauCeti.qPochhammerInf ((1 / 2 : ℂ) * (1 / 2 : ℂ)) (1 / 2 : ℂ) *
      TauCeti.qPochhammerInf ((1 / 2 : ℂ) * (1 / 2 : ℂ)) (1 / 2 : ℂ) =
      TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2 : ℂ) := by
    set p1 : ℂ := TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2 : ℂ)
    set p2 : ℂ := TauCeti.qPochhammerInf ((1 / 2 : ℂ) * (1 / 2 : ℂ)) (1 / 2 : ℂ)
    have hmul : (1 / p1) * (p1 * (p2 * p2)) = (1 / p2 * (1 / p2)) * (p1 * (p2 * p2)) :=
      congr_arg (· * (p1 * (p2 * p2))) heq
    field_simp [hp1_ne, hp2_ne] at hmul
    simpa only [sq] using hmul
  rw [hshift] at hsq
  have hval : TauCeti.qPochhammerInf ((1 / 2 : ℂ) * (1 / 2 : ℂ)) (1 / 2 : ℂ) = 1 / 2 := by
    have h := mul_right_cancel₀ hp2_ne hsq
    rw [show (1 : ℂ) - (1 / 2 : ℂ) = 1 / 2 by ring] at h
    exact h
  let a : ℕ → ℂ := fun n ↦
    (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ n.choose 2 * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) ^ n /
      TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) n
  have hsum : HasSum a (TauCeti.qPochhammerInf ((1 / 2 : ℂ) * (1 / 2 : ℂ)) (1 / 2 : ℂ)) :=
    QCalculus.hasSum_euler_qPochhammerInf hq ((1 / 2 : ℂ) * (1 / 2 : ℂ))
  have hnorm_sum : Summable fun n : ℕ ↦ ‖a n‖ :=
    QCalculus.summable_norm_euler_qPochhammerInf hq ((1 / 2 : ℂ) * (1 / 2 : ℂ))
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = -(1 / 2 : ℂ) := by
    simp only [a, pow_one, show Nat.choose 1 2 = 0 by decide, pow_zero, mul_one,
      TauCeti.qPochhammer_def, Finset.range_one, Finset.prod_singleton]
    norm_num
  have ha2 : a 2 = (1 / 12 : ℂ) := by
    simp only [a, show Nat.choose 2 2 = 1 by decide, pow_one, TauCeti.qPochhammer_def,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one]
    norm_num
  have hsplit : TauCeti.qPochhammerInf ((1 / 2 : ℂ) * (1 / 2 : ℂ)) (1 / 2 : ℂ) =
      (a 0 + a 1 + a 2) + ∑' n : ℕ, a (n + 3) := by
    have h3 := hsum.summable.sum_add_tsum_nat_add 3
    rw [hsum.tsum_eq] at h3
    rw [← h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have htail_le : ∀ n : ℕ, ‖a (n + 3)‖ ≤ (1 / 2 : ℝ) ^ (n + 6) := fun n ↦ by
    have hpoch_ge : (1 / 2 : ℝ) ^ (n + 3) ≤
        ‖TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) (n + 3)‖ := by
      rw [TauCeti.qPochhammer_def, norm_prod]
      have hcard : (1 / 2 : ℝ) ^ (n + 3) = ∏ _k ∈ range (n + 3), (1 / 2 : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hcard]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun k _ ↦ ?_
      have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
      have hnorm_eq : ‖(1 : ℂ) - (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ k‖ = 1 - (1 / 2 : ℝ) ^ (k + 1) := by
        rw [← pow_succ', show (1 : ℂ) - (1 / 2 : ℂ) ^ (k + 1) =
          ((1 - (1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg (by linarith)]
      rw [hnorm_eq]; linarith
    dsimp only [a]
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
      show ‖(1 / 2 : ℂ) * (1 / 2 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
    have hch_ge : 3 ≤ (n + 3).choose 2 := by
      rw [Nat.choose_two_right, show n + 3 - 1 = n + 2 by omega]
      have : 6 ≤ (n + 3) * (n + 2) := by nlinarith
      omega
    have hch_le : (1 / 2 : ℝ) ^ (n + 3).choose 2 ≤ (1 / 2 : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hch_ge
    have hnum_le : (1 / 2 : ℝ) ^ (n + 3).choose 2 * (1 / 4 : ℝ) ^ (n + 3) ≤
        (1 / 2 : ℝ) ^ (n + 6) * (1 / 2 : ℝ) ^ (n + 3) := by
      have h4 : (1 / 4 : ℝ) ^ (n + 3) = (1 / 2 : ℝ) ^ (n + 3) * (1 / 2 : ℝ) ^ (n + 3) := by
        rw [← mul_pow]; norm_num
      have hpow6 : (1 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (n + 3) = (1 / 2 : ℝ) ^ (n + 6) := by
        rw [← pow_add, show 3 + (n + 3) = n + 6 by omega]
      rw [h4, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← hpow6]
      exact mul_le_mul_of_nonneg_right hch_le (by positivity)
    exact (div_le_iff₀ (lt_of_lt_of_le (by positivity) hpoch_ge)).mpr
      (hnum_le.trans (mul_le_mul_of_nonneg_left hpoch_ge (by positivity)))
  have htail_norm : ‖∑' n : ℕ, a (n + 3)‖ ≤ 1 / 32 := by
    have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 6) := by
      simpa only [pow_add] using
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right
          ((1 / 2 : ℝ) ^ 6)
    have hgeom_val : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 6) = 1 / 32 := by
      simp_rw [pow_add]
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hs3 : Summable fun n : ℕ ↦ ‖a (n + 3)‖ := (summable_nat_add_iff 3).mpr hnorm_sum
    exact (norm_tsum_le_tsum_norm hs3).trans
      ((hs3.tsum_le_tsum htail_le hgeom).trans_eq hgeom_val)
  rw [hval, ha0, ha1, ha2] at hsplit
  have hdiff : ∑' n : ℕ, a (n + 3) = -(1 / 12 : ℂ) := by linear_combination -hsplit
  rw [hdiff] at htail_norm
  norm_num at htail_norm

private lemma qInt_half_two : QAnalogue.qInt ((1 / 2 : ℝ) : ℂ) 2 = 3 / 2 := by
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]; push_cast; ring

private lemma qInt_half_three : QAnalogue.qInt ((1 / 2 : ℝ) : ℂ) 3 = 7 / 4 := by
  rw [QAnalogue.qInt_succ, qInt_half_two]; push_cast; ring

/-- Counterexample refuting the printed negative-integer $q$-Hurwitz-Zeta formula (Theorem 2.11)
at $q = 1/2 \in (0, 1)$, $x = 1 > 0$, $\alpha = 1$, and $n = 1$: the left-hand side is $3 / 16$
while the printed right-hand side is $3 / 4$. -/
theorem erratum_thm211_neg_one_counterexample :
    qHurwitzZeta (1 / 2 : ℝ) (-1) 1 1 ≠
      ((1 / 2 : ℝ) : ℂ) ^ (-(1 : ℤ)) * higherQGenocchiEval ((1 / 2 : ℝ) : ℂ) 1 (1 + 1) 1 /
        (QAnalogue.qFactorial ((1 / 2 : ℝ) : ℂ) 1 *
          QAnalogue.qBinom ((1 / 2 : ℝ) : ℂ) (1 + 1) 1) := by
  have hq2_ne : QAnalogue.qInt ((1 / 2 : ℝ) : ℂ) 2 ≠ 0 := by rw [qInt_half_two]; norm_num
  rw [qHurwitzZeta_neg_one_one, show 1 + 1 = 2 from rfl,
    higherQGenocchiEval_one_two _ two_ne_zero hq2_ne, QAnalogue.qFactorial_one_right,
    QAnalogue.qBinom_one_right, qInt_half_two]
  norm_num

/-- Explicit nonvanishing witness $G_{3, 1/2}^{(1)}(1) \ne 0$, showing that even with the
exponent sign on $q$ corrected, $\Im_{1/2}(-2, 1 : 1) = 0$ cannot equal a nonzero multiple of
$G_{3, 1/2}^{(1)}(1)$. -/
theorem higherQGenocchiEval_half_one_three_one_ne_zero :
    higherQGenocchiEval ((1 / 2 : ℝ) : ℂ) 1 3 1 ≠ 0 := by
  have hq2_ne : QAnalogue.qInt ((1 / 2 : ℝ) : ℂ) 2 ≠ 0 := by rw [qInt_half_two]; norm_num
  have hq3_ne : QAnalogue.qInt ((1 / 2 : ℝ) : ℂ) 3 ≠ 0 := by rw [qInt_half_three]; norm_num
  rw [higherQGenocchiEval_one_three _ two_ne_zero hq2_ne hq3_ne, qInt_half_two, qInt_half_three]
  norm_num

/-- Counterexample refuting the printed negative-integer $q$-Hurwitz-Zeta formula (Theorem 2.11)
at $q = 1/2 \in (0, 1)$, $x = 1 > 0$, $\alpha = 1$, and $n = 2$: the left-hand side is $0$ whereas
the printed right-hand side is nonzero. -/
theorem erratum_thm211_neg_two_counterexample :
    qHurwitzZeta (1 / 2 : ℝ) (-2) 1 1 ≠
      ((1 / 2 : ℝ) : ℂ) ^ (-(2 : ℤ)) * higherQGenocchiEval ((1 / 2 : ℝ) : ℂ) 1 (2 + 1) 1 /
        (QAnalogue.qFactorial ((1 / 2 : ℝ) : ℂ) 1 *
          QAnalogue.qBinom ((1 / 2 : ℝ) : ℂ) (2 + 1) 1) := by
  rw [qHurwitzZeta_neg_two_one, show 2 + 1 = 3 from rfl, QAnalogue.qFactorial_one_right,
    QAnalogue.qBinom_one_right, qInt_half_three, one_mul]
  refine Ne.symm (div_ne_zero (mul_ne_zero ?_ higherQGenocchiEval_half_one_three_one_ne_zero)
    (by norm_num))
  norm_num

/-- Classical $q \to 1^-$ limit of `qHurwitzZeta` at every nonpositive integer $-n$: for all
$x > 0$, $\alpha \ge 1$, and $n \in \mathbb{N}$,
$$\lim_{q \to 1^-} \Im_q(-n, x : \alpha) =
\frac{G_{n+\alpha}^{(\alpha)}(x)}{\alpha! \binom{n+\alpha}{\alpha}}.$$ -/
theorem tendsto_qHurwitzZeta_neg_nat_nhdsLT_one {x : ℝ} (hx : 0 < x) {α : ℕ} (hα : 1 ≤ α)
    (n : ℕ) :
    Tendsto (fun q : ℝ ↦ qHurwitzZeta q (-(n : ℂ)) x α) (𝓝[<] 1)
      (𝓝 (Polynomial.aeval (x : ℂ) (higherGenocchiPoly α (n + α)) /
        ((α.factorial : ℂ) * ((n + α).choose α : ℂ)))) := by
  have hq2 : Tendsto (fun q : ℝ ↦ (QAnalogue.qInt (q : ℂ) 2 / 2) ^ α) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
    have h1 := (QCalculus.tendsto_qInt_nhdsLT_one 2).div_const (2 : ℂ)
    rw [Nat.cast_ofNat, div_self two_ne_zero] at h1
    simpa only [one_pow] using h1.pow α
  have hqn : Tendsto (fun q : ℝ ↦ (q : ℂ) ^ n) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
    have hq : Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa only [one_pow] using hq.pow n
  have hlim := ((hq2.mul hqn).mul
      (tendsto_const_nhds (x := Polynomial.aeval (x : ℂ) (higherGenocchiPoly α (n + α))))).div_const
    ((α.factorial : ℂ) * ((n + α).choose α : ℂ))
  simp only [mul_one, one_mul] at hlim
  exact hlim.congr fun q ↦ (qHurwitzZeta_neg_nat_all q hx hα n).symm

/-- Classical $q \to 1^-$ limit of the printed right-hand side of the negative-integer
$q$-Hurwitz-Zeta formula (Theorem 2.11): for all $x \in \mathbb{R}$ and $\alpha, n \in \mathbb{N}$,
$$\lim_{q \to 1^-} \frac{q^{-n} G_{n+\alpha, q}^{(\alpha)}(x)}{[\alpha]_q!
\binom{n+\alpha}{\alpha}_q} =
\frac{G_{n+\alpha}^{(\alpha)}(x)}{\alpha! \binom{n+\alpha}{\alpha}}.$$ -/
theorem tendsto_thm211_rhs_nhdsLT_one (x : ℝ) (α n : ℕ) :
    Tendsto (fun q : ℝ ↦ (q : ℂ) ^ (-(n : ℤ)) *
        higherQGenocchiEval (q : ℂ) α (n + α) (x : ℂ) /
          (QAnalogue.qFactorial (q : ℂ) α * QAnalogue.qBinom (q : ℂ) (n + α) α))
      (𝓝[<] 1)
      (𝓝 (Polynomial.aeval (x : ℂ) (higherGenocchiPoly α (n + α)) /
        ((α.factorial : ℂ) * ((n + α).choose α : ℂ)))) := by
  have hq_inv : Tendsto (fun q : ℝ ↦ (q : ℂ) ^ (-(n : ℤ))) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
    have hq : Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    have hpow : Tendsto (fun q : ℝ ↦ ((q : ℂ) ^ n)⁻¹) (𝓝[<] 1) (𝓝 (((1 : ℂ) ^ n)⁻¹)) :=
      (hq.pow n).inv₀ (by simp)
    simpa only [one_pow, inv_one] using hpow.congr fun q ↦ by rw [zpow_neg, zpow_natCast]
  have hnum := hq_inv.mul (tendsto_higherQGenocchiEval_aeval_nhdsLT_one α (n + α) (x : ℂ))
  rw [one_mul] at hnum
  have hden := (QCalculus.tendsto_qFactorial_nhdsLT_one α).mul
    (QCalculus.tendsto_qBinom_nhdsLT_one (n + α) α)
  have hden_ne : (α.factorial : ℂ) * ((n + α).choose α : ℂ) ≠ 0 :=
    mul_ne_zero (mod_cast Nat.factorial_ne_zero α)
      (mod_cast (Nat.choose_pos (Nat.le_add_left α n)).ne')
  exact hnum.div hden hden_ne

/-- Classical $q \to 1^-$ discrepancy cancellation: although the printed negative-integer formula
(Theorem 2.11) for $\Im_q(-n, x : \alpha)$ differs from $\Im_q(-n, x : \alpha)$ for $q \in (0, 1)$,
the difference between the two sides tends to $0$ as $q \to 1^-$ for every $x > 0$, $\alpha \ge 1$,
and $n \in \mathbb{N}$. -/
theorem tendsto_qHurwitzZeta_sub_rhs_nhdsLT_one {x : ℝ} (hx : 0 < x) {α : ℕ} (hα : 1 ≤ α)
    (n : ℕ) :
    Tendsto (fun q : ℝ ↦ qHurwitzZeta q (-(n : ℂ)) x α -
        (q : ℂ) ^ (-(n : ℤ)) * higherQGenocchiEval (q : ℂ) α (n + α) (x : ℂ) /
          (QAnalogue.qFactorial (q : ℂ) α * QAnalogue.qBinom (q : ℂ) (n + α) α))
      (𝓝[<] 1) (𝓝 0) := by
  simpa only [sub_self] using
    (tendsto_qHurwitzZeta_neg_nat_nhdsLT_one hx hα n).sub (tendsto_thm211_rhs_nhdsLT_one x α n)

end QHurwitzZetaErrataAndLimit

end Papers.arxiv_1205_2854
