module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ning Xu, "Integral-type operators from Hardy
space to Bloch space on the upper half-plane", arXiv:1212.1526, https://arxiv.org/abs/1212.1526.
Original paper copyright (c) 2012 the author, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_1212_1526.Defs

/-!
# Counterexamples for Statement and Proof Discrepancies in `arXiv:1212.1526 (2012-12-06)`

Constructs explicit analytic witnesses and counterexamples on `UpperHalfPlane.upperHalfPlaneSet`,
`Complex.HalfPlaneHardyTwoSpace`, and `Complex.HalfPlaneBlochSpace` documenting the statement and
proof-step discrepancies in Ning Xu, `arXiv:1212.1526 (2012-12-06)`:

1. **Theorem 3(a) sufficiency counterexample** (`main.tex` lines 214--221): for every basepoint
   $z_0 \in \Pi_+$, the oscillatory exponential $g(z) = \exp(i z)$ belongs to $H^\infty(\Pi_+)$ and
   $B_\infty(\Pi_+)$, induces a bounded operator $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$, and
   satisfies the small-imaginary boundary condition
   $\lim_{r \to 0^+} \sup_{0 < \mathrm{Im}\, z < r} (\mathrm{Im}\, z)^{1/2} |g'(z)| = 0$, yet $J_g$
   is not compact on $H^2(\Pi_+) \to B_\infty(\Pi_+)$ as witnessed quantitatively by the horizontal
   translation family $f_n(z) = (z - n + i)^{-1}$ with
   $\|J_g f_n\|_{B_\infty(\Pi_+)} \ge (2 e)^{-1}$.
2. **Basepoint modulus annulus emptiness** (`main.tex` lines 134, 155, 270): for
   $z_0 = 2 i \in \Pi_+$, the set $\{\zeta \in \Pi_+ : |z_0| \le |\zeta| \le 1\}$ appearing in the
   displayed upper bounds for $|J_g f(i)|$ and $|I_g f(i)|$ is empty because $|z_0| = 2 > 1$.
3. **Line-integral difference-factor counterexample for $J_g$** (`main.tex` lines 134, 270): for
   $z_0 = 2 i$, $g(z) = \frac{(z - i)(z - 2 i)}{(z + i)(z + 2 i)} \in H^\infty(\Pi_+)$, and
   $f(z) = (z + i)^{-1} \in H^2(\Pi_+)$, one has $g(i) - g(z_0) = 0$ while
   $|J_g f(i)| = \int_0^1 \frac{(1 - t) t}{(3 - t)^3 (4 - t)}\,\mathrm{d}t > 0$.
4. **Line-integral difference-factor counterexample for $I_g$** (`main.tex` line 155): for
   $z_0 = 2 i$, $g(z) = (z + i)^{-1} \in H^\infty(\Pi_+)$, and
   $f(z) = \frac{(z - i)(z - 2 i)}{(z + i)^3} \in H^2(\Pi_+)$, one has $f(i) - f(z_0) = 0$ while
   $|I_g f(i)| = \int_0^1 \frac{(1 - t) t}{(3 - t)^5}\,\mathrm{d}t > 0$.
5. **Reproducing test-kernel norm and evaluation constants** (`main.tex` lines 141--147, 189--196):
   for $f_w(z) = \pi^{-1/2} (\mathrm{Im}\, w)^{3/2} (z - \overline{w})^{-2}$, one has
   $\|f_w\|_{H^2(\Pi_+)} = 2^{-1/2} \ne 1$ and
   $\mathrm{Im}\, i \, |f_i(i)| = \frac{1}{4 \sqrt{\pi}} \ne \frac{1}{\sqrt{\pi}}$.

## Main declarations

* `Papers.arxiv_1212_1526.erratum_theorem3a_counterexample`: counterexample $g(z) = \exp(i z)$
  to Theorem 3(a) for arbitrary $z_0 \in \Pi_+$.
* `Papers.arxiv_1212_1526.erratum_line134_empty_annulus`: emptiness of the modulus annulus
  $\{\zeta \in \Pi_+ : |z_0| \le |\zeta| \le 1\}$ at $z_0 = 2 i$.
* `Papers.arxiv_1212_1526.erratumSymbol134`, `Papers.arxiv_1212_1526.erratumHardy134`,
  `Papers.arxiv_1212_1526.uhpVolterraJ_erratum134_eq`,
  `Papers.arxiv_1212_1526.erratum_line134_segment_bound_false`: explicit $H^\infty(\Pi_+)$ and
  $H^2(\Pi_+)$ counterexample to the $|g(i) - g(z_0)|$ segment estimate for $J_g f(i)$.
* `Papers.arxiv_1212_1526.erratumSymbol155`, `Papers.arxiv_1212_1526.erratumHardy155`,
  `Papers.arxiv_1212_1526.uhpVolterraI_erratum155_eq`,
  `Papers.arxiv_1212_1526.erratum_line155_segment_bound_false`: explicit $H^\infty(\Pi_+)$ and
  $H^2(\Pi_+)$ counterexample to the $|f(i) - f(z_0)|$ segment estimate for $I_g f(i)$.
* `Papers.arxiv_1212_1526.erratum_line144_testFun_norm_ne_one`,
  `Papers.arxiv_1212_1526.erratum_line195_self_eval_factor`: exact norm and self-evaluation
  constants for `Complex.halfPlaneTestFun`.

## Source correspondence

* `main.tex` lines 133--135, 141--147, 154--156, 189--196, 214--221,
  and 269--271 (`arXiv:1212.1526 (2012-12-06)`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology Complex
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1212_1526

section Theorem3aCounterexample

/-- **Counterexample to Theorem 3(a)** (`main.tex` lines 214--221, `arXiv:1212.1526` (2012-12-06)):
for every basepoint $z_0 \in \Pi_+$, the symbol $g(z) = \exp(i z)$ satisfies every hypothesis of
Theorem 3(a)
($g \in H^\infty(\Pi_+)$, $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ bounded, $g \in B_\infty(\Pi_+)$,
and $\lim_{r \to 0} \sup_{\mathrm{Im}\, z < r} (\mathrm{Im}\, z)^{1/2} |g'(z)| = 0$), yet $J_g$
satisfies the uniform lower bound $\|J_g f_n\|_{B_\infty(\Pi_+)} \ge (2 e)^{-1}$ along the
translation sequence $f_n(z) = (z - n + i)^{-1}$ and is not compact from $H^2(\Pi_+)$ to
$B_\infty(\Pi_+)$. -/
theorem erratum_theorem3a_counterexample {z₀ : ℂ}
    (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (fun z : ℂ ↦ exp (I * z)) ∧
      IsBoundedHardyToBloch
        (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ (fun z : ℂ ↦ exp (I * z)) f) ∧
      IsBlochUHP (fun z : ℂ ↦ exp (I * z)) ∧
      Tendsto (uhpVolterraJSmallImSup (fun z : ℂ ↦ exp (I * z))) (𝓝 0) (𝓝 0) ∧
      (∀ n : ℕ, ENNReal.ofReal (1 / (2 * Real.exp 1)) ≤ halfPlaneBlochENorm
        (uhpVolterraJ z₀ (fun z : ℂ ↦ exp (I * z)) (halfPlaneShiftFun n))) ∧
      ¬ IsCompactHardyToBloch
        (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ (fun z : ℂ ↦ exp (I * z)) f) :=
  ⟨isBoundedHolomorphicOn_exp_I_mul,
    isBoundedHardyToBloch_uhpVolterraJ_exp_I_mul hz₀,
    isBlochUHP_exp_I_mul,
    tendsto_uhpVolterraJSmallImSup_exp_I_mul,
    le_halfPlaneBlochENorm_uhpVolterraJ_exp_I_mul_shiftFun hz₀,
    not_isCompactHardyToBloch_uhpVolterraJ_exp_I_mul hz₀⟩

end Theorem3aCounterexample

section AnnulusAndSegmentCounterexamples

private lemma add_mul_I_ne_zero {z : ℂ} {c : ℝ} (hz : 0 < z.im) (hc : 0 ≤ c) :
    z + (c : ℂ) * I ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
    zero_im] at him
  linarith

private lemma norm_sub_mul_I_le_norm_add_mul_I {z : ℂ} {c : ℝ} (hz : 0 ≤ z.im) (hc : 0 ≤ c) :
    ‖z - (c : ℂ) * I‖ ≤ ‖z + (c : ℂ) * I‖ := by
  have hsq : ‖z - (c : ℂ) * I‖ ^ 2 ≤ ‖z + (c : ℂ) * I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero]
    nlinarith
  nlinarith [norm_nonneg (z - (c : ℂ) * I), norm_nonneg (z + (c : ℂ) * I)]

private lemma one_le_norm_add_I {z : ℂ} (hz : 0 < z.im) : 1 ≤ ‖z + I‖ :=
  calc (1 : ℝ) ≤ z.im + 1 := by linarith
    _ = (z + I).im := by simp
    _ ≤ |(z + I).im| := le_abs_self _
    _ ≤ ‖z + I‖ := Complex.abs_im_le_norm _

private lemma deriv_inv_add_I_eq {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    deriv (fun w : ℂ ↦ (w + I)⁻¹) z = -((z + I) ^ 2)⁻¹ := by
  have hne : z + I ≠ 0 := by simpa using add_mul_I_ne_zero hz zero_le_one
  have hd : HasDerivAt (fun w : ℂ ↦ (w + I)⁻¹) (-1 / (z + I) ^ 2) z := by
    simpa using ((hasDerivAt_id z).add_const I).fun_inv hne
  rw [hd.deriv]; ring

private lemma segment_two_I_to_I (t : ℝ) :
    (1 - t) • (2 * I : ℂ) + t • (I : ℂ) = ((2 - t : ℝ) : ℂ) * I := by
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- **Emptiness of the modulus annulus at $z_0 = 2 i$** (`main.tex` lines 134, 155, 270,
`arXiv:1212.1526 (2012-12-06)`): the basepoint $z_0 = 2 i$ lies in $\Pi_+$, yet the set
$\{\zeta \in \Pi_+ : |z_0| \le |\zeta| \le 1\}$ is empty because $|2 i| = 2 > 1$. -/
theorem erratum_line134_empty_annulus :
    (2 * Complex.I : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet ∧
      {ζ : ℂ | ζ ∈ UpperHalfPlane.upperHalfPlaneSet ∧
        ‖(2 * Complex.I : ℂ)‖ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1} = ∅ := by
  refine ⟨by change 0 < (2 * Complex.I).im; simp, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro ζ ⟨_, hlow, hhigh⟩
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one] at hlow
  linarith

/-- Bounded holomorphic symbol on $\Pi_+$ vanishing at both $i$ and $2 i$:
$$g(z) = \frac{(z - i)(z - 2 i)}{(z + i)(z + 2 i)}.$$ -/
noncomputable def erratumSymbol134 (z : ℂ) : ℂ :=
  ((z - Complex.I) * (z - 2 * Complex.I)) / ((z + Complex.I) * (z + 2 * Complex.I))

/-- Definitional unfolding of `erratumSymbol134`. -/
theorem erratumSymbol134_def (z : ℂ) :
    erratumSymbol134 z =
      ((z - Complex.I) * (z - 2 * Complex.I)) / ((z + Complex.I) * (z + 2 * Complex.I)) :=
  rfl

@[simp, grind =]
theorem erratumSymbol134_I : erratumSymbol134 Complex.I = 0 := by
  simp [erratumSymbol134_def]

@[simp, grind =]
theorem erratumSymbol134_two_I : erratumSymbol134 (2 * Complex.I) = 0 := by
  simp [erratumSymbol134_def]

/-- Hardy function $f(z) = (z + i)^{-1} \in H^2(\Pi_+)$ paired with `erratumSymbol134`. -/
noncomputable def erratumHardy134 (z : ℂ) : ℂ := (z + Complex.I)⁻¹

/-- Definitional unfolding of `erratumHardy134`. -/
theorem erratumHardy134_def (z : ℂ) : erratumHardy134 z = (z + Complex.I)⁻¹ := rfl

/-- `erratumSymbol134` belongs to $H^\infty(\Pi_+)$ with supremum bound $1$. -/
theorem isBoundedHolomorphicOn_erratumSymbol134 :
    IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet erratumSymbol134 := by
  refine isBoundedHolomorphicOn_iff.mpr ⟨?_, 1, zero_le_one, fun z hz ↦ ?_⟩
  · intro z hz
    have hne1 : z + I ≠ 0 := by simpa using add_mul_I_ne_zero hz zero_le_one
    have hne2 : z + 2 * I ≠ 0 := by
      simpa using add_mul_I_ne_zero hz (by positivity : (0 : ℝ) ≤ 2)
    have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ (w - I) * (w - 2 * I)) z := by fun_prop
    have hden : DifferentiableAt ℂ (fun w : ℂ ↦ (w + I) * (w + 2 * I)) z := by fun_prop
    exact (hnum.div hden (mul_ne_zero hne1 hne2)).differentiableWithinAt
  · have hz_pos : 0 < z.im := hz
    have h1 : ‖z - I‖ ≤ ‖z + I‖ := by
      simpa using norm_sub_mul_I_le_norm_add_mul_I hz_pos.le zero_le_one
    have h2 : ‖z - 2 * I‖ ≤ ‖z + 2 * I‖ := by
      simpa using norm_sub_mul_I_le_norm_add_mul_I hz_pos.le (by positivity : (0 : ℝ) ≤ 2)
    rw [erratumSymbol134_def, norm_div, norm_mul, norm_mul]
    exact div_le_one_of_le₀ (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)) (by positivity)

/-- `erratumHardy134` belongs to $H^2(\Pi_+)$. -/
theorem isHalfPlaneHardyTwo_erratumHardy134 : IsHalfPlaneHardyTwo erratumHardy134 := by
  have hshift : IsHalfPlaneHardyTwo (fun z : ℂ ↦ (z - ((0 : ℕ) : ℂ) + I)⁻¹) :=
    isHalfPlaneHardyTwo_iff.mpr ⟨differentiableOn_halfPlaneShift 0,
      by rw [halfPlaneHardyTwoENormSq_shift]; exact ENNReal.ofReal_lt_top⟩
  exact hshift.congr fun z _ ↦ by simp [erratumHardy134_def]

/-- Exact evaluation of `uhpVolterraJ (2 * I) erratumSymbol134 erratumHardy134 I` via integration
by parts along the vertical segment $[2 i, i]$. -/
theorem uhpVolterraJ_erratum134_eq :
    uhpVolterraJ (2 * Complex.I) erratumSymbol134 erratumHardy134 Complex.I =
      -(((∫ t in (0 : ℝ)..1, (1 - t) * t / ((3 - t) ^ 3 * (4 - t)) : ℝ) : ℂ) * Complex.I) := by
  have hz₀ : (2 * I : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < (2 * I).im; simp
  have hI : (I : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < I.im; simp
  have hibp := uhpVolterraJ_add_uhpVolterraI hz₀
    isBoundedHolomorphicOn_erratumSymbol134.differentiableOn
    isHalfPlaneHardyTwo_erratumHardy134.differentiableOn hI
  simp only [uhpMult_apply, erratumSymbol134_I, erratumSymbol134_two_I, zero_mul, mul_zero,
    sub_self] at hibp
  have heq : uhpVolterraJ (2 * I) erratumSymbol134 erratumHardy134 I =
      -uhpVolterraI (2 * I) erratumSymbol134 erratumHardy134 I := eq_neg_of_add_eq_zero_left hibp
  rw [heq, neg_inj, uhpVolterraI_apply]
  have hint : ∫ t in (0 : ℝ)..1,
      deriv erratumHardy134 ((1 - t) • (2 * I) + t • I) *
        erratumSymbol134 ((1 - t) • (2 * I) + t • I) * (I - 2 * I) =
      ∫ t in (0 : ℝ)..1, (((1 - t) * t / ((3 - t) ^ 3 * (4 - t)) : ℝ) : ℂ) * I := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hw_uhp : ((2 - t : ℝ) : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < (((2 - t : ℝ) : ℂ) * I).im; simp; linarith [ht.2]
    rw [segment_two_I_to_I, show deriv erratumHardy134 (((2 - t : ℝ) : ℂ) * I) =
        -(((((2 - t : ℝ) : ℂ) * I) + I) ^ 2)⁻¹ by
      rw [show erratumHardy134 = fun w : ℂ ↦ (w + I)⁻¹ from funext erratumHardy134_def,
        deriv_inv_add_I_eq hw_uhp], erratumSymbol134_def]
    have hsub1 : ((2 - t : ℝ) : ℂ) * I - I = ((1 - t : ℝ) : ℂ) * I := by push_cast; ring
    have hsub2 : ((2 - t : ℝ) : ℂ) * I - 2 * I = -((t : ℂ) * I) := by push_cast; ring
    have hadd1 : ((2 - t : ℝ) : ℂ) * I + I = ((3 - t : ℝ) : ℂ) * I := by push_cast; ring
    have hadd2 : ((2 - t : ℝ) : ℂ) * I + 2 * I = ((4 - t : ℝ) : ℂ) * I := by push_cast; ring
    have h3 : ((3 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ht.2])
    have h4 : ((4 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ht.2])
    rw [hsub1, hsub2, hadd1, hadd2]
    have hsq3 : (((3 - t : ℝ) : ℂ) * I) ^ 2 = -(((3 - t : ℝ) : ℂ) ^ 2) := by
      rw [mul_pow, Complex.I_sq]; ring
    have hmul_num : (((1 - t : ℝ) : ℂ) * I) * -((t : ℂ) * I) = ((1 - t : ℝ) : ℂ) * (t : ℂ) := by
      calc (((1 - t : ℝ) : ℂ) * I) * -((t : ℂ) * I)
          = -(((1 - t : ℝ) : ℂ) * (t : ℂ) * I ^ 2) := by ring
        _ = ((1 - t : ℝ) : ℂ) * (t : ℂ) := by rw [Complex.I_sq]; ring
    have hmul_den : (((3 - t : ℝ) : ℂ) * I) * (((4 - t : ℝ) : ℂ) * I) =
        -(((3 - t : ℝ) : ℂ) * ((4 - t : ℝ) : ℂ)) := by
      calc (((3 - t : ℝ) : ℂ) * I) * (((4 - t : ℝ) : ℂ) * I)
          = ((3 - t : ℝ) : ℂ) * ((4 - t : ℝ) : ℂ) * I ^ 2 := by ring
        _ = -(((3 - t : ℝ) : ℂ) * ((4 - t : ℝ) : ℂ)) := by rw [Complex.I_sq]; ring
    rw [hsq3, hmul_num, hmul_den, show (I : ℂ) - 2 * I = -I by ring]
    push_cast
    have h3' : (3 - (t : ℂ)) ≠ 0 := by simpa using h3
    have h4' : (4 - (t : ℂ)) ≠ 0 := by simpa using h4
    field_simp [h3', h4']
  rw [hint, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]

/-- **Counterexample to the $|g(i) - g(z_0)|$ segment estimate for $J_g$** (`main.tex` lines 134,
270, `arXiv:1212.1526` (2012-12-06)): for $z_0 = 2 i \in \Pi_+$,
`erratumSymbol134` $\in H^\infty(\Pi_+)$, and `erratumHardy134` $\in H^2(\Pi_+)$, the endpoint
difference $g(i) - g(z_0)$ vanishes whereas $\|J_g f(i)\| > 0$. -/
theorem erratum_line134_segment_bound_false :
    IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet erratumSymbol134 ∧
      IsHalfPlaneHardyTwo erratumHardy134 ∧
      erratumSymbol134 Complex.I - erratumSymbol134 (2 * Complex.I) = 0 ∧
      0 < ‖uhpVolterraJ (2 * Complex.I) erratumSymbol134 erratumHardy134 Complex.I‖ := by
  refine ⟨isBoundedHolomorphicOn_erratumSymbol134, isHalfPlaneHardyTwo_erratumHardy134, by simp, ?_⟩
  have hpos : 0 < ∫ t in (0 : ℝ)..1, (1 - t) * t / ((3 - t) ^ 3 * (4 - t)) := by
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      exact mul_ne_zero (pow_ne_zero 3 (by linarith [ht.2])) (by linarith [ht.2])
    · intro t ht
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1.le)
        (mul_nonneg (pow_nonneg (by linarith [ht.2]) 3) (by linarith [ht.2]))
    · norm_num
  rw [uhpVolterraJ_erratum134_eq, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hpos.le]
  exact hpos

/-- Bounded holomorphic symbol $g(z) = (z + i)^{-1} \in H^\infty(\Pi_+)$ for line 155. -/
noncomputable def erratumSymbol155 (z : ℂ) : ℂ := (z + Complex.I)⁻¹

/-- Definitional unfolding of `erratumSymbol155`. -/
theorem erratumSymbol155_def (z : ℂ) : erratumSymbol155 z = (z + Complex.I)⁻¹ := rfl

/-- Hardy function on $\Pi_+$ vanishing at both $i$ and $2 i$:
$$f(z) = \frac{(z - i)(z - 2 i)}{(z + i)^3}.$$ -/
noncomputable def erratumHardy155 (z : ℂ) : ℂ :=
  ((z - Complex.I) * (z - 2 * Complex.I)) / (z + Complex.I) ^ 3

/-- Definitional unfolding of `erratumHardy155`. -/
theorem erratumHardy155_def (z : ℂ) :
    erratumHardy155 z = ((z - Complex.I) * (z - 2 * Complex.I)) / (z + Complex.I) ^ 3 :=
  rfl

@[simp, grind =]
theorem erratumHardy155_I : erratumHardy155 Complex.I = 0 := by
  simp [erratumHardy155_def]

@[simp, grind =]
theorem erratumHardy155_two_I : erratumHardy155 (2 * Complex.I) = 0 := by
  simp [erratumHardy155_def]

/-- `erratumSymbol155` belongs to $H^\infty(\Pi_+)$. -/
theorem isBoundedHolomorphicOn_erratumSymbol155 :
    IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet erratumSymbol155 :=
  isBoundedHolomorphicOn_inv_add_I

/-- Quantitative Hardy squared-norm bound
`halfPlaneHardyTwoENormSq erratumHardy155 ≤ ENNReal.ofReal (16 * π)`. -/
theorem halfPlaneHardyTwoENormSq_erratumHardy155_le :
    halfPlaneHardyTwoENormSq erratumHardy155 ≤ ENNReal.ofReal (16 * Real.pi) := by
  have hpt : ∀ z : ℂ, 0 < z.im → ‖erratumHardy155 z‖ ≤ ‖(4 : ℂ) * (z - ((0 : ℕ) : ℂ) + I)⁻¹‖ := by
    intro z hz
    have h1 : 1 ≤ ‖z + I‖ := one_le_norm_add_I hz
    have hsub1 : ‖z - I‖ ≤ ‖z + I‖ := by
      simpa using norm_sub_mul_I_le_norm_add_mul_I hz.le zero_le_one
    have hsub2 : ‖z - 2 * I‖ ≤ 4 * ‖z + I‖ := by
      calc ‖z - 2 * I‖ = ‖(z + I) - 3 * I‖ := by ring_nf
        _ ≤ ‖z + I‖ + ‖(3 : ℂ) * I‖ := norm_sub_le _ _
        _ = ‖z + I‖ + 3 := by rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
        _ ≤ 4 * ‖z + I‖ := by linarith
    have hpos : 0 < ‖z + I‖ := lt_of_lt_of_le zero_lt_one h1
    rw [erratumHardy155_def, norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, norm_inv,
      Nat.cast_zero, sub_zero]
    calc ‖z - I‖ * ‖z - 2 * I‖ / ‖z + I‖ ^ 3
        ≤ ‖z + I‖ * (4 * ‖z + I‖) / ‖z + I‖ ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul hsub1 hsub2 (norm_nonneg _) (norm_nonneg _))
            (by positivity)
      _ = 4 * ‖z + I‖⁻¹ := by field_simp [hpos.ne']
  have hle : halfPlaneHardyTwoENormSq erratumHardy155 ≤
      halfPlaneHardyTwoENormSq (fun z : ℂ ↦ (4 : ℂ) * (z - ((0 : ℕ) : ℂ) + I)⁻¹) := by
    rw [halfPlaneHardyTwoENormSq_le_iff]
    intro y hy
    refine (lintegral_mono fun x ↦ ?_).trans
      (lintegral_slice_le_halfPlaneHardyTwoENormSq _ hy)
    have hz : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simpa using hy
    exact pow_le_pow_left' (eNorm_le_iff_norm_le.mpr (hpt _ hz)) 2
  refine hle.trans_eq ?_
  rw [halfPlaneHardyTwoENormSq_const_mul, halfPlaneHardyTwoENormSq_shift,
    ← ofReal_norm, Complex.norm_ofNat, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  norm_num

/-- `erratumHardy155` belongs to $H^2(\Pi_+)$. -/
theorem isHalfPlaneHardyTwo_erratumHardy155 : IsHalfPlaneHardyTwo erratumHardy155 := by
  refine isHalfPlaneHardyTwo_iff.mpr ⟨?_,
    halfPlaneHardyTwoENormSq_erratumHardy155_le.trans_lt ENNReal.ofReal_lt_top⟩
  intro z hz
  have hne : z + I ≠ 0 := by simpa using add_mul_I_ne_zero hz zero_le_one
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ (w - I) * (w - 2 * I)) z := by fun_prop
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦ (w + I) ^ 3) z := by fun_prop
  exact (hnum.div hden (pow_ne_zero 3 hne)).differentiableWithinAt

/-- Exact evaluation of `uhpVolterraI (2 * I) erratumSymbol155 erratumHardy155 I` via integration
by parts along the vertical segment $[2 i, i]$. -/
theorem uhpVolterraI_erratum155_eq :
    uhpVolterraI (2 * Complex.I) erratumSymbol155 erratumHardy155 Complex.I =
      -((∫ t in (0 : ℝ)..1, (1 - t) * t / (3 - t) ^ 5 : ℝ) : ℂ) := by
  have hz₀ : (2 * I : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < (2 * I).im; simp
  have hI : (I : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < I.im; simp
  have hibp := uhpVolterraJ_add_uhpVolterraI hz₀
    isBoundedHolomorphicOn_erratumSymbol155.differentiableOn
    isHalfPlaneHardyTwo_erratumHardy155.differentiableOn hI
  simp only [uhpMult_apply, erratumHardy155_I, erratumHardy155_two_I, mul_zero, zero_mul,
    sub_self] at hibp
  have heq : uhpVolterraI (2 * I) erratumSymbol155 erratumHardy155 I =
      -uhpVolterraJ (2 * I) erratumSymbol155 erratumHardy155 I := eq_neg_of_add_eq_zero_right hibp
  rw [heq, neg_inj, uhpVolterraJ_apply]
  have hint : ∫ t in (0 : ℝ)..1,
      erratumHardy155 ((1 - t) • (2 * I) + t • I) *
        deriv erratumSymbol155 ((1 - t) • (2 * I) + t • I) * (I - 2 * I) =
      ∫ t in (0 : ℝ)..1, (((1 - t) * t / (3 - t) ^ 5 : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hw_uhp : ((2 - t : ℝ) : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < (((2 - t : ℝ) : ℂ) * I).im; simp; linarith [ht.2]
    rw [segment_two_I_to_I, show deriv erratumSymbol155 (((2 - t : ℝ) : ℂ) * I) =
        -(((((2 - t : ℝ) : ℂ) * I) + I) ^ 2)⁻¹ by
      rw [show erratumSymbol155 = fun w : ℂ ↦ (w + I)⁻¹ from funext erratumSymbol155_def,
        deriv_inv_add_I_eq hw_uhp], erratumHardy155_def]
    have hsub1 : ((2 - t : ℝ) : ℂ) * I - I = ((1 - t : ℝ) : ℂ) * I := by push_cast; ring
    have hsub2 : ((2 - t : ℝ) : ℂ) * I - 2 * I = -((t : ℂ) * I) := by push_cast; ring
    have hadd1 : ((2 - t : ℝ) : ℂ) * I + I = ((3 - t : ℝ) : ℂ) * I := by push_cast; ring
    have h3 : ((3 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ht.2])
    rw [hsub1, hsub2, hadd1]
    have hsq3 : (((3 - t : ℝ) : ℂ) * I) ^ 2 = -(((3 - t : ℝ) : ℂ) ^ 2) := by
      rw [mul_pow, Complex.I_sq]; ring
    have hcube3 : (((3 - t : ℝ) : ℂ) * I) ^ 3 = -(((3 - t : ℝ) : ℂ) ^ 3 * I) := by
      rw [mul_pow, Complex.I_pow_three]; ring
    have hmul_num : (((1 - t : ℝ) : ℂ) * I) * -((t : ℂ) * I) = ((1 - t : ℝ) : ℂ) * (t : ℂ) := by
      calc (((1 - t : ℝ) : ℂ) * I) * -((t : ℂ) * I)
          = -(((1 - t : ℝ) : ℂ) * (t : ℂ) * I ^ 2) := by ring
        _ = ((1 - t : ℝ) : ℂ) * (t : ℂ) := by rw [Complex.I_sq]; ring
    rw [hsq3, hcube3, hmul_num, show (I : ℂ) - 2 * I = -I by ring]
    push_cast
    have h3' : (3 - (t : ℂ)) ≠ 0 := by simpa using h3
    field_simp [h3', Complex.I_ne_zero]
  rw [hint, intervalIntegral.integral_ofReal]

/-- **Counterexample to the $|f(i) - f(z_0)|$ segment estimate for $I_g$** (`main.tex` line 155,
`arXiv:1212.1526` (2012-12-06)): for $z_0 = 2 i \in \Pi_+$,
`erratumSymbol155` $\in H^\infty(\Pi_+)$, and `erratumHardy155` $\in H^2(\Pi_+)$, the endpoint
difference $f(i) - f(z_0)$ vanishes whereas $\|I_g f(i)\| > 0$. -/
theorem erratum_line155_segment_bound_false :
    IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet erratumSymbol155 ∧
      IsHalfPlaneHardyTwo erratumHardy155 ∧
      erratumHardy155 Complex.I - erratumHardy155 (2 * Complex.I) = 0 ∧
      0 < ‖uhpVolterraI (2 * Complex.I) erratumSymbol155 erratumHardy155 Complex.I‖ := by
  refine ⟨isBoundedHolomorphicOn_erratumSymbol155, isHalfPlaneHardyTwo_erratumHardy155, by simp, ?_⟩
  have hpos : 0 < ∫ t in (0 : ℝ)..1, (1 - t) * t / (3 - t) ^ 5 := by
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      exact pow_ne_zero 5 (by linarith [ht.2])
    · intro t ht
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1.le)
        (pow_nonneg (by linarith [ht.2]) 5)
    · norm_num
  rw [uhpVolterraI_erratum155_eq, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact hpos

end AnnulusAndSegmentCounterexamples

section TestKernelConstants

/-- For every $w \in \Pi_+$, the test function `halfPlaneTestFun w` has Hardy norm
$2^{-1/2} \ne 1$. -/
theorem norm_halfPlaneTestFun_ne_one (w : UpperHalfPlane) :
    ‖halfPlaneTestFun w‖ ≠ 1 := by
  intro h1
  have hsq := norm_halfPlaneTestFun_sq w
  rw [h1] at hsq
  norm_num at hsq

/-- **Test-kernel $H^2(\Pi_+)$ norm discrepancy** (`main.tex` lines 141--144,
`arXiv:1212.1526` (2012-12-06)): at $w = i$, $\|f_i\|_{H^2(\Pi_+)} = 2^{-1/2} \ne 1$. -/
theorem erratum_line144_testFun_norm_ne_one :
    ‖halfPlaneTestFun UpperHalfPlane.I‖ = 1 / Real.sqrt 2 ∧
      ‖halfPlaneTestFun UpperHalfPlane.I‖ ≠ 1 :=
  ⟨norm_halfPlaneTestFun UpperHalfPlane.I, norm_halfPlaneTestFun_ne_one UpperHalfPlane.I⟩

/-- Weighted self-evaluation identity for `halfPlaneTestFun w`:
$\mathrm{Im}\, w \, \|f_w(w)\| = \frac{(\mathrm{Im}\, w)^{1/2}}{4 \sqrt{\pi}}$. -/
theorem im_mul_halfPlaneTestFun_self_norm (w : UpperHalfPlane) :
    w.im * ‖halfPlaneTestFun w (w : ℂ)‖ = w.im ^ (1 / 2 : ℝ) / (4 * Real.sqrt Real.pi) := by
  have hw := w.im_pos
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpow : w.im ^ (1 / 2 : ℝ) * w.im ^ (1 / 2 : ℝ) = w.im := by
    rw [← Real.rpow_add hw]
    norm_num
  rw [halfPlaneTestFun_self_norm]
  field_simp [hpi.ne', (Real.rpow_pos_of_pos hw _).ne']
  rw [sq, hpow]

/-- **Test-kernel self-evaluation prefactor discrepancy** (`main.tex` line 195,
`arXiv:1212.1526` (2012-12-06)): at $w = i$,
$\mathrm{Im}\, i \, \|f_i(i)\| = \frac{1}{4 \sqrt{\pi}} \ne \frac{1}{\sqrt{\pi}}$ (differing from
line 195 by the factor $\frac{1}{4}$ from $|w - \overline{w}|^2 = 4 (\mathrm{Im}\, w)^2$, matching
line 147). -/
theorem erratum_line195_self_eval_factor :
    (UpperHalfPlane.I : ℂ).im * ‖halfPlaneTestFun UpperHalfPlane.I (UpperHalfPlane.I : ℂ)‖ =
        1 / (4 * Real.sqrt Real.pi) ∧
      (UpperHalfPlane.I : ℂ).im * ‖halfPlaneTestFun UpperHalfPlane.I (UpperHalfPlane.I : ℂ)‖ ≠
        1 / Real.sqrt Real.pi := by
  have heval :
      (UpperHalfPlane.I : ℂ).im * ‖halfPlaneTestFun UpperHalfPlane.I (UpperHalfPlane.I : ℂ)‖ =
        1 / (4 * Real.sqrt Real.pi) := by
    rw [UpperHalfPlane.coe_im, im_mul_halfPlaneTestFun_self_norm, UpperHalfPlane.I_im,
      Real.one_rpow]
  refine ⟨heval, ?_⟩
  rw [heval]
  intro heq
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h4 : (1 : ℝ) = 4 := by
    field_simp [hpi.ne'] at heq
    linarith
  norm_num at h4

end TestKernelConstants

end Papers.arxiv_1212_1526
