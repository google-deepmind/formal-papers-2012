module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Fagnani, Sophie M. Fosson, Chiara
   Ravazzi, "A distributed classification/estimation algorithm for sensor networks",
   arXiv:1206.3793 (v1), https://arxiv.org/abs/1206.3793. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1206_3793.ProfileLikelihood
public import Papers.arxiv_1206_3793.GaussianMixtureProb

import TauCeti.Probability.StrongLaw

/-!
# Uniform Law of Large Numbers for the Profile Log-Likelihood

Formalizes Section 4.3's pointwise profile log-likelihood integrand `\mathcal{J}(s, θ)` (Eq. (15))
and the uniform law of large numbers in Eq. (14) on arbitrary compact sets `K ⊆ ℝ` under
`iidMixtureMeasure`, proved under standard Lean axioms.

## Formalization notes

* Eq. (15) in `IDCAforARXIV.tex` repeats the sign error from Eq. (6)
  (`+ \log(((1-p)/p)(\beta/\alpha))` inside the negated term) and leaves `\omega_j = \alpha`
  unexpanded instead of the optimal indicator `|s - θ| < δ`. Here `profileIntegrand` uses the
  exact `- Real.log ((1 - p) / p * (β / α))` sign and optimal classification threshold, matching
  `scaledLogLikelihood_eq` and `omegaHat`.
-/

public section

namespace Papers.arxiv_1206_3793

open Finset Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Topology

/-- Pointwise profile log-likelihood integrand `\mathcal{J}(s, θ)` from Section 4.3
(Eq. (15)) with the exact `- Real.log ((1 - p) / p * (β / α))`
sign and the substituted optimal indicator `|s - θ| < thresholdDelta α β p`. -/
noncomputable def profileIntegrand (α β p s θ : ℝ) : ℝ :=
  -((s - θ) ^ 2 / (2 * β ^ 2) +
    if |s - θ| < thresholdDelta α β p then
      (s - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
    else 0) + Real.log (p / (β * Real.sqrt (2 * Real.pi)))

theorem profileIntegrand_def (α β p s θ : ℝ) : profileIntegrand α β p s θ =
    -((s - θ) ^ 2 / (2 * β ^ 2) +
      if |s - θ| < thresholdDelta α β p then
        (s - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
      else 0) + Real.log (p / (β * Real.sqrt (2 * Real.pi))) := by rfl

/-- Exact identification of `profileLogLikelihood y α β p θ` with the empirical sample mean of
`profileIntegrand α β p (y j) θ`. -/
theorem profileLogLikelihood_eq_sampleMean_profileIntegrand {V : Type*} [Fintype V] [Nonempty V]
    (y : V → ℝ) {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1) (θ : ℝ) :
    profileLogLikelihood y α β p θ =
      sampleMean fun j : V ↦ profileIntegrand α β p (y j) θ := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [profileLogLikelihood_def,
    scaledLogLikelihood_eq y hα hαβ hp0 hp1 θ (omegaHat_mem y α β (thresholdDelta α β p) θ),
    sampleMean_apply]
  have hsum : ∑ j : V, profileIntegrand α β p (y j) θ =
      -(∑ j : V, ((y j - θ) ^ 2 / (2 * β ^ 2) +
        if omegaHat y α β (thresholdDelta α β p) θ j = α then
          (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
        else 0)) + (Fintype.card V : ℝ) * Real.log (p / (β * Real.sqrt (2 * Real.pi))) := by
    simp only [profileIntegrand_def, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [add_right_cancel_iff, neg_inj, add_left_cancel_iff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt : |y j - θ| < thresholdDelta α β p
    · simp [omegaHat_apply, hlt]
    · simp [omegaHat_apply, hlt, hαβ.ne']
  set S := ∑ j : V, ((y j - θ) ^ 2 / (2 * β ^ 2) +
    if omegaHat y α β (thresholdDelta α β p) θ j = α then
      (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
    else 0)
  rw [hsum, add_div, mul_div_cancel_left₀ _ hcard, neg_div, div_eq_inv_mul S, ← neg_mul]

/-- On prefix coordinates `Fin N`, `profileLogLikelihood` equals the average over `Finset.range N`
of `profileIntegrand`. -/
theorem profileLogLikelihood_fin_eq_inv_sum (N : ℕ) (hN : 1 ≤ N) (ω : ℕ → ℝ)
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1) (θ : ℝ) :
    profileLogLikelihood (fun i : Fin N ↦ ω i.1) α β p θ =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, profileIntegrand α β p (ω i) θ := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  rw [profileLogLikelihood_eq_sampleMean_profileIntegrand _ hα hαβ hp0 hp1 θ,
    sampleMean_apply, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range, div_eq_inv_mul]

/-- Exact two-branch maximum representation of `profileIntegrand`, showing continuity in `(s, θ)`
across the switching boundary `|s - θ| = δ`. -/
theorem profileIntegrand_eq_max {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) (s θ : ℝ) :
    profileIntegrand α β p s θ = max
      (-((s - θ) ^ 2 / (2 * α ^ 2)) + Real.log ((1 - p) / (α * Real.sqrt (2 * Real.pi))))
      (-((s - θ) ^ 2 / (2 * β ^ 2)) + Real.log (p / (β * Real.sqrt (2 * Real.pi)))) := by
  have hβ : 0 < β := hα.trans hαβ
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hδ : 0 < thresholdDelta α β p := thresholdDelta_pos hα hαβ hp_thresh
  have hdiff : 0 < α⁻¹ ^ 2 - β⁻¹ ^ 2 := by
    have h1 : β⁻¹ < α⁻¹ := inv_strictAnti₀ hα hαβ
    nlinarith [inv_pos.mpr hβ]
  have hlog : Real.log ((1 - p) / (α * Real.sqrt (2 * Real.pi))) =
      Real.log (p / (β * Real.sqrt (2 * Real.pi))) + Real.log ((1 - p) / p * (β / α)) := by
    have hmul : (1 - p) / (α * Real.sqrt (2 * Real.pi)) =
        (p / (β * Real.sqrt (2 * Real.pi))) * ((1 - p) / p * (β / α)) := by
      field_simp [hp0.ne', hα.ne', hβ.ne', hsqrt.ne']
    rw [hmul, Real.log_mul (by positivity) (by positivity)]
  have hlog_sq : Real.log ((1 - p) / p * (β / α)) =
      (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 * thresholdDelta α β p ^ 2 := by
    calc Real.log ((1 - p) / p * (β / α))
      _ = ((α⁻¹ ^ 2 - β⁻¹ ^ 2) / (α⁻¹ ^ 2 - β⁻¹ ^ 2)) * Real.log ((1 - p) / p * (β / α)) := by
          rw [div_self hdiff.ne', one_mul]
      _ = (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 *
            (2 * Real.log ((1 - p) / p * (β / α)) / (α⁻¹ ^ 2 - β⁻¹ ^ 2)) := by ring
      _ = (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 * thresholdDelta α β p ^ 2 := by
          rw [← sq_thresholdDelta hα hαβ hp_thresh]
  have hq : -((s - θ) ^ 2 / (2 * α ^ 2)) + Real.log ((1 - p) / (α * Real.sqrt (2 * Real.pi))) -
      (-((s - θ) ^ 2 / (2 * β ^ 2)) + Real.log (p / (β * Real.sqrt (2 * Real.pi)))) =
      (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 * (thresholdDelta α β p ^ 2 - (s - θ) ^ 2) := by
    rw [hlog, hlog_sq]; field_simp [hα.ne', hβ.ne']; ring
  have hbranch1 :
      -((s - θ) ^ 2 / (2 * β ^ 2) +
          ((s - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α)))) +
        Real.log (p / (β * Real.sqrt (2 * Real.pi))) =
      -((s - θ) ^ 2 / (2 * α ^ 2)) + Real.log ((1 - p) / (α * Real.sqrt (2 * Real.pi))) := by
    rw [hlog]; field_simp [hα.ne', hβ.ne']; ring
  rw [profileIntegrand_def]
  by_cases hlt : |s - θ| < thresholdDelta α β p
  · have hsq : (s - θ) ^ 2 < thresholdDelta α β p ^ 2 := by
      simpa only [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg (s - θ)]) hlt
    have hpos : 0 < (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 * (thresholdDelta α β p ^ 2 - (s - θ) ^ 2) :=
      mul_pos (half_pos hdiff) (sub_pos.mpr hsq)
    simp only [hlt, ↓reduceIte, hbranch1]
    exact (max_eq_left (by linarith)).symm
  · have hsq : thresholdDelta α β p ^ 2 ≤ (s - θ) ^ 2 := by
      simpa only [sq_abs] using sq_le_sq' (by linarith [hδ, not_lt.mp hlt]) (not_lt.mp hlt)
    have hnonpos : (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 * (thresholdDelta α β p ^ 2 - (s - θ) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (half_pos hdiff).le (sub_nonpos.mpr hsq)
    simp only [hlt, ↓reduceIte, add_zero]
    exact (max_eq_right (by linarith)).symm

private lemma continuous_profileIntegrand {α β p : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hp0 : 0 < p) (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) :
    Continuous fun z : ℝ × ℝ ↦ profileIntegrand α β p z.1 z.2 := by
  simp_rw [profileIntegrand_eq_max hα hαβ hp0 hp1 hp_thresh]
  fun_prop

theorem integrable_profileIntegrand {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p)
    (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar θ : ℝ) :
    Integrable (fun s ↦ profileIntegrand α β p s θ) (gaussianMixtureMeasure α β p θStar) := by
  set μ := gaussianMixtureMeasure α β p θStar
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  have hq (σ c : ℝ) : Integrable (fun s ↦ -((s - θ) ^ 2 / (2 * σ ^ 2)) + c) μ := by
    have hsq : Integrable (fun s : ℝ ↦ (s - θ) ^ 2) μ := by
      have h1 := ((integrable_sq_gaussianMixtureMeasure α β p θStar).sub
        ((integrable_id_gaussianMixtureMeasure α β p θStar).const_mul (2 * θ))).add
        (integrable_const (θ ^ 2))
      refine h1.congr (.of_forall fun s ↦ ?_)
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact (hsq.div_const (2 * σ ^ 2)).neg.add (integrable_const c)
  have h1 := hq α (Real.log ((1 - p) / (α * Real.sqrt (2 * Real.pi))))
  have h2 := hq β (Real.log (p / (β * Real.sqrt (2 * Real.pi))))
  have hm : Measurable fun s ↦ profileIntegrand α β p s θ :=
    (continuous_profileIntegrand hα hαβ hp0 hp1 hp_thresh).comp
      (continuous_id.prodMk continuous_const) |>.measurable
  refine (h1.abs.add h2.abs).mono' hm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [profileIntegrand_eq_max hα hαβ hp0 hp1 hp_thresh, Real.norm_eq_abs]
  set a := -((s - θ) ^ 2 / (2 * α ^ 2)) + Real.log ((1 - p) / (α * Real.sqrt (2 * Real.pi)))
  set b := -((s - θ) ^ 2 / (2 * β ^ 2)) + Real.log (p / (β * Real.sqrt (2 * Real.pi)))
  change |max a b| ≤ |a| + |b|
  exact abs_le.mpr ⟨by linarith [le_max_left a b, neg_abs_le a, abs_nonneg b],
    max_le ((le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg b)))
      ((le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg a)))⟩

private lemma abs_max_sub_max_le (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_le]; constructor
  · rcases le_total a₂ b₂ with h2 | h2
    · rw [max_eq_right h2]
      linarith [le_max_right a₁ b₁, le_abs_self (b₂ - b₁), abs_sub_comm b₂ b₁,
        le_max_right |a₁ - a₂| |b₁ - b₂|]
    · rw [max_eq_left h2]
      linarith [le_max_left a₁ b₁, le_abs_self (a₂ - a₁), abs_sub_comm a₂ a₁,
        le_max_left |a₁ - a₂| |b₁ - b₂|]
  · rcases le_total a₁ b₁ with h1 | h1
    · rw [max_eq_right h1]
      linarith [le_max_right a₂ b₂, le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
    · rw [max_eq_left h1]
      linarith [le_max_left a₂ b₂, le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]

private lemma abs_profileIntegrand_sub_le {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p)
    (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) {R : ℝ} (s θ θ' : ℝ)
    (hθ : |θ| ≤ R) (hθ' : |θ'| ≤ R) :
    |profileIntegrand α β p s θ - profileIntegrand α β p s θ'| ≤
      α⁻¹ ^ 2 * (|s| + R) * |θ - θ'| := by
  have hquad {σ : ℝ} (hσ : α ≤ σ) (c : ℝ) :
      |(-((s - θ) ^ 2 / (2 * σ ^ 2)) + c) - (-((s - θ') ^ 2 / (2 * σ ^ 2)) + c)| ≤
        α⁻¹ ^ 2 * (|s| + R) * |θ - θ'| := by
    have hσ0 : 0 < σ := hα.trans_le hσ
    rw [show (-((s - θ) ^ 2 / (2 * σ ^ 2)) + c) - (-((s - θ') ^ 2 / (2 * σ ^ 2)) + c) =
        (θ - θ') * (2 * s - θ - θ') / (2 * σ ^ 2) by ring,
      abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * σ ^ 2)]
    have h2s : |2 * s| = 2 * |s| := by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have htri : |2 * s - θ - θ'| ≤ 2 * (|s| + R) := by
      linarith [abs_sub (2 * s - θ) θ', abs_sub (2 * s) θ]
    have hinv : (2 * σ ^ 2)⁻¹ ≤ (2 * α ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hσ) zero_le_two)
    calc |θ - θ'| * |2 * s - θ - θ'| / (2 * σ ^ 2)
      _ ≤ |θ - θ'| * (2 * (|s| + R)) / (2 * σ ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri (abs_nonneg _)) (by positivity)
      _ = |θ - θ'| * (2 * (|s| + R)) * (2 * σ ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ |θ - θ'| * (2 * (|s| + R)) * (2 * α ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (mul_nonneg (abs_nonneg _)
            (by linarith [abs_nonneg s, (abs_nonneg θ).trans hθ]))
      _ = α⁻¹ ^ 2 * (|s| + R) * |θ - θ'| := by field_simp [hα.ne']
  rw [profileIntegrand_eq_max hα hαβ hp0 hp1 hp_thresh,
    profileIntegrand_eq_max hα hαβ hp0 hp1 hp_thresh]
  exact (abs_max_sub_max_le _ _ _ _).trans (max_le (hquad le_rfl _) (hquad hαβ.le _))

/-- Continuity of the population profile objective `θ ↦ ∫ s, profileIntegrand α β p s θ dμ`. -/
theorem continuous_expectedProfileIntegrand {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p)
    (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ) :
    Continuous fun θ : ℝ ↦
      ∫ s, profileIntegrand α β p s θ ∂gaussianMixtureMeasure α β p θStar := by
  set μ := gaussianMixtureMeasure α β p θStar
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  have habs_int : Integrable (fun s : ℝ ↦ |s|) μ :=
    (integrable_id_gaussianMixtureMeasure α β p θStar).abs
  refine continuous_iff_continuousAt.mpr fun θ₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  set R : ℝ := |θ₀| + 1
  set L : ℝ := α⁻¹ ^ 2 * (∫ s, |s| ∂μ + R) + 1
  have hL : 0 < L := by
    have hnn : 0 ≤ ∫ s, |s| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
    have hR : 0 ≤ R := by positivity
    positivity
  refine ⟨min 1 (ε / L), lt_min one_pos (div_pos hε hL), fun {θ} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hθ0 : |θ₀| ≤ R := by linarith
  have hθ : |θ| ≤ R := by
    linarith [abs_sub_abs_le_abs_sub θ θ₀, lt_of_lt_of_le hdist (min_le_left _ _)]
  have hint1 := integrable_profileIntegrand hα hαβ hp0 hp1 hp_thresh θStar θ
  have hint0 := integrable_profileIntegrand hα hαβ hp0 hp1 hp_thresh θStar θ₀
  have hdom : Integrable (fun s : ℝ ↦ α⁻¹ ^ 2 * (|s| + R) * |θ - θ₀|) μ :=
    ((habs_int.add (integrable_const R)).const_mul _).mul_const _
  calc |∫ s, profileIntegrand α β p s θ ∂μ - ∫ s, profileIntegrand α β p s θ₀ ∂μ|
    _ = |∫ s, (profileIntegrand α β p s θ - profileIntegrand α β p s θ₀) ∂μ| := by
        rw [integral_sub hint1 hint0]
    _ ≤ ∫ s, |profileIntegrand α β p s θ - profileIntegrand α β p s θ₀| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ s, α⁻¹ ^ 2 * (|s| + R) * |θ - θ₀| ∂μ :=
        integral_mono (hint1.sub hint0).abs hdom fun s ↦
          abs_profileIntegrand_sub_le hα hαβ hp0 hp1 hp_thresh s θ θ₀ hθ hθ0
    _ = α⁻¹ ^ 2 * (∫ s, |s| ∂μ + R) * |θ - θ₀| := by
        rw [integral_mul_const, integral_const_mul,
          integral_add habs_int (integrable_const R), integral_const, probReal_univ, one_smul]
    _ < L * (ε / L) := by
        have hlt : α⁻¹ ^ 2 * (∫ s, |s| ∂μ + R) < L := by linarith
        exact mul_lt_mul' hlt.le (lt_of_lt_of_le hdist (min_le_right _ _)) (abs_nonneg _) hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- **Section 4.3 Uniform Law of Large Numbers** (Eq. (14)):
for every compact set `K ⊆ ℝ`, almost surely under `iidMixtureMeasure α β p θStar`,
`sup_{θ ∈ K} |L_N(θ, ω̂(θ)) - ∫ J(s, θ) f(s) ds| → 0` as `N → ∞`. -/
theorem uniform_lln_profileLogLikelihood {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p)
    (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ) {K : Set ℝ}
    (hK : IsCompact K) :
    ∀ᵐ ω ∂iidMixtureMeasure α β p θStar,
      Tendsto (fun N : ℕ ↦ sSup ((fun θ ↦
        |profileLogLikelihood (fun i : Fin N ↦ ω i.1) α β p θ -
          ∫ s, profileIntegrand α β p s θ ∂gaussianMixtureMeasure α β p θStar|) '' K))
        atTop (𝓝 0) := by
  by_cases hKne : K.Nonempty
  · set μ := gaussianMixtureMeasure α β p θStar
    set P := iidMixtureMeasure α β p θStar
    have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
    have := isProbabilityMeasure_iidMixtureMeasure α β p θStar
    have habs_int : Integrable (fun s : ℝ ↦ |s|) μ :=
      (integrable_id_gaussianMixtureMeasure α β p θStar).abs
    obtain ⟨R₀, hKR⟩ := hK.isBounded.subset_closedBall 0
    set R : ℝ := max R₀ 0
    have hK_bd : ∀ θ ∈ K, |θ| ≤ R := fun θ hθ ↦ by
      have hm := Metric.mem_closedBall.mp (hKR hθ)
      rw [Real.dist_eq, sub_zero] at hm
      exact hm.trans (le_max_left _ _)
    have hR : 0 ≤ R := le_max_right _ _
    set M_abs : ℝ := ∫ s, |s| ∂μ
    have hM_nn : 0 ≤ M_abs := integral_nonneg fun _ ↦ abs_nonneg _
    set L : ℝ := α⁻¹ ^ 2 * (M_abs + 1 + R) + 1
    have hL : 0 < L := by positivity
    have hcov (m : ℕ) :
        ∃ F : Finset ℝ, (∀ θ₀ ∈ F, θ₀ ∈ K) ∧
          ∀ θ ∈ K, ∃ θ₀ ∈ F, |θ - θ₀| < ((m : ℝ) + 1)⁻¹ / (4 * L) := by
      let r : ℝ := ((m : ℝ) + 1)⁻¹ / (4 * L)
      have hr : 0 < r := by positivity
      obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 r)
        (fun _ ↦ Metric.isOpen_ball)
        fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hr⟩
      classical
      refine ⟨s.image Subtype.val, fun θ₀ hθ₀ ↦ ?_, fun θ hθ ↦ ?_⟩
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hθ₀; exact x.2
      · obtain ⟨x, hx, hxb⟩ := Set.mem_iUnion₂.mp (hs hθ)
        exact ⟨x.1, Finset.mem_image_of_mem _ hx, Real.dist_eq _ _ ▸ hxb⟩
    choose F hFK hFcov using hcov
    have hslln_abs : ∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, |ω i|) atTop (𝓝 M_abs) := by
      have h := TauCeti.Probability.strong_law_ae_infinitePi μ habs_int
      dsimp only [P, M_abs]; rw [iidMixtureMeasure_def]
      exact h.mono fun _ hω ↦ by simpa [smul_eq_mul] using hω
    have hslln_pt (m : ℕ) (θ₀ : F m) : ∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, profileIntegrand α β p (ω i) θ₀.1)
          atTop (𝓝 (∫ s, profileIntegrand α β p s θ₀.1 ∂μ)) := by
      have h := TauCeti.Probability.strong_law_ae_infinitePi μ
        (integrable_profileIntegrand hα hαβ hp0 hp1 hp_thresh θStar θ₀.1)
      dsimp only [P]; rw [iidMixtureMeasure_def]
      exact h.mono fun _ hω ↦ by simpa [smul_eq_mul] using hω
    have hall_pt : ∀ᵐ ω ∂P, ∀ (m : ℕ) (θ₀ : F m),
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, profileIntegrand α β p (ω i) θ₀.1)
          atTop (𝓝 (∫ s, profileIntegrand α β p s θ₀.1 ∂μ)) :=
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun θ₀ ↦ hslln_pt m θ₀
    filter_upwards [hslln_abs, hall_pt] with ω hω_abs hω_pt
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
    set δm : ℝ := ((m : ℝ) + 1)⁻¹
    have hδm_pos : 0 < δm := by positivity
    have hδm_lt : δm < ε / 2 := by
      have h2 : 2 / ε < (m : ℝ) + 1 := hm.trans (by linarith)
      rw [div_lt_iff₀ hε] at h2
      dsimp only [δm]; rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      linarith
    have hev_abs : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, |ω i| ≤ M_abs + 1 :=
      hω_abs.eventually (ge_mem_nhds (by linarith : M_abs < M_abs + 1))
    have hev_pts : ∀ᶠ N : ℕ in atTop, ∀ θ₀ ∈ F m,
        |profileLogLikelihood (fun i : Fin N ↦ ω i.1) α β p θ₀ -
          ∫ s, profileIntegrand α β p s θ₀ ∂μ| < δm / 2 := by
      have hf : ∀ θ₀ : F m, ∀ᶠ N : ℕ in atTop,
          |profileLogLikelihood (fun i : Fin N ↦ ω i.1) α β p θ₀.1 -
            ∫ s, profileIntegrand α β p s θ₀.1 ∂μ| < δm / 2 := fun θ₀ ↦ by
        filter_upwards [eventually_ge_atTop 1,
          (hω_pt m θ₀).eventually (Metric.ball_mem_nhds _ (half_pos hδm_pos))] with N hN hball
        rw [Real.dist_eq] at hball
        rwa [profileLogLikelihood_fin_eq_inv_sum N hN ω hα hαβ hp0 hp1 θ₀.1]
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (Filter.eventually_all.mpr hf)
      exact eventually_atTop.mpr ⟨M₀, fun N hN θ₀ hθ₀ ↦ hM₀ N hN ⟨θ₀, hθ₀⟩⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (hev_abs.and hev_pts))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hN1, hN_abs, hN_pts⟩ := hN₀ N hN
    have hsup_nn : 0 ≤ sSup ((fun θ ↦
        |profileLogLikelihood (fun i : Fin N ↦ ω i.1) α β p θ -
          ∫ s, profileIntegrand α β p s θ ∂μ|) '' K) :=
      Real.sSup_nonneg fun y hy ↦ by rcases hy with ⟨θ, _, rfl⟩; exact abs_nonneg _
    have hsup_le : sSup ((fun θ ↦
        |profileLogLikelihood (fun i : Fin N ↦ ω i.1) α β p θ -
          ∫ s, profileIntegrand α β p s θ ∂μ|) '' K) ≤ δm := by
      refine csSup_le (hKne.image _) ?_
      rintro _ ⟨θ, hθK, rfl⟩
      obtain ⟨θ₀, hθ₀F, hdist⟩ := hFcov m θ hθK
      have hθ₀K : θ₀ ∈ K := hFK m θ₀ hθ₀F
      have hN_lip : |profileLogLikelihood (fun i : Fin N ↦ ω i.1) α β p θ -
          profileLogLikelihood (fun i : Fin N ↦ ω i.1) α β p θ₀| ≤ L * |θ - θ₀| := by
        rw [profileLogLikelihood_fin_eq_inv_sum N hN1 ω hα hαβ hp0 hp1 θ,
          profileLogLikelihood_fin_eq_inv_sum N hN1 ω hα hαβ hp0 hp1 θ₀,
          ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        have hN_pos : (0 : ℝ) < N := by positivity
        have hsum_le : |∑ i ∈ Finset.range N,
            (profileIntegrand α β p (ω i) θ - profileIntegrand α β p (ω i) θ₀)| ≤
            ∑ i ∈ Finset.range N, α⁻¹ ^ 2 * (|ω i| + R) * |θ - θ₀| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            abs_profileIntegrand_sub_le hα hαβ hp0 hp1 hp_thresh (ω i) θ θ₀
              (hK_bd θ hθK) (hK_bd θ₀ hθ₀K))
        have hsum_eq : (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, α⁻¹ ^ 2 * (|ω i| + R) * |θ - θ₀| =
            α⁻¹ ^ 2 * ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, |ω i| + R) * |θ - θ₀| := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          field_simp [hN_pos.ne']
        refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
          (hsum_eq ▸ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        have h1 : α⁻¹ ^ 2 * ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, |ω i| + R) ≤
            α⁻¹ ^ 2 * (M_abs + 1 + R) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        linarith
      have hI_lip : |∫ s, profileIntegrand α β p s θ ∂μ -
          ∫ s, profileIntegrand α β p s θ₀ ∂μ| ≤ L * |θ - θ₀| := by
        have hint := integrable_profileIntegrand hα hαβ hp0 hp1 hp_thresh θStar θ
        have hint0 := integrable_profileIntegrand hα hαβ hp0 hp1 hp_thresh θStar θ₀
        have hdom : Integrable (fun s : ℝ ↦ α⁻¹ ^ 2 * (|s| + R) * |θ - θ₀|) μ :=
          ((habs_int.add (integrable_const R)).const_mul _).mul_const _
        calc |∫ s, profileIntegrand α β p s θ ∂μ - ∫ s, profileIntegrand α β p s θ₀ ∂μ|
          _ = |∫ s, (profileIntegrand α β p s θ - profileIntegrand α β p s θ₀) ∂μ| := by
              rw [integral_sub hint hint0]
          _ ≤ ∫ s, |profileIntegrand α β p s θ - profileIntegrand α β p s θ₀| ∂μ :=
              abs_integral_le_integral_abs
          _ ≤ ∫ s, α⁻¹ ^ 2 * (|s| + R) * |θ - θ₀| ∂μ :=
              integral_mono (hint.sub hint0).abs hdom fun s ↦
                abs_profileIntegrand_sub_le hα hαβ hp0 hp1 hp_thresh s θ θ₀
                  (hK_bd θ hθK) (hK_bd θ₀ hθ₀K)
          _ = α⁻¹ ^ 2 * (M_abs + R) * |θ - θ₀| := by
              rw [integral_mul_const, integral_const_mul,
                integral_add habs_int (integrable_const R), integral_const, probReal_univ, one_smul]
          _ ≤ L * |θ - θ₀| := mul_le_mul_of_nonneg_right
              (by linarith [sq_nonneg α⁻¹]) (abs_nonneg _)
      have hL_rad : L * |θ - θ₀| < δm / 4 := by
        have hm' := mul_lt_mul_of_pos_left hdist hL
        change L * |θ - θ₀| < L * (δm / (4 * L)) at hm'
        exact hm'.trans_eq (by field_simp [hL.ne'])
      have hpt := hN_pts θ₀ hθ₀F
      have h1 := abs_sub_le
        (profileLogLikelihood (fun i : Fin N ↦ ω i.1) α β p θ)
        (profileLogLikelihood (fun i : Fin N ↦ ω i.1) α β p θ₀)
        (∫ s, profileIntegrand α β p s θ ∂μ)
      have h2 := abs_sub_le
        (profileLogLikelihood (fun i : Fin N ↦ ω i.1) α β p θ₀)
        (∫ s, profileIntegrand α β p s θ₀ ∂μ)
        (∫ s, profileIntegrand α β p s θ ∂μ)
      rw [abs_sub_comm (∫ s, profileIntegrand α β p s θ₀ ∂μ)] at h2
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
    exact hsup_le.trans_lt (hδm_lt.trans (half_lt_self hε))
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact .of_forall fun _ ↦ by simp

end Papers.arxiv_1206_3793
