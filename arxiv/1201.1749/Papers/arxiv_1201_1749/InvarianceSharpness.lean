module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Operator Covariant
   Transform and Local Principle", arXiv:1201.1749 (v1), https://arxiv.org/abs/1201.1749, DOI:
   https://doi.org/10.1088/1751-8113/45/24/244022. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1749.InvarianceAndUniqueness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# `p = ∞` Sharpness Counterexample for Section 4 Lemmas 1 and 2

Formalization of the `p = ∞` sharpness counterexample showing that the `p ≠ ∞` hypothesis in
Section 4 Lemmas 1 and 2 (`homogeneous_eq_iff_simonenkoSymbol`,
`homogeneous_shiftInvariant_eq_iff_simonenkoSymbol`, and `homogeneous_eq_of_locallyEquivAt`) of
Vladimir V. Kisil, *Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`) is
strictly necessary.

On `G = Multiplicative (Fin 1 → ℝ)` with `F_e = euclidClosedUnitBall 1`, we construct an explicit
rank-one compact operator `K : Lp ℂ ∞ μG →L[ℂ] Lp ℂ ∞ μG` from an ultrafilter limit of
logarithmic Cesàro averages `logCesaroAvg` on `L^∞(ℝ)`. This operator `K` is nonzero, compact,
homogeneous, shift-invariant, locally equivalent to `0` at every `g : G`, and has vanishing
Simonenko symbol `S_K(h) = 0` everywhere (`not_homogeneous_eq_of_locallyEquivAt_top`).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

open CovariantTransform SimonenkoLocal

private lemma ae_norm_le_norm_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ ∞ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have h1 : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ∞ μ := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f), eLpNormEssSup_eq_essSup_eNorm]
    exact ae_le_essSup
  exact h1.mono fun x hx ↦ by
    rw [Lp.norm_def, ← toReal_eNorm]; exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hx

private lemma intervalIntegrable_addInv_mul_lp (b : ℝ) {u v : ℝ}
    (hu : 0 < u + b) (hv : 0 < v + b) (f : Lp ℂ ∞ (volume : Measure ℝ)) :
    IntervalIntegrable (fun x : ℝ ↦ (((x + b)⁻¹ : ℝ) : ℂ) * f x) volume u v := by
  have hle : ∀ {p q : ℝ}, p ≤ q → 0 < p + b →
      IntervalIntegrable (fun x : ℝ ↦ (((x + b)⁻¹ : ℝ) : ℂ) * f x) volume p q :=
    fun {p q} hpq hp ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
      have hfin : Fact ((volume.restrict (Set.Ioc p q)) Set.univ < ⊤) := ⟨by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact measure_Ioc_lt_top⟩
      have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (((x + b)⁻¹ : ℝ) : ℂ) * f x)
          (volume.restrict (Set.Ioc p q)) :=
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_inv.comp (measurable_id.add_const b))).aestronglyMeasurable.restrict).mul
          (Lp.aestronglyMeasurable f).restrict
      refine (memLp_top_of_bound hmeas ((p + b)⁻¹ * ‖f‖) ?_).integrable le_top
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc p q)),
        ae_restrict_of_ae (ae_norm_le_norm_top f)] with x hx hfx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos (hp.trans (by linarith [hx.1]))]
      exact mul_le_mul (inv_anti₀ hp (by linarith [hx.1])) hfx (norm_nonneg _)
        (inv_nonneg.mpr hp.le)
  exact (le_total u v).elim (hle · hu) fun h ↦ (hle h hv).symm

private lemma intervalIntegrable_inv_mul_lp {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : Lp ℂ ∞ (volume : Measure ℝ)) :
    IntervalIntegrable (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ) * f x) volume a b := by
  simpa only [add_zero] using intervalIntegrable_addInv_mul_lp 0 (by simpa) (by simpa) f

/-- The constant function `1` as an element of `Lp ℂ ∞ (volume : Measure ℝ)`. -/
noncomputable def constOneLinf : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_of_bound aestronglyMeasurable_const 1
    (.of_forall fun _ ↦ by norm_num)).toLp (fun _ ↦ (1 : ℂ))

private lemma coeFn_constOneLinf : (constOneLinf : ℝ → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) :=
  MemLp.coeFn_toLp _

/-- Logarithmic Cesàro average `(log R)⁻¹ ∫_{1}^{R} x⁻¹ f(x) dx` for `1 < R`, and `0`
otherwise. -/
noncomputable def logCesaroAvg (f : Lp ℂ ∞ (volume : Measure ℝ)) (R : ℝ) : ℂ :=
  if 1 < R then ((Real.log R)⁻¹ : ℝ) • ∫ x in Set.Ioc (1 : ℝ) R, ((x⁻¹ : ℝ) : ℂ) * f x else 0

private lemma norm_intervalIntegral_inv_le (f : Lp ℂ ∞ (volume : Measure ℝ))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ‖∫ x in a..b, ((x⁻¹ : ℝ) : ℂ) * f x‖ ≤ |Real.log (b / a)| * ‖f‖ := by
  have hle : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      ‖∫ x in u..v, ((x⁻¹ : ℝ) : ℂ) * f x‖ ≤ Real.log (v / u) * ‖f‖ := fun {u v} hu huv ↦ by
    rw [intervalIntegral.integral_of_le huv]
    have hint_f := (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp
      (intervalIntegrable_inv_mul_lp hu (hu.trans_le huv) f)
    have hint_bd : IntegrableOn (fun x : ℝ ↦ x⁻¹ * ‖f‖) (Set.Ioc u v) volume :=
      ((continuousOn_inv₀.mono fun (x : ℝ) (hx : x ∈ Set.Icc u v) ↦
        ne_of_gt (lt_of_lt_of_le hu hx.1)).mul continuousOn_const).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    calc ‖∫ x in Set.Ioc u v, ((x⁻¹ : ℝ) : ℂ) * f x‖
      _ ≤ ∫ x in Set.Ioc u v, ‖((x⁻¹ : ℝ) : ℂ) * f x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioc u v, x⁻¹ * ‖f‖ := by
          refine setIntegral_mono_ae_restrict hint_f.norm hint_bd ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc u v)),
            ae_restrict_of_ae (ae_norm_le_norm_top f)] with x hx hfx
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (hu.trans hx.1)]
          exact mul_le_mul_of_nonneg_left hfx (inv_nonneg.mpr (hu.trans hx.1).le)
      _ = Real.log (v / u) * ‖f‖ := by
          rw [← intervalIntegral.integral_of_le huv, intervalIntegral.integral_mul_const,
            integral_inv_of_pos hu (hu.trans_le huv)]
  rcases le_total a b with hab | hba
  · exact (hle ha hab).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg f))
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (hle hb hba).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    rw [← inv_div b a, Real.log_inv]; exact neg_le_abs _

private lemma norm_logCesaroAvg_le (f : Lp ℂ ∞ (volume : Measure ℝ)) (R : ℝ) :
    ‖logCesaroAvg f R‖ ≤ ‖f‖ := by
  rw [logCesaroAvg]; split_ifs with hR
  · have hlog := Real.log_pos hR
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlog.le), ← intervalIntegral.integral_of_le
      hR.le]
    have hbd := norm_intervalIntegral_inv_le f zero_lt_one (zero_lt_one.trans hR)
    rw [div_one, abs_of_pos hlog] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hlog.le)).trans_eq
      (inv_mul_cancel_left₀ hlog.ne' ‖f‖)
  · rw [norm_zero]; exact norm_nonneg f

private lemma logCesaroAvg_constOneLinf {R : ℝ} (hR : 1 < R) :
    logCesaroAvg constOneLinf R = 1 := by
  rw [logCesaroAvg, ite_eq_left_iff.mpr fun h ↦ absurd hR h]
  have hcongr : ∫ x in Set.Ioc (1 : ℝ) R, ((x⁻¹ : ℝ) : ℂ) * constOneLinf x =
      ∫ x in Set.Ioc (1 : ℝ) R, ((x⁻¹ : ℝ) : ℂ) :=
    setIntegral_congr_ae measurableSet_Ioc (coeFn_constOneLinf.mono fun x hx _ ↦ by rw [hx,
      mul_one])
  have hof : ∫ x in Set.Ioc (1 : ℝ) R, ((x⁻¹ : ℝ) : ℂ) =
      ((∫ x in Set.Ioc (1 : ℝ) R, x⁻¹ : ℝ) : ℂ) := integral_ofReal
  rw [hcongr, hof, ← intervalIntegral.integral_of_le hR.le,
    integral_inv_of_pos zero_lt_one (zero_lt_one.trans hR), div_one, Complex.real_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.log_pos hR).ne', Complex.ofReal_one]

private lemma logCesaroAvg_add (f g : Lp ℂ ∞ (volume : Measure ℝ)) (R : ℝ) :
    logCesaroAvg (f + g) R = logCesaroAvg f R + logCesaroAvg g R := by
  rw [logCesaroAvg, logCesaroAvg, logCesaroAvg]; split_ifs with hR
  · have hcongr : ∫ x in Set.Ioc (1 : ℝ) R, ((x⁻¹ : ℝ) : ℂ) * (f + g) x =
        ∫ x in Set.Ioc (1 : ℝ) R, (((x⁻¹ : ℝ) : ℂ) * f x + ((x⁻¹ : ℝ) : ℂ) * g x) :=
      setIntegral_congr_ae measurableSet_Ioc
        ((Lp.coeFn_add f g).mono fun x hx _ ↦ by rw [hx, Pi.add_apply, mul_add])
    rw [hcongr, integral_add ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
          (intervalIntegrable_inv_mul_lp zero_lt_one (zero_lt_one.trans hR) f))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
          (intervalIntegrable_inv_mul_lp zero_lt_one (zero_lt_one.trans hR) g)), smul_add]
  · rw [add_zero]

private lemma logCesaroAvg_smul (c : ℂ) (f : Lp ℂ ∞ (volume : Measure ℝ)) (R : ℝ) :
    logCesaroAvg (c • f) R = c * logCesaroAvg f R := by
  rw [logCesaroAvg, logCesaroAvg]; split_ifs with hR
  · have hcongr : ∫ x in Set.Ioc (1 : ℝ) R, ((x⁻¹ : ℝ) : ℂ) * (c • f) x =
        ∫ x in Set.Ioc (1 : ℝ) R, c * (((x⁻¹ : ℝ) : ℂ) * f x) :=
      setIntegral_congr_ae measurableSet_Ioc
        ((Lp.coeFn_smul c f).mono fun x hx _ ↦ by rw [hx, Pi.smul_apply, smul_eq_mul,
          mul_left_comm])
    rw [hcongr, integral_const_mul, Complex.real_smul, Complex.real_smul]; ring
  · rw [mul_zero]

private lemma tendsto_inv_log_mul_const (M : ℝ) :
    Tendsto (fun R : ℝ ↦ (Real.log R)⁻¹ * M) atTop (𝓝 0) := by
  have hinv : Tendsto (fun R : ℝ ↦ (Real.log R)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  simpa only [zero_mul] using hinv.mul (tendsto_const_nhds (x := M))

private lemma tendsto_logCesaroAvg_of_bounded_support (f : Lp ℂ ∞ (volume : Measure ℝ))
    {B : ℝ} (hf : ∀ᵐ x ∂volume, B < |x| → f x = 0) : Tendsto (logCesaroAvg f) atTop (𝓝 0) := by
  let M : ℝ := max 1 B; let C : ℂ := ∫ x in Set.Ioc (1 : ℝ) M, ((x⁻¹ : ℝ) : ℂ) * f x
  have hev : ∀ᶠ R : ℝ in atTop, logCesaroAvg f R = ((Real.log R)⁻¹ : ℝ) • C := by
    refine eventually_atTop.mpr ⟨M + 1, fun R hR ↦ ?_⟩
    have hR1 : 1 < R := lt_of_le_of_lt (le_max_left 1 B) (by linarith)
    have hM1 : 1 ≤ M := le_max_left 1 B
    rw [logCesaroAvg, ite_eq_left_iff.mpr fun h ↦ absurd hR1 h, ← intervalIntegral.integral_of_le
      hR1.le]
    have htail0 : ∫ x in M..R, ((x⁻¹ : ℝ) : ℂ) * f x = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith : M ≤ R)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc M R)),
        ae_restrict_of_ae hf] with x hx hfx
      rw [hfx ((lt_of_le_of_lt (le_max_right 1 B) hx.1).trans_le (le_abs_self x)), mul_zero]; rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_inv_mul_lp zero_lt_one (zero_lt_one.trans_le hM1) f)
        (intervalIntegrable_inv_mul_lp (zero_lt_one.trans_le hM1) (zero_lt_one.trans hR1) f),
      htail0, add_zero, intervalIntegral.integral_of_le hM1]
  have hs := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).smul (tendsto_const_nhds (x := C))
  rw [zero_smul ℝ C] at hs; exact hs.congr' (hev.mono fun _ h ↦ h.symm)

private lemma tendsto_logCesaroAvg_dilation_sub (t : PosReal) (f g : Lp ℂ ∞ (volume : Measure ℝ))
    (hg : (g : ℝ → ℂ) =ᵐ[volume] fun x ↦ f (t.val⁻¹ * x)) :
    Tendsto (fun R : ℝ ↦ logCesaroAvg g R - logCesaroAvg f R) atTop (𝓝 0) := by
  have hev_bd : ∀ᶠ R : ℝ in atTop,
      ‖logCesaroAvg g R - logCesaroAvg f R‖ ≤ (Real.log R)⁻¹ * (2 * |Real.log t.val| * ‖f‖) := by
    refine eventually_atTop.mpr ⟨2, fun R hR2 ↦ ?_⟩
    have hR : 1 < R := by linarith
    have hlogR := Real.log_pos hR; have hR_pos := zero_lt_one.trans hR
    have ht_inv_pos := inv_pos.mpr t.pos; have htR_pos := mul_pos ht_inv_pos hR_pos
    have hcongr_g : ∫ x in Set.Ioc (1 : ℝ) R, ((x⁻¹ : ℝ) : ℂ) * g x =
        ∫ x in Set.Ioc (1 : ℝ) R, ((x⁻¹ : ℝ) : ℂ) * f (t.val⁻¹ * x) :=
      setIntegral_congr_ae measurableSet_Ioc (hg.mono fun x hx _ ↦ by rw [hx])
    have hsub_var : ∫ x in (1 : ℝ)..R, ((x⁻¹ : ℝ) : ℂ) * f (t.val⁻¹ * x) =
        ∫ u in (t.val⁻¹)..(t.val⁻¹ * R), ((u⁻¹ : ℝ) : ℂ) * f u := by
      have hmul : (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ) * f (t.val⁻¹ * x)) =
          fun x : ℝ ↦ t.val⁻¹ • ((((t.val⁻¹ * x)⁻¹ : ℝ) : ℂ) * f (t.val⁻¹ * x)) := by
        ext x; rw [Complex.real_smul, mul_inv, inv_inv, Complex.ofReal_mul, ← mul_assoc,
          ← mul_assoc ((t.val⁻¹ : ℝ) : ℂ), ← Complex.ofReal_mul, inv_mul_cancel₀ t.pos.ne',
          Complex.ofReal_one, one_mul]
      rw [hmul, intervalIntegral.integral_smul, intervalIntegral.integral_comp_mul_left
          (a := (1 : ℝ)) (b := R) (fun u : ℝ ↦ ((u⁻¹ : ℝ) : ℂ) * f u) ht_inv_pos.ne',
        mul_one, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ ht_inv_pos.ne', one_smul]
    let hfun : ℝ → ℂ := fun u ↦ ((u⁻¹ : ℝ) : ℂ) * f u
    have h1 := intervalIntegrable_inv_mul_lp ht_inv_pos zero_lt_one f
    have h2 := intervalIntegrable_inv_mul_lp zero_lt_one hR_pos f
    have hdiff_eq : logCesaroAvg g R - logCesaroAvg f R = ((Real.log R)⁻¹ : ℝ) •
        ((∫ u in (t.val⁻¹)..(1 : ℝ), hfun u) + (∫ u in R..(t.val⁻¹ * R), hfun u)) := by
      simp only [logCesaroAvg, hR, ↓reduceIte]
      rw [hcongr_g, ← intervalIntegral.integral_of_le hR.le, hsub_var,
        ← intervalIntegral.integral_of_le hR.le, ← smul_sub,
        ← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2)
          (intervalIntegrable_inv_mul_lp hR_pos htR_pos f),
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2]; dsimp only [hfun]; module
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlogR.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlogR.le)
    have hb1 : ‖∫ u in (t.val⁻¹)..(1 : ℝ), hfun u‖ ≤ |Real.log t.val| * ‖f‖ := by
      simpa only [one_div, inv_inv] using norm_intervalIntegral_inv_le f ht_inv_pos zero_lt_one
    have hb2 : ‖∫ u in R..(t.val⁻¹ * R), hfun u‖ ≤ |Real.log t.val| * ‖f‖ := by
      have hbn := norm_intervalIntegral_inv_le f hR_pos htR_pos
      rwa [mul_div_cancel_right₀ _ hR_pos.ne', Real.log_inv, abs_neg] at hbn
    exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
  exact squeeze_zero_norm' hev_bd (tendsto_inv_log_mul_const _)

private lemma norm_shiftTail_le (b : ℝ) (f : Lp ℂ ∞ (volume : Measure ℝ))
    {R : ℝ} (hRb1 : 1 ≤ R + b) (hRb2 : 1 ≤ R - b + b) :
    ‖∫ u in R..(R - b), (((u + b)⁻¹ : ℝ) : ℂ) * f u‖ ≤ |b| * ‖f‖ := by
  let φb : ℝ → ℂ := fun u ↦ (((u + b)⁻¹ : ℝ) : ℂ) * f u
  have hle_const : ∀ {p q : ℝ}, p ≤ q → 1 ≤ p + b → ‖∫ u in p..q, φb u‖ ≤ (q - p) * ‖f‖ :=
    fun {p q} hpq hp ↦ by
      rw [intervalIntegral.integral_of_le hpq]
      have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mp
        (intervalIntegrable_addInv_mul_lp b (by linarith) (by linarith) f)
      have hbd : ∀ᵐ u ∂volume.restrict (Set.Ioc p q), ‖φb u‖ ≤ ‖f‖ := by
        filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc p q)),
          ae_restrict_of_ae (ae_norm_le_norm_top f)] with u hu hfu
        have hub : 1 ≤ u + b := hp.trans (by linarith [hu.1])
        have hinv : ‖(((u + b)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (zero_lt_one.trans_le hub)]
          exact inv_le_one_of_one_le₀ hub
        simpa [φb, norm_mul] using mul_le_mul hinv hfu (norm_nonneg _) zero_le_one
      calc ‖∫ u in Set.Ioc p q, φb u‖
        _ ≤ ∫ u in Set.Ioc p q, ‖φb u‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Set.Ioc p q, ‖f‖ := setIntegral_mono_ae_restrict hint.norm
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hbd
        _ = (q - p) * ‖f‖ := by rw [setIntegral_const, smul_eq_mul, Measure.real,
            Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hpq)]
  rcases le_total R (R - b) with hle | hge
  · exact (hle_const hle hRb1).trans_eq (by rw [abs_of_nonpos (by linarith)]; ring)
  · rw [intervalIntegral.integral_symm, norm_neg]
    exact (hle_const hge hRb2).trans_eq (by rw [abs_of_nonneg (by linarith)]; ring)

private lemma norm_shiftDiff_le (b C R : ℝ) (hC_pos : 0 < C) (hCb : 2 * |b| ≤ C)
    (hCR : C < R) (f : Lp ℂ ∞ (volume : Measure ℝ)) :
    ‖(∫ u in C..R, (((u + b)⁻¹ : ℝ) : ℂ) * f u) - (∫ u in C..R, ((u⁻¹ : ℝ) : ℂ) * f u)‖ ≤
      (2 * |b| / C) * ‖f‖ := by
  let φb : ℝ → ℂ := fun u ↦ (((u + b)⁻¹ : ℝ) : ℂ) * f u
  let φ0 : ℝ → ℂ := fun u ↦ ((u⁻¹ : ℝ) : ℂ) * f u
  have hb_int := intervalIntegrable_addInv_mul_lp b (u := C) (v := R)
    (by linarith [neg_abs_le b]) (by linarith [neg_abs_le b]) f
  have h0_int := intervalIntegrable_inv_mul_lp hC_pos (hC_pos.trans hCR) f
  rw [← intervalIntegral.integral_sub hb_int h0_int, intervalIntegral.integral_of_le hCR.le]
  have hint_rhs : IntegrableOn (fun u : ℝ ↦ (2 * |b| * ‖f‖) * u ^ (-2 : ℤ)) (Set.Ioc C R) volume :=
    (continuousOn_const.mul ((continuousOn_zpow₀ (-2)).mono fun (u : ℝ) (hu : u ∈ Set.Icc C R) ↦
      ne_of_gt (lt_of_lt_of_le hC_pos hu.1))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hbd_sub : ∀ᵐ u ∂volume.restrict (Set.Ioc C R),
      ‖φb u - φ0 u‖ ≤ (2 * |b| * ‖f‖) * u ^ (-2 : ℤ) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc C R)),
      ae_restrict_of_ae (ae_norm_le_norm_top f)] with u hu hfu
    have hu_pos : 0 < u := lt_of_lt_of_le hC_pos hu.1.le
    have hub_lo : u / 2 ≤ u + b := by linarith [neg_abs_le b, hu.1.le]
    have hub_pos : 0 < u + b := lt_of_lt_of_le (half_pos hu_pos) hub_lo
    have hdiff_id : (((u + b)⁻¹ : ℝ) : ℂ) - ((u⁻¹ : ℝ) : ℂ) =
        (((-b / (u * (u + b)) : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_sub]; congr 1; field_simp [hu_pos.ne', hub_pos.ne']; ring
    have hcoeff_bd : ‖(((u + b)⁻¹ : ℝ) : ℂ) - ((u⁻¹ : ℝ) : ℂ)‖ ≤ 2 * |b| * u ^ (-2 : ℤ) := by
      rw [hdiff_id, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos (mul_pos hu_pos hub_pos), zpow_neg, zpow_two, inv_eq_one_div]
      calc |b| / (u * (u + b))
        _ ≤ |b| / (u * (u / 2)) := div_le_div_of_nonneg_left (abs_nonneg b)
            (mul_pos hu_pos (half_pos hu_pos)) (mul_le_mul_of_nonneg_left hub_lo hu_pos.le)
        _ = 2 * |b| * (1 / (u * u)) := by field_simp [hu_pos.ne']
    rw [show φb u - φ0 u = ((((u + b)⁻¹ : ℝ) : ℂ) - ((u⁻¹ : ℝ) : ℂ)) * f u from by
      dsimp only [φb, φ0]; ring, norm_mul]
    exact (mul_le_mul hcoeff_bd hfu (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hzpow : ∫ u in C..R, u ^ (-2 : ℤ) = C⁻¹ - R⁻¹ := by
    have hnot : (0 : ℝ) ∉ Set.uIcc C R := by
      rw [Set.uIcc_of_le hCR.le]; exact fun h ↦ absurd h.1 (not_le_of_gt hC_pos)
    rw [integral_zpow (Or.inr ⟨by norm_num, hnot⟩)]; norm_num [zpow_neg, zpow_one]; ring
  calc ‖∫ u in Set.Ioc C R, (φb u - φ0 u)‖
    _ ≤ ∫ u in Set.Ioc C R, ‖φb u - φ0 u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Ioc C R, (2 * |b| * ‖f‖) * u ^ (-2 : ℤ) :=
        setIntegral_mono_ae_restrict (((intervalIntegrable_iff_integrableOn_Ioc_of_le hCR.le).mp
          hb_int).sub ((intervalIntegrable_iff_integrableOn_Ioc_of_le hCR.le).mp
          h0_int)).norm hint_rhs hbd_sub
    _ = (2 * |b| * ‖f‖) * (C⁻¹ - R⁻¹) := by
        rw [← intervalIntegral.integral_of_le hCR.le, intervalIntegral.integral_const_mul, hzpow]
    _ ≤ (2 * |b| * ‖f‖) * C⁻¹ := mul_le_mul_of_nonneg_left
        (sub_le_self _ (inv_nonneg.mpr (hC_pos.trans hCR).le)) (by positivity)
    _ = (2 * |b| / C) * ‖f‖ := by ring

private lemma tendsto_logCesaroAvg_shift_sub (b : ℝ) (f g : Lp ℂ ∞ (volume : Measure ℝ))
    (hg : (g : ℝ → ℂ) =ᵐ[volume] fun x ↦ f (x - b)) :
    Tendsto (fun R : ℝ ↦ logCesaroAvg g R - logCesaroAvg f R) atTop (𝓝 0) := by
  let C : ℝ := max 2 (2 * |b| + 2)
  have hC_pos : 0 < C := by linarith [le_max_left 2 (2 * |b| + 2)]
  have hCb_pos : 0 < C + b := by linarith [le_max_right 2 (2 * |b| + 2), neg_abs_le b]
  let φb : ℝ → ℂ := fun u ↦ (((u + b)⁻¹ : ℝ) : ℂ) * f u
  let φ0 : ℝ → ℂ := fun u ↦ ((u⁻¹ : ℝ) : ℂ) * f u
  let Aconst : ℂ := (∫ u in (1 - b)..C, φb u) - (∫ u in (1 : ℝ)..C, φ0 u)
  let M : ℝ := ‖Aconst‖ + |b| * ‖f‖ + (2 * |b| / C) * ‖f‖
  have hev_bd : ∀ᶠ R : ℝ in atTop, ‖logCesaroAvg g R - logCesaroAvg f R‖ ≤ (Real.log R)⁻¹ * M := by
    refine eventually_atTop.mpr ⟨C + |b| + 1, fun R hR_big ↦ ?_⟩
    have hR1 : 1 < R := by linarith [le_max_left 2 (2 * |b| + 2), abs_nonneg b]
    have hlogR := Real.log_pos hR1; have hCR : C < R := by linarith [abs_nonneg b]
    have hcongr_g : ∫ x in Set.Ioc (1 : ℝ) R, ((x⁻¹ : ℝ) : ℂ) * g x =
        ∫ x in Set.Ioc (1 : ℝ) R, ((x⁻¹ : ℝ) : ℂ) * f (x - b) :=
      setIntegral_congr_ae measurableSet_Ioc (hg.mono fun x hx _ ↦ by rw [hx])
    have htrans : ∫ x in (1 : ℝ)..R, ((x⁻¹ : ℝ) : ℂ) * f (x - b) =
        ∫ u in (1 - b)..(R - b), φb u := by
      rw [show (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ) * f (x - b)) = fun x : ℝ ↦ φb (x - b) from by
        ext x; simp [φb, sub_add_cancel], intervalIntegral.integral_comp_sub_right]
    have hb1 := intervalIntegrable_addInv_mul_lp b (u := 1 - b) (v := C)
      (by rw [sub_add_cancel]; exact zero_lt_one) hCb_pos f
    have hb2 := intervalIntegrable_addInv_mul_lp b (u := C) (v := R) hCb_pos (by linarith) f
    have hfull : logCesaroAvg g R - logCesaroAvg f R = ((Real.log R)⁻¹ : ℝ) •
        (Aconst + (∫ u in R..(R - b), φb u) + ((∫ u in C..R, φb u) - (∫ u in C..R, φ0 u))) := by
      simp only [logCesaroAvg, hR1, ↓reduceIte]
      rw [hcongr_g, ← intervalIntegral.integral_of_le hR1.le, htrans,
        ← intervalIntegral.integral_of_le hR1.le, ← smul_sub,
        ← intervalIntegral.integral_add_adjacent_intervals (hb1.trans hb2)
          (intervalIntegrable_addInv_mul_lp b (u := R) (v := R - b) (by linarith) (by linarith) f),
        ← intervalIntegral.integral_add_adjacent_intervals hb1 hb2,
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_inv_mul_lp zero_lt_one hC_pos f)
          (intervalIntegrable_inv_mul_lp hC_pos (zero_lt_one.trans hR1) f)]
      dsimp only [Aconst, φb, φ0]; module
    rw [hfull, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlogR.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlogR.le)
    have htail := norm_shiftTail_le b f (R := R)
      (by linarith [le_max_right 2 (2 * |b| + 2), neg_abs_le b, abs_nonneg b])
      (by rw [sub_add_cancel]; exact hR1.le)
    have hcore := norm_shiftDiff_le b C R hC_pos (by linarith [le_max_right 2 (2 * |b| + 2)]) hCR f
    calc ‖Aconst + (∫ u in R..(R - b), φb u) + ((∫ u in C..R, φb u) - (∫ u in C..R, φ0 u))‖
      _ ≤ ‖Aconst‖ + ‖∫ u in R..(R - b), φb u‖ + ‖(∫ u in C..R, φb u) - (∫ u in C..R, φ0 u)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ M := by dsimp only [M]; gcongr
  exact squeeze_zero_norm' hev_bd (tendsto_inv_log_mul_const M)

private noncomputable def logUltrafilter : Ultrafilter ℝ := Ultrafilter.of Filter.atTop

private lemma exists_tendsto_logCesaroAvg (f : Lp ℂ ∞ (volume : Measure ℝ)) :
    ∃ L ∈ Metric.closedBall (0 : ℂ) ‖f‖,
      Tendsto (logCesaroAvg f) (logUltrafilter : Filter ℝ) (𝓝 L) := by
  have hmem : Metric.closedBall (0 : ℂ) ‖f‖ ∈ logUltrafilter.map (logCesaroAvg f) := by
    change (logCesaroAvg f) ⁻¹' Metric.closedBall (0 : ℂ) ‖f‖ ∈ (logUltrafilter : Filter ℝ)
    exact Filter.mem_of_superset Filter.univ_mem fun R _ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using norm_logCesaroAvg_le f R
  exact (isCompact_closedBall (0 : ℂ) ‖f‖).ultrafilter_le_nhds
    (logUltrafilter.map (logCesaroAvg f)) (Filter.le_principal_iff.mpr hmem)

private noncomputable def logCesaroMeanFun (f : Lp ℂ ∞ (volume : Measure ℝ)) : ℂ :=
  Filter.limUnder (logUltrafilter : Filter ℝ) (logCesaroAvg f)

private lemma tendsto_logCesaroAvg_mean (f : Lp ℂ ∞ (volume : Measure ℝ)) :
    Tendsto (logCesaroAvg f) (logUltrafilter : Filter ℝ) (𝓝 (logCesaroMeanFun f)) := by
  obtain ⟨L, _, hL⟩ := exists_tendsto_logCesaroAvg f
  rwa [show logCesaroMeanFun f = L from hL.limUnder_eq]

/-- Bounded `ℂ`-linear functional `Lp ℂ ∞ (volume : Measure ℝ) →L[ℂ] ℂ` obtained as the
ultrafilter limit of `logCesaroAvg` along `atTop`. -/
noncomputable def logCesaroMean : Lp ℂ ∞ (volume : Measure ℝ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := logCesaroMeanFun
      map_add' := fun f g ↦ tendsto_nhds_unique (tendsto_logCesaroAvg_mean (f + g)) <|
        ((tendsto_logCesaroAvg_mean f).add (tendsto_logCesaroAvg_mean g)).congr
          fun R ↦ (logCesaroAvg_add f g R).symm
      map_smul' := fun c f ↦ tendsto_nhds_unique (tendsto_logCesaroAvg_mean (c • f)) <|
        ((tendsto_const_nhds (x := c)).mul (tendsto_logCesaroAvg_mean f)).congr
          fun R ↦ (logCesaroAvg_smul c f R).symm }
    1 (fun f ↦ by
      obtain ⟨L, hL_mem, hL⟩ := exists_tendsto_logCesaroAvg f
      change ‖logCesaroMeanFun f‖ ≤ 1 * ‖f‖
      rw [one_mul, show logCesaroMeanFun f = L from hL.limUnder_eq]
      simpa [Metric.mem_closedBall, dist_zero_right] using hL_mem)

theorem logCesaroMean_constOneLinf : logCesaroMean constOneLinf = 1 :=
  tendsto_nhds_unique (tendsto_logCesaroAvg_mean constOneLinf)
    ((tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
      exact (logCesaroAvg_constOneLinf hR).symm).mono_left (Ultrafilter.of_le Filter.atTop))

private lemma logCesaroMean_of_bounded_support (f : Lp ℂ ∞ (volume : Measure ℝ))
    {B : ℝ} (hf : ∀ᵐ x ∂volume, B < |x| → f x = 0) : logCesaroMean f = 0 :=
  tendsto_nhds_unique (tendsto_logCesaroAvg_mean f)
    ((tendsto_logCesaroAvg_of_bounded_support f hf).mono_left (Ultrafilter.of_le Filter.atTop))

private lemma logCesaroMean_eq_of_tendsto_sub {f g : Lp ℂ ∞ (volume : Measure ℝ)}
    (hsub : Tendsto (fun R : ℝ ↦ logCesaroAvg g R - logCesaroAvg f R) atTop (𝓝 0)) :
    logCesaroMean g = logCesaroMean f :=
  sub_eq_zero.mp <| tendsto_nhds_unique
    ((tendsto_logCesaroAvg_mean g).sub (tendsto_logCesaroAvg_mean f))
    (hsub.mono_left (Ultrafilter.of_le Filter.atTop))

section TransportAndSharpness

local notation "R1" => Multiplicative (Fin 1 → ℝ)
local notation "μR1" => HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))

private def realOneEquiv : R1 ≃ₜ ℝ where
  toFun g := Multiplicative.toAdd g 0
  invFun x := Multiplicative.ofAdd (fun _ ↦ x)
  left_inv g := by apply Multiplicative.toAdd.injective; ext i; fin_cases i; rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply 0).comp continuous_toAdd
  continuous_invFun := continuous_ofAdd.comp (continuous_pi fun _ ↦ continuous_id)

private lemma realOneEquiv_dilation_inv_mul (r : ℝ) (g : R1) (x : ℝ) :
    realOneEquiv (HomogeneousGroup.dilation r (g⁻¹ * realOneEquiv.symm x)) =
      r * (x - realOneEquiv g) := by
  have h1 := HomogeneousGroup.coords_dilation r (g⁻¹ * realOneEquiv.symm x) 0
  change realOneEquiv (HomogeneousGroup.dilation r (g⁻¹ * realOneEquiv.symm x)) =
    r ^ (1 : ℝ) * Multiplicative.toAdd (g⁻¹ * realOneEquiv.symm x) 0 at h1
  rw [h1, Real.rpow_one, toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply]
  change r * (-realOneEquiv g + x) = r * (x - realOneEquiv g); ring

private lemma measurePreserving_realOneEquiv_symm :
    MeasurePreserving realOneEquiv.symm (volume : Measure ℝ) μR1 := by
  have he : (⇑realOneEquiv.symm : ℝ → R1) =
      ⇑(HomogeneousGroup.coords (G := R1)).symm ∘ ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
    ext x; rfl
  rw [he]; exact MeasurePreserving.comp
    ⟨HomogeneousGroup.coords.symm.continuous.measurable, HomogeneousGroup.haarMeasure_def⟩
    (volume_preserving_funUnique (Fin 1) ℝ).symm

private noncomputable def realOneLinfToReal : Lp ℂ ∞ μR1 →ₗᵢ[ℂ] Lp ℂ ∞ (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℂ realOneEquiv.symm measurePreserving_realOneEquiv_symm

private lemma realOneLinfToReal_apply_ae (f : Lp ℂ ∞ μR1) :
    (realOneLinfToReal f : ℝ → ℂ) =ᵐ[volume] fun x ↦ f (realOneEquiv.symm x) :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_realOneEquiv_symm

/-- Constant function `1` in `Lp ℂ ∞ μR1`. -/
noncomputable def constOneGLinf : Lp ℂ ∞ μR1 :=
  (memLp_top_of_bound aestronglyMeasurable_const 1
    (.of_forall fun _ ↦ by norm_num)).toLp (fun _ ↦ (1 : ℂ))

private lemma coeFn_constOneGLinf : (constOneGLinf : R1 → ℂ) =ᵐ[μR1] fun _ ↦ (1 : ℂ) :=
  MemLp.coeFn_toLp _

private lemma realOneLinfToReal_constOneGLinf : realOneLinfToReal constOneGLinf = constOneLinf := by
  refine Lp.ext ?_
  filter_upwards [realOneLinfToReal_apply_ae constOneGLinf,
    measurePreserving_realOneEquiv_symm.quasiMeasurePreserving.ae_eq_comp coeFn_constOneGLinf,
    coeFn_constOneLinf] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans hx3.symm)

private lemma coeFn_semidirectLpRep_top (h : HomogeneousSemidirect R1) (f : Lp ℂ ∞ μR1) :
    (semidirectLpRep (𝕜 := ℂ) h f : R1 → ℂ) =ᵐ[μR1] fun x ↦ f (h⁻¹ • x) :=
  (coeFn_semidirectLpRep (𝕜 := ℂ) h f).mono fun _ hx ↦ by simpa only [ENNReal.toReal_top,
    div_zero, neg_zero, Real.rpow_zero, RCLike.ofReal_one, one_smul] using hx

private lemma semidirectLpRep_constOneGLinf (h : HomogeneousSemidirect R1) :
    semidirectLpRep (𝕜 := ℂ) h constOneGLinf = constOneGLinf := by
  refine Lp.ext ?_
  filter_upwards [coeFn_semidirectLpRep_top h constOneGLinf,
    (HomogeneousSemidirect.quasiMeasurePreserving_act h⁻¹).ae_eq_comp coeFn_constOneGLinf,
    coeFn_constOneGLinf] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans hx3.symm)

/-- Rank-one compact homogeneous shift-invariant operator
`K f = logCesaroMean (realOneLinfToReal f) • constOneGLinf` on `L^∞(ℝ)`. -/
noncomputable def sharpnessOpLinf : Lp ℂ ∞ μR1 →L[ℂ] Lp ℂ ∞ μR1 :=
  (logCesaroMean.comp realOneLinfToReal.toContinuousLinearMap).smulRight constOneGLinf

private lemma sharpnessOpLinf_apply (f : Lp ℂ ∞ μR1) :
    sharpnessOpLinf f = logCesaroMean (realOneLinfToReal f) • constOneGLinf := rfl

private lemma isCompactOperator_sharpnessOpLinf : IsCompactOperator sharpnessOpLinf :=
  (isCompactOperator_of_locallyCompactSpace_dom (logCesaroMean.comp
    realOneLinfToReal.toContinuousLinearMap : Lp ℂ ∞ μR1 →L[ℂ] ℂ)).continuous_comp
    ((continuous_id : Continuous fun c : ℂ ↦ c).smul continuous_const)

private lemma isHomogeneous_sharpnessOpLinf : IsHomogeneous sharpnessOpLinf := by
  intro t; ext1 f
  change sharpnessOpLinf (semidirectLpRep (𝕜 := ℂ) ⟨t, 1⟩ f) =
    semidirectLpRep (𝕜 := ℂ) ⟨t, 1⟩ (sharpnessOpLinf f)
  rw [sharpnessOpLinf_apply, sharpnessOpLinf_apply, map_smul, semidirectLpRep_constOneGLinf]
  congr 1; refine logCesaroMean_eq_of_tendsto_sub (tendsto_logCesaroAvg_dilation_sub t _ _ ?_)
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ t.val⁻¹ • x) volume volume :=
    QuasiMeasurePreserving.of_map_le_smul (measurable_const_smul t.val⁻¹)
      (Measure.map_addHaar_smul volume (inv_ne_zero t.pos.ne')).le
  filter_upwards [realOneLinfToReal_apply_ae (semidirectLpRep (𝕜 := ℂ) ⟨t, 1⟩ f),
    measurePreserving_realOneEquiv_symm.quasiMeasurePreserving.ae_eq_comp
      (coeFn_semidirectLpRep_top ⟨t, 1⟩ f),
    hqmp.ae_eq_comp (realOneLinfToReal_apply_ae f)] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply, smul_eq_mul] at hx2 hx3
  have hinv : (⟨t, 1⟩ : HomogeneousSemidirect R1)⁻¹ • realOneEquiv.symm x =
      realOneEquiv.symm (t.val⁻¹ * x) := realOneEquiv.injective <| by
    rw [HomogeneousSemidirect.inv_smul_eq, realOneEquiv_dilation_inv_mul]; simp [realOneEquiv]
  exact hx1.trans (hx2.trans (hinv ▸ hx3.symm))

private lemma isShiftInvariant_sharpnessOpLinf : IsShiftInvariant sharpnessOpLinf := by
  intro g₀; ext1 f
  change sharpnessOpLinf (semidirectLpRep (𝕜 := ℂ) ⟨1, g₀⟩ f) =
    semidirectLpRep (𝕜 := ℂ) ⟨1, g₀⟩ (sharpnessOpLinf f)
  rw [sharpnessOpLinf_apply, sharpnessOpLinf_apply, map_smul, semidirectLpRep_constOneGLinf]
  congr 1
  refine logCesaroMean_eq_of_tendsto_sub (tendsto_logCesaroAvg_shift_sub (realOneEquiv g₀) _ _ ?_)
  have hqmp := (measurePreserving_sub_right volume (realOneEquiv g₀)).quasiMeasurePreserving
  filter_upwards [realOneLinfToReal_apply_ae (semidirectLpRep (𝕜 := ℂ) ⟨1, g₀⟩ f),
    measurePreserving_realOneEquiv_symm.quasiMeasurePreserving.ae_eq_comp
      (coeFn_semidirectLpRep_top ⟨1, g₀⟩ f),
    hqmp.ae_eq_comp (realOneLinfToReal_apply_ae f)] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx2 hx3
  have hinv : (⟨1, g₀⟩ : HomogeneousSemidirect R1)⁻¹ • realOneEquiv.symm x =
      realOneEquiv.symm (x - realOneEquiv g₀) := realOneEquiv.injective <| by
    rw [HomogeneousSemidirect.inv_smul_eq, realOneEquiv_dilation_inv_mul]; simp [realOneEquiv]
  exact hx1.trans (hx2.trans (hinv ▸ hx3.symm))

private lemma sharpnessOpLinf_comp_indicatorProjLp_of_isCompact
    {S : Set R1} (hSc : IsCompact S) (hSm : MeasurableSet S) :
    sharpnessOpLinf.comp (indicatorProjLp μR1 ∞ ℂ S hSm) = 0 := by
  ext1 f; rw [ContinuousLinearMap.comp_apply, sharpnessOpLinf_apply, zero_apply,
    ← zero_smul ℂ constOneGLinf]; congr 1
  obtain ⟨R, hR⟩ := (hSc.image realOneEquiv.continuous).isBounded.exists_norm_le
  refine logCesaroMean_of_bounded_support _ (B := max 1 R) ?_
  filter_upwards [realOneLinfToReal_apply_ae (indicatorProjLp μR1 ∞ ℂ S hSm f),
    measurePreserving_realOneEquiv_symm.quasiMeasurePreserving.ae_eq_comp
      (coeFn_indicatorProjLp (𝕜 := ℂ) hSm f)] with x hx1 hx2 hBx
  dsimp only [Function.comp_apply] at hx2
  have hnot : realOneEquiv.symm x ∉ S := fun hy ↦ by
    linarith [(Real.norm_eq_abs x ▸
      hR x ⟨realOneEquiv.symm x, hy, realOneEquiv.apply_symm_apply x⟩).trans (le_max_right 1 R)]
  rw [hx1, hx2, Set.indicator_of_notMem hnot]

/-- **Sharpness of `p ≠ ∞` in Section 4 Lemmas 1 and 2**:
On `G = Multiplicative (Fin 1 → ℝ)` with `F_e = euclidClosedUnitBall 1` (compact measurable
neighborhood of `1`), `sharpnessOpLinf` is a nonzero rank-one compact homogeneous shift-invariant
operator on `Lp ℂ ∞ μG` that is locally equivalent to `0` everywhere and has zero Simonenko symbol
everywhere. -/
theorem not_homogeneous_eq_of_locallyEquivAt_top :
    let G := Multiplicative (Fin 1 → ℝ)
    let μG := HomogeneousGroup.haarMeasure G
    let hFe : MeasurableSet (euclidClosedUnitBall 1) :=
      (isCompact_euclidClosedUnitBall 1).isClosed.measurableSet
    ∃ K : Lp ℂ ∞ μG →L[ℂ] Lp ℂ ∞ μG,
      IsCompactOperator K ∧ IsHomogeneous K ∧ IsShiftInvariant K ∧
      (∀ g : G, LocallyEquivAt K 0 g) ∧
      (∀ h : HomogeneousSemidirect G, simonenkoSymbol (euclidClosedUnitBall 1) hFe K h = 0) ∧
      (∀ g : G, LocallyEquivAtSymbol (euclidClosedUnitBall 1) hFe K 0 g) ∧ K ≠ 0 := by
  intro G μG hFe
  have hsym0 : ∀ h : HomogeneousSemidirect G,
      simonenkoSymbol (euclidClosedUnitBall 1) hFe sharpnessOpLinf h = 0 := fun h ↦ by
    rw [simonenkoSymbol_eq_doubleOpRep_alt, altSimonenkoPresymbol_def,
      sharpnessOpLinf_comp_indicatorProjLp_of_isCompact
        (HomogeneousSemidirect.isCompact_smul_set h (isCompact_euclidClosedUnitBall 1))
        (HomogeneousSemidirect.measurableSet_smul_set h hFe), ContinuousLinearMap.comp_zero]
    ext1 f; simp [doubleOpRep_apply]
  refine ⟨sharpnessOpLinf, isCompactOperator_sharpnessOpLinf, isHomogeneous_sharpnessOpLinf,
    isShiftInvariant_sharpnessOpLinf, ?_, hsym0, ?_, ?_⟩
  · intro g ε hε
    have hc : ContinuousLinearMap.essentialNorm sharpnessOpLinf = 0 :=
      ContinuousLinearMap.essentialNorm_eq_zero_of_isCompactOperator
        (by convert isCompactOperator_sharpnessOpLinf)
    refine ⟨Set.univ, univ_mem, MeasurableSet.univ, ?_, ?_⟩ <;>
      simpa only [sub_zero, indicatorProjLp_univ, ContinuousLinearMap.one_def,
        ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, hc] using hε
  · intro g; refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [dite_eq_left ht, sub_zero, hsym0 ⟨⟨t, ht⟩, g⟩, ContinuousLinearMap.essentialNorm_zero]
  · intro hK0
    have hev := congrArg (fun T : Lp ℂ ∞ μG →L[ℂ] Lp ℂ ∞ μG ↦
      logCesaroMean (realOneLinfToReal (T constOneGLinf))) hK0
    rw [sharpnessOpLinf_apply, realOneLinfToReal_constOneGLinf, logCesaroMean_constOneLinf,
      one_smul, realOneLinfToReal_constOneGLinf, logCesaroMean_constOneLinf] at hev
    exact one_ne_zero (hev.trans (by simp))

end TransportAndSharpness

end Papers.arxiv_1201_1749.HomogeneousLocalization
