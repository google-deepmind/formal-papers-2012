module

public import Papers.arxiv_1212_3807.Defs
public import Papers.arxiv_1212_3807.ReductionTheorem
public import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted
import Mathlib.Probability.Moments.Variance

/-!
# Stationary Distributions and Two-Dimensional Macro-Reduction

This module formalizes the asymptotic concentration at the essential supremum in the unpunished
regime (`f = 0`), the replicator differential equation for exponentially tilted clone densities
and set measures, the necessary and sufficient characterization of stationary distributions via
almost-everywhere constant effective growth rates, Dirac rigidity for non-critical linear
punishment, clone ratio invariance, and the autonomous two-dimensional stationary reduction
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `tendsto_tiltedDistribution_zero_le_essSup_sub`: asymptotic concentration of the tilted
  distribution on `{ω | essSup c P₀ - ε < c ω}` as `t → ∞` in the absence of punishment (`f = 0`).
- `tiltedDensity`, `hasDerivAt_tiltedDensity`, `hasDerivAt_tilted_setMeasure`: replicator
  differential equation for the exponentially tilted clone density and set probabilities.
- `stationary_tilted_iff_ae_eq_const`, `stationary_tilted_dirac`,
  `stationary_tilted_punishLinear_eq_dirac`: characterization of stationary tilted distributions
  via a.e.-constant effective growth rates and Dirac rigidity for non-critical linear punishment.
- `clone_ratio_const_of_stationary`, `stationary_2D_ODE_reduction`,
  `stationary_equilibrium_2D_iff`: invariance of clone population ratios on a stationary support
  and reduction to an autonomous two-dimensional macro-system with repaired equilibrium scaling.

## Source correspondence

Corresponds to the first half of *On the existence and properties of stationary distributions*
in `toc_forArXiv_a.tex` (`arXiv:1212.3807v1`, Equations
(13)-(17)), incorporating the repaired scaling documented in
`README.md#formalization-notes`.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal
namespace Papers.arxiv_1212_3807

/-! ## Asymptotic concentration at the essential supremum when `f = 0` -/

section AsymptoticConcentration

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem bddBelow_null_upper_sets (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (c : Ω → ℝ) :
    BddBelow {a : ℝ | P₀ {ω | a < c ω} = 0} := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P₀ {ω | -(n : ℝ) < c ω} ≠ 0 := by
    by_contra hall
    push Not at hall
    have huniv : (⋃ n : ℕ, {ω | -(n : ℝ) < c ω}) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (-c ω)
      exact ⟨n, by linarith⟩
    have hzero : P₀ Set.univ = 0 := by
      rw [← huniv]
      exact measure_iUnion_null hall
    simp at hzero
  refine ⟨-(n : ℝ), fun a ha ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hsub : {ω | -(n : ℝ) < c ω} ⊆ {ω | a < c ω} := fun ω hω ↦ lt_trans hlt hω
  exact hn (measure_mono_null hsub ha)

private theorem meas_essSup_sub_half_pos (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {c : Ω → ℝ} {ε : ℝ} (hε : 0 < ε) :
    0 < P₀.real {ω | essSup c P₀ - ε / 2 < c ω} := by
  have hmeas_ne : P₀ {ω | essSup c P₀ - ε / 2 < c ω} ≠ 0 := by
    intro hzero
    have hmem : essSup c P₀ - ε / 2 ∈ {a : ℝ | P₀ {ω | a < c ω} = 0} := hzero
    have hle : essSup c P₀ ≤ essSup c P₀ - ε / 2 := by
      rw [essSup_eq_sInf] at hmem ⊢
      exact csInf_le (bddBelow_null_upper_sets P₀ c) hmem
    linarith
  rw [Measure.real, ENNReal.toReal_pos_iff]
  exact ⟨pos_iff_ne_zero.mpr hmeas_ne, measure_lt_top P₀ _⟩

/-- In the absence of punishment (`f = 0`) with `r > 0`, for any measurable consumption trait `c`
bounded above on a probability space `(Ω, P₀)`, the exponentially tilted clone measure
`tiltedDistribution P₀ r 0 c t` assigns vanishing probability to `{ω | c ω ≤ essSup c P₀ - ε}`
as `t → ∞` for every `ε > 0`. -/
theorem tendsto_tiltedDistribution_zero_le_essSup_sub (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {c : Ω → ℝ} (hc_meas : Measurable c) (hc_ub : ∃ M : ℝ, ∀ ω, c ω ≤ M)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    Tendsto (fun t ↦ (tiltedDistribution P₀ r 0 c t {ω | c ω ≤ essSup c P₀ - ε}).toReal)
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hc_ub
  set cMax := essSup c P₀
  set S : Set Ω := {ω | c ω ≤ cMax - ε}
  set T : Set Ω := {ω | cMax - ε / 2 < c ω}
  have hS_meas : MeasurableSet S := measurableSet_le hc_meas measurable_const
  have hT_meas : MeasurableSet T := measurableSet_lt measurable_const hc_meas
  have hT_pos : 0 < P₀.real T := meas_essSup_sub_half_pos P₀ hε
  have h_le : ∀ᶠ t in atTop,
      (tiltedDistribution P₀ r 0 c t S).toReal ≤
        (P₀.real S / P₀.real T) * Real.exp (-(r * ε / 2) * t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hφ_meas : Measurable (fun ω ↦ effectiveRate r 0 (c ω)) := by
      have heq : (fun ω ↦ effectiveRate r 0 (c ω)) = fun ω ↦ r * c ω := by
        ext ω
        simp [effectiveRate_apply]
      rw [heq]
      exact measurable_const.mul hc_meas
    have hexp_meas : Measurable (fun ω ↦ Real.exp (t * effectiveRate r 0 (c ω))) :=
      Real.measurable_exp.comp (measurable_const.mul hφ_meas)
    have hexp_int : Integrable (fun ω ↦ Real.exp (t * effectiveRate r 0 (c ω))) P₀ := by
      refine Integrable.of_bound hexp_meas.aestronglyMeasurable (Real.exp (t * r * M)) ?_
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      simp only [effectiveRate_apply, Pi.zero_apply, add_zero]
      have hmul : t * (r * c ω) ≤ t * (r * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM ω) hr.le) ht.le
      linarith
    set Z := ∫ ω, Real.exp (t * effectiveRate r 0 (c ω)) ∂P₀
    have hZ_lb : P₀.real T * Real.exp (t * r * (cMax - ε / 2)) ≤ Z := by
      calc
        P₀.real T * Real.exp (t * r * (cMax - ε / 2))
            = ∫ _ in T, Real.exp (t * r * (cMax - ε / 2)) ∂P₀ := by
              rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ ω in T, Real.exp (t * effectiveRate r 0 (c ω)) ∂P₀ := by
              refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P₀ T))
                hexp_int.integrableOn hT_meas fun ω hω ↦ ?_
              rw [Real.exp_le_exp]
              simp only [effectiveRate_apply, Pi.zero_apply, add_zero]
              have hω' : cMax - ε / 2 < c ω := hω
              have hmul : t * (r * (cMax - ε / 2)) ≤ t * (r * c ω) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω'.le hr.le) ht.le
              linarith
        _ ≤ Z := setIntegral_le_integral hexp_int
              (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hZ_pos : 0 < Z := lt_of_lt_of_le (mul_pos hT_pos (Real.exp_pos _)) hZ_lb
    have htilted_eq :
        (tiltedDistribution P₀ r 0 c t S).toReal =
          ∫ ω in S, Real.exp (t * effectiveRate r 0 (c ω)) / Z ∂P₀ := by
      rw [tiltedDistribution_apply, tilted_apply_eq_ofReal_integral' _ hS_meas,
        ENNReal.toReal_ofReal]
      exact setIntegral_nonneg hS_meas fun _ _ ↦
        div_nonneg (Real.exp_pos _).le hZ_pos.le
    have hnum_ub :
        (tiltedDistribution P₀ r 0 c t S).toReal ≤
          P₀.real S * (Real.exp (t * r * (cMax - ε)) / Z) := by
      rw [htilted_eq]
      calc
        ∫ ω in S, Real.exp (t * effectiveRate r 0 (c ω)) / Z ∂P₀
            ≤ ∫ _ in S, Real.exp (t * r * (cMax - ε)) / Z ∂P₀ := by
              refine setIntegral_mono_on (hexp_int.div_const Z).integrableOn
                (integrableOn_const (hs := measure_ne_top P₀ S)) hS_meas fun ω hω ↦ ?_
              refine div_le_div_of_nonneg_right ?_ hZ_pos.le
              rw [Real.exp_le_exp]
              simp only [effectiveRate_apply, Pi.zero_apply, add_zero]
              have hω' : c ω ≤ cMax - ε := hω
              have hmul : t * (r * c ω) ≤ t * (r * (cMax - ε)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω' hr.le) ht.le
              linarith
        _ = P₀.real S * (Real.exp (t * r * (cMax - ε)) / Z) := by
              rw [setIntegral_const, smul_eq_mul]
    have hden_pos : 0 < P₀.real T * Real.exp (t * r * (cMax - ε / 2)) :=
      mul_pos hT_pos (Real.exp_pos _)
    have hquot :
        Real.exp (t * r * (cMax - ε)) / Z ≤
          (P₀.real T)⁻¹ * Real.exp (-(r * ε / 2) * t) := by
      calc
        Real.exp (t * r * (cMax - ε)) / Z
            ≤ Real.exp (t * r * (cMax - ε)) /
                (P₀.real T * Real.exp (t * r * (cMax - ε / 2))) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hZ_lb
        _ = (P₀.real T)⁻¹ *
              (Real.exp (t * r * (cMax - ε)) / Real.exp (t * r * (cMax - ε / 2))) := by
              ring
        _ = (P₀.real T)⁻¹ * Real.exp (-(r * ε / 2) * t) := by
              rw [← Real.exp_sub]
              congr 2
              ring
    calc
      (tiltedDistribution P₀ r 0 c t S).toReal
          ≤ P₀.real S * (Real.exp (t * r * (cMax - ε)) / Z) := hnum_ub
      _ ≤ P₀.real S * ((P₀.real T)⁻¹ * Real.exp (-(r * ε / 2) * t)) :=
          mul_le_mul_of_nonneg_left hquot measureReal_nonneg
      _ = (P₀.real S / P₀.real T) * Real.exp (-(r * ε / 2) * t) := by ring
  have hlim_rhs :
      Tendsto (fun t ↦ (P₀.real S / P₀.real T) * Real.exp (-(r * ε / 2) * t)) atTop (𝓝 0) := by
    have hneg : -(r * ε / 2) < 0 := by
      have : 0 < r * ε / 2 := half_pos (mul_pos hr hε)
      linarith
    have hexp_lim : Tendsto (fun t ↦ Real.exp (-(r * ε / 2) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
    simpa [mul_zero] using hexp_lim.const_mul (P₀.real S / P₀.real T)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) h_le

end AsymptoticConcentration

/-! ## Replicator equation for tilted density and measure -/

section ReplicatorEquation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Radon-Nikodym density `exp(t * (r * c ω + f (c ω))) / M_{r c + f(c)}(t)` of
`tiltedDistribution P₀ r f c t` with respect to `P₀`. -/
noncomputable def tiltedDensity (P₀ : Measure Ω) (r : ℝ) (f : ℝ → ℝ) (c : Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (t * effectiveRate r f (c ω)) /
    ProbabilityTheory.mgf (fun u ↦ effectiveRate r f (c u)) P₀ t

theorem tiltedDensity_def (P₀ : Measure Ω) (r : ℝ) (f : ℝ → ℝ) (c : Ω → ℝ) :
    tiltedDensity P₀ r f c = fun t ω ↦
      Real.exp (t * effectiveRate r f (c ω)) /
        ProbabilityTheory.mgf (fun u ↦ effectiveRate r f (c u)) P₀ t := by
  rfl

@[simp]
theorem tiltedDensity_apply (P₀ : Measure Ω) (r : ℝ) (f : ℝ → ℝ) (c : Ω → ℝ) (t : ℝ) (ω : Ω) :
    tiltedDensity P₀ r f c t ω =
      Real.exp (t * effectiveRate r f (c ω)) /
        ProbabilityTheory.mgf (fun u ↦ effectiveRate r f (c u)) P₀ t := by
  rfl

/-- Real-valued probability of a set `S` under `tiltedDistribution P₀ r f c t` expressed as the
set integral of `tiltedDensity P₀ r f c t` against `P₀`. -/
theorem tiltedDistribution_real_eq_setIntegral_tiltedDensity (P₀ : Measure Ω) [SFinite P₀]
    (r : ℝ) (f : ℝ → ℝ) (c : Ω → ℝ) (t : ℝ) (S : Set Ω) :
    (tiltedDistribution P₀ r f c t).real S = ∫ ω in S, tiltedDensity P₀ r f c t ω ∂P₀ := by
  rw [Measure.real, tiltedDistribution_apply, tilted_apply_eq_ofReal_integral,
    ENNReal.toReal_ofReal]
  · rfl
  · refine setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
    exact div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- Replicator equation for the tilted density (Equation (13)): at any `t₀` in the interior of
the exponential integrability domain of `r * c + f(c)`,
`d/dt tiltedDensity(t₀, ω) = tiltedDensity(t₀, ω) * (r * c(ω) + f(c(ω)) - E^{t₀}[r * c + f(c)])`. -/
theorem hasDerivAt_tiltedDensity (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {r : ℝ} {f : ℝ → ℝ} {c : Ω → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ interior (ProbabilityTheory.integrableExpSet
      (fun u ↦ effectiveRate r f (c u)) P₀)) (ω : Ω) :
    HasDerivAt (fun t ↦ tiltedDensity P₀ r f c t ω)
      (tiltedDensity P₀ r f c t₀ ω *
        (effectiveRate r f (c ω) -
          ∫ u, effectiveRate r f (c u) ∂(tiltedDistribution P₀ r f c t₀))) t₀ := by
  let φ : Ω → ℝ := fun u ↦ effectiveRate r f (c u)
  let M : ℝ → ℝ := ProbabilityTheory.mgf φ P₀
  have hM_pos : 0 < M t₀ := ProbabilityTheory.mgf_pos (interior_subset ht₀)
  have hM_ne : M t₀ ≠ 0 := hM_pos.ne'
  have hnum : HasDerivAt (fun t ↦ Real.exp (t * φ ω)) (Real.exp (t₀ * φ ω) * φ ω) t₀ := by
    have harg : HasDerivAt (fun t ↦ t * φ ω) (1 * φ ω) t₀ :=
      (hasDerivAt_id t₀).mul_const (φ ω)
    change HasDerivAt (Real.exp ∘ fun t ↦ t * φ ω) _ t₀
    simpa [mul_one] using (Real.hasDerivAt_exp (t₀ * φ ω)).comp t₀ harg
  have hden : HasDerivAt M (∫ u, φ u * Real.exp (t₀ * φ u) ∂P₀) t₀ :=
    ProbabilityTheory.hasDerivAt_mgf ht₀
  have hcgf :
      (∫ u, φ u * Real.exp (t₀ * φ u) ∂P₀) / M t₀ =
        ∫ u, φ u ∂(tiltedDistribution P₀ r f c t₀) := by
    rw [← ProbabilityTheory.deriv_cgf ht₀, ← ProbabilityTheory.integral_tilted_mul_self ht₀,
      tiltedDistribution_apply]
  rw [tiltedDensity_def]
  convert hnum.div hden hM_ne using 1
  rw [← hcgf]
  set M₀ := M t₀
  have hM₀_ne : M₀ ≠ 0 := hM_ne
  change Real.exp (t₀ * φ ω) / M₀ * (φ ω - (∫ u, φ u * Real.exp (t₀ * φ u) ∂P₀) / M₀) =
    (Real.exp (t₀ * φ ω) * φ ω * M₀ - Real.exp (t₀ * φ ω) * ∫ u, φ u * Real.exp (t₀ * φ u) ∂P₀) /
      M₀ ^ 2
  field_simp [hM₀_ne]

/-- Replicator differential equation for set probabilities under `tiltedDistribution`:
`d/dt P_t(S) = ∫_{ω ∈ S} (r * c(ω) + f(c(ω)) - E^{t₀}[r * c + f(c)]) dP_{t₀}(ω)`. -/
theorem hasDerivAt_tilted_setMeasure (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {r : ℝ} {f : ℝ → ℝ} {c : Ω → ℝ} {S : Set Ω} (hS : MeasurableSet S) {t₀ : ℝ}
    (ht₀ : t₀ ∈ interior (ProbabilityTheory.integrableExpSet
      (fun u ↦ effectiveRate r f (c u)) P₀)) :
    HasDerivAt (fun t ↦ (tiltedDistribution P₀ r f c t).real S)
      (∫ ω in S,
        (effectiveRate r f (c ω) -
          ∫ u, effectiveRate r f (c u) ∂(tiltedDistribution P₀ r f c t₀))
        ∂(tiltedDistribution P₀ r f c t₀)) t₀ := by
  let φ : Ω → ℝ := fun u ↦ effectiveRate r f (c u)
  let M : ℝ → ℝ := ProbabilityTheory.mgf φ P₀
  let N_S : ℝ → ℝ := ProbabilityTheory.mgf φ (P₀.restrict S)
  have hM_pos : 0 < M t₀ := ProbabilityTheory.mgf_pos (interior_subset ht₀)
  have hM_ne : M t₀ ≠ 0 := hM_pos.ne'
  have hsub_exp :
      ProbabilityTheory.integrableExpSet φ P₀ ⊆
        ProbabilityTheory.integrableExpSet φ (P₀.restrict S) :=
    fun _ ht ↦ ht.restrict
  have ht₀_S : t₀ ∈ interior (ProbabilityTheory.integrableExpSet φ (P₀.restrict S)) :=
    interior_mono hsub_exp ht₀
  have hN_deriv : HasDerivAt N_S (∫ ω in S, φ ω * Real.exp (t₀ * φ ω) ∂P₀) t₀ := by
    simpa [N_S, ProbabilityTheory.mgf] using ProbabilityTheory.hasDerivAt_mgf ht₀_S
  have hM_deriv : HasDerivAt M (∫ u, φ u * Real.exp (t₀ * φ u) ∂P₀) t₀ :=
    ProbabilityTheory.hasDerivAt_mgf ht₀
  have h_eq_fun : (fun t ↦ (tiltedDistribution P₀ r f c t).real S) = fun t ↦ N_S t / M t := by
    ext t
    rw [tiltedDistribution_real_eq_setIntegral_tiltedDensity, tiltedDensity_def,
      integral_div]
    rfl
  rw [h_eq_fun]
  have hcgf :
      (∫ u, φ u * Real.exp (t₀ * φ u) ∂P₀) / M t₀ =
        ∫ u, φ u ∂(tiltedDistribution P₀ r f c t₀) := by
    rw [← ProbabilityTheory.deriv_cgf ht₀, ← ProbabilityTheory.integral_tilted_mul_self ht₀,
      tiltedDistribution_apply]
  have h_rhs :
      ∫ ω in S, (φ ω - ∫ u, φ u ∂(tiltedDistribution P₀ r f c t₀))
        ∂(tiltedDistribution P₀ r f c t₀) =
      ((∫ ω in S, φ ω * Real.exp (t₀ * φ ω) ∂P₀) * M t₀ -
        N_S t₀ * (∫ u, φ u * Real.exp (t₀ * φ u) ∂P₀)) / M t₀ ^ 2 := by
    let E₀ := ∫ u, φ u ∂(tiltedDistribution P₀ r f c t₀)
    have hwd :
        ∫ ω in S, (φ ω - E₀) ∂(tiltedDistribution P₀ r f c t₀) =
          ∫ ω in S, (Real.exp (t₀ * φ ω) / M t₀) * (φ ω - E₀) ∂P₀ := by
      rw [tiltedDistribution_apply, ProbabilityTheory.setIntegral_tilted_mul_eq_mgf' (hs := hS)]
      refine setIntegral_congr_fun hS fun ω _ ↦ ?_
      rw [smul_eq_mul, mul_comm]
    have hint1 : IntegrableOn (fun ω ↦ φ ω * Real.exp (t₀ * φ ω)) S P₀ := by
      have hp1 : Integrable (fun ω ↦ φ ω * Real.exp (t₀ * φ ω)) P₀ := by
        simpa only [pow_one] using
          ProbabilityTheory.integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht₀ 1
      exact hp1.integrableOn
    have hint2 : IntegrableOn (fun ω ↦ Real.exp (t₀ * φ ω)) S P₀ :=
      (interior_subset ht₀).integrableOn
    rw [hwd]
    have hsplit :
        ∫ ω in S, (Real.exp (t₀ * φ ω) / M t₀) * (φ ω - E₀) ∂P₀ =
          (∫ ω in S, φ ω * Real.exp (t₀ * φ ω) ∂P₀ -
            E₀ * ∫ ω in S, Real.exp (t₀ * φ ω) ∂P₀) / M t₀ := by
      have hfn :
          (fun ω ↦ (Real.exp (t₀ * φ ω) / M t₀) * (φ ω - E₀)) =
            fun ω ↦ (φ ω * Real.exp (t₀ * φ ω) - E₀ * Real.exp (t₀ * φ ω)) / M t₀ := by
        ext ω
        ring
      rw [hfn, integral_div, integral_sub hint1 (hint2.const_mul E₀), integral_const_mul]
    rw [hsplit]
    dsimp only [E₀, N_S, ProbabilityTheory.mgf]
    rw [← hcgf]
    set M₀ := M t₀
    have hM₀_ne : M₀ ≠ 0 := hM_ne
    set I_S := ∫ ω in S, φ ω * Real.exp (t₀ * φ ω) ∂P₀
    set I_all := ∫ u, φ u * Real.exp (t₀ * φ u) ∂P₀
    set N₀ := ∫ ω in S, Real.exp (t₀ * φ ω) ∂P₀
    field_simp [hM₀_ne]
  rw [h_rhs]
  exact hN_deriv.div hM_deriv hM_ne

end ReplicatorEquation

/-! ## Stationary distribution characterization and linear-`f` Dirac rigidity -/

section StationaryCharacterization

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem ae_eq_const_of_stationary_tilted (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {φ : Ω → ℝ} (hφ_meas : AEMeasurable φ P₀) (hφ_bdd : ∃ B : ℝ, ∀ᵐ ω ∂P₀, |φ ω| ≤ B)
    (hstat : ∀ t : ℝ, P₀.tilted (fun ω ↦ t * φ ω) = P₀) :
    ∃ K : ℝ, ∀ᵐ ω ∂P₀, φ ω = K := by
  obtain ⟨B, hB⟩ := hφ_bdd
  have hmem : MemLp φ 2 P₀ :=
    MemLp.of_bound hφ_meas.aestronglyMeasurable B hB
  have hexp_univ : ProbabilityTheory.integrableExpSet φ P₀ = Set.univ := by
    ext t
    simp only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine Integrable.of_bound
      (Real.measurable_exp.comp_aemeasurable
        (aemeasurable_const.mul hφ_meas)).aestronglyMeasurable
      (Real.exp (|t| * B)) ?_
    filter_upwards [hB] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc
      t * φ ω ≤ |t * φ ω| := le_abs_self _
      _ = |t| * |φ ω| := abs_mul t (φ ω)
      _ ≤ |t| * B := mul_le_mul_of_nonneg_left hω (abs_nonneg t)
  have h0_int : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet φ P₀) := by
    rw [hexp_univ, interior_univ]
    exact Set.mem_univ _
  have hderiv_const : deriv (ProbabilityTheory.cgf φ P₀) = fun _ ↦ ∫ ω, φ ω ∂P₀ := by
    ext t
    have ht_int : t ∈ interior (ProbabilityTheory.integrableExpSet φ P₀) := by
      rw [hexp_univ, interior_univ]
      exact Set.mem_univ _
    rw [← ProbabilityTheory.integral_tilted_mul_self ht_int, hstat t]
  have hvar_zero : ProbabilityTheory.variance φ P₀ = 0 := by
    have hvar_eq := ProbabilityTheory.variance_tilted_mul h0_int
    have hzero_fn : (fun ω ↦ (0 : ℝ) * φ ω) = 0 := by
      ext ω
      simp
    rw [hzero_fn, tilted_zero] at hvar_eq
    rw [hvar_eq, iteratedDeriv_succ, iteratedDeriv_one, hderiv_const, deriv_const]
  exact ⟨∫ ω, φ ω ∂P₀, ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hmem hvar_zero⟩

/-- Characterization of stationary tilted distributions (Equations (14)-(16)): for a probability
measure `P₀` and a measurable, bounded effective growth rate `r * c + f(c)`, the tilted
distribution `tiltedDistribution P₀ r f c t` equals `P₀` for all `t : ℝ` if and only if
`r * c + f(c)` is almost surely constant under `P₀`. -/
theorem stationary_tilted_iff_ae_eq_const (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {r : ℝ} {f : ℝ → ℝ} {c : Ω → ℝ}
    (hφ_meas : AEMeasurable (fun ω ↦ effectiveRate r f (c ω)) P₀)
    (hφ_bdd : ∃ B : ℝ, ∀ ω, |effectiveRate r f (c ω)| ≤ B) :
    (∀ t : ℝ, tiltedDistribution P₀ r f c t = P₀) ↔
      ∃ K : ℝ, ∀ᵐ ω ∂P₀, effectiveRate r f (c ω) = K := by
  constructor
  · intro hstat
    refine ae_eq_const_of_stationary_tilted P₀ hφ_meas ?_ fun t ↦ ?_
    · obtain ⟨B, hB⟩ := hφ_bdd
      exact ⟨B, Filter.Eventually.of_forall hB⟩
    · simpa [tiltedDistribution_apply] using hstat t
  · rintro ⟨K, hK⟩ t
    rw [tiltedDistribution_apply]
    have hae : (fun ω ↦ t * effectiveRate r f (c ω)) =ᵐ[P₀] fun _ ↦ t * K := by
      filter_upwards [hK] with ω hω
      rw [hω]
    rw [tilted_congr hae, tilted_const]

/-- Any Dirac probability measure `Measure.dirac ω₀` is stationary under exponential tilting for
every punishment function `f`. -/
theorem stationary_tilted_dirac [MeasurableSingletonClass Ω] (ω₀ : Ω) (r : ℝ) (f : ℝ → ℝ)
    (c : Ω → ℝ) (t : ℝ) :
    tiltedDistribution (Measure.dirac ω₀) r f c t = Measure.dirac ω₀ :=
  tiltedDistribution_dirac ω₀ r f c t

/-- Rigidity for non-critical linear punishment `f(c) = a * c` (`r + a ≠ 0`): any bounded
stationary probability distribution `P₀` on `ℝ` is necessarily a single Dirac mass
`Measure.dirac c₀`. -/
theorem stationary_tilted_punishLinear_eq_dirac (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {r a : ℝ} (hra : r + a ≠ 0) (hbdd : ∃ B : ℝ, ∀ᵐ c ∂P₀, |c| ≤ B)
    (hstat : ∀ t : ℝ, tiltedDistribution P₀ r (punishLinear a) id t = P₀) :
    ∃ c₀ : ℝ, P₀ = Measure.dirac c₀ := by
  let φ : ℝ → ℝ := fun c ↦ effectiveRate r (punishLinear a) (id c)
  have hφ_eq : φ = fun c ↦ (r + a) * c := by
    ext c
    simp only [φ, effectiveRate_apply, punishLinear_apply, id_eq]
    ring
  have hφ_meas : AEMeasurable φ P₀ := by
    rw [hφ_eq]
    exact (measurable_const.mul measurable_id).aemeasurable
  have hφ_bdd : ∃ B' : ℝ, ∀ᵐ c ∂P₀, |φ c| ≤ B' := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨|r + a| * B, ?_⟩
    filter_upwards [hB] with c hc
    rw [hφ_eq, abs_mul]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  obtain ⟨K, hK⟩ := ae_eq_const_of_stationary_tilted P₀ hφ_meas hφ_bdd fun t ↦ by
    simpa [tiltedDistribution_apply, φ] using hstat t
  let c₀ : ℝ := K / (r + a)
  have hc_ae : ∀ᵐ c ∂P₀, c = c₀ := by
    filter_upwards [hK] with c hc
    rw [hφ_eq] at hc
    dsimp only [c₀]
    rw [eq_div_iff hra, mul_comm]
    exact hc
  refine ⟨c₀, ?_⟩
  ext S hS
  have hcompl_zero : P₀ {c | c ≠ c₀} = 0 := ae_iff.mp hc_ae
  by_cases hc₀ : c₀ ∈ S
  · have hSc_sub : Sᶜ ⊆ {c | c ≠ c₀} := fun c hc hceq ↦ hc (hceq ▸ hc₀)
    have hSc_zero : P₀ Sᶜ = 0 := measure_mono_null hSc_sub hcompl_zero
    have hsum : P₀ S + P₀ Sᶜ = P₀ Set.univ := measure_add_measure_compl hS
    rw [hSc_zero, add_zero, measure_univ] at hsum
    rw [hsum, Measure.dirac_apply_of_mem hc₀]
  · have hS_sub : S ⊆ {c | c ≠ c₀} := fun c hc hceq ↦ hc₀ (hceq ▸ hc)
    rw [measure_mono_null hS_sub hcompl_zero, Measure.dirac_apply' _ hS,
      Set.indicator_of_notMem hc₀]

end StationaryCharacterization

/-! ## Stationary clone ratio invariance and 2D autonomous ODE reduction -/

section StationaryReduction

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- Along any exponential trajectory `x(t, ω) = x₀(ω) * exp(-r * q(t) + t * (r * c(ω) + f(c(ω))))`,
any two clones `ω₁, ω₂` sharing the same effective growth rate `K` maintain a time-invariant
population ratio `x(t, ω₁) * x₀(ω₂) = x₀(ω₁) * x(t, ω₂)`. -/
theorem clone_ratio_const_of_stationary {r K : ℝ} {f : ℝ → ℝ} {c : Ω → ℝ} {x₀ : Ω → ℝ}
    {q : ℝ → ℝ} {ω₁ ω₂ : Ω}
    (h₁ : effectiveRate r f (c ω₁) = K) (h₂ : effectiveRate r f (c ω₂) = K) (t : ℝ) :
    (x₀ ω₁ * Real.exp (-r * q t + t * effectiveRate r f (c ω₁))) * x₀ ω₂ =
      x₀ ω₁ * (x₀ ω₂ * Real.exp (-r * q t + t * effectiveRate r f (c ω₂))) := by
  rw [h₁, h₂]
  ring

omit [MeasurableSpace Ω] in
/-- Division form of stationary clone ratio invariance: `x(t, ω₁) / x(t, ω₂) = x₀(ω₁) / x₀(ω₂)`
whenever `x₀(ω₂) ≠ 0` and both clones have effective growth rate `K`. -/
theorem clone_div_const_of_stationary {r K : ℝ} {f : ℝ → ℝ} {c : Ω → ℝ} {x₀ : Ω → ℝ}
    {q : ℝ → ℝ} {ω₁ ω₂ : Ω}
    (h₁ : effectiveRate r f (c ω₁) = K) (h₂ : effectiveRate r f (c ω₂) = K)
    (hx₀ : x₀ ω₂ ≠ 0) (t : ℝ) :
    (x₀ ω₁ * Real.exp (-r * q t + t * effectiveRate r f (c ω₁))) /
        (x₀ ω₂ * Real.exp (-r * q t + t * effectiveRate r f (c ω₂))) =
      x₀ ω₁ / x₀ ω₂ := by
  rw [h₁, h₂]
  have hexp_ne : Real.exp (-r * q t + t * K) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hx₀, hexp_ne]

/-- When `r * c(ω) + f(c(ω)) = K` almost surely under a probability measure `P₀`, the MGF of the
effective growth rate equals `exp(t * K)`. -/
theorem mgf_effectiveRate_eq_exp_of_ae_eq_const (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {r K : ℝ} {f : ℝ → ℝ} {c : Ω → ℝ}
    (hK : ∀ᵐ ω ∂P₀, effectiveRate r f (c ω) = K) (t : ℝ) :
    ProbabilityTheory.mgf (fun ω ↦ effectiveRate r f (c ω)) P₀ t = Real.exp (t * K) := by
  rw [ProbabilityTheory.mgf]
  have hae : (fun ω ↦ Real.exp (t * effectiveRate r f (c ω))) =ᵐ[P₀] fun _ ↦ Real.exp (t * K) := by
    filter_upwards [hK] with ω hω
    rw [hω]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Autonomous two-dimensional reduction on a stationary support (Equation (17), repaired):
when `r * c(ω) + f(c(ω)) = K` almost surely under `P₀`, `reducedPopulation` simplifies to
`N₀ * exp(-r * q(t) + t * K)`, `reducedExpectation` is constant and equal to `E = ∫ c dP₀`,
and `(N, z)` satisfies the autonomous two-dimensional ODE system
`dN/dt = N * (K - r * N / (k * z))`, `dz/dt = γ - δ * z + e * N * (1 - E) / (z + N)`. -/
theorem stationary_2D_ODE_reduction (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {N₀ r k e γ δ K : ℝ} {f : ℝ → ℝ} {c : Ω → ℝ} {q z : ℝ → ℝ} {I : Set ℝ}
    (hK : ∀ᵐ ω ∂P₀, effectiveRate r f (c ω) = K)
    (hq : ∀ t ∈ I,
      HasDerivWithinAt q (reducedPopulation N₀ r f P₀ c q t / (k * z t)) I t)
    (hz : ∀ t ∈ I,
      HasDerivWithinAt z
        (γ - δ * z t +
          e * reducedPopulation N₀ r f P₀ c q t *
            (1 - reducedExpectation P₀ r f c t) /
            (reducedPopulation N₀ r f P₀ c q t + z t)) I t)
    {t : ℝ} (ht : t ∈ I) :
    reducedPopulation N₀ r f P₀ c q t = N₀ * Real.exp (-r * q t + t * K) ∧
      reducedExpectation P₀ r f c t = ∫ ω, c ω ∂P₀ ∧
      HasDerivWithinAt (reducedPopulation N₀ r f P₀ c q)
        (reducedPopulation N₀ r f P₀ c q t *
          (K - r * reducedPopulation N₀ r f P₀ c q t / (k * z t))) I t ∧
      HasDerivWithinAt z
        (γ - δ * z t +
          e * reducedPopulation N₀ r f P₀ c q t * (1 - ∫ ω, c ω ∂P₀) /
            (z t + reducedPopulation N₀ r f P₀ c q t)) I t := by
  let N := reducedPopulation N₀ r f P₀ c q
  let E := ∫ ω, c ω ∂P₀
  have htilt : ∀ s : ℝ, tiltedDistribution P₀ r f c s = P₀ := by
    intro s
    rw [tiltedDistribution_apply]
    have hae : (fun ω ↦ s * effectiveRate r f (c ω)) =ᵐ[P₀] fun _ ↦ s * K := by
      filter_upwards [hK] with ω hω
      rw [hω]
    rw [tilted_congr hae, tilted_const]
  have hN_fun : N = fun s ↦ N₀ * Real.exp (-r * q s + s * K) := by
    ext s
    dsimp only [N]
    rw [reducedPopulation_apply, mgf_effectiveRate_eq_exp_of_ae_eq_const P₀ hK s,
      mul_assoc, ← Real.exp_add]
  have hE : reducedExpectation P₀ r f c t = E := by
    rw [reducedExpectation_apply, htilt t]
  refine ⟨congrFun hN_fun t, hE, ?_, ?_⟩
  · change HasDerivWithinAt N (N t * (K - r * N t / (k * z t))) I t
    have hNt_val : N t = N₀ * Real.exp (-r * q t + t * K) := congrFun hN_fun t
    rw [hN_fun]
    have harg : HasDerivWithinAt (fun s ↦ -r * q s + s * K)
        (-r * (N t / (k * z t)) + 1 * K) I t :=
      ((hq t ht).const_mul (-r)).add ((hasDerivWithinAt_id t I).mul_const K)
    have hexp :
        HasDerivWithinAt (fun s ↦ Real.exp (-r * q s + s * K))
          (Real.exp (-r * q t + t * K) * (-r * (N t / (k * z t)) + 1 * K)) I t := by
      change HasDerivWithinAt (Real.exp ∘ fun s ↦ -r * q s + s * K) _ I t
      exact (Real.hasDerivAt_exp (-r * q t + t * K)).comp_hasDerivWithinAt t harg
    convert hexp.const_mul N₀ using 1
    rw [hNt_val]
    ring
  · have hz_t := hz t ht
    rw [hE] at hz_t
    dsimp only [N, E] at hz_t ⊢
    convert hz_t using 2
    ring

/-- Equilibrium characterization of the autonomous stationary-support 2D ODE system (repaired
version of the equilibrium calculation following Equation (17)): for `r, k, δ, K > 0` and
`N_star, z_star > 0`, `(N_star, z_star)` is an equilibrium if and only if
`N_star = (k * K / r) * z_star` and `z_star = (γ + e * k * K * (1 - E) / (r + k * K)) / δ` with
`0 < γ + e * k * K * (1 - E) / (r + k * K)`. -/
theorem stationary_equilibrium_2D_iff {r k e γ δ K E N_star z_star : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hδ : 0 < δ) (hK : 0 < K)
    (hN : 0 < N_star) (hz : 0 < z_star) :
    (N_star * (K - r * N_star / (k * z_star)) = 0 ∧
        γ - δ * z_star + e * N_star * (1 - E) / (z_star + N_star) = 0) ↔
      (N_star = (k * K / r) * z_star ∧
        z_star = (γ + e * k * K * (1 - E) / (r + k * K)) / δ ∧
        0 < γ + e * k * K * (1 - E) / (r + k * K)) := by
  have hkz : k * z_star ≠ 0 := (mul_pos hk hz).ne'
  have hrk : r + k * K ≠ 0 := (add_pos hr (mul_pos hk hK)).ne'
  have hN_iff :
      N_star * (K - r * N_star / (k * z_star)) = 0 ↔ N_star = (k * K / r) * z_star := by
    rw [mul_eq_zero, or_iff_right hN.ne', sub_eq_zero]
    constructor
    · intro h
      calc
        N_star = (k * z_star / r) * (r * N_star / (k * z_star)) := by field_simp [hr.ne', hkz]
        _ = (k * z_star / r) * K := by rw [← h]
        _ = (k * K / r) * z_star := by ring
    · intro h
      rw [h]
      field_simp [hr.ne', hkz]
  have hflux_of_N :
      N_star = (k * K / r) * z_star →
        e * N_star * (1 - E) / (z_star + N_star) = e * k * K * (1 - E) / (r + k * K) := by
    intro hN_eq
    rw [hN_eq]
    field_simp [hr.ne', hz.ne', hrk]
  constructor
  · rintro ⟨h1, h2⟩
    have hN_eq : N_star = (k * K / r) * z_star := hN_iff.mp h1
    rw [hflux_of_N hN_eq] at h2
    have hz_eq : z_star = (γ + e * k * K * (1 - E) / (r + k * K)) / δ := by
      rw [eq_div_iff hδ.ne']
      linarith
    have hpos : 0 < γ + e * k * K * (1 - E) / (r + k * K) := by
      have : 0 < δ * z_star := mul_pos hδ hz
      linarith
    exact ⟨hN_eq, hz_eq, hpos⟩
  · rintro ⟨hN_eq, hz_eq, _⟩
    refine ⟨hN_iff.mpr hN_eq, ?_⟩
    rw [hflux_of_N hN_eq, hz_eq]
    field_simp [hδ.ne']
    ring

end StationaryReduction

end Papers.arxiv_1212_3807
