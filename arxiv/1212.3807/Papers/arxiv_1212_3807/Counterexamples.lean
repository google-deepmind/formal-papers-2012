module

public import Papers.arxiv_1212_3807.Defs
public import Papers.arxiv_1212_3807.AdaptiveDynamics
public import Papers.arxiv_1212_3807.ReductionTheorem

/-!
# Counterexamples for Source Discrepancies in Heterogeneous Consumer-Resource Punishment Models

This module formalizes concrete, machine-checked counterexamples for every compiled mathematical
discrepancy in `toc_forArXiv_a.tex`, paired with the corresponding
corrected statements under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `erratum1_moderate_singular_not_convergenceStable`: for moderate punishment `f(c) = a(1-c)/(1+c)`
  at `a = 1, r = 1`, the interior singular strategy `c₁* = √2 - 1` has positive selection-gradient
  derivative `√2 > 0` and is therefore convergence unstable rather than convergence stable.
- `erratum2_severe_selectionGradient_disjunction_false`: for severe punishment `f(c) = a(1-c)^3`
  at `a = 1, r = 1`, `c_m = 3` satisfies `1 - √(1/3) < 3` yet `D(3) = -11 < 0`, refuting the
  disjunctive positivity condition `c_m > 1 - √(r/(3a)) ∨ c_m < 1 + √(r/(3a))`.
- `erratum3a_separated_sublinear_neg_when_eq_rate` and
  `erratum3b_separated_superlinear_pos_when_eq_rate`: for separated punishment/reward
  `f(c) = ρ(1 - c^η)` with `r = ρ = 1`, sublinear `η = 1/2` gives `λ(0, 1/4) = -1/4 < 0` and
  superlinear `η = 2` gives `λ(0, 1/2) = 1/4 > 0` on `[0, 1]`.
- `erratum4_linear_critical_nonDirac_stationary`: for linear punishment `f(c) = -r c` at `r = 1`,
  the balanced two-point probability measure `(1/2) δ₀ + (1/2) δ₁` is stationary under exponential
  tilting without being concentrated at a single point.
- `erratum5_stationary_equilibrium_scaling_mismatch`: for `r = 2, k = 1, e = 1, γ = 1, δ = 1,
  K = 1, E = 0`, the unscaled equilibrium flux `(1 - E) e k K / (1 + e k K) = 1/2` disagrees
  with the true equilibrium flux `e k K (1 - E) / (r + k K) = 1/3`, and `N = k K z` fails to
  annihilate the stationary-support growth rate `N (K - r N / (k z))` for `z > 0`.
- `erratum6a_example2_tangent_value_mismatch`, `erratum6b_example2_Kmin_gt_Kmax`: for
  `f(c) = a(1 - c)^3` with `ψ = √(r/(3a))`, `f(1 - ψ) = 2 ψ^3 ≠ -ψ` at `a = 2, r = 1`, and
  `r(1 - ψ) + ψ^3 < r(1 + ψ) - ψ^3` at `a = 1, r = 1`, reversing the claimed fold bounds.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Papers.arxiv_1212_3807

/-! ## Erratum 1: Convergence instability of the singular strategy under moderate punishment -/

/-- For moderate punishment `f(c) = a * (1 - c) / (1 + c)` at `a = 1` and `r = 1`, the interior
singular strategy `c₁* = √2 - 1` satisfies `D₁'(c₁*) = √2 > 0`; thus it is convergence unstable
and not convergence stable. -/
theorem erratum1_moderate_singular_not_convergenceStable :
    0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < c1Star 1 1 ∧
      IsSingularStrategy 1 (punishModerate 1) (c1Star 1 1) ∧
      deriv (selectionGradient 1 (punishModerate 1)) (c1Star 1 1) = Real.sqrt 2 ∧
      IsConvergenceUnstable 1 (punishModerate 1) (c1Star 1 1) ∧
      ¬ IsConvergenceStable 1 (punishModerate 1) (c1Star 1 1) := by
  let a : ℝ := 1
  let r : ℝ := 1
  have ha : 0 < a := zero_lt_one
  have hr : 0 < r := zero_lt_one
  have hc_pos : 0 < c1Star a r := (c1Star_pos_iff hr).mpr (by dsimp [a, r]; norm_num)
  have hsing : IsSingularStrategy r (punishModerate a) (c1Star a r) :=
    isSingularStrategy_c1Star ha hr
  have h1c : 1 + c1Star a r = Real.sqrt 2 := by
    rw [c1Star_apply]
    dsimp [a, r]
    norm_num
  have h1c_ne : 1 + c1Star a r ≠ 0 := by
    rw [h1c]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hderiv : deriv (selectionGradient r (punishModerate a)) (c1Star a r) = Real.sqrt 2 := by
    rw [deriv_selectionGradient_punishModerate r a h1c_ne, h1c]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      calc
        Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [hsq]
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    dsimp [a]
    rw [hcube]
    field_simp [hsqrt_ne]
    linarith [hsq]
  have hunst : IsConvergenceUnstable r (punishModerate a) (c1Star a r) :=
    isConvergenceUnstable_c1Star ha hr
  have hnot_st : ¬ IsConvergenceStable r (punishModerate a) (c1Star a r) := by
    rw [isConvergenceStable_iff]
    rw [isConvergenceUnstable_iff] at hunst
    linarith
  exact ⟨ha, hr, hc_pos, hsing, hderiv, hunst, hnot_st⟩

/-! ## Erratum 2: Disjunctive versus conjunctive positivity of the severe-punishment gradient -/

/-- For severe punishment `f(c) = a * (1 - c)^3`, the disjunctive condition
`1 - √(r / (3 * a)) < c_m ∨ c_m < 1 + √(r / (3 * a))` holds identically for every real `c_m`
whenever `a > 0` and `r > 0`. -/
theorem erratum2_severe_disjunction_tautological {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (c_m : ℝ) :
    1 - Real.sqrt (r / (3 * a)) < c_m ∨ c_m < 1 + Real.sqrt (r / (3 * a)) := by
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  have hs_pos : 0 < Real.sqrt (r / (3 * a)) := Real.sqrt_pos.mpr (div_pos hr h3a)
  by_cases h : c_m < 1 + Real.sqrt (r / (3 * a))
  · exact Or.inr h
  · left
    push Not at h
    linarith

/-- Counterexample to the disjunctive positivity criterion for `f(c) = a * (1 - c)^3`: at `a = 1`,
`r = 1`, and `c_m = 3`, one has `1 - √(1 / (3 * 1)) < 3`, yet `D₂(3) = -11 < 0`. -/
theorem erratum2_severe_selectionGradient_disjunction_false :
    0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ (0 : ℝ) ≤ 3 ∧
      1 - Real.sqrt (1 / (3 * 1)) < 3 ∧
      selectionGradient 1 (punishSevere 1) 3 = -11 ∧
      ¬ (0 < selectionGradient 1 (punishSevere 1) 3) := by
  let a : ℝ := 1
  let r : ℝ := 1
  let c_m : ℝ := 3
  have ha : 0 < a := zero_lt_one
  have hr : 0 < r := zero_lt_one
  have hc0 : 0 ≤ c_m := by dsimp [c_m]; norm_num
  have hdisj : 1 - Real.sqrt (r / (3 * a)) < c_m := by
    have hs_nonneg : 0 ≤ Real.sqrt (r / (3 * a)) := Real.sqrt_nonneg _
    dsimp [c_m]
    linarith
  have hgrad : selectionGradient r (punishSevere a) c_m = -11 := by
    rw [selectionGradient_punishSevere]
    dsimp [a, r, c_m]
    norm_num
  have hnot_pos : ¬ (0 < selectionGradient r (punishSevere a) c_m) := by
    rw [hgrad]
    norm_num
  exact ⟨ha, hr, hc0, hdisj, hgrad, hnot_pos⟩

/-! ## Erratum 3: Equal-rate invasion sign reversal on `[0, 1]` for `f(c) = ρ * (1 - c^η)` -/

/-- Counterexample for sublinear exponent `0 < η < 1` at equal growth and reward rates `r = ρ = 1`:
for `η = 1 / 2`, `c_res = 0`, and `c_m = 1 / 4`, the invasion eigenvalue is `-1 / 4 < 0` rather
than strictly positive. -/
theorem erratum3a_separated_sublinear_neg_when_eq_rate :
    0 < (1 : ℝ) ∧ (1 : ℝ) = 1 ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 / 4 ∧
      invasionEigenvalue 1 (punishSeparated 1 (1 / 2)) 0 (1 / 4) = -1 / 4 ∧
      ¬ (0 < invasionEigenvalue 1 (punishSeparated 1 (1 / 2)) 0 (1 / 4)) := by
  let r : ℝ := 1
  let ρ : ℝ := 1
  let η : ℝ := 1 / 2
  let c_res : ℝ := 0
  let c_m : ℝ := 1 / 4
  have h0pow : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have h4pow : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow]
    have hq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hq, Real.sqrt_sq (by norm_num)]
  have hlam : invasionEigenvalue r (punishSeparated ρ η) c_res c_m = -1 / 4 := by
    rw [invasionEigenvalue_punishSeparated_eq]
    dsimp [r, ρ, η, c_res, c_m]
    rw [h0pow, h4pow]
    norm_num
  have hnot_pos : ¬ (0 < invasionEigenvalue r (punishSeparated ρ η) c_res c_m) := by
    rw [hlam]
    norm_num
  exact ⟨zero_lt_one, rfl, by norm_num, by norm_num, le_rfl, by norm_num, hlam, hnot_pos⟩

/-- Counterexample for superlinear exponent `1 < η` at equal growth and reward rates `r = ρ = 1`:
for `η = 2`, `c_res = 0`, and `c_m = 1 / 2`, the invasion eigenvalue is `1 / 4 > 0` rather than
strictly negative. -/
theorem erratum3b_separated_superlinear_pos_when_eq_rate :
    0 < (1 : ℝ) ∧ (1 : ℝ) = 1 ∧ 1 < (2 : ℝ) ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 / 2 ∧
      invasionEigenvalue 1 (punishSeparated 1 2) 0 (1 / 2) = 1 / 4 ∧
      ¬ (invasionEigenvalue 1 (punishSeparated 1 2) 0 (1 / 2) < 0) := by
  let r : ℝ := 1
  let ρ : ℝ := 1
  let η : ℝ := 2
  let c_res : ℝ := 0
  let c_m : ℝ := 1 / 2
  have h0pow : (0 : ℝ) ^ (2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have h2pow : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by
    rw [Real.rpow_two]
    norm_num
  have hlam : invasionEigenvalue r (punishSeparated ρ η) c_res c_m = 1 / 4 := by
    rw [invasionEigenvalue_punishSeparated_eq]
    dsimp [r, ρ, η, c_res, c_m]
    rw [h0pow, h2pow]
    norm_num
  have hnot_neg : ¬ (invasionEigenvalue r (punishSeparated ρ η) c_res c_m < 0) := by
    rw [hlam]
    norm_num
  exact ⟨zero_lt_one, rfl, by norm_num, le_rfl, by norm_num, hlam, hnot_neg⟩

/-! ## Erratum 4: Non-Dirac stationary distributions for critical linear punishment -/

/-- At the critical slope `a = -r`, `effectiveRate r (punishLinear (-r))` vanishes identically, so
every probability measure `P₀` on `ℝ` is stationary under exponential tilting. -/
theorem erratum4_linear_critical_all_probability_stationary (r : ℝ) (P₀ : Measure ℝ)
    [IsProbabilityMeasure P₀] (t : ℝ) :
    tiltedDistribution P₀ r (punishLinear (-r)) id t = P₀ := by
  rw [tiltedDistribution_apply]
  have hzero : (fun ω : ℝ ↦ t * effectiveRate r (punishLinear (-r)) (id ω)) = 0 := by
    ext ω
    simp [effectiveRate_apply, punishLinear_apply]
  rw [hzero]
  simp

/-- Counterexample to uniqueness of Dirac stationary distributions under linear punishment: for
`r = 1` and `f(c) = -c` (`punishLinear (-1)`), the balanced two-point probability measure
`(1 / 2) • δ₀ + (1 / 2) • δ₁` is stationary for all `t : ℝ` and is not equal to `Measure.dirac c₀`
for any `c₀ : ℝ`. -/
theorem erratum4_linear_critical_nonDirac_stationary :
    IsProbabilityMeasure
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) ∧
      (∀ t : ℝ, tiltedDistribution
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1)
        1 (punishLinear (-1)) id t =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) ∧
      (∀ c₀ : ℝ,
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 ≠
          Measure.dirac c₀) := by
  let P₀ : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hprob : IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩
    dsimp [P₀]
    simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, one_div, ENNReal.inv_two_add_inv_two]
  have hstat : ∀ t : ℝ, tiltedDistribution P₀ 1 (punishLinear (-1)) id t = P₀ :=
    erratum4_linear_critical_all_probability_stationary 1 P₀
  have hnon_dirac : ∀ c₀ : ℝ, P₀ ≠ Measure.dirac c₀ := by
    intro c₀ heq
    have hmeas : P₀ {c₀} = (Measure.dirac c₀) {c₀} := congrFun (congrArg DFunLike.coe heq) {c₀}
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton c₀)] at hmeas
    by_cases hc0 : c₀ = 0
    · subst hc0
      dsimp [P₀] at hmeas
      simp only [add_apply, smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ)),
        Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)), Set.mem_singleton_iff,
        one_ne_zero, Set.indicator_of_notMem, not_false_eq_true, smul_eq_mul,
        mul_one, mul_zero, add_zero] at hmeas
      have hreal := congrArg ENNReal.toReal hmeas
      norm_num at hreal
    · by_cases hc1 : c₀ = 1
      · subst hc1
        dsimp [P₀] at hmeas
        simp only [add_apply, smul_apply,
          Measure.dirac_apply_of_mem (Set.mem_singleton (1 : ℝ)),
          Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)), Set.mem_singleton_iff,
          zero_ne_one, Set.indicator_of_notMem, not_false_eq_true, smul_eq_mul,
          mul_one, mul_zero, zero_add] at hmeas
        have hreal := congrArg ENNReal.toReal hmeas
        norm_num at hreal
      · dsimp [P₀] at hmeas
        have h0_not : (0 : ℝ) ∉ ({c₀} : Set ℝ) := by simp [Ne.symm hc0]
        have h1_not : (1 : ℝ) ∉ ({c₀} : Set ℝ) := by simp [Ne.symm hc1]
        simp only [add_apply, smul_apply,
          Measure.dirac_apply' _ (measurableSet_singleton c₀),
          Set.indicator_of_notMem h0_not, Set.indicator_of_notMem h1_not,
          smul_eq_mul, mul_zero, add_zero] at hmeas
        simp at hmeas
  exact ⟨hprob, hstat, hnon_dirac⟩

/-! ## Erratum 5: Missing proliferation factor `r` in stationary-support equilibrium scaling -/

/-- For positive parameters `r, k, K > 0` and resource level `z > 0`, the true stationary-support
equilibrium population `N_true = (k * K / r) * z` annihilates the stationary-support growth rate
`N * (K - r * N / (k * z))` and produces the equilibrium resource flux
`B_true = e * k * K * (1 - E) / (r + k * K)`. -/
theorem erratum5_true_stationary_equilibrium {r k e K E z : ℝ}
    (hr : r ≠ 0) (hk : k ≠ 0) (hz : z ≠ 0) (hrk : r + k * K ≠ 0) :
    ((k * K / r) * z) * (K - r * ((k * K / r) * z) / (k * z)) = 0 ∧
      e * ((k * K / r) * z) * (1 - E) / (z + (k * K / r) * z) =
        e * k * K * (1 - E) / (r + k * K) := by
  have hkz : k * z ≠ 0 := mul_ne_zero hk hz
  refine ⟨?_, ?_⟩
  · field_simp [hr, hkz]
    ring
  · field_simp [hr, hz, hrk]

/-- Counterexample to the unscaled stationary equilibrium formulas `N* = k * K * z*` and
`B = (1 - E) * e * k * K / (1 + e * k * K)`: at `r = 2, k = 1, e = 1, γ = 1, δ = 1, K = 1, E = 0`,
the unscaled flux equals `1 / 2` whereas the exact equilibrium flux equals `1 / 3`, and
substituting `N_paper = k * K * z` into the true stationary-support ODE leaves residual `-z ≠ 0`
for every `z > 0`. -/
theorem erratum5_stationary_equilibrium_scaling_mismatch :
    0 < (2 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
      0 < (1 : ℝ) ∧ (0 : ℝ) ≤ 0 ∧
      (1 - (0 : ℝ)) * 1 * 1 * 1 / (1 + 1 * 1 * 1) = 1 / 2 ∧
      (1 : ℝ) * 1 * 1 * (1 - 0) / (2 + 1 * 1) = 1 / 3 ∧
      (1 - (0 : ℝ)) * 1 * 1 * 1 / (1 + 1 * 1 * 1) ≠
        (1 : ℝ) * 1 * 1 * (1 - 0) / (2 + 1 * 1) ∧
      ∀ z : ℝ, 0 < z →
        (1 * 1 * z) * (1 - 2 * (1 * 1 * z) / (1 * z)) = -z ∧
          (1 * 1 * z) * (1 - 2 * (1 * 1 * z) / (1 * z)) ≠ 0 := by
  let r : ℝ := 2
  let k : ℝ := 1
  let e : ℝ := 1
  let γ : ℝ := 1
  let δ : ℝ := 1
  let K : ℝ := 1
  let E : ℝ := 0
  let B_paper : ℝ := (1 - E) * e * k * K / (1 + e * k * K)
  let B_true : ℝ := e * k * K * (1 - E) / (r + k * K)
  have hBp : B_paper = 1 / 2 := by
    dsimp [B_paper, e, k, K, E]
    norm_num
  have hBt : B_true = 1 / 3 := by
    dsimp [B_true, r, e, k, K, E]
    norm_num
  have hBne : B_paper ≠ B_true := by
    rw [hBp, hBt]
    norm_num
  refine ⟨by norm_num, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, le_rfl,
    hBp, hBt, hBne, fun z hz ↦ ?_⟩
  let N_paper : ℝ := k * K * z
  have hres : N_paper * (K - r * N_paper / (k * z)) = -z := by
    dsimp [N_paper, r, k, K]
    field_simp [hz.ne']
    ring
  have hne : N_paper * (K - r * N_paper / (k * z)) ≠ 0 := by
    rw [hres]
    exact neg_ne_zero.mpr hz.ne'
  exact ⟨hres, hne⟩

/-! ## Erratum 6: Tangency values and reversed fold bounds for `f(c) = a * (1 - c)^3` -/

/-- For severe punishment `f(c) = a * (1 - c)^3` with `a > 0`, `r > 0`, and `ψ = √(r / (3 * a))`,
the true fold intercepts `K_lo = r * (1 - ψ) + a * ψ^3` and `K_hi = r * (1 + ψ) - a * ψ^3` satisfy
`K_lo < K_hi` whenever `0 < ψ`. -/
theorem erratum6_true_fold_ordering {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    r * (1 - Real.sqrt (r / (3 * a))) + a * Real.sqrt (r / (3 * a)) ^ 3 <
      r * (1 + Real.sqrt (r / (3 * a))) - a * Real.sqrt (r / (3 * a)) ^ 3 := by
  let ψ : ℝ := Real.sqrt (r / (3 * a))
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  have hψ_pos : 0 < ψ := Real.sqrt_pos.mpr (div_pos hr h3a)
  have hψ_sq : ψ ^ 2 = r / (3 * a) := Real.sq_sqrt (div_nonneg hr.le h3a.le)
  have hr_eq : r = 3 * a * ψ ^ 2 := by
    rw [hψ_sq]
    field_simp [h3a.ne']
  have hdiff : (r * (1 + ψ) - a * ψ ^ 3) - (r * (1 - ψ) + a * ψ ^ 3) = 4 * a * ψ ^ 3 := by
    rw [hr_eq]
    ring
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) ha) (pow_pos hψ_pos 3)]

/-- Counterexample to the tangency value formula `f(c*_{1,2}) = ∓ ψ` for `f(c) = a * (1 - c)^3`:
at `a = 2`, `r = 1`, and `ψ = √(1 / 6)`, one has `0 < ψ < 1`, while
`punishSevere 2 (1 - ψ) = 2 * ψ^3 > 0 > -ψ`, so `punishSevere 2 (1 - ψ) ≠ -ψ`. -/
theorem erratum6a_example2_tangent_value_mismatch :
    0 < (2 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < Real.sqrt (1 / 6) ∧ Real.sqrt (1 / 6) < 1 ∧
      punishSevere 2 (1 - Real.sqrt (1 / 6)) = 2 * Real.sqrt (1 / 6) ^ 3 ∧
      0 < punishSevere 2 (1 - Real.sqrt (1 / 6)) ∧
      -Real.sqrt (1 / 6) < 0 ∧
      punishSevere 2 (1 - Real.sqrt (1 / 6)) ≠ -Real.sqrt (1 / 6) := by
  let a : ℝ := 2
  let r : ℝ := 1
  let ψ : ℝ := Real.sqrt (1 / 6)
  have hψ_pos : 0 < ψ := Real.sqrt_pos.mpr (by norm_num)
  have hψ_lt1 : ψ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hval : punishSevere a (1 - ψ) = 2 * ψ ^ 3 := by
    rw [punishSevere_apply]
    dsimp [a]
    ring
  have hval_pos : 0 < punishSevere a (1 - ψ) := by
    rw [hval]
    exact mul_pos (by norm_num) (pow_pos hψ_pos 3)
  have hneg_lt : -ψ < 0 := neg_lt_zero.mpr hψ_pos
  have hne : punishSevere a (1 - ψ) ≠ -ψ := by linarith
  exact ⟨by norm_num, zero_lt_one, hψ_pos, hψ_lt1, hval, hval_pos, hneg_lt, hne⟩

/-- Counterexample to the reversed fold-interval inequality `K_min < K_max` for severe
punishment `f(c) = a * (1 - c)^3`: at `a = 1`, `r = 1`, and `ψ = √(1 / 3)`, one has
`1 * (1 - ψ) + ψ^3 < 1 * (1 + ψ) - ψ^3`, so the claimed upper bound `K_max` is strictly smaller
than the claimed lower bound `K_min`. -/
theorem erratum6b_example2_Kmin_gt_Kmax :
    0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < Real.sqrt (1 / 3) ∧ Real.sqrt (1 / 3) < 1 ∧
      1 * (1 - Real.sqrt (1 / 3)) + Real.sqrt (1 / 3) ^ 3 <
        1 * (1 + Real.sqrt (1 / 3)) - Real.sqrt (1 / 3) ^ 3 := by
  let a : ℝ := 1
  let r : ℝ := 1
  let ψ : ℝ := Real.sqrt (1 / 3)
  have hψ_pos : 0 < ψ := Real.sqrt_pos.mpr (by norm_num)
  have hψ_lt1 : ψ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hψ_sq : ψ ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hdiff : (r * (1 + ψ) - ψ ^ 3) - (r * (1 - ψ) + ψ ^ 3) = (4 / 3) * ψ := by
    dsimp [r]
    calc
      (1 * (1 + ψ) - ψ ^ 3) - (1 * (1 - ψ) + ψ ^ 3) = 2 * ψ * (1 - ψ ^ 2) := by ring
      _ = 2 * ψ * (1 - 1 / 3) := by rw [hψ_sq]
      _ = (4 / 3) * ψ := by ring
  refine ⟨zero_lt_one, zero_lt_one, hψ_pos, hψ_lt1, ?_⟩
  linarith [mul_pos (by norm_num : (0 : ℝ) < 4 / 3) hψ_pos]

end Papers.arxiv_1212_3807
