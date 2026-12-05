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

public import Papers.arxiv_1206_3793.SwitchingConvergence
public import Papers.arxiv_1206_3793.UniformLLN

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit Counterexamples for Formalization Notes

Constructs compiling Lean 4 counterexamples on genuine canonical carriers (satisfying all standing
paper hypotheses, including a primitive symmetric row-stochastic matrix `P₂` with strictly positive
eigenvalues and an admissible step size `γ t = (t + 2)^(-1/2)`) witnessing each discrepancy
documented in `## Formalization Notes` of `README.md`.
-/

public section

namespace Papers.arxiv_1206_3793

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix Topology

/-- Section 1 erratum (`IDCAforARXIV.tex:220, 376`): the literal `+ log((1-p)/p * (β/α))` sign in
the negated sum differs from `scaledLogLikelihood` by `2 * Real.log 4 ≠ 0` at
`N = 1, α = 1, β = 2, p = 1/3, y = ![0], ω = ![1], θ = 0`. -/
theorem erratum_scaledLogLikelihood_sign_ne :
    let y : Fin 1 → ℝ := ![0]
    let ω : Fin 1 → ℝ := ![1]
    let literalFormula : ℝ := -(1 : ℝ)⁻¹ * ∑ j : Fin 1,
      ((y j - 0) ^ 2 / (2 * (2 : ℝ) ^ 2) +
        (if ω j = 1 then
          (y j - 0) ^ 2 / 2 * ((1 : ℝ)⁻¹ ^ 2 - (2 : ℝ)⁻¹ ^ 2) +
            Real.log ((1 - 1 / 3) / (1 / 3) * (2 / 1))
        else 0)) + Real.log ((1 / 3) / (2 * Real.sqrt (2 * Real.pi)))
    scaledLogLikelihood y 1 2 (1 / 3) 0 ω - literalFormula = 2 * Real.log 4 ∧
    scaledLogLikelihood y 1 2 (1 / 3) 0 ω ≠ literalFormula := by
  intro y ω literalFormula
  have hω : ∀ j : Fin 1, ω j = 1 ∨ ω j = 2 := fun j ↦ Or.inl (by fin_cases j; rfl)
  have hsc := scaledLogLikelihood_eq (α := 1) (β := 2) (p := 1 / 3) y
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 hω
  simp only [y, ω, Fintype.card_fin, Nat.cast_one, Fin.sum_univ_one, Matrix.cons_val_zero,
    inv_one, one_pow, ↓reduceIte, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul,
    zero_sub, zero_add] at hsc
  have hlit : literalFormula = -(Real.log 4) +
      Real.log ((1 / 3) / (2 * Real.sqrt (2 * Real.pi))) := by
    dsimp [literalFormula]
    simp only [y, ω, Fin.sum_univ_one, Matrix.cons_val_zero, ↓reduceIte, sub_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, zero_add]
    norm_num
  have hdiff : scaledLogLikelihood y 1 2 (1 / 3) 0 ω - literalFormula = 2 * Real.log 4 := by
    rw [hsc, hlit]; norm_num; ring
  have hpos : 0 < 2 * Real.log 4 := mul_pos two_pos (Real.log_pos (by norm_num))
  exact ⟨hdiff, sub_ne_zero.mp (hdiff ▸ hpos.ne')⟩

/-- Section 2 erratum (`IDCAforARXIV.tex:232`): omitting the regime hypothesis
`1 < (1 - p) / p * (β / α)` allows `(1 - p) / p * (β / α) ≤ 1`, collapsing `thresholdDelta` to
`0` (e.g., `α = 1, β = 2, p = 4/5`). -/
theorem erratum_thresholdDelta_zero_of_ratio_le_one :
    (1 - (4 / 5 : ℝ)) / (4 / 5) * (2 / 1) = 1 / 2 ∧ thresholdDelta 1 2 (4 / 5) = 0 := by
  refine ⟨by norm_num, ?_⟩
  rw [thresholdDelta_def]
  have hle : 2 * Real.log ((1 - (4 / 5 : ℝ)) / (4 / 5) * (2 / 1)) / ((1 : ℝ)⁻¹ ^ 2 - (2 : ℝ)⁻¹ ^ 2)
      ≤ 0 := by
    rw [show (1 - (4 / 5 : ℝ)) / (4 / 5) * (2 / 1) = 1 / 2 by norm_num]
    have hlog : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hlog)
      (by norm_num)
  exact Real.sqrt_eq_zero'.mpr hle

/-- Section 2 erratum (`IDCAforARXIV.tex:332, 353, 577`): `γ^{(t)} ≥ 1 / t` violates
`γ^{(t)} ∈ (0, 1)` at `t = 0, 1`, and the cited example `t⁻¹ * (Real.log t) ^ 4` exceeds `1` at
`t = 21`. -/
theorem erratum_stepSize_inv_not_mem_Ioo :
    ((0 : ℕ) : ℝ)⁻¹ ∉ Set.Ioo (0 : ℝ) 1 ∧ ((1 : ℕ) : ℝ)⁻¹ ∉ Set.Ioo (0 : ℝ) 1 ∧
      (1 : ℝ) < (21 : ℝ)⁻¹ * (Real.log 21) ^ 4 := by
  refine ⟨by simp, by simp, ?_⟩
  have hexp3 : Real.exp 3 < 21 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
    linarith [h3, hpow, (by norm_num : (2.7182818286 : ℝ) ^ 3 < 21)]
  have hlog21 : 3 < Real.log 21 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp3
  have hpow4 : (81 : ℝ) < (Real.log 21) ^ 4 := by
    have : (3 : ℝ) ^ 4 < (Real.log 21) ^ 4 := pow_lt_pow_left₀ hlog21 (by norm_num) (by norm_num)
    linarith
  linarith

/-- Section 3 erratum (`IDCAforARXIV.tex:238, 247, 1327`): a kink fixed point of
`θ = θ̂(ω̂(θ))` can belong to `stationaryThetaSet` without being a local maximum of
`profileLogLikelihood`. Witness: `N = 2, α = 1, β = 2, p = 1/3, y = ![0, 5δ/4], θ = δ/4`. -/
theorem erratum_stationary_kink_not_localMax :
    let δ := thresholdDelta 1 2 (1 / 3)
    let y : Fin 2 → ℝ := ![0, 5 * δ / 4]
    δ / 4 ∈ stationaryThetaSet y 1 2 δ ∧ δ / 4 ∉ mlLocalMaxSet y 1 2 (1 / 3) := by
  intro δ y
  have hδ : 0 < δ := thresholdDelta_pos (by norm_num) (by norm_num) (by norm_num)
  have hδ_sq : δ ^ 2 = (8 / 3 : ℝ) * Real.log 4 := by
    dsimp [δ]; rw [sq_thresholdDelta (by norm_num) (by norm_num) (by norm_num)]; norm_num; ring
  have hω_at : omegaHat y 1 2 δ (δ / 4) = ![1, 2] := by
    ext i; rw [omegaHat_apply]; fin_cases i
    · change (if |0 - δ / 4| < δ then (1 : ℝ) else 2) = 1
      rw [zero_sub, abs_neg, abs_of_pos (by linarith), ite_eq_left_iff]
      exact fun h ↦ absurd (by linarith) h
    · change (if |5 * δ / 4 - δ / 4| < δ then (1 : ℝ) else 2) = 2
      rw [show (5 * δ / 4 - δ / 4 : ℝ) = δ by ring, abs_of_pos hδ, ite_eq_right_iff]
      exact fun h ↦ absurd h (lt_irrefl δ)
  have hstat : δ / 4 ∈ stationaryThetaSet y 1 2 δ := by
    rw [mem_stationaryThetaSet_iff_fixed y (by norm_num), hω_at, thetaHat_def, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, zero_add]
    ring
  refine ⟨hstat, fun hloc ↦ ?_⟩
  rw [mlLocalMaxSet_def] at hloc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  let x : ℝ := δ / 4 + min (ε / 2) (δ / 4)
  have hmin_pos : 0 < min (ε / 2) (δ / 4) := lt_min (half_pos hε) (by linarith)
  have hx_dist : dist x (δ / 4) < ε := by
    rw [Real.dist_eq, show x - δ / 4 = min (ε / 2) (δ / 4) by dsimp [x]; ring,
      abs_of_pos hmin_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hx_gt : δ / 4 < x := by dsimp [x]; linarith
  have hx_le : x ≤ δ / 2 := by dsimp [x]; linarith [min_le_right (ε / 2) (δ / 4)]
  have hx_lt_δ : x < δ := by linarith
  have hle_val := hball hx_dist
  have hω_x : omegaHat y 1 2 δ x = ![1, 1] := by
    ext i; rw [omegaHat_apply]; fin_cases i
    · change (if |0 - x| < δ then (1 : ℝ) else 2) = 1
      rw [zero_sub, abs_neg, abs_of_pos (by linarith), ite_eq_left_iff]
      exact fun h ↦ absurd hx_lt_δ h
    · change (if |5 * δ / 4 - x| < δ then (1 : ℝ) else 2) = 1
      rw [abs_of_pos (by linarith), ite_eq_left_iff]
      exact fun h ↦ absurd (by linarith : 5 * δ / 4 - x < δ) h
  have hval_x : profileLogLikelihood y 1 2 (1 / 3) x =
      -(1 / 2 : ℝ) * (x ^ 2 / 2 + (5 * δ / 4 - x) ^ 2 / 2 - 2 * Real.log 4) +
        Real.log ((1 / 3) / (2 * Real.sqrt (2 * Real.pi))) := by
    rw [profileLogLikelihood_def, hω_x]
    have hm : ∀ j : Fin 2, (![(1 : ℝ), 1] : Fin 2 → ℝ) j = 1 ∨
        (![(1 : ℝ), 1] : Fin 2 → ℝ) j = 2 := fun j ↦ Or.inl (by fin_cases j <;> rfl)
    rw [scaledLogLikelihood_eq (α := 1) (β := 2) (p := 1 / 3) y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) x hm]
    simp only [y, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte]
    norm_num; ring
  have hval_kink : profileLogLikelihood y 1 2 (1 / 3) (δ / 4) =
      -(1 / 2 : ℝ) * ((δ / 4) ^ 2 / 2 + (5 * δ / 4 - δ / 4) ^ 2 / 8 - Real.log 4) +
        Real.log ((1 / 3) / (2 * Real.sqrt (2 * Real.pi))) := by
    rw [profileLogLikelihood_def, hω_at]
    have hm : ∀ j : Fin 2, (![(1 : ℝ), 2] : Fin 2 → ℝ) j = 1 ∨
        (![(1 : ℝ), 2] : Fin 2 → ℝ) j = 2 := fun j ↦ by fin_cases j <;> simp
    rw [scaledLogLikelihood_eq (α := 1) (β := 2) (p := 1 / 3) y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (δ / 4) hm]
    simp only [y, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, show (2 : ℝ) ≠ 1 by norm_num]
    norm_num; ring
  have hlog4 : Real.log 4 = 3 / 8 * δ ^ 2 := by linarith
  have hdiff_eq : profileLogLikelihood y 1 2 (1 / 3) x -
      profileLogLikelihood y 1 2 (1 / 3) (δ / 4) = -(1 / 2 : ℝ) * (x - δ / 4) * (x - δ) := by
    rw [hval_x, hval_kink, hlog4]; ring
  have hstrict : 0 < -(1 / 2 : ℝ) * (x - δ / 4) * (x - δ) := by nlinarith
  linarith

/-- Primitive symmetric row-stochastic matrix `P₂ = (3/4) I + (1/4) K₂` on `Fin 2` with strictly
positive eigenvalues, satisfying all standing network assumptions of Section 4. -/
noncomputable def lazyCompleteMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - (1 / 4 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (1 / 4 : ℝ) • Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹

theorem lazyCompleteMatrix2_props :
    lazyCompleteMatrix2 ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
    lazyCompleteMatrix2.IsSymm ∧
    lazyCompleteMatrix2.IsPrimitive ∧
    ∀ (hSym : lazyCompleteMatrix2.IsSymm) (j : Fin 2),
      0 < (Matrix.isHermitian_iff_isSymm.mpr hSym).eigenvalues j := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹
  have hKs : K ∈ Matrix.rowStochastic ℝ (Fin 2) :=
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ by norm_num [K], fun _ ↦ by simp [K]⟩
  have hKsym : K.IsSymm := by ext i j; rfl
  have hKprim : K.IsPrimitive := ⟨fun _ _ ↦ by norm_num [K], 1, Nat.one_pos, fun _ _ ↦ by
    rw [pow_one]; norm_num [K]⟩
  have hl := lazyMatrix_isPrimitive_pos_eigs hKs hKsym hKprim (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  exact ⟨hl.1, hl.2.choose, hl.2.choose_spec.1, fun _ j ↦ hl.2.choose_spec.2 j⟩

/-- Section 4 erratum (`IDCAforARXIV.tex:695`): for the primitive network `P₂ = (3/4)I + (1/4)K₂`
and admissible step size `γ t = (t + 2)^(-1/2)`, at `t = 1` we have
`sampleMean (nuSeq P₂ γ 0 1 2 δ 1) < α⁻¹ ^ 2`, refuting `\bar{\nu}^{(t)} ≥ α⁻²` for `t > 0`. -/
theorem erratum_sampleMean_nuSeq_lt_inv_sq (δ : ℝ) :
    let γ : ℕ → ℝ := fun t ↦ ((t + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
    IsAdmissibleStepSize γ ∧
    sampleMean (nuSeq lazyCompleteMatrix2 γ 0 1 2 δ 1) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    sampleMean (nuSeq lazyCompleteMatrix2 γ 0 1 2 δ 1) < (1 : ℝ)⁻¹ ^ 2 := by
  intro γ
  have hγ : IsAdmissibleStepSize γ := isAdmissibleStepSize_rpow_neg (by norm_num) (by norm_num)
  have hnu1 : nuSeq lazyCompleteMatrix2 γ 0 1 2 δ 1 = fun _ ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    ext i
    rw [nuSeq_succ]
    simp [nuSeq_zero, omegaHatSeq_zero, γ]
  have hm : sampleMean (nuSeq lazyCompleteMatrix2 γ 0 1 2 δ 1) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hnu1, sampleMean_const]
  refine ⟨hγ, hm, ?_⟩
  rw [hm, inv_one, one_pow]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- Section 5 erratum (`IDCAforARXIV.tex:830–836`): without the closure-intersection requirement,
two non-adjacent cells (`(-∞, -1)` and `(1, 4)` for `y = ![0, 5], δ = 1`) satisfy nonemptiness,
`hammingDist = 1`, and pointwise ordering `a < b`, yet have disjoint closures. -/
theorem erratum_nonadjacent_cells_without_closure :
    let y : Fin 2 → ℝ := ![0, 5]
    let ω : Fin 2 → AugLabel := ![.betaMinus, .betaMinus]
    let ω' : Fin 2 → AugLabel := ![.betaPlus, .betaMinus]
    (diagSet y 1 ω).Nonempty ∧ (diagSet y 1 ω').Nonempty ∧
    _root_.hammingDist ω ω' = 1 ∧
    (∀ a ∈ diagSet y 1 ω, ∀ b ∈ diagSet y 1 ω', a < b) ∧
    closure (diagSet y 1 ω) ∩ closure (diagSet y 1 ω') = ∅ ∧
    ¬ IsFutureFollower y 1 ω ω' := by
  intro y ω ω'
  have h1 : (-2 : ℝ) ∈ diagSet y 1 ω := mem_diagSet.mpr <| mem_thetaRegion.mpr fun i ↦ by
    fin_cases i
    · simp [y, ω]
    · simp [y, ω]; norm_num
  have h2 : (2 : ℝ) ∈ diagSet y 1 ω' := mem_diagSet.mpr <| mem_thetaRegion.mpr fun i ↦ by
    fin_cases i
    · simp [y, ω']
    · simp [y, ω']; norm_num
  have hham : _root_.hammingDist ω ω' = 1 := by
    unfold _root_.hammingDist
    rw [Finset.card_filter, Fin.sum_univ_two]
    simp [ω, ω']
  have hord : ∀ a ∈ diagSet y 1 ω, ∀ b ∈ diagSet y 1 ω', a < b := by
    intro a ha b hb
    have ha0 := (mem_thetaRegion.mp (mem_diagSet.mp ha)) 0
    have hb0 := (mem_thetaRegion.mp (mem_diagSet.mp hb)) 0
    simp only [constVec_apply, y, ω, ω', Matrix.cons_val_zero, coordInRegion_betaMinus,
      coordInRegion_betaPlus] at ha0 hb0
    linarith
  have hdisj : closure (diagSet y 1 ω) ∩ closure (diagSet y 1 ω') = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx1 hx2
    have hle : x ≤ -1 := closure_minimal (fun a ha ↦ by
      have ha0 := (mem_thetaRegion.mp (mem_diagSet.mp ha)) 0
      simp only [constVec_apply, y, ω, Matrix.cons_val_zero, coordInRegion_betaMinus] at ha0
      exact Set.mem_Iic.mpr (by linarith)) isClosed_Iic hx1
    have hge : 1 ≤ x := closure_minimal (fun b hb ↦ by
      have hb0 := (mem_thetaRegion.mp (mem_diagSet.mp hb)) 0
      simp only [constVec_apply, y, ω', Matrix.cons_val_zero, coordInRegion_betaPlus] at hb0
      exact Set.mem_Ici.mpr (by linarith)) isClosed_Ici hx2
    linarith
  refine ⟨⟨-2, h1⟩, ⟨2, h2⟩, hham, hord, hdisj, fun hff ↦ ?_⟩
  obtain ⟨x, hx⟩ := (isFutureFollower_iff.mp hff).2.2.2.2
  exact Set.notMem_empty x (hdisj ▸ hx)

/-- Section 5 erratum (`IDCAforARXIV.tex:903, 928`): for primitive `P₂`, admissible
`γ t = (t + 2)^(-1/2)`, `α = 1, β = 21/20, p = 1/3, y = 0`, at `t = 1` we have
`β^2 / α^2 < parallelStepCoeff P₂ γ 0 1 (21/20) δ 1`, refuting `c^{(t)} ≤ β^2 / α^2` for all
`t`. -/
theorem erratum_parallelStepCoeff_gt_sq_ratio :
    let γ : ℕ → ℝ := fun t ↦ ((t + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
    let δ := thresholdDelta 1 (21 / 20) (1 / 3)
    (21 / 20 : ℝ) ^ 2 / 1 ^ 2 < parallelStepCoeff lazyCompleteMatrix2 γ 0 1 (21 / 20) δ 1 := by
  intro γ δ
  have hδ : 0 < δ := thresholdDelta_pos (by norm_num) (by norm_num) (by norm_num)
  have hP := lazyCompleteMatrix2_props.1
  have hnu1 : nuSeq lazyCompleteMatrix2 γ 0 1 (21 / 20) δ 1 = fun _ ↦ γ 0 := by
    ext i; rw [nuSeq_succ]; simp [nuSeq_zero, omegaHatSeq_zero]
  have hmu1 : muSeq lazyCompleteMatrix2 γ 0 1 (21 / 20) δ 1 = 0 := by
    ext i; rw [muSeq_succ]; simp [muSeq_zero]
  have hth1 : thetaHatSeq lazyCompleteMatrix2 γ 0 1 (21 / 20) δ 1 = 0 := by
    ext i; simp [thetaHatSeq_def, hmu1]
  have hω1 : omegaHatSeq lazyCompleteMatrix2 γ 0 1 (21 / 20) δ 1 = fun _ ↦ 1 := by
    ext i; rw [omegaHatSeq_succ, hth1]; simp [hδ]
  have hPconst (c : ℝ) : lazyCompleteMatrix2 *ᵥ (fun _ : Fin 2 ↦ c) = fun _ ↦ c := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    have hrow := Matrix.sum_row_of_mem_rowStochastic hP i
    simp_rw [← Finset.sum_mul, hrow, one_mul]
  have hnu2 : nuSeq lazyCompleteMatrix2 γ 0 1 (21 / 20) δ 2 =
      fun _ ↦ (1 - γ 1) * γ 0 + γ 1 := by
    ext i
    rw [nuSeq_succ, hnu1, hω1, hPconst]
    simp
  have hnum : sampleMean (fun i : Fin 2 ↦ 1 / omegaHatSeq lazyCompleteMatrix2 γ 0 1 (21 / 20) δ 1 i
      ^ 2) = 1 := by
    simp [hω1]
  have hden : sampleMean (nuSeq lazyCompleteMatrix2 γ 0 1 (21 / 20) δ 2) =
      (1 - γ 1) * γ 0 + γ 1 := by
    rw [hnu2, sampleMean_const]
  have hγ0_lo : (0.707 : ℝ) < γ 0 := by
    dsimp [γ]; rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, ← one_div,
      lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hrt : Real.sqrt 2 < 1.4143 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    nlinarith
  have hγ0_hi : γ 0 < 0.708 := by
    dsimp [γ]; rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, ← one_div,
      div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hrt : (1.414 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    nlinarith
  have hγ1_hi : γ 1 < 0.578 := by
    dsimp [γ]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_eq_rpow, ← one_div,
      div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hrt : (1.732 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    nlinarith
  have hγ1_pos : 0 < γ 1 := by dsimp [γ]; positivity
  have hden_pos : 0 < (1 - γ 1) * γ 0 + γ 1 := by nlinarith
  have hden_lt : (1 - γ 1) * γ 0 + γ 1 < (20 / 21 : ℝ) ^ 2 := by nlinarith
  rw [parallelStepCoeff_def, hnum, hden, lt_div_iff₀ hden_pos]
  nlinarith

/-- Section 7 erratum (`IDCAforARXIV.tex:1421`): omitting `i ≠ j` in `\mathcal{B}_2` makes the
event coincide with `Set.univ` (probability `1`) for every `N ≥ 1`. -/
theorem erratum_badEvent2_without_ne_prob_one {N : ℕ} (hN : 1 ≤ N) (α β p θStar : ℝ) :
    {ω : ℕ → ℝ | ∃ i j : Fin N, |ω i.1 - ω j.1| ≤ (N : ℝ)⁻¹ ^ 4} = Set.univ ∧
    iidMixtureMeasure α β p θStar
      {ω : ℕ → ℝ | ∃ i j : Fin N, |ω i.1 - ω j.1| ≤ (N : ℝ)⁻¹ ^ 4} = 1 := by
  have := isProbabilityMeasure_iidMixtureMeasure α β p θStar
  have huniv : {ω : ℕ → ℝ | ∃ i j : Fin N, |ω i.1 - ω j.1| ≤ (N : ℝ)⁻¹ ^ 4} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨⟨0, hN⟩, ⟨0, hN⟩, ?_⟩
    rw [sub_self, abs_zero]
    positivity
  exact ⟨huniv, by rw [huniv, measure_univ]⟩

/-- Section 7 erratum (`IDCAforARXIV.tex:1472, 1477`): Proposition `concentration4` does not hold
at finite `N`. At `N = 1, α = 1, β = 2, p = 1/3, θ⋆ = 0`, the exact expected Hamming error is
`1 / 3`, strictly greater than `classificationErrorLimit (1 / 3) 1 2`. -/
theorem erratum_finite_concentration4_ne_limit :
    (1 : ℝ)⁻¹ * ∫ s, (_root_.hammingDist
      (mlOmegaN 1 1 2 (1 / 3) (fun i : Fin 1 ↦ obsAt s i.1))
      (fun i : Fin 1 ↦ trueScaleAt s i.1) : ℝ) ∂jointSensorProductMeasure 1 2 (1 / 3) 0 = 1 / 3 ∧
    classificationErrorLimit (1 / 3) 1 2 < 1 / 3 := by
  let Q := jointSensorProductMeasure 1 2 (1 / 3) 0
  let ν := jointSensorMeasure 1 2 (1 / 3) 0
  have := isProbabilityMeasure_jointSensorMeasure (α := 1) (β := 2) (p := 1 / 3) (θStar := 0)
    (by norm_num) (by norm_num)
  have hδ : 0 < thresholdDelta 1 2 (1 / 3) :=
    thresholdDelta_pos (by norm_num) (by norm_num) (by norm_num)
  have hθ_one (s : ℕ → ℝ × ℝ) : mlThetaN 1 1 2 (1 / 3) (fun i : Fin 1 ↦ obsAt s i.1) =
      (s 0).2 := by
    have hmem := mlLocalMaxSet_subset_stationaryThetaSet (α := 1) (β := 2) (p := 1 / 3)
      (fun i : Fin 1 ↦ obsAt s i.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (mlThetaN_mem_mlLocalMaxSet 1 (fun i : Fin 1 ↦ obsAt s i.1) (α := 1)
        (β := 2) (p := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
    rw [stationaryThetaSet_def] at hmem
    obtain ⟨ω, hω, hth, _⟩ := hmem
    have hω0 : ω 0 ≠ 0 := by rcases hω 0 with h | h <;> linarith
    rw [hth, thetaHat_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [obsAt_apply, Fin.val_zero]
    field_simp [hω0]
  have hham_eq (s : ℕ → ℝ × ℝ) :
      (_root_.hammingDist (mlOmegaN 1 1 2 (1 / 3) (fun i : Fin 1 ↦ obsAt s i.1))
        (fun i : Fin 1 ↦ trueScaleAt s i.1) : ℝ) =
      if (1 : ℝ) ≠ (s 0).1 then (1 : ℝ) else 0 := by
    unfold _root_.hammingDist
    rw [Finset.card_filter, Fin.sum_univ_one, mlOmegaN_apply, hθ_one s]
    simp only [obsAt_apply, trueScaleAt_apply, Fin.val_zero, sub_self, abs_zero, hδ, ↓reduceIte]
    split_ifs <;> norm_num
  have hint_fn : Integrable (fun z : ℝ × ℝ ↦ if (1 : ℝ) ≠ z.1 then (1 : ℝ) else 0)
      ((Measure.dirac 1).prod (gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2)))) :=
    (integrable_const (1 : ℝ)).mono' (Measurable.ite (measurableSet_eq_fun measurable_const
      measurable_fst).compl measurable_const measurable_const).aestronglyMeasurable
      (.of_forall fun _ ↦ by split_ifs <;> norm_num)
  have hint_fn2 : Integrable (fun z : ℝ × ℝ ↦ if (1 : ℝ) ≠ z.1 then (1 : ℝ) else 0)
      ((Measure.dirac 2).prod (gaussianReal 0 (Real.toNNReal ((2 : ℝ) ^ 2)))) :=
    (integrable_const (1 : ℝ)).mono' (Measurable.ite (measurableSet_eq_fun measurable_const
      measurable_fst).compl measurable_const measurable_const).aestronglyMeasurable
      (.of_forall fun _ ↦ by split_ifs <;> norm_num)
  have hint_exp : (1 : ℝ)⁻¹ * ∫ s, (_root_.hammingDist
      (mlOmegaN 1 1 2 (1 / 3) (fun i : Fin 1 ↦ obsAt s i.1))
      (fun i : Fin 1 ↦ trueScaleAt s i.1) : ℝ) ∂Q = 1 / 3 := by
    simp_rw [hham_eq]
    have hmap : Q.map (fun s : ℕ → ℝ × ℝ ↦ s 0) = ν := by
      dsimp [Q, ν]; rw [jointSensorProductMeasure_def]; exact Measure.infinitePi_map_eval _ 0
    have hm : Measurable (fun z : ℝ × ℝ ↦ if (1 : ℝ) ≠ z.1 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_eq_fun measurable_const measurable_fst).compl
        measurable_const measurable_const
    have hint_map : ∫ s : ℕ → ℝ × ℝ, (if (1 : ℝ) ≠ (s 0).1 then (1 : ℝ) else 0) ∂Q =
        ∫ z : ℝ × ℝ, (if (1 : ℝ) ≠ z.1 then (1 : ℝ) else 0) ∂(Q.map (fun s ↦ s 0)) :=
      (integral_map (μ := Q) (φ := fun s : ℕ → ℝ × ℝ ↦ s 0)
        (f := fun z : ℝ × ℝ ↦ if (1 : ℝ) ≠ z.1 then (1 : ℝ) else 0)
        (measurable_pi_apply 0).aemeasurable hm.aestronglyMeasurable).symm
    have hI1 : ∫ z : ℝ × ℝ, (if (1 : ℝ) ≠ z.1 then (1 : ℝ) else 0) ∂
        ((Measure.dirac 1).prod (gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2)))) = 0 := by
      rw [integral_prod _ hint_fn]; simp
    have hI2 : ∫ z : ℝ × ℝ, (if (1 : ℝ) ≠ z.1 then (1 : ℝ) else 0) ∂
        ((Measure.dirac 2).prod (gaussianReal 0 (Real.toNNReal ((2 : ℝ) ^ 2)))) = 1 := by
      rw [integral_prod _ hint_fn2]
      have hne : (1 : ℝ) ≠ 2 := by norm_num
      simp [hne]
    rw [inv_one, one_mul, hint_map, hmap, show ν = jointSensorMeasure 1 2 (1 / 3) 0 from rfl,
      jointSensorMeasure_def,
      integral_add_measure (hint_fn.smul_measure ENNReal.ofReal_ne_top)
        (hint_fn2.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul, hI1, hI2]
    norm_num
  refine ⟨hint_exp, ?_⟩
  set δ := thresholdDelta 1 2 (1 / 3)
  have hδ_sq : δ ^ 2 = (8 / 3 : ℝ) * Real.log 4 := by
    dsimp [δ]; rw [sq_thresholdDelta (by norm_num) (by norm_num) (by norm_num)]; norm_num; ring
  have hlog4 : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    (Real.exp_one_lt_d9.trans (by norm_num))
  have hδ_sq_gt : 8 / 3 < δ ^ 2 := by rw [hδ_sq]; linarith
  have hq_rew : classificationErrorLimit (1 / 3) 1 2 =
      1 / 3 + (2 / 3) * (2 * gaussianQ δ - gaussianQ (δ / 2)) := by
    have h1 : TauCeti.Real.erfc (δ / Real.sqrt 2) = 2 * gaussianQ δ := by
      rw [gaussianQ_eq_erfc_div_two]; ring
    have h2 : TauCeti.Real.erfc (δ / (2 * Real.sqrt 2)) = 2 * gaussianQ (δ / 2) := by
      rw [gaussianQ_eq_erfc_div_two, show (δ / 2) / Real.sqrt 2 = δ / (2 * Real.sqrt 2) by ring]
      ring
    rw [classificationErrorLimit_def]
    dsimp only [δ]
    rw [show thresholdDelta 1 2 (1 / 3) / (1 * Real.sqrt 2) =
        thresholdDelta 1 2 (1 / 3) / Real.sqrt 2 by ring, h1, h2]
    ring
  have hQ_ub : 2 * gaussianQ δ < 2 * gaussianPDFReal 0 1 δ / δ := by
    have hlt := mul_gaussianQ_lt_gaussianPDFReal δ
    rw [mul_comm] at hlt
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left ((lt_div_iff₀ hδ).mpr hlt) two_pos
  have hQ_lb : 2 * gaussianPDFReal 0 1 (δ / 2) / (Real.sqrt ((δ / 2) ^ 2 + 4) + δ / 2) <
      gaussianQ (δ / 2) :=
    two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (δ / 2)
  have hpdf_eq : gaussianPDFReal 0 1 δ = (1 / 4 : ℝ) * gaussianPDFReal 0 1 (δ / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp : Real.exp (-(δ ^ 2 / 2)) = (1 / 4 : ℝ) * Real.exp (-((δ / 2) ^ 2 / 2)) := by
      have h38 : -(δ ^ 2 / 2) = -(3 / 8 * δ ^ 2) + -((δ / 2) ^ 2 / 2) := by ring
      have hlog' : 3 / 8 * δ ^ 2 = Real.log 4 := by linarith
      rw [h38, Real.exp_add, hlog', Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [hexp]; ring
  have hden_pos : 0 < Real.sqrt ((δ / 2) ^ 2 + 4) + δ / 2 := by positivity
  have hden_lt : Real.sqrt ((δ / 2) ^ 2 + 4) + δ / 2 < 4 * δ := by
    have hsq : (δ / 2) ^ 2 + 4 < (7 / 2 * δ) ^ 2 := by nlinarith
    have hrt : Real.sqrt ((δ / 2) ^ 2 + 4) < 7 / 2 * δ :=
      Real.sqrt_lt' (by linarith) |>.mpr hsq
    linarith
  have hpdf_pos : 0 < gaussianPDFReal 0 1 (δ / 2) := gaussianPDFReal_pos 0 1 (δ / 2) one_ne_zero
  have hcmp : 2 * gaussianPDFReal 0 1 δ / δ <
      2 * gaussianPDFReal 0 1 (δ / 2) / (Real.sqrt ((δ / 2) ^ 2 + 4) + δ / 2) := by
    rw [hpdf_eq, show 2 * ((1 / 4 : ℝ) * gaussianPDFReal 0 1 (δ / 2)) / δ =
        2 * gaussianPDFReal 0 1 (δ / 2) / (4 * δ) by ring]
    exact div_lt_div_of_pos_left (by positivity) hden_pos hden_lt
  linarith

/-- Section 7 erratum (`IDCAforARXIV.tex:417`): for `0 < p ≤ 1/2`, as `β / α → 1⁺`,
`q(p, α, β) → p`, refuting the stated limit `1` (witnessed at `α = 1, p = 1/3`). -/
theorem erratum_classificationErrorLimit_ratio_one_ne_one :
    Tendsto (fun r ↦ classificationErrorLimit (1 / 3) 1 (r * 1)) (𝓝[>] 1) (𝓝 (1 / 3)) ∧
    ¬ Tendsto (fun r ↦ classificationErrorLimit (1 / 3) 1 (r * 1)) (𝓝[>] 1) (𝓝 1) := by
  have ht := tendsto_classificationErrorLimit_ratio_one (α := 1) (p := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨ht, fun h1 ↦ by have heq := tendsto_nhds_unique ht h1; norm_num at heq⟩

end Papers.arxiv_1206_3793
