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

public import Papers.arxiv_1201_1749.HomogeneousSemidirect

/-!
# Section 3 Representation and Presymbol Discrepancy Counterexamples

Explicit `L²(ℝ)` counterexamples documenting three sign/inversion discrepancies in Section 3
(`\label{sec:affine-group-local}`, lines 417, 426, and 520–522) of Vladimir V. Kisil,
*Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`):

1. Eq. `\label{eq:Gbar-represent}` (line 417) prints dilation exponent `+k/p` instead of `-k/p`;
   with `+k/p`, `rawPlusExpOp` doubles the `L²(ℝ)` norm of `unitIntervalFun` (`t = 2`, `k = 1`,
   `p = 2`).
2. Eq. `\label{eq:uir-double-op}` (line 426) writes `ρ_d(h₁; h₂) A = ρ(h₁⁻¹) A ρ(h₂)`, which
   sends `P_{[-1, 1]}` under `(h; h)` to `P_{h⁻¹ • [-1, 1]}` rather than `P_{h • [-1, 1]}`
   (`kisilRawDoubleOp_counterexample_proj`) and reverses composition order
   (`kisilRawDoubleOp_counterexample_mul_order`).
3. Lines 520–522 relate `Ŝ_A(h⁻¹, (h')⁻¹)` to `ρ_d(h; h') S̃_A(h; h')`, which fails for
   `A = P_{h • [-1, 1]}` at `h = (2, 10)` (`not_kisil_presymbol_alt_relation`).

## Main declarations

* `Papers.«arxiv-1201.1749».HomogeneousLocalization.rawPlusExpOp`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.unitIntervalFun`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.not_isometry_plus_exp_Gbar_rep`: norm-doubling
  refutation of the `+k/p` exponent in Eq. `\label{eq:Gbar-represent}`.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.kisilRawDoubleOp`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.kisilRawDoubleOp_counterexample_proj`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.kisilRawDoubleOp_counterexample_mul_order`:
  projection-shift and left-composition-order refutations of Eq. `\label{eq:uir-double-op}`.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.not_kisil_presymbol_alt_relation`: refutation
  of lines 520–522 connecting `Ŝ_A` and `S̃_A`.

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:affine-group-local}`):
  Eq. `\label{eq:Gbar-represent}` (line 417), Eq. `\label{eq:uir-double-op}` (line 426),
  Eq. `\label{eq:shift-dilat-proj}` (line 438), and presymbol relation (lines 520–522).

## Formalization notes

All declarations in this module witness the source discrepancies documented above; the repaired
operators are `semidirectLpRep`, `doubleOpRep`, and `simonenkoPresymbol_eq_doubleOpRep_alt`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

open CovariantTransform SimonenkoLocal

/-! ### Formalization note counterexamples on `L²(ℝ)` -/

section SourceErrata

local notation "R1" => Multiplicative (Fin 1 → ℝ)
local notation "μR1" => HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))

private theorem measurableSet_intervalSet (a b : ℝ) :
    MeasurableSet {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc a b} :=
  measurableSet_Icc.preimage (continuous_apply 0).measurable

private theorem haar_intervalSet (a b : ℝ) :
    μR1 {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc a b} = ENNReal.ofReal (b - a) := by
  rw [HomogeneousGroup.haarMeasure_def, Measure.map_apply
    (HomogeneousGroup.coords (G := R1)).symm.continuous.measurable (measurableSet_intervalSet a b)]
  have hpre : (HomogeneousGroup.coords (G := R1)).symm ⁻¹'
      {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc a b} =
      Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc a b) := by
    ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
  rw [hpre, MeasureTheory.volume_pi_pi (fun _ : Fin 1 ↦ Set.Icc a b), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_one, Real.volume_Icc]

private theorem smul_intervalSet (t : PosReal) (b₀ a b : ℝ) :
    (⟨t, Multiplicative.ofAdd (fun _ ↦ b₀)⟩ : HomogeneousSemidirect R1) •
      {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc a b} =
      {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc (b₀ + t.val * a) (b₀ + t.val * b)} := by
  ext x; simp only [Set.mem_smul_set_iff_inv_smul_mem, HomogeneousSemidirect.inv_smul_eq,
    Set.mem_ofPred_eq, Set.mem_Icc]
  have hd : Multiplicative.toAdd (HomogeneousGroup.dilation t.val⁻¹
      ((Multiplicative.ofAdd (fun _ : Fin 1 ↦ b₀))⁻¹ * x)) 0 =
      t.val⁻¹ * (Multiplicative.toAdd x 0 - b₀) := by
    have h1 := HomogeneousGroup.coords_dilation t.val⁻¹
      ((Multiplicative.ofAdd (fun _ : Fin 1 ↦ b₀))⁻¹ * x) 0
    change t.val⁻¹ ^ (1 : ℝ) * Multiplicative.toAdd
      ((Multiplicative.ofAdd (fun _ : Fin 1 ↦ b₀))⁻¹ * x) 0 = _ at h1
    rw [Real.rpow_one, toAdd_mul, toAdd_inv, toAdd_ofAdd, Pi.add_apply, Pi.neg_apply,
      add_comm, ← sub_eq_add_neg] at h1
    exact h1.symm ▸ rfl
  rw [hd]; have ht : 0 < t.val := t.pos; constructor <;> rintro ⟨hlo, hhi⟩
  · have h1 := mul_le_mul_of_nonneg_left hlo ht.le
    have h2 := mul_le_mul_of_nonneg_left hhi ht.le
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · have h1 := mul_le_mul_of_nonneg_left
      (show t.val * a ≤ Multiplicative.toAdd x 0 - b₀ by linarith) (inv_pos.mpr ht).le
    have h2 := mul_le_mul_of_nonneg_left
      (show Multiplicative.toAdd x 0 - b₀ ≤ t.val * b by linarith) (inv_pos.mpr ht).le
    rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at h1 h2
    exact ⟨h1, h2⟩

private theorem indicatorProjLp_interval_ne_zero {a b : ℝ} (hab : a < b) :
    indicatorProjLp (E := ℂ) μR1 2 ℂ
      {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc a b} (measurableSet_intervalSet a b) ≠ 0 := by
  have hlt : μR1 {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc a b} < ⊤ := by
    rw [haar_intervalSet a b]; exact ENNReal.ofReal_lt_top
  let f := indicatorConstLp 2 (measurableSet_intervalSet a b) hlt.ne (1 : ℂ)
  have hf_pos : 0 < ‖f‖ := by
    rw [show f = indicatorConstLp 2 (measurableSet_intervalSet a b) hlt.ne (1 : ℂ) from rfl,
      norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, Measure.real_def,
      haar_intervalSet a b, norm_one, one_mul, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
    exact Real.rpow_pos_of_pos (sub_pos.mpr hab) _
  have hPf : indicatorProjLp (E := ℂ) μR1 2 ℂ
      {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc a b} (measurableSet_intervalSet a b) f = f := by
    rw [indicatorProjLp_eq_iff]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_intervalSet a b)
      (hμs := hlt.ne) (c := (1 : ℂ))] with x hx
    rw [Set.indicator_apply]
    split_ifs with hxs <;> [exact rfl; rw [hx, Set.indicator_of_notMem hxs]]
  intro h0; have hf0 : f = 0 := by rw [← hPf, h0]; rfl
  rw [hf0, norm_zero] at hf_pos; exact lt_irrefl 0 hf_pos

/-- Raw operator with the `+k/p` exponent written in Eq. `\label{eq:Gbar-represent}` (line 417)
at `t = 2, g = 1` on `L²(ℝ)`. -/
noncomputable def rawPlusExpOp : Lp ℂ 2 μR1 →L[ℂ] Lp ℂ 2 μR1 :=
  let h₀ : HomogeneousSemidirect R1 := ⟨⟨2, by norm_num⟩, 1⟩
  ((h₀.fst.val ^ (HomogeneousGroup.homDim R1 / (2 : ℝ≥0∞).toReal) : ℝ) : ℂ) •
    Lp.compOfMapLeSmul ℂ
      (HomogeneousSemidirect.continuous_smul_right h₀⁻¹).measurable ENNReal.ofReal_ne_top
      (HomogeneousSemidirect.map_act_inv_haarMeasure h₀).le

/-- Indicator of `[0, 1]` in `Lp ℂ 2` on `Multiplicative (Fin 1 → ℝ)`. -/
noncomputable def unitIntervalFun : Lp ℂ 2 μR1 :=
  indicatorConstLp (E := ℂ) (p := 2)
    (measurableSet_Icc.preimage (continuous_apply 0).measurable :
      MeasurableSet {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc (0 : ℝ) 1})
    (by change μR1 {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc (0 : ℝ) 1} ≠ ⊤
        rw [haar_intervalSet (0 : ℝ) 1]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

private theorem norm_unitIntervalFun : ‖unitIntervalFun‖ = 1 := by
  rw [unitIntervalFun, norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top,
    norm_one, one_mul, Measure.real_def]
  have hμ : μR1 ((fun x : R1 ↦ Multiplicative.toAdd x 0) ⁻¹' Set.Icc (0 : ℝ) 1) = 1 := by
    change μR1 {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc 0 1} = 1
    rw [haar_intervalSet 0 1]; norm_num
  rw [hμ]; simp

private theorem proj_interval_unitFun :
    indicatorProjLp (E := ℂ) μR1 2 ℂ {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc 0 1}
      (measurableSet_intervalSet 0 1) unitIntervalFun = unitIntervalFun := by
  rw [unitIntervalFun, indicatorProjLp_eq_iff]
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_intervalSet 0 1)
    (hμs := (by rw [haar_intervalSet 0 1]; exact ENNReal.ofReal_ne_top)) (c := (1 : ℂ))] with x hx
  rw [Set.indicator_apply]
  split_ifs with hxs <;> [exact rfl; rw [hx, Set.indicator_of_notMem hxs]]

/-- **Erratum witness for Eq. `\label{eq:Gbar-represent}` (line 417)**: with the printed
`+k/p` exponent, `rawPlusExpOp` doubles the norm of `unitIntervalFun` and is not an isometry. -/
theorem not_isometry_plus_exp_Gbar_rep :
    ‖rawPlusExpOp unitIntervalFun‖ = 2 * ‖unitIntervalFun‖ ∧
      ‖rawPlusExpOp unitIntervalFun‖ ≠ ‖unitIntervalFun‖ := by
  let h₀ : HomogeneousSemidirect R1 := ⟨⟨2, by norm_num⟩, 1⟩
  have hQ : HomogeneousGroup.homDim R1 = 1 := by simp [HomogeneousGroup.homDim_multiplicative_pi 1]
  have hp2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hpre : ‖Lp.compOfMapLeSmul (E := ℂ) (p := 2) ℂ
      (HomogeneousSemidirect.continuous_smul_right h₀⁻¹).measurable ENNReal.ofReal_ne_top
      (HomogeneousSemidirect.map_act_inv_haarMeasure h₀).le unitIntervalFun‖ =
      (2 : ℝ) ^ ((1 : ℝ) / 2) * ‖unitIntervalFun‖ := by
    have h := norm_compEquiv_act (𝕜 := ℂ) (E := ℂ) (p := 2) h₀ unitIntervalFun
    rw [Lp.compEquivOfMapLeSmul_apply] at h; simpa [h₀, hQ, hp2] using h
  have hnorm_op : ‖rawPlusExpOp unitIntervalFun‖ = 2 * ‖unitIntervalFun‖ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (HomogeneousGroup.homDim R1 / (2 : ℝ≥0∞).toReal) :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [rawPlusExpOp, smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos, hpre]
    change (2 : ℝ) ^ (HomogeneousGroup.homDim R1 / (2 : ℝ≥0∞).toReal) *
      ((2 : ℝ) ^ ((1 : ℝ) / 2) * ‖unitIntervalFun‖) = 2 * ‖unitIntervalFun‖
    rw [hQ, hp2, ← mul_assoc, ← Real.rpow_add zero_lt_two]; norm_num
  refine ⟨hnorm_op, ?_⟩; rw [hnorm_op, norm_unitIntervalFun]; norm_num

/-- Kisil's raw double operator action from Eq. `\label{eq:uir-double-op}` (line 426):
`ρ_d(h₁; h₂) A = ρ(h₁⁻¹) ∘L A ∘L ρ(h₂)`. -/
noncomputable def kisilRawDoubleOp {G 𝕜 E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h₁ h₂ : HomogeneousSemidirect G)
    (A : Lp E p (HomogeneousGroup.haarMeasure G) →L[𝕜]
      Lp E p (HomogeneousGroup.haarMeasure G)) :
    Lp E p (HomogeneousGroup.haarMeasure G) →L[𝕜] Lp E p (HomogeneousGroup.haarMeasure G) :=
  (semidirectLpRep (𝕜 := 𝕜) h₁⁻¹).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp (semidirectLpRep (𝕜 := 𝕜) h₂).toContinuousLinearEquiv.toContinuousLinearMap)

theorem kisilRawDoubleOp_eq_doubleOpRep {G 𝕜 E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h₁ h₂ : HomogeneousSemidirect G)
    (A : Lp E p (HomogeneousGroup.haarMeasure G) →L[𝕜]
      Lp E p (HomogeneousGroup.haarMeasure G)) :
    kisilRawDoubleOp h₁ h₂ A = doubleOpRep h₁⁻¹ h₂⁻¹ A := by
  rw [kisilRawDoubleOp, doubleOpRep_def, inv_inv]

/-- **Erratum witness for Eqs. `\label{eq:uir-double-op}` and `\label{eq:shift-dilat-proj}`**:
`kisilRawDoubleOp h h` sends `P_{[-1, 1]}` to `P_{[-11/2, -9/2]}` rather than `P_{[8, 12]}`. -/
theorem kisilRawDoubleOp_counterexample_proj :
    let F_e : Set R1 := {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc (-1) 1}
    let hFe : MeasurableSet F_e := measurableSet_Icc.preimage (continuous_apply 0).measurable
    let h : HomogeneousSemidirect R1 := ⟨⟨2, by norm_num⟩, Multiplicative.ofAdd (fun _ ↦ 10)⟩
    kisilRawDoubleOp h h (indicatorProjLp (E := ℂ) _ 2 ℂ F_e hFe) ≠
      indicatorProjLp (E := ℂ) _ 2 ℂ (h • F_e)
        (HomogeneousSemidirect.measurableSet_smul_set h hFe) := by
  intro F_e hFe h heq
  rw [kisilRawDoubleOp_eq_doubleOpRep, doubleOpRep_diag_indicatorProjLp] at heq
  have h1 : h • F_e = {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc 8 12} :=
    (smul_intervalSet ⟨2, by norm_num⟩ 10 (-1) 1).trans (by norm_num)
  have hinv_eq : h⁻¹ = ⟨⟨(2⁻¹ : ℝ), by norm_num⟩, Multiplicative.ofAdd (fun _ ↦ -5)⟩ := by
    refine HomogeneousSemidirect.ext rfl ?_; apply Multiplicative.toAdd.injective; ext i
    rw [HomogeneousSemidirect.inv_snd]
    change HomogeneousGroup.coords
      (HomogeneousGroup.dilation (h.fst.val⁻¹) h.snd⁻¹) i = (-5 : ℝ)
    rw [HomogeneousGroup.coords_dilation]; change (2 : ℝ)⁻¹ ^ (1 : ℝ) * (-10 : ℝ) = (-5 : ℝ)
    norm_num
  have h2 : h⁻¹ • F_e = {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc (-11 / 2) (-9 / 2)} := by
    rw [hinv_eq]; exact (smul_intervalSet ⟨2⁻¹, by norm_num⟩ (-5) (-1) 1).trans (by norm_num)
  have hdisj : Disjoint (h⁻¹ • F_e) (h • F_e) := by
    rw [h1, h2, Set.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hx1 hx2; linarith
  have hself : indicatorProjLp (E := ℂ) μR1 2 ℂ (h⁻¹ • F_e)
      (HomogeneousSemidirect.measurableSet_smul_set h⁻¹ hFe) = 0 := by
    rw [← indicatorProjLp_comp_self (HomogeneousSemidirect.measurableSet_smul_set h⁻¹ hFe)]
    nth_rw 2 [heq]; exact indicatorProjLp_comp_of_disjoint hdisj _ _
  rw [indicatorProjLp_congr h2 _ (measurableSet_intervalSet (-11 / 2) (-9 / 2))] at hself
  exact indicatorProjLp_interval_ne_zero (by norm_num : (-11 / 2 : ℝ) < -9 / 2) hself

/-- **Erratum witness for Eq. `\label{eq:uir-double-op}` (line 426)**:
`kisilRawDoubleOp` reverses the multiplication order of the first component. -/
theorem kisilRawDoubleOp_counterexample_mul_order :
    let h₁ : HomogeneousSemidirect R1 := ⟨⟨2, by norm_num⟩, 1⟩
    let h₂ : HomogeneousSemidirect R1 := ⟨1, Multiplicative.ofAdd (fun _ ↦ 4)⟩
    kisilRawDoubleOp h₁ 1 (kisilRawDoubleOp h₂ 1 (1 : Lp ℂ 2 μR1 →L[ℂ] Lp ℂ 2 μR1)) ≠
      kisilRawDoubleOp (h₁ * h₂) 1 1 := by
  intro h₁ h₂ heq
  let s : Set R1 := {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc (-2) (-3 / 2)}
  let hs := measurableSet_intervalSet (-2) (-3 / 2)
  let P := indicatorProjLp (E := ℂ) μR1 2 ℂ s hs
  have h12 : (h₁ * h₂) = ⟨⟨2, by norm_num⟩, Multiplicative.ofAdd (fun _ ↦ 8)⟩ := by
    refine HomogeneousSemidirect.ext (PosReal.ext (by simp [h₁, h₂])) ?_
    apply Multiplicative.toAdd.injective; ext i
    simp only [h₁, h₂, HomogeneousSemidirect.mul_snd, toAdd_mul, toAdd_one, Pi.add_apply,
      Pi.zero_apply, zero_add]
    change HomogeneousGroup.coords (HomogeneousGroup.dilation (2 : ℝ)
      (Multiplicative.ofAdd (fun _ ↦ 4) : R1)) i = 8
    rw [HomogeneousGroup.coords_dilation]; change (2 : ℝ) ^ (1 : ℝ) * 4 = 8; norm_num
  have h21 : (h₂ * h₁) = ⟨⟨2, by norm_num⟩, Multiplicative.ofAdd (fun _ ↦ 4)⟩ :=
    HomogeneousSemidirect.ext (PosReal.ext (by simp [h₁, h₂])) (by simp [h₁, h₂])
  have hs1 : (h₂ * h₁) • s = {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc 0 1} := by
    rw [h21]; exact (smul_intervalSet ⟨2, by norm_num⟩ 4 (-2) (-3 / 2)).trans (by norm_num)
  have hlhs_u : kisilRawDoubleOp h₁ 1 (kisilRawDoubleOp h₂ 1 (1 : Lp ℂ 2 μR1 →L[ℂ] Lp ℂ 2 μR1))
      unitIntervalFun = semidirectLpRep (𝕜 := ℂ) (h₂ * h₁)⁻¹ unitIntervalFun := by
    simp only [kisilRawDoubleOp, ContinuousLinearMap.comp_apply, one_apply_eq_self,
      LinearIsometryEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
    change semidirectLpRep (𝕜 := ℂ) h₁⁻¹ (semidirectLpRep (𝕜 := ℂ) h₂⁻¹
      (semidirectLpRep (𝕜 := ℂ) (1 : HomogeneousSemidirect _)
        (semidirectLpRep (𝕜 := ℂ) (1 : HomogeneousSemidirect _) unitIntervalFun))) =
      semidirectLpRep (𝕜 := ℂ) (h₂ * h₁)⁻¹ unitIntervalFun
    rw [semidirectLpRep_one]; simp only [LinearIsometryEquiv.coe_refl, id_eq,
      ← semidirectLpRep_mul_apply, mul_inv_rev]
  have hrhs_u :
      kisilRawDoubleOp (h₁ * h₂) 1 (1 : Lp ℂ 2 μR1 →L[ℂ] Lp ℂ 2 μR1) unitIntervalFun =
        semidirectLpRep (𝕜 := ℂ) (h₁ * h₂)⁻¹ unitIntervalFun := by simp [kisilRawDoubleOp]
  have hleft : P (semidirectLpRep (𝕜 := ℂ) (h₂ * h₁)⁻¹ unitIntervalFun) =
      semidirectLpRep (𝕜 := ℂ) (h₂ * h₁)⁻¹ unitIntervalFun := by
    have hcomm := congrArg (fun T ↦ T unitIntervalFun)
      (indicatorProjLp_comp_semidirectLpRep (𝕜 := ℂ) (E := ℂ) (p := 2) (h₂ * h₁)⁻¹ hs)
    simp only [ContinuousLinearMap.comp_apply, inv_inv] at hcomm
    rw [indicatorProjLp_congr hs1 _ (measurableSet_intervalSet 0 1), proj_interval_unitFun] at hcomm
    exact hcomm
  have hs2 : (h₁ * h₂)⁻¹ • {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc 0 1} =
      {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc (-4) (-7 / 2)} := by
    have heq' : (h₁ * h₂) • {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc (-4) (-7 / 2)} =
        {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc 0 1} := by
      rw [h12]; exact (smul_intervalSet ⟨2, by norm_num⟩ 8 (-4) (-7 / 2)).trans (by norm_num)
    rw [← heq', inv_smul_smul]
  have hright : P (semidirectLpRep (𝕜 := ℂ) (h₁ * h₂)⁻¹ unitIntervalFun) = 0 := by
    have hdisj : Disjoint s {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc (-4) (-7 / 2)} := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      simp only [s, Set.mem_ofPred_eq, Set.mem_Icc] at hx1 hx2; linarith
    have hcomm2 := congrArg (fun T ↦ T unitIntervalFun)
      (semidirectLpRep_comp_indicatorProjLp (𝕜 := ℂ) (E := ℂ) (p := 2) (h₁ * h₂)⁻¹
        (measurableSet_intervalSet 0 1))
    dsimp only [ContinuousLinearMap.comp_apply] at hcomm2; rw [proj_interval_unitFun] at hcomm2
    change P ((semidirectLpRep (𝕜 := ℂ) (h₁ * h₂)⁻¹).toContinuousLinearEquiv
      |>.toContinuousLinearMap unitIntervalFun) = 0
    rw [hcomm2]; change (P.comp (indicatorProjLp (E := ℂ) μR1 2 ℂ _ _)) _ = 0
    rw [indicatorProjLp_congr hs2 _ (measurableSet_intervalSet (-4) (-7 / 2)),
      indicatorProjLp_comp_of_disjoint hdisj]; rfl
  have heval := congrArg (fun T : Lp ℂ 2 μR1 →L[ℂ] Lp ℂ 2 μR1 ↦ P (T unitIntervalFun)) heq
  rw [hlhs_u, hrhs_u, hleft, hright] at heval
  have hnorm1 : ‖semidirectLpRep (𝕜 := ℂ) (h₂ * h₁)⁻¹ unitIntervalFun‖ = 1 := by
    rw [norm_semidirectLpRep, norm_unitIntervalFun]
  rw [heval, norm_zero] at hnorm1; exact zero_ne_one hnorm1

/-- **Erratum witness for lines 520–522**: `Ŝ_A(h⁻¹, h⁻¹) ≠ kisilRawDoubleOp h h (S̃_A(h, h))`
for the local-type projection `A = P_{h • F_e}` on `L²(ℝ)` with `F_e = [-1, 1]`, `h = (2, 10)`. -/
theorem not_kisil_presymbol_alt_relation :
    let F_e : Set R1 := {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc (-1) 1}
    let hFe : MeasurableSet F_e := measurableSet_Icc.preimage (continuous_apply 0).measurable
    let h : HomogeneousSemidirect R1 := ⟨⟨2, by norm_num⟩, Multiplicative.ofAdd (fun _ ↦ 10)⟩
    let A : Lp ℂ 2 μR1 →L[ℂ] Lp ℂ 2 μR1 :=
      indicatorProjLp _ 2 ℂ (h • F_e) (HomogeneousSemidirect.measurableSet_smul_set h hFe)
    IsLocalType A ∧ simonenkoPresymbol F_e hFe A h⁻¹ h⁻¹ ≠
      kisilRawDoubleOp h h (altSimonenkoPresymbol F_e hFe A h h) := by
  intro F_e hFe h A; refine ⟨isLocalType_indicatorProjLp _ _, fun heq ↦ ?_⟩
  have halt : altSimonenkoPresymbol F_e hFe A h h = A := by
    rw [altSimonenkoPresymbol_def]; change A.comp (A.comp A) = A
    rw [indicatorProjLp_comp_self, indicatorProjLp_comp_self]
  have hrhs : kisilRawDoubleOp h h (altSimonenkoPresymbol F_e hFe A h h) =
      indicatorProjLp _ 2 ℂ F_e hFe := by
    rw [halt, kisilRawDoubleOp_eq_doubleOpRep, doubleOpRep_diag_indicatorProjLp,
      indicatorProjLp_congr (inv_smul_smul h F_e)]
  have h1 : h • F_e = {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc 8 12} :=
    (smul_intervalSet ⟨2, by norm_num⟩ 10 (-1) 1).trans (by norm_num)
  have h2 : h • (h • F_e) = {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc 26 34} := by
    rw [h1]; exact (smul_intervalSet ⟨2, by norm_num⟩ 10 8 12).trans (by norm_num)
  have hdisj : Disjoint F_e (h • (h • F_e)) := by
    rw [h2, Set.disjoint_left]; intro x hx1 hx2
    simp only [F_e, Set.mem_ofPred_eq, Set.mem_Icc] at hx1 hx2; linarith
  have hlhs : simonenkoPresymbol F_e hFe A h⁻¹ h⁻¹ = 0 := by
    rw [simonenkoPresymbol_def, inv_inv, doubleOpRep_diag_indicatorProjLp h (h • F_e) _,
      ← ContinuousLinearMap.comp_assoc, indicatorProjLp_comp_of_disjoint hdisj,
      ContinuousLinearMap.zero_comp]
  rw [hlhs, hrhs] at heq
  exact indicatorProjLp_interval_ne_zero (by norm_num : (-1 : ℝ) < 1) heq.symm

end SourceErrata

end Papers.arxiv_1201_1749.HomogeneousLocalization
