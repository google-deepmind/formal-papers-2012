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

public import Papers.arxiv_1201_1749.SymbolLocalization

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 3 Presymbol, Symbol-Uniqueness, and Covering-Center Counterexamples

Explicit `L²(ℝ)` and `ℝ²` counterexamples documenting the two remaining discrepancies in Section 3
(`\label{sec:affine-group-local}`, lines 534–621) of Vladimir V. Kisil, *Operator Covariant
Transform and Local Principle* (`arXiv:1201.1749v1`):

1. **Compact remainder in Proposition `\label{eq:decompos-less}` and its corollaries** (lines
   534–547, 609–621): `rankOneSeparatedOp`, a nonzero rank-one compact operator supported between
   `[-6, -5]` and `[5, 6]` on `L²(ℝ)`, satisfies `S_A(t, g) = 0` for all `0 < t ≤ 1` and `g ∈ ℝ`
   while `Ŝ_A((10, 0), (10, 0)) ≠ 0`, refuting literal equality in lines 541, 609–615, and
   616–621 (`not_presymbol_exact_sum_of_symbol`, `not_presymbol_determined_by_symbol`,
   `not_eq_of_forall_simonenkoSymbol_eq`).
2. **Covering center membership `h_k ∈ F_{(t₁, g₁)} ∪ F_{(t₂, g₂)}`** (lines 543–544, 585–586):
   on `ℝ²` with `F_e = euclidClosedUnitBall 2` (`r = 2`), two intersecting half-radius disks
   centered inside `F_{h₁} ∪ F_{h₂}` have no unit disk covering their union with center in
   `F_{h₁} ∪ F_{h₂}` (`euclidTwoBalls_coveringCenter_not_mem`).

## Main declarations

* `Papers.«arxiv-1201.1749».HomogeneousLocalization.rankOneSeparatedOp`,
  `not_presymbol_exact_sum_of_symbol`, `not_presymbol_determined_by_symbol`,
  `not_eq_of_forall_simonenkoSymbol_eq`: rank-one `L²(ℝ)` counterexamples.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.r2Vec`,
  `euclidTwoBalls_coveringCenter_not_mem`: planar `2`-ball covering-center counterexample.

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:affine-group-local}`):
  lines 534–588 (Proposition `\label{eq:decompos-less}`), lines 609–615, and lines 616–621
  (`\label{co:hardy-behaviour}`).

## Formalization notes

All counterexamples in this module witness why `SymbolLocalization.lean` states lines 534–621
modulo compact operators (via `CalkinAlgebra`) and drops the `h_k ∈ F_{(t₁, g₁)} ∪ F_{(t₂, g₂)}`
membership restriction.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

open CovariantTransform SimonenkoLocal

/-! ### Formalization note counterexamples (lines 534–621) -/

section SourceErrata

section RankOneCounterexample

local notation "R1" => Multiplicative (Fin 1 → ℝ)
local notation "μR1" => HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))

/-- Closed interval `{x ∈ ℝ | x 0 ∈ [a, b]}` inside `Multiplicative (Fin 1 → ℝ)`. -/
def iSet (a b : ℝ) : Set R1 := {x : R1 | Multiplicative.toAdd x 0 ∈ Set.Icc a b}

/-- Measurability of `iSet a b`. -/
theorem measurableSet_iSet (a b : ℝ) : MeasurableSet (iSet a b) :=
  measurableSet_Icc.preimage (continuous_apply 0).measurable

private theorem haar_iSet (a b : ℝ) : μR1 (iSet a b) = ENNReal.ofReal (b - a) := by
  rw [HomogeneousGroup.haarMeasure_def, Measure.map_apply
    (HomogeneousGroup.coords (G := R1)).symm.continuous.measurable (measurableSet_iSet a b)]
  have hpre : (HomogeneousGroup.coords (G := R1)).symm ⁻¹' iSet a b =
      Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc a b) := by
    ext u; simp only [iSet, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
  rw [hpre, MeasureTheory.volume_pi_pi (fun _ : Fin 1 ↦ Set.Icc a b), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_one, Real.volume_Icc]

private theorem smul_iSet (t : PosReal) (b₀ a b : ℝ) :
    (⟨t, Multiplicative.ofAdd (fun _ : Fin 1 ↦ b₀)⟩ : HomogeneousSemidirect R1) • iSet a b =
      iSet (b₀ + t.val * a) (b₀ + t.val * b) := by
  ext x; simp only [iSet, Set.mem_smul_set_iff_inv_smul_mem, HomogeneousSemidirect.inv_smul_eq,
    Set.mem_ofPred_eq, Set.mem_Icc]
  have hd : Multiplicative.toAdd (HomogeneousGroup.dilation t.val⁻¹
      ((Multiplicative.ofAdd (fun _ : Fin 1 ↦ b₀))⁻¹ * x)) 0 =
      t.val⁻¹ * (Multiplicative.toAdd x 0 - b₀) := by
    have h1 := HomogeneousGroup.coords_dilation t.val⁻¹
      ((Multiplicative.ofAdd (fun _ : Fin 1 ↦ b₀))⁻¹ * x) 0
    change t.val⁻¹ ^ (1 : ℝ) * Multiplicative.toAdd
      ((Multiplicative.ofAdd (fun _ : Fin 1 ↦ b₀))⁻¹ * x) 0 = _ at h1
    rw [Real.rpow_one, toAdd_mul, toAdd_inv, toAdd_ofAdd, Pi.add_apply, Pi.neg_apply,
      add_comm, ← sub_eq_add_neg] at h1; exact h1.symm ▸ rfl
  rw [hd]; have ht : 0 < t.val := t.pos; constructor <;> rintro ⟨hlo, hhi⟩
  · have h1 := mul_le_mul_of_nonneg_left hlo ht.le
    have h2 := mul_le_mul_of_nonneg_left hhi ht.le
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h1 h2; exact ⟨by linarith, by linarith⟩
  · have h1 := mul_le_mul_of_nonneg_left
      (show t.val * a ≤ Multiplicative.toAdd x 0 - b₀ by linarith) (inv_pos.mpr ht).le
    have h2 := mul_le_mul_of_nonneg_left
      (show Multiplicative.toAdd x 0 - b₀ ≤ t.val * b by linarith) (inv_pos.mpr ht).le
    rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at h1 h2; exact ⟨h1, h2⟩

/-- Characteristic function of `iSet a b` viewed as an element of `L²(ℝ)`. -/
noncomputable def iChar (a b : ℝ) : Lp ℂ 2 μR1 :=
  indicatorConstLp 2 (measurableSet_iSet a b)
    (by rw [haar_iSet a b]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

private theorem norm_iChar {a b : ℝ} (hab : a ≤ b) :
    ‖iChar a b‖ = (b - a) ^ ((1 : ℝ) / 2) := by
  rw [iChar, norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, norm_one, one_mul,
    Measure.real_def, haar_iSet a b, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofNat]

private theorem proj_iChar (a b : ℝ) :
    indicatorProjLp (E := ℂ) μR1 2 ℂ (iSet a b) (measurableSet_iSet a b) (iChar a b) =
      iChar a b := by
  classical
  rw [iChar, indicatorProjLp_eq_iff]
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_iSet a b)
    (hμs := (by rw [haar_iSet a b]; exact ENNReal.ofReal_ne_top)) (c := (1 : ℂ))] with x hx
  rw [Set.indicator_apply]
  split_ifs with hxs <;> [exact rfl; rw [hx, Set.indicator_of_notMem hxs]]

private theorem proj_iChar_of_subset {a b c d : ℝ} (hac : c ≤ a) (hbd : b ≤ d) :
    indicatorProjLp (E := ℂ) μR1 2 ℂ (iSet c d) (measurableSet_iSet c d) (iChar a b) =
      iChar a b := by
  have hsub : iSet a b ⊆ iSet c d := fun x hx ↦ ⟨hac.trans hx.1, hx.2.trans hbd⟩
  rw [← proj_iChar a b, ← ContinuousLinearMap.comp_apply,
    indicatorProjLp_comp_of_subset_right hsub (measurableSet_iSet a b) (measurableSet_iSet c d)]

private theorem proj_iChar_of_disjoint {a b : ℝ} {S : Set R1} (hSm : MeasurableSet S)
    (hdisj : Disjoint S (iSet a b)) :
    indicatorProjLp (E := ℂ) μR1 2 ℂ S hSm (iChar a b) = 0 := by
  rw [← proj_iChar a b, ← ContinuousLinearMap.comp_apply,
    indicatorProjLp_comp_of_disjoint hdisj hSm (measurableSet_iSet a b), zero_apply]

/-- Rank-one compact operator `f ↦ ⟪iChar (-6) (-5), f⟫ · iChar 5 6` on `L²(ℝ)`, used as a
nonzero local-type counterexample whose Simonenko symbols vanish on all scales `0 < t ≤ 1`. -/
noncomputable def rankOneSeparatedOp : Lp ℂ 2 μR1 →L[ℂ] Lp ℂ 2 μR1 :=
  ContinuousLinearMap.smulRight (innerSL ℂ (iChar (-6) (-5))) (iChar 5 6)

private theorem rankOneSeparatedOp_apply (f : Lp ℂ 2 μR1) :
    rankOneSeparatedOp f = (inner ℂ (iChar (-6) (-5)) f) • iChar 5 6 := by
  simp [rankOneSeparatedOp]

/-- `rankOneSeparatedOp` has finite rank (rank `1`), hence is a compact operator and therefore
of local type. -/
theorem isCompactOperator_rankOneSeparatedOp :
    IsCompactOperator (rankOneSeparatedOp : Lp ℂ 2 μR1 →L[ℂ] Lp ℂ 2 μR1) := by
  have hdom : IsCompactOperator
      ((innerSL (𝕜 := ℂ) (iChar (-6) (-5)) : Lp ℂ 2 μR1 →L[ℂ] ℂ) :
        Lp ℂ 2 μR1 → ℂ) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  exact hdom.continuous_comp ((continuous_id : Continuous fun c : ℂ ↦ c).smul continuous_const)

/-- `rankOneSeparatedOp` is nonzero (`rankOneSeparatedOp (iChar (-6) (-5)) = iChar 5 6 ≠ 0`). -/
theorem rankOneSeparatedOp_ne_zero : rankOneSeparatedOp ≠ 0 := by
  intro h0
  have heval := congrArg (fun T : Lp ℂ 2 μR1 →L[ℂ] Lp ℂ 2 μR1 ↦ T (iChar (-6) (-5))) h0
  rw [zero_apply, rankOneSeparatedOp_apply] at heval
  have hinner : inner ℂ (iChar (-6) (-5)) (iChar (-6) (-5)) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, norm_iChar (by norm_num)]
    norm_num
  rw [hinner, one_smul] at heval
  have hnorm : ‖iChar 5 6‖ = 1 := by rw [norm_iChar (by norm_num)]; norm_num
  rw [heval, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- On `L²(ℝ)` with `F_e = [-1, 1]`, for every `0 < t ≤ 1` and `g : ℝ`,
`simonenkoSymbol F_e hFe rankOneSeparatedOp ⟨t, g⟩ = 0`, because no interval of length `2 * t ≤ 2`
can meet both `[-6, -5]` and `[5, 6]`. -/
theorem simonenkoSymbol_rankOneSeparatedOp_eq_zero (t : PosReal) (ht : t.val ≤ 1) (g : R1) :
    simonenkoSymbol (iSet (-1) 1) (measurableSet_iSet (-1) 1) rankOneSeparatedOp ⟨t, g⟩ = 0 := by
  let h : HomogeneousSemidirect R1 := ⟨t, g⟩
  let S : Set R1 := h • iSet (-1) 1
  have hS_meas : MeasurableSet S := HomogeneousSemidirect.measurableSet_smul_set h
    (measurableSet_iSet (-1) 1)
  have hS_eq : S = iSet (Multiplicative.toAdd g 0 - t.val) (Multiplicative.toAdd g 0 + t.val) := by
    have hg : g = Multiplicative.ofAdd (fun _ : Fin 1 ↦ Multiplicative.toAdd g 0) := by
      apply Multiplicative.toAdd.injective; ext i; fin_cases i; rfl
    change (⟨t, g⟩ : HomogeneousSemidirect R1) • iSet (-1) 1 = _
    rw [hg, smul_iSet t (Multiplicative.toAdd g 0) (-1) 1]
    simp only [toAdd_ofAdd]; congr 1 <;> ring
  have halt : altSimonenkoPresymbol (iSet (-1) 1) (measurableSet_iSet (-1) 1)
      rankOneSeparatedOp h h = 0 := by
    rw [altSimonenkoPresymbol_def]
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, zero_apply, rankOneSeparatedOp_apply]
    change indicatorProjLp (E := ℂ) μR1 2 ℂ S hS_meas
      ((inner ℂ (iChar (-6) (-5)) (indicatorProjLp (E := ℂ) μR1 2 ℂ S hS_meas f)) • iChar 5 6) = 0
    rw [map_smul]
    by_cases hneg : Disjoint S (iSet (-6) (-5))
    · have hinner0 : inner ℂ (iChar (-6) (-5))
          (indicatorProjLp (E := ℂ) μR1 2 ℂ S hS_meas f) = 0 := by
        have hdisj_f : ∀ g₁ g₂ : Lp ℂ 2 μR1,
            (∀ᵐ x ∂μR1, g₁ x = 0 ∨ g₂ x = 0) → inner ℂ g₁ g₂ = 0 := fun g₁ g₂ h0 ↦ by
          rw [L2.inner_def]
          refine integral_eq_zero_of_ae (h0.mono fun x hx ↦ ?_)
          rcases hx with h1 | h2
          · simp [RCLike.inner_apply, h1]
          · simp [RCLike.inner_apply, h2]
        refine hdisj_f _ _ ?_
        filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ) (measurableSet_iSet (-6) (-5))
            (iChar (-6) (-5)),
          coeFn_indicatorProjLp (𝕜 := ℂ) hS_meas f] with x hx1 hx2
        by_cases hxS : x ∈ S
        · left
          have hx_not : x ∉ iSet (-6) (-5) := Set.disjoint_left.mp hneg hxS
          rw [← proj_iChar (-6) (-5), hx1, Set.indicator_of_notMem hx_not]
        · right; rw [hx2, Set.indicator_of_notMem hxS]
      rw [hinner0, zero_smul]
    · have hpos : Disjoint S (iSet 5 6) := by
        rw [Set.not_disjoint_iff] at hneg
        obtain ⟨x, hxS, hx1⟩ := hneg
        rw [hS_eq] at hxS ⊢
        rw [Set.disjoint_left]
        intro y hyS hy2
        simp only [iSet, Set.mem_ofPred_eq, Set.mem_Icc] at hxS hx1 hyS hy2
        linarith
      rw [proj_iChar_of_disjoint hS_meas hpos, smul_zero]
  rw [simonenkoSymbol_eq_doubleOpRep_alt, halt]
  ext1 f; simp [doubleOpRep_apply]

/-- **Erratum witness for Proposition `\label{eq:decompos-less}` (lines 534–547)**:
With `F_e = [-1, 1]` on `L²(ℝ)`, `h₁ = h₂ = (10, 0)`, and `t' = 1`, `simonenkoSymbol` vanishes
at all `(1, g)` for `rankOneSeparatedOp`, whereas
`simonenkoPresymbol F_e hFe rankOneSeparatedOp h₁ h₂ ≠ 0`, refuting any exact finite linear
combination `Ŝ_A(h₁, h₂) = ∑_k B_k S_A(t', c_k) C_k` without compact remainder. -/
theorem not_presymbol_exact_sum_of_symbol :
    ∃ (h₁ h₂ : HomogeneousSemidirect R1) (t' : PosReal)
      (A : Lp ℂ 2 μR1 →L[ℂ] Lp ℂ 2 μR1),
      t'.val < min h₁.fst.val h₂.fst.val ∧
      IsLocalType A ∧
      (∀ g : R1, simonenkoSymbol (iSet (-1) 1) (measurableSet_iSet (-1) 1) A ⟨t', g⟩ = 0) ∧
      simonenkoPresymbol (iSet (-1) 1) (measurableSet_iSet (-1) 1) A h₁ h₂ ≠ 0 := by
  let h₀ : HomogeneousSemidirect R1 := ⟨⟨10, by norm_num⟩, 1⟩
  refine ⟨h₀, h₀, ⟨1, one_pos⟩, rankOneSeparatedOp, by norm_num [h₀],
    isLocalType_of_isCompactOperator isCompactOperator_rankOneSeparatedOp,
    fun g ↦ simonenkoSymbol_rankOneSeparatedOp_eq_zero ⟨1, one_pos⟩ le_rfl g, ?_⟩
  have hS_eq : h₀ • iSet (-1) 1 = iSet (-10) 10 := by
    have h1 : (1 : R1) = Multiplicative.ofAdd (fun _ : Fin 1 ↦ (0 : ℝ)) := rfl
    change (⟨⟨10, by norm_num⟩, 1⟩ : HomogeneousSemidirect R1) • iSet (-1) 1 = _
    rw [h1, smul_iSet ⟨10, by norm_num⟩ 0 (-1) 1]
    norm_num
  have halt : altSimonenkoPresymbol (iSet (-1) 1) (measurableSet_iSet (-1) 1)
      rankOneSeparatedOp h₀ h₀ = rankOneSeparatedOp := by
    rw [altSimonenkoPresymbol_def]
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, rankOneSeparatedOp_apply]
    have h65 : iSet (-6) (-5) ⊆ h₀ • iSet (-1) 1 := by
      rw [hS_eq]; intro x hx; simp only [iSet, Set.mem_ofPred_eq, Set.mem_Icc] at hx ⊢
      exact ⟨by linarith, by linarith⟩
    have hadj : inner ℂ (iChar (-6) (-5))
        (indicatorProjLp (E := ℂ) μR1 2 ℂ (h₀ • iSet (-1) 1)
          (HomogeneousSemidirect.measurableSet_smul_set h₀ (measurableSet_iSet (-1) 1)) f) =
        inner ℂ (iChar (-6) (-5)) f := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ)
          (HomogeneousSemidirect.measurableSet_smul_set h₀ (measurableSet_iSet (-1) 1)) f,
        indicatorConstLp_coeFn (p := 2) (hs := measurableSet_iSet (-6) (-5))
          (hμs := (by rw [haar_iSet (-6) (-5)]; exact ENNReal.ofReal_ne_top)) (c := (1 : ℂ))]
        with x hPf hc
      simp only [RCLike.inner_apply]
      have h1 : (iChar (-6) (-5)) x = (iSet (-6) (-5)).indicator (fun _ ↦ (1 : ℂ)) x := hc
      by_cases hx : x ∈ iSet (-6) (-5)
      · rw [hPf, Set.indicator_of_mem (h65 hx)]
      · rw [h1, Set.indicator_of_notMem hx, map_zero, mul_zero, mul_zero]
    rw [hadj, map_smul]
    congr 1
    rw [indicatorProjLp_congr hS_eq _ (measurableSet_iSet (-10) 10)]
    exact proj_iChar_of_subset (by norm_num) (by norm_num)
  intro hzero
  have halt0 : altSimonenkoPresymbol (iSet (-1) 1) (measurableSet_iSet (-1) 1)
      rankOneSeparatedOp h₀ h₀ = 0 := by
    rw [altSimonenkoPresymbol_eq_doubleOpRep, hzero]
    ext1 f; simp [doubleOpRep_apply]
  rw [halt] at halt0
  exact rankOneSeparatedOp_ne_zero halt0

/-- **Erratum witness for presymbol determination (lines 609–615)**:
The exact presymbol `Ŝ_A(h₁, h₂)` is not determined by the fixed-scale symbols `S_A(t', g)`:
`A = rankOneSeparatedOp` and `B = 0` have identical `S_*(1, g)` for all `g : ℝ`, yet different
`Ŝ_*((10, 0), (10, 0))`. -/
theorem not_presymbol_determined_by_symbol :
    ∃ (h₁ h₂ : HomogeneousSemidirect R1) (t' : PosReal)
      (A B : Lp ℂ 2 μR1 →L[ℂ] Lp ℂ 2 μR1),
      t'.val ≤ min h₁.fst.val h₂.fst.val ∧
      IsLocalType A ∧ IsLocalType B ∧
      (∀ g : R1, simonenkoSymbol (iSet (-1) 1) (measurableSet_iSet (-1) 1) A ⟨t', g⟩ =
        simonenkoSymbol (iSet (-1) 1) (measurableSet_iSet (-1) 1) B ⟨t', g⟩) ∧
      simonenkoPresymbol (iSet (-1) 1) (measurableSet_iSet (-1) 1) A h₁ h₂ ≠
        simonenkoPresymbol (iSet (-1) 1) (measurableSet_iSet (-1) 1) B h₁ h₂ := by
  obtain ⟨h₁, h₂, t', A, ht, hA, hsym, _⟩ := not_presymbol_exact_sum_of_symbol
  refine ⟨h₁, h₂, t', A, 0, ht.le, hA, isLocalType_zero, fun g ↦ ?_, ?_⟩
  · rw [hsym g, simonenkoSymbol_zero]
  · rwa [simonenkoPresymbol_zero]

/-- **Erratum witness for Corollary `\label{co:hardy-behaviour}` (lines 616–621)**:
Equal Simonenko symbols `S_A(t, g) = S_B(t, g)` for arbitrarily small `t > 0` and all `g` do not
imply `A = B`, only that `A - B` is compact and locally zero everywhere: `A = rankOneSeparatedOp`
and `B = 0` satisfy `S_A(t, g) = 0 = S_B(t, g)` for all `0 < t ≤ 1` and `g`, yet `A ≠ 0`. -/
theorem not_eq_of_forall_simonenkoSymbol_eq :
    ∃ A B : Lp ℂ 2 μR1 →L[ℂ] Lp ℂ 2 μR1,
      IsLocalType A ∧ IsLocalType B ∧
      (∀ ε > 0, ∃ t : PosReal, t.val < ε ∧ ∀ g : R1,
        simonenkoSymbol (iSet (-1) 1) (measurableSet_iSet (-1) 1) A ⟨t, g⟩ =
          simonenkoSymbol (iSet (-1) 1) (measurableSet_iSet (-1) 1) B ⟨t, g⟩) ∧
      A ≠ B := by
  refine ⟨rankOneSeparatedOp, 0,
    isLocalType_of_isCompactOperator isCompactOperator_rankOneSeparatedOp, isLocalType_zero,
    fun ε hε ↦ ?_, ?_⟩
  · let t₀ : PosReal := ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (half_pos hε)⟩
    refine ⟨t₀, (min_le_right _ _).trans_lt (half_lt_self hε), fun g ↦ ?_⟩
    rw [simonenkoSymbol_rankOneSeparatedOp_eq_zero t₀ ((min_le_left _ _).trans (by norm_num)) g,
      simonenkoSymbol_zero]
  · simpa [sub_zero] using rankOneSeparatedOp_ne_zero

end RankOneCounterexample

section CoveringCenterCounterexample

local notation "R2" => Multiplicative (Fin 2 → ℝ)

/-- Element of `Multiplicative (Fin 2 → ℝ)` with planar coordinates `(a, b)`. -/
def r2Vec (a b : ℝ) : R2 := Multiplicative.ofAdd ![a, b]

@[simp, grind =]
private theorem toAdd_r2Vec_zero (a b : ℝ) : Multiplicative.toAdd (r2Vec a b) 0 = a := rfl

@[simp, grind =]
private theorem toAdd_r2Vec_one (a b : ℝ) : Multiplicative.toAdd (r2Vec a b) 1 = b := rfl

private theorem smul_euclidClosedUnitBall_two (t : PosReal) (c x : R2) :
    x ∈ (⟨t, c⟩ : HomogeneousSemidirect R2) • euclidClosedUnitBall 2 ↔
      (Multiplicative.toAdd x 0 - Multiplicative.toAdd c 0) ^ 2 +
        (Multiplicative.toAdd x 1 - Multiplicative.toAdd c 1) ^ 2 ≤ t.val ^ 2 := by
  have hd_val : ∀ (u : R2) (i : Fin 2),
      Multiplicative.toAdd (HomogeneousGroup.dilation t.val u) i =
        t.val * Multiplicative.toAdd u i := fun u i ↦ by
    have h := HomogeneousGroup.coords_dilation t.val u i
    change Multiplicative.toAdd (HomogeneousGroup.dilation t.val u) i =
      t.val ^ (1 : ℝ) * Multiplicative.toAdd u i at h
    rwa [Real.rpow_one] at h
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hsm : ∀ i : Fin 2, Multiplicative.toAdd ((⟨t, c⟩ : HomogeneousSemidirect R2) • u) i =
        Multiplicative.toAdd c i + t.val * Multiplicative.toAdd u i := fun i ↦ by
      rw [HomogeneousSemidirect.smul_def, toAdd_mul, Pi.add_apply, hd_val]
    rw [hsm 0, hsm 1]
    have hu' : ∑ i : Fin 2, (Multiplicative.toAdd u i) ^ 2 ≤ 1 := by
      simpa [euclidClosedUnitBall_def] using hu
    rw [Fin.sum_univ_two] at hu'
    nlinarith [sq_nonneg t.val]
  · intro hle
    let u : R2 := Multiplicative.ofAdd ![
      (Multiplicative.toAdd x 0 - Multiplicative.toAdd c 0) / t.val,
      (Multiplicative.toAdd x 1 - Multiplicative.toAdd c 1) / t.val]
    have ht0 : t.val ≠ 0 := t.pos.ne'
    refine ⟨u, ?_, ?_⟩
    · rw [euclidClosedUnitBall_def, Set.mem_ofPred_eq, Fin.sum_univ_two]
      change ((Multiplicative.toAdd x 0 - Multiplicative.toAdd c 0) / t.val) ^ 2 +
        ((Multiplicative.toAdd x 1 - Multiplicative.toAdd c 1) / t.val) ^ 2 ≤ 1
      rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_ne_zero ht0)]
      exact hle
    · apply Multiplicative.toAdd.injective; ext i; dsimp only
      rw [HomogeneousSemidirect.smul_def, toAdd_mul, Pi.add_apply, hd_val]
      fin_cases i
      · change Multiplicative.toAdd c 0 +
            t.val * ((Multiplicative.toAdd x 0 - Multiplicative.toAdd c 0) / t.val) =
          Multiplicative.toAdd x 0
        field_simp [ht0]; ring
      · change Multiplicative.toAdd c 1 +
            t.val * ((Multiplicative.toAdd x 1 - Multiplicative.toAdd c 1) / t.val) =
          Multiplicative.toAdd x 1
        field_simp [ht0]; ring

/-- **Erratum witness for covering-center membership (lines 543–544, 585–586)**:
In `ℝ²` with `F_e = euclidClosedUnitBall 2` (`r = 2`), take `h₁ = (1, (-4/5, 0))`,
`h₂ = (1, (4/5, 0))`, `t' = 1`, `t'' = 1/2`, and centers `g₁ = (-12/25, 22/25)`,
`g₂ = (12/25, 22/25)` strictly inside `F_{h₁} ∪ F_{h₂}`. Their half-radius balls intersect
openly (`(0, 22/25)` lies in the interior of both), yet any unit disk `F_{(1, g)}` covering
`F_{(1/2, g₁)} ∪ F_{(1/2, g₂)}` satisfies `‖g - (±12/25, 22/25)‖ ≤ 1/2`, forcing
`|g_x| ≤ 1/50` and `g_y ≥ 37/50`, hence `g ∉ F_{h₁} ∪ F_{h₂}`
(`(4/5 - 1/50)² + (37/50)² = 289/250 > 1`). -/
theorem euclidTwoBalls_coveringCenter_not_mem :
    let F_e : Set R2 := euclidClosedUnitBall 2
    let t_half : PosReal := ⟨1 / 2, by norm_num⟩
    let h₁ : HomogeneousSemidirect R2 := ⟨1, r2Vec (-4 / 5) 0⟩
    let h₂ : HomogeneousSemidirect R2 := ⟨1, r2Vec (4 / 5) 0⟩
    let g₁ : R2 := r2Vec (-12 / 25) (22 / 25)
    let g₂ : R2 := r2Vec (12 / 25) (22 / 25)
    g₁ ∈ interior (h₁ • F_e) ∪ interior (h₂ • F_e) ∧
    g₂ ∈ interior (h₁ • F_e) ∪ interior (h₂ • F_e) ∧
    g₁ ∈ h₁ • F_e ∪ h₂ • F_e ∧
    g₂ ∈ h₁ • F_e ∪ h₂ • F_e ∧
    (interior ((⟨t_half, g₁⟩ : HomogeneousSemidirect R2) • F_e) ∩
      interior ((⟨t_half, g₂⟩ : HomogeneousSemidirect R2) • F_e)).Nonempty ∧
    ∀ g : R2,
      (⟨t_half, g₁⟩ : HomogeneousSemidirect R2) • F_e ∪
        (⟨t_half, g₂⟩ : HomogeneousSemidirect R2) • F_e ⊆
        (⟨1, g⟩ : HomogeneousSemidirect R2) • F_e →
      g ∉ h₁ • F_e ∪ h₂ • F_e := by
  intro F_e t_half h₁ h₂ g₁ g₂
  have hpos1 : (1 : PosReal).val = 1 := rfl
  have hmem_int : ∀ (c x : R2) (t : PosReal),
      (Multiplicative.toAdd x 0 - Multiplicative.toAdd c 0) ^ 2 +
        (Multiplicative.toAdd x 1 - Multiplicative.toAdd c 1) ^ 2 < t.val ^ 2 →
      x ∈ interior ((⟨t, c⟩ : HomogeneousSemidirect R2) • F_e) := by
    intro c x t hlt
    let U : Set R2 := {y : R2 | (Multiplicative.toAdd y 0 - Multiplicative.toAdd c 0) ^ 2 +
      (Multiplicative.toAdd y 1 - Multiplicative.toAdd c 1) ^ 2 < t.val ^ 2}
    have hU_open : IsOpen U := isOpen_lt
      (by fun_prop : Continuous fun y : R2 ↦
        (Multiplicative.toAdd y 0 - Multiplicative.toAdd c 0) ^ 2 +
          (Multiplicative.toAdd y 1 - Multiplicative.toAdd c 1) ^ 2) continuous_const
    have hU_sub : U ⊆ (⟨t, c⟩ : HomogeneousSemidirect R2) • F_e := fun y hy ↦ by
      dsimp only [F_e]; rw [smul_euclidClosedUnitBall_two]; exact le_of_lt hy
    exact mem_interior.mpr ⟨U, hU_sub, hU_open, hlt⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · left; exact hmem_int (r2Vec (-4 / 5) 0) g₁ 1 (by
      dsimp only [g₁]; simp only [toAdd_r2Vec_zero, toAdd_r2Vec_one, hpos1]; norm_num)
  · right; exact hmem_int (r2Vec (4 / 5) 0) g₂ 1 (by
      dsimp only [g₂]; simp only [toAdd_r2Vec_zero, toAdd_r2Vec_one, hpos1]; norm_num)
  · left; dsimp only [h₁, g₁, F_e]; rw [smul_euclidClosedUnitBall_two]
    simp only [toAdd_r2Vec_zero, toAdd_r2Vec_one, hpos1]; norm_num
  · right; dsimp only [h₂, g₂, F_e]; rw [smul_euclidClosedUnitBall_two]
    simp only [toAdd_r2Vec_zero, toAdd_r2Vec_one, hpos1]; norm_num
  · refine ⟨r2Vec 0 (22 / 25), ?_, ?_⟩
    · exact hmem_int g₁ (r2Vec 0 (22 / 25)) t_half (by
        dsimp only [g₁, t_half]; simp only [toAdd_r2Vec_zero, toAdd_r2Vec_one]; norm_num)
    · exact hmem_int g₂ (r2Vec 0 (22 / 25)) t_half (by
        dsimp only [g₂, t_half]; simp only [toAdd_r2Vec_zero, toAdd_r2Vec_one]; norm_num)
  · intro g hsub hg_mem
    have hrad : ∀ c : R2, ((⟨t_half, c⟩ : HomogeneousSemidirect R2) • F_e) ⊆
        (⟨1, g⟩ : HomogeneousSemidirect R2) • F_e →
        (Multiplicative.toAdd g 0 - Multiplicative.toAdd c 0) ^ 2 +
          (Multiplicative.toAdd g 1 - Multiplicative.toAdd c 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      intro c hc_sub
      let dx := Multiplicative.toAdd c 0 - Multiplicative.toAdd g 0
      let dy := Multiplicative.toAdd c 1 - Multiplicative.toAdd g 1
      let v : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 (Multiplicative.toAdd c - Multiplicative.toAdd g)
      have hnv : ‖v‖ ^ 2 = dx ^ 2 + dy ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v, dx, dy, Real.norm_eq_abs, sq_abs]
      by_cases hv0 : ‖v‖ = 0
      · have hnv0 : ‖v‖ ^ 2 = 0 := by rw [hv0]; norm_num
        linarith [hnv]
      · have hv_pos : 0 < ‖v‖ := (norm_nonneg v).lt_of_ne' hv0
        let x : R2 := r2Vec
          (Multiplicative.toAdd c 0 + (1 / 2 / ‖v‖) * dx)
          (Multiplicative.toAdd c 1 + (1 / 2 / ‖v‖) * dy)
        have hx_c : x ∈ (⟨t_half, c⟩ : HomogeneousSemidirect R2) • F_e := by
          dsimp only [F_e]; rw [smul_euclidClosedUnitBall_two]
          simp only [x, toAdd_r2Vec_zero, toAdd_r2Vec_one, t_half]
          have hid : ((1 / 2 / ‖v‖) * dx) ^ 2 + ((1 / 2 / ‖v‖) * dy) ^ 2 =
              (1 / 2 / ‖v‖) ^ 2 * ‖v‖ ^ 2 := by rw [hnv]; ring
          have hid2 : (Multiplicative.toAdd c 0 + (1 / 2 / ‖v‖) * dx -
                Multiplicative.toAdd c 0) ^ 2 +
              (Multiplicative.toAdd c 1 + (1 / 2 / ‖v‖) * dy -
                Multiplicative.toAdd c 1) ^ 2 =
              (1 / 2 / ‖v‖) ^ 2 * ‖v‖ ^ 2 := by rw [← hid]; ring
          rw [hid2]; field_simp [hv_pos.ne']; exact le_rfl
        have hx_g := hc_sub hx_c
        dsimp only [F_e] at hx_g; rw [smul_euclidClosedUnitBall_two] at hx_g
        simp only [x, toAdd_r2Vec_zero, toAdd_r2Vec_one, hpos1] at hx_g
        have hidg : (Multiplicative.toAdd c 0 + (1 / 2 / ‖v‖) * dx -
              Multiplicative.toAdd g 0) ^ 2 +
          (Multiplicative.toAdd c 1 + (1 / 2 / ‖v‖) * dy -
              Multiplicative.toAdd g 1) ^ 2 =
            (1 + 1 / 2 / ‖v‖) ^ 2 * ‖v‖ ^ 2 := by dsimp only [dx, dy] at *; rw [hnv]; ring
        rw [hidg] at hx_g
        have hidv : (1 + 1 / 2 / ‖v‖) ^ 2 * ‖v‖ ^ 2 = (‖v‖ + 1 / 2) ^ 2 := by
          field_simp [hv_pos.ne']
        rw [hidv] at hx_g
        have hle1 : ‖v‖ + 1 / 2 ≤ 1 := (abs_le_of_sq_le_sq' hx_g (by norm_num)).2
        have hle_half : ‖v‖ ≤ 1 / 2 := by linarith
        have hsq_half : ‖v‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg v]
        linarith [hnv]
    have hg1_le := hrad g₁ (Set.subset_union_left.trans hsub)
    have hg2_le := hrad g₂ (Set.subset_union_right.trans hsub)
    dsimp only [g₁, g₂] at hg1_le hg2_le
    simp only [toAdd_r2Vec_zero, toAdd_r2Vec_one] at hg1_le hg2_le
    have hgx_lo : -(1 / 50 : ℝ) ≤ Multiplicative.toAdd g 0 := by
      have hsq : (Multiplicative.toAdd g 0 - 12 / 25) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (Multiplicative.toAdd g 1 - 22 / 25)]
      linarith [(abs_le_of_sq_le_sq' hsq (by norm_num)).1]
    have hgx_hi : Multiplicative.toAdd g 0 ≤ 1 / 50 := by
      have hsq : (Multiplicative.toAdd g 0 + 12 / 25) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (Multiplicative.toAdd g 1 - 22 / 25)]
      linarith [(abs_le_of_sq_le_sq' hsq (by norm_num)).2]
    have hgy_lo : (37 / 50 : ℝ) ≤ Multiplicative.toAdd g 1 := by
      have hsum : 2 * (Multiplicative.toAdd g 0) ^ 2 + 2 * (12 / 25 : ℝ) ^ 2 +
          2 * (Multiplicative.toAdd g 1 - 22 / 25) ^ 2 ≤ 2 * (1 / 2 : ℝ) ^ 2 := by
        nlinarith [hg1_le, hg2_le]
      have hsq_y : (Multiplicative.toAdd g 1 - 22 / 25) ^ 2 ≤ (7 / 50 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (Multiplicative.toAdd g 0)]
      linarith [(abs_le_of_sq_le_sq' hsq_y (by norm_num)).1]
    rcases hg_mem with hg1 | hg2
    · dsimp only [h₁, F_e] at hg1; rw [smul_euclidClosedUnitBall_two] at hg1
      simp only [toAdd_r2Vec_zero, toAdd_r2Vec_one, hpos1] at hg1
      have hx_sq : (39 / 50 : ℝ) ^ 2 ≤ (Multiplicative.toAdd g 0 - (-4 / 5)) ^ 2 := by nlinarith
      have hy_sq : (37 / 50 : ℝ) ^ 2 ≤ (Multiplicative.toAdd g 1 - 0) ^ 2 := by nlinarith
      linarith
    · dsimp only [h₂, F_e] at hg2; rw [smul_euclidClosedUnitBall_two] at hg2
      simp only [toAdd_r2Vec_zero, toAdd_r2Vec_one, hpos1] at hg2
      have hx_sq : (39 / 50 : ℝ) ^ 2 ≤ (Multiplicative.toAdd g 0 - 4 / 5) ^ 2 := by nlinarith
      have hy_sq : (37 / 50 : ℝ) ^ 2 ≤ (Multiplicative.toAdd g 1 - 0) ^ 2 := by nlinarith
      linarith

end CoveringCenterCounterexample

end SourceErrata

end Papers.arxiv_1201_1749.HomogeneousLocalization
