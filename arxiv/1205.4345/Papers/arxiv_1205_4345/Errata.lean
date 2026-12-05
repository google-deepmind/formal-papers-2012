module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brahim Brahimi, "Involving copula functions
   in Conditional Tail Expectation", arXiv:1205.4345v4, https://arxiv.org/abs/1205.4345v4.
   Original paper copyright (c) 2012-2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Checkerboard
public import Papers.arxiv_1205_4345.MainFormula

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.ConditionalProbability

/-!
# Counterexamples and Sharp Repairs for `arXiv:1205.4345v4`

Counterexamples and sharp repairs for five mathematical discrepancies in Brahim Brahimi's
*Involving copula functions in Conditional Tail Expectation* (`arXiv:1205.4345v4`,
`CCTE-rev2014.tex`, revised April 2, 2014):

1. **CCTE monotonicity/coherence failure** (`168–169`): bounded atomless PQD risks `X₁ ≤ Y₁`,
   paired with `copulaCondTailExpFun_mono_of_fixed_copula`.
2. **PQD/NQD `CCTE` vs. `CTE`** (Eq. (2.5), `301–311`): `3 × 3` checkerboard copula
   measures (`PQD` `11/18 < 2/3`; `NQD` `CCTE > CTE`), paired with `ccte_cte_sharp_repairs`.
3. **Unrestricted 2D tail limits** (`359–361`): `Copula.frechetUpper`, plus diagonal limits.
4. **Lomax vs. Pareto I shift, Table 3, and non-monotonicity** (`438–469`, Table 3 `775`,
   `1142–1144`): `- 1` shift, `13.765 < CCTE` (Gumbel `θ = 10`), and FGM non-monotonicity.
5. **Appendix conditional tail CDF** (`1189–1195`): refutation, plus `condTailCdf_eq_piecewise`.

## Source correspondence

* Lines `168–169`, Eq. (2.5) (`301–311`), lines `359–361` (`CCTE-rev2014.tex`): items 1–3.
* Eqs. (4.2)–(4.4) (`438–469`), Table 3 (`775`), Section 6 (`1142–1144`), Appendix (`1189–1195`):
  items 4–5.

## Notes

All five items formalize mathematical discrepancies in `arXiv:1205.4345v4` with counterexamples
and sharp repairs.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_1205_4345

/-! ### Shared Uniform Quantile, Clamping, and Measure Helpers -/

private lemma quantile_unitUniformMeasure {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    unitUniformMeasure.quantile u = u := by
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Measure.quantile_le_iff unitUniformMeasure hu.1 hu.2, cdf_unitUniformMeasure]
  exact ⟨fun h ↦ (le_max_iff.mp h).elim (fun h0 ↦ absurd h0 hu.1.not_ge)
      (fun hm ↦ (le_min_iff.mp hm).1), fun h ↦ le_max_of_le_right (le_min h hu.2.le)⟩

private lemma projIcc_cdf_unitUniform (x : ℝ) :
    Set.projIcc 0 1 zero_le_one (cdf unitUniformMeasure x) = Set.projIcc 0 1 zero_le_one x := by
  ext; rw [Set.coe_projIcc, Set.coe_projIcc, cdf_unitUniformMeasure,
    min_eq_right (max_le zero_le_one (min_le_right x 1)), max_eq_right (le_max_left 0 _), min_comm]

private lemma copula_cdf_unitUniform_right (C : Copula) (u y : ℝ) :
    C.cdf u (cdf unitUniformMeasure y) = C.cdf u y := by
  rw [C.cdf_def, C.cdf_def, projIcc_cdf_unitUniform]

private lemma copula_cdf_unitUniform_both (C : Copula) (x y : ℝ) :
    C.cdf (cdf unitUniformMeasure x) (cdf unitUniformMeasure y) = C.cdf x y := by
  rw [C.cdf_def, C.cdf_def, projIcc_cdf_unitUniform, projIcc_cdf_unitUniform]

private lemma measureReal_unitProd_rect (A B : Set ℝ) :
    (unitUniformMeasure.prod unitUniformMeasure).real (A ×ˢ B) =
      unitUniformMeasure.real A * unitUniformMeasure.real B := by
  rw [measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

private lemma unitUniformMeasure_real_Ioo (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitUniformMeasure.real (Set.Ioo a b) = b - a := by
  rw [measureReal_def, unitUniformMeasure_eq_Ioo, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo ha hb), Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma ae_mem_Ioo_unitProd : ∀ᵐ p : ℝ × ℝ ∂(unitUniformMeasure.prod unitUniformMeasure),
    p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
  (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst ae_mem_Ioo_unitUniformMeasure).and
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ae_mem_Ioo_unitUniformMeasure)

private lemma cond_integral_eq_inv_real_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {S : Set Ω} (hS_pos : 0 < P.real S) (hS_top : P S ≠ ⊤) (X : Ω → ℝ) :
    (∫ ω, X ω ∂(P[|S])) = (P.real S)⁻¹ * ∫ ω in S, X ω ∂P := by
  rw [← Measure.toNNReal_smul_integral_cond_eq_setIntegral P S X hS_top, NNReal.smul_def,
    smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def, inv_mul_cancel_left₀ hS_pos.ne']

/-! ### 1. Erratum 1 (`CCTE-rev2014.tex` L168–169): Monotonicity and Coherence Failure -/

/-- Lower risk `X₁` on `(ℝ × ℝ, unitUniformMeasure.prod unitUniformMeasure)` exhibiting the
monotonicity failure of CCTE among bounded, atomless, positively quadrant dependent risks. -/
def monotonicityCounterexampleLow (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ 1 / 2 then (if p.2 ≤ 1 / 2 then p.1 else 1 + p.1)
  else (if p.2 ≤ 1 / 2 then 2 + p.1 else 10 + p.1)

/-- Definitional unfolding of `monotonicityCounterexampleLow`. -/
theorem monotonicityCounterexampleLow_def : monotonicityCounterexampleLow = fun p : ℝ × ℝ ↦
    if p.1 ≤ 1 / 2 then (if p.2 ≤ 1 / 2 then p.1 else 1 + p.1)
    else (if p.2 ≤ 1 / 2 then 2 + p.1 else 10 + p.1) := (rfl)

/-- Pointwise evaluation of `monotonicityCounterexampleLow`. -/
@[simp, grind =] theorem monotonicityCounterexampleLow_apply (p : ℝ × ℝ) :
    monotonicityCounterexampleLow p = if p.1 ≤ 1 / 2 then (if p.2 ≤ 1 / 2 then p.1 else 1 + p.1)
      else (if p.2 ≤ 1 / 2 then 2 + p.1 else 10 + p.1) := (rfl)

/-- Dominated risk `Y₁ ≥ X₁` on `(ℝ × ℝ, unitUniformMeasure.prod unitUniformMeasure)` obtained by
raising `X₁` by `+2` on `[0, 1/2] × (1/2, 1]`, yielding strictly smaller `CCTE` at `(1/2, 1/2)`.
-/
def monotonicityCounterexampleHigh (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ 1 / 2 then (if p.2 ≤ 1 / 2 then p.1 else 3 + p.1)
  else (if p.2 ≤ 1 / 2 then 2 + p.1 else 10 + p.1)

/-- Definitional unfolding of `monotonicityCounterexampleHigh`. -/
theorem monotonicityCounterexampleHigh_def : monotonicityCounterexampleHigh = fun p : ℝ × ℝ ↦
    if p.1 ≤ 1 / 2 then (if p.2 ≤ 1 / 2 then p.1 else 3 + p.1)
    else (if p.2 ≤ 1 / 2 then 2 + p.1 else 10 + p.1) := (rfl)

/-- Pointwise evaluation of `monotonicityCounterexampleHigh`. -/
@[simp, grind =] theorem monotonicityCounterexampleHigh_apply (p : ℝ × ℝ) :
    monotonicityCounterexampleHigh p = if p.1 ≤ 1 / 2 then (if p.2 ≤ 1 / 2 then p.1 else 3 + p.1)
      else (if p.2 ≤ 1 / 2 then 2 + p.1 else 10 + p.1) := (rfl)

/-- Pointwise dominance `monotonicityCounterexampleLow ≤ monotonicityCounterexampleHigh`. -/
theorem monotonicityCounterexampleLow_le_high (p : ℝ × ℝ) :
    monotonicityCounterexampleLow p ≤ monotonicityCounterexampleHigh p := by
  simp only [monotonicityCounterexampleLow_apply, monotonicityCounterexampleHigh_apply]
  split_ifs <;> linarith

private lemma isPosQuadrantDepFun_twoStrip {f g : ℝ → ℝ} (hg : Measurable g)
    (hfg : ∀ u, f u ≤ g u) : IsPosQuadrantDepFun (fun p : ℝ × ℝ ↦ if p.2 ≤ 1 / 2 then
      f p.1 else g p.1) Prod.snd (unitUniformMeasure.prod unitUniformMeasure) := by
  rw [isPosQuadrantDepFun_iff]; intro x y; let U := unitUniformMeasure.prod unitUniformMeasure
  let Z : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ 1 / 2 then f p.1 else g p.1
  let A : Set ℝ := {u | f u ≤ x}; let B : Set ℝ := {u | g u ≤ x}
  have hB : MeasurableSet B := measurableSet_le hg measurable_const
  have hba : unitUniformMeasure.real B ≤ unitUniformMeasure.real A :=
    measureReal_mono fun u hu ↦ (hfg u).trans hu
  have hIic : unitUniformMeasure.real (Set.Iic (1 / 2 : ℝ)) = 1 / 2 := by
    rw [measureReal_Iic_unitUniformMeasure]; norm_num
  have hIoi : unitUniformMeasure.real (Set.Ioi (1 / 2 : ℝ)) = 1 / 2 := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_unitUniformMeasure]; norm_num
  have hrect (S : Set ℝ) (hS : MeasurableSet S) : U.real {p : ℝ × ℝ | Z p ≤ x ∧ p.2 ∈ S} =
      unitUniformMeasure.real A * unitUniformMeasure.real (Set.Iic (1 / 2 : ℝ) ∩ S) +
      unitUniformMeasure.real B * unitUniformMeasure.real (Set.Ioi (1 / 2 : ℝ) ∩ S) := by
    have heq : {p : ℝ × ℝ | Z p ≤ x ∧ p.2 ∈ S} =
        (A ×ˢ (Set.Iic (1 / 2 : ℝ) ∩ S)) ∪ (B ×ˢ (Set.Ioi (1 / 2 : ℝ) ∩ S)) := by
      ext ⟨u, v⟩; simp only [Z, A, B, mem_ofPred_eq, mem_union, mem_prod, mem_inter_iff, mem_Iic,
        mem_Ioi]; split_ifs with hv
      · exact ⟨fun h ↦ Or.inl ⟨h.1, hv, h.2⟩,
          fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.2⟩) fun h ↦ absurd h.2.1 (not_lt_of_ge hv)⟩
      · exact ⟨fun h ↦ Or.inr ⟨h.1, lt_of_not_ge hv, h.2⟩,
          fun h ↦ h.elim (fun h ↦ absurd h.2.1 hv) fun h ↦ ⟨h.1, h.2.2⟩⟩
    have hdisj : Disjoint (A ×ˢ (Set.Iic (1 / 2 : ℝ) ∩ S)) (B ×ˢ (Set.Ioi (1 / 2 : ℝ) ∩ S)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.2.1 h1.2.1
    rw [heq, measureReal_union hdisj (hB.prod (measurableSet_Ioi.inter hS)),
      measureReal_unitProd_rect, measureReal_unitProd_rect]
  have hP_Z : U.real {p : ℝ × ℝ | Z p ≤ x} =
      (unitUniformMeasure.real A + unitUniformMeasure.real B) / 2 := by
    rw [show {p : ℝ × ℝ | Z p ≤ x} = {p : ℝ × ℝ | Z p ≤ x ∧ p.2 ∈ Set.univ} by simp,
      hrect Set.univ MeasurableSet.univ, Set.inter_univ, Set.inter_univ, hIic, hIoi]; ring
  change U.real {p : ℝ × ℝ | Z p ≤ x} * U.real {p : ℝ × ℝ | p.2 ≤ y} ≤
    U.real {p : ℝ × ℝ | Z p ≤ x ∧ p.2 ∈ Set.Iic y}
  rw [hP_Z, hrect (Set.Iic y) measurableSet_Iic, show U.real {p : ℝ × ℝ | p.2 ≤ y} =
      unitUniformMeasure.real (Set.Iic y) by
    rw [show {p : ℝ × ℝ | p.2 ≤ y} = Set.univ ×ˢ Set.Iic y by ext; simp,
      measureReal_unitProd_rect, probReal_univ, one_mul]]
  have hq0 : 0 ≤ unitUniformMeasure.real (Set.Iic y) := measureReal_nonneg
  have hq1 : unitUniformMeasure.real (Set.Iic y) ≤ 1 := measureReal_le_one
  rcases le_or_gt y (1 / 2) with hy | hy
  · rw [Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr hy),
      Set.eq_empty_of_forall_notMem fun _ (h : _ ∈ Set.Ioi (1 / 2 : ℝ) ∩ Set.Iic y) ↦
        not_le_of_gt h.1 (h.2.trans hy), measureReal_empty, mul_zero, add_zero]; nlinarith
  · have hdisj₃ : Disjoint (Set.Iic (1 / 2 : ℝ) ∩ Set.Iic y) (Set.Ioi (1 / 2 : ℝ) ∩ Set.Iic y) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.1
    have hsum : unitUniformMeasure.real (Set.Iic (1 / 2 : ℝ) ∩ Set.Iic y) +
        unitUniformMeasure.real (Set.Ioi (1 / 2 : ℝ) ∩ Set.Iic y) =
        unitUniformMeasure.real (Set.Iic y) := by
      rw [← measureReal_union hdisj₃ (measurableSet_Ioi.inter measurableSet_Iic),
        show (Set.Iic (1 / 2 : ℝ) ∩ Set.Iic y) ∪ (Set.Ioi (1 / 2 : ℝ) ∩ Set.Iic y) = Set.Iic y by
          ext v; simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ioi]
          exact ⟨fun h ↦ h.elim And.right And.right,
            fun h ↦ (le_or_gt v (1 / 2)).imp (⟨·, h⟩) (⟨·, h⟩)⟩]
    rw [Set.inter_eq_left.mpr (Set.Iic_subset_Iic.mpr hy.le), hIic] at hsum
    rw [Set.inter_eq_left.mpr (Set.Iic_subset_Iic.mpr hy.le), hIic,
      show unitUniformMeasure.real (Set.Ioi (1 / 2 : ℝ) ∩ Set.Iic y) =
        unitUniformMeasure.real (Set.Iic y) - 1 / 2 by linarith]
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hq1)]

private def twoStripRisk (a b c d : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ 1 / 2 then (if p.2 ≤ 1 / 2 then a + p.1 else c + p.1)
  else (if p.2 ≤ 1 / 2 then b + p.1 else d + p.1)

private lemma twoStripRisk_regular (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbd : b ≤ d) :
    let U := unitUniformMeasure.prod unitUniformMeasure; let X := twoStripRisk a b c d
    Measurable X ∧ Integrable X U ∧ (0 ≤ᵐ[U] X) ∧ NullSingletonClass (U.map X) ∧
      IsPosQuadrantDepFun X Prod.snd U := by
  intro U X
  have hswap : X = fun p : ℝ × ℝ ↦ if p.2 ≤ 1 / 2 then (if p.1 ≤ 1 / 2 then a + p.1 else b + p.1)
      else (if p.1 ≤ 1 / 2 then c + p.1 else d + p.1) := by
    ext ⟨u, v⟩; dsimp only [X, twoStripRisk]; split_ifs <;> rfl
  have hm2 (r s : ℝ) : Measurable fun u : ℝ ↦ if u ≤ 1 / 2 then r + u else s + u :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_const.add measurable_id) (measurable_const.add measurable_id)
  have hm : Measurable X := hswap ▸
    Measurable.ite (measurableSet_le measurable_snd measurable_const)
      ((hm2 a b).comp measurable_fst) ((hm2 c d).comp measurable_fst)
  have hbdd : ∀ᵐ p ∂U, ‖X p‖ ≤ c + d + 1 := ae_mem_Ioo_unitProd.mono fun p hp ↦ by
    simp only [X, twoStripRisk, Real.norm_eq_abs]
    split_ifs <;> rw [abs_of_nonneg (by linarith [hp.1.1])] <;> linarith [hp.1.2]
  have hnn : 0 ≤ᵐ[U] X := ae_mem_Ioo_unitProd.mono fun p hp ↦ by
    simp only [Pi.zero_apply, X, twoStripRisk]; split_ifs <;> linarith [hp.1.1]
  have hno : NullSingletonClass (U.map X) := ⟨fun x ↦ by
    let S : Finset ℝ := {x - a, x - b, x - c, x - d}
    rw [Measure.map_apply hm (measurableSet_singleton x)]
    refine measure_mono_null (t := ⋃ r ∈ S, ({r} : Set ℝ) ×ˢ Set.univ) (fun p hp ↦ ?_)
      ((measure_biUnion_null_iff S.countable_toSet).mpr fun r _ ↦ by
        rw [Measure.prod_prod, measure_singleton, zero_mul])
    simp only [S, mem_preimage, mem_singleton_iff, X, twoStripRisk, mem_iUnion, Finset.mem_insert,
      Finset.mem_singleton, mem_prod, mem_univ, and_true, exists_prop] at hp ⊢
    split_ifs at hp; exacts [⟨x - a, Or.inl rfl, by linarith⟩,
      ⟨x - c, Or.inr (Or.inr (Or.inl rfl)), by linarith⟩,
      ⟨x - b, Or.inr (Or.inl rfl), by linarith⟩,
      ⟨x - d, Or.inr (Or.inr (Or.inr rfl)), by linarith⟩]⟩
  exact ⟨hm, Integrable.of_bound hm.aestronglyMeasurable (c + d + 1) hbdd, hnn, hno,
    hswap ▸ isPosQuadrantDepFun_twoStrip (f := fun u ↦ if u ≤ 1 / 2 then a + u else b + u)
      (hm2 c d) fun u ↦ by split_ifs <;> linarith⟩

/-- Both counterexample risks `X₁` and `Y₁` on `(ℝ × ℝ, unitUniformMeasure.prod unitUniformMeasure)`
are measurable, integrable, nonnegative a.e., atomless, and positively quadrant dependent with
`Prod.snd`. -/
theorem monotonicityCounterexample_pqd_and_regular :
    let U := unitUniformMeasure.prod unitUniformMeasure
    Integrable monotonicityCounterexampleLow U ∧ Integrable monotonicityCounterexampleHigh U ∧
    (0 ≤ᵐ[U] monotonicityCounterexampleLow) ∧ (0 ≤ᵐ[U] monotonicityCounterexampleHigh) ∧
    NullSingletonClass (U.map monotonicityCounterexampleLow) ∧
    NullSingletonClass (U.map monotonicityCounterexampleHigh) ∧
    IsPosQuadrantDepFun monotonicityCounterexampleLow Prod.snd U ∧
    IsPosQuadrantDepFun monotonicityCounterexampleHigh Prod.snd U := by
  have h1 := twoStripRisk_regular 0 2 1 10 le_rfl (by norm_num) (by norm_num) (by norm_num)
  have h2 := twoStripRisk_regular 0 2 3 10 le_rfl (by norm_num) (by norm_num) (by norm_num)
  rw [show twoStripRisk 0 2 1 10 = monotonicityCounterexampleLow from
    by ext; simp [twoStripRisk]] at h1
  rw [show twoStripRisk 0 2 3 10 = monotonicityCounterexampleHigh from
    by ext; simp [twoStripRisk]] at h2
  exact ⟨h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2.1, h2.2.2.2.1, h1.2.2.2.2, h2.2.2.2.2⟩

private lemma rvValueAtRisk_half_of_cdf {X : ℝ × ℝ → ℝ}
    (hXm : AEMeasurable X (unitUniformMeasure.prod unitUniformMeasure)) {v : ℝ}
    (hcdf_eq : cdf ((unitUniformMeasure.prod unitUniformMeasure).map X) v = 1 / 2)
    (hcdf_lt : ∀ x < v, cdf ((unitUniformMeasure.prod unitUniformMeasure).map X) x < 1 / 2) :
    rvValueAtRisk (unitUniformMeasure.prod unitUniformMeasure) (1 / 2) X = v := by
  let μ := (unitUniformMeasure.prod unitUniformMeasure).map X
  have _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hXm).mpr inferInstance
  rw [rvValueAtRisk_apply, valueAtRisk_apply]
  refine le_antisymm
    ((Measure.quantile_le_iff μ (by norm_num) (by norm_num)).mpr (by linarith [hcdf_eq])) ?_
  by_contra hlt; push Not at hlt
  have hcd := (Measure.quantile_le_iff μ (by norm_num) (by norm_num)).mp
    (by linarith : μ.quantile (1 / 2) ≤ (μ.quantile (1 / 2) + v) / 2)
  linarith [hcdf_lt ((μ.quantile (1 / 2) + v) / 2) (by linarith)]

private lemma cdf_map_lt_half_of_ae_subset {X : ℝ × ℝ → ℝ}
    (hXm : AEMeasurable X (unitUniformMeasure.prod unitUniformMeasure)) {x : ℝ}
    {S : Set (ℝ × ℝ)} (hS : (unitUniformMeasure.prod unitUniformMeasure).real S < 1 / 2)
    (hae : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure), p ∈ X ⁻¹' Set.Iic x → p ∈ S) :
    cdf ((unitUniformMeasure.prod unitUniformMeasure).map X) x < 1 / 2 := by
  rw [(unitUniformMeasure.prod unitUniformMeasure).cdf_map _ hXm]
  exact (ENNReal.toReal_mono (measure_ne_top _ S) (measure_mono_ae hae)).trans_lt
    (by simpa only [measureReal_def] using hS)

private lemma rvValueAtRisk_low_half : rvValueAtRisk
    (unitUniformMeasure.prod unitUniformMeasure) (1 / 2) monotonicityCounterexampleLow = 3 / 2 := by
  let U := unitUniformMeasure.prod unitUniformMeasure
  have hm := monotonicityCounterexample_pqd_and_regular.1.aemeasurable
  refine rvValueAtRisk_half_of_cdf hm ?_ fun x hx ↦ ?_
  · rw [U.cdf_map _ hm, measureReal_congr (t := Set.Iic (1 / 2 : ℝ) ×ˢ Set.univ)
      (ae_mem_Ioo_unitProd.mono fun p hp ↦ by
        simp only [mem_preimage, mem_prod, mem_Iic, mem_univ, and_true,
          monotonicityCounterexampleLow_apply]; split_ifs <;>
          exact ⟨fun _ ↦ by linarith [hp.1.1, hp.1.2], fun _ ↦ by linarith [hp.1.1, hp.1.2]⟩),
      measureReal_unitProd_rect, probReal_univ, mul_one, measureReal_Iic_unitUniformMeasure]
    norm_num
  · let A₁ := Set.Iic (1 / 2 : ℝ) ×ˢ Set.Iic (1 / 2 : ℝ)
    let A₂ := Set.Iic (x - 1) ×ˢ Set.Ioi (1 / 2 : ℝ)
    refine cdf_map_lt_half_of_ae_subset hm (S := A₁ ∪ A₂) ?_
      (ae_mem_Ioo_unitProd.mono fun p hp hle ↦ by
        simp only [A₁, A₂, mem_union, mem_prod, mem_Iic, mem_Ioi, mem_preimage,
          monotonicityCounterexampleLow_apply] at hle ⊢
        by_cases h1 : p.1 ≤ 1 / 2 <;> by_cases h2 : p.2 ≤ 1 / 2 <;>
          simp only [h1, h2, ↓reduceIte] at hle
        exacts [Or.inl ⟨h1, h2⟩, Or.inr ⟨by linarith, lt_of_not_ge h2⟩,
          by linarith [hp.1.1], by linarith [hp.1.1]])
    rw [measureReal_union
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.2 h1.2 : Disjoint A₁ A₂)
        (measurableSet_Iic.prod measurableSet_Ioi),
      measureReal_unitProd_rect, measureReal_unitProd_rect, measureReal_Iic_unitUniformMeasure,
      Measure.measureReal_Ioi_eq_one_sub_cdf, ← cdf_eq_real, cdf_unitUniformMeasure,
      cdf_unitUniformMeasure]
    have hmax : max (0 : ℝ) (min (x - 1) 1) < 1 / 2 :=
      max_lt (by norm_num) (min_lt_of_left_lt (by linarith))
    norm_num; linarith

private lemma rvValueAtRisk_high_half : rvValueAtRisk
    (unitUniformMeasure.prod unitUniformMeasure) (1 / 2) monotonicityCounterexampleHigh = 3 := by
  let U := unitUniformMeasure.prod unitUniformMeasure
  have hm := monotonicityCounterexample_pqd_and_regular.2.1.aemeasurable
  refine rvValueAtRisk_half_of_cdf hm ?_ fun x hx ↦ ?_
  · rw [U.cdf_map _ hm, measureReal_congr (t := Set.univ ×ˢ Set.Iic (1 / 2 : ℝ))
      (ae_mem_Ioo_unitProd.mono fun p hp ↦ by
        simp only [mem_preimage, mem_prod, mem_univ, mem_Iic, true_and,
          monotonicityCounterexampleHigh_apply]; split_ifs <;>
          exact ⟨fun _ ↦ by linarith [hp.1.1, hp.1.2], fun _ ↦ by linarith [hp.1.1, hp.1.2]⟩),
      measureReal_unitProd_rect, probReal_univ, one_mul, measureReal_Iic_unitUniformMeasure]
    norm_num
  · refine cdf_map_lt_half_of_ae_subset hm (S := Set.Iic (max (1 / 2 : ℝ) (x - 2)) ×ˢ
        Set.Iic (1 / 2 : ℝ)) ?_ (ae_mem_Ioo_unitProd.mono fun p hp hle ↦ by
      simp only [mem_prod, mem_Iic, le_max_iff, mem_preimage,
        monotonicityCounterexampleHigh_apply] at hle ⊢
      by_cases h1 : p.1 ≤ 1 / 2 <;> by_cases h2 : p.2 ≤ 1 / 2 <;>
        simp only [h1, h2, ↓reduceIte] at hle
      exacts [⟨Or.inl h1, h2⟩, by linarith [hp.1.1], ⟨Or.inr (by linarith), h2⟩,
        by linarith [hp.1.1]])
    rw [measureReal_unitProd_rect, measureReal_Iic_unitUniformMeasure, ← cdf_eq_real,
      cdf_unitUniformMeasure]
    have hmax : max (0 : ℝ) (min (max (1 / 2 : ℝ) (x - 2)) 1) < 1 :=
      max_lt zero_lt_one (min_lt_of_left_lt (max_lt (by norm_num) (by linarith)))
    norm_num; linarith

private lemma rvValueAtRisk_snd_half :
    rvValueAtRisk (unitUniformMeasure.prod unitUniformMeasure) (1 / 2) Prod.snd = 1 / 2 := by
  rw [rvValueAtRisk_apply, valueAtRisk_apply]
  change (unitUniformMeasure.prod unitUniformMeasure).snd.quantile (1 / 2) = 1 / 2
  rw [Measure.snd_prod]; exact quantile_unitUniformMeasure ⟨by norm_num, by norm_num⟩

private lemma setIntegral_twoStrip_Ioo (a b k : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (X : ℝ × ℝ → ℝ) (hX : ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo (1 / 2 : ℝ) 1, X (u, v) = k + u) :
    (∫ p in Set.Ioo a b ×ˢ Set.Ioo (1 / 2 : ℝ) 1, X p
        ∂(unitUniformMeasure.prod unitUniformMeasure)) =
      (1 / 2 : ℝ) * (k * (b - a) + (b ^ 2 - a ^ 2) / 2) := by
  rw [setIntegral_congr_fun (g := fun p : ℝ × ℝ ↦ k + p.1)
      (measurableSet_Ioo.prod measurableSet_Ioo) (fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ hX u hu v hv),
    ← Measure.prod_restrict (Set.Ioo a b) (Set.Ioo (1 / 2 : ℝ) 1),
    show (fun p : ℝ × ℝ ↦ k + p.1) = fun p ↦ (k + p.1) * (fun _ : ℝ ↦ (1 : ℝ)) p.2 from
      funext fun _ ↦ (mul_one _).symm,
    integral_prod_mul (μ := unitUniformMeasure.restrict (Set.Ioo a b))
      (ν := unitUniformMeasure.restrict (Set.Ioo (1 / 2 : ℝ) 1))
      (fun u ↦ k + u) (fun _ : ℝ ↦ (1 : ℝ)), integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, mul_one, unitUniformMeasure_real_Ioo (1 / 2) 1 (by norm_num) (by norm_num) le_rfl,
    mul_comm, unitUniformMeasure_eq_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo ha hb), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_add (f := fun _ ↦ k) (g := fun x ↦ x) intervalIntegrable_const
      (continuous_id.intervalIntegrable a b),
    intervalIntegral.integral_const, smul_eq_mul, integral_id]; norm_num; ring

private lemma ccte_half_of_ae (X : ℝ × ℝ → ℝ) (E : Set (ℝ × ℝ)) {r val : ℝ} (hr_pos : 0 < r)
    (hae : ({p : ℝ × ℝ | rvValueAtRisk (unitUniformMeasure.prod unitUniformMeasure) (1 / 2) X <
        X p ∧ rvValueAtRisk (unitUniformMeasure.prod unitUniformMeasure) (1 / 2) Prod.snd < p.2} :
        Set (ℝ × ℝ)) =ᵐ[unitUniformMeasure.prod unitUniformMeasure] E)
    (hE_real : (unitUniformMeasure.prod unitUniformMeasure).real E = r)
    (hint : (∫ p in E, X p ∂(unitUniformMeasure.prod unitUniformMeasure)) = r * val) :
    copulaCondTailExpFun (unitUniformMeasure.prod unitUniformMeasure) (1 / 2) (1 / 2) X
        Prod.snd = val := by
  let U := unitUniformMeasure.prod unitUniformMeasure
  rw [copulaCondTailExpFun_apply, cond_congr_ae hae,
    cond_integral_eq_inv_real_mul U (hr_pos.trans_eq hE_real.symm) (measure_ne_top U E),
    hE_real, hint, inv_mul_cancel_left₀ hr_pos.ne']

/-- Exact evaluation of `CCTE` on the monotonicity counterexample: for `s = t = 1 / 2`,
`CCTE(Y₁) = 7 < 43 / 4 = CCTE(X₁)` even though `X₁ ≤ Y₁` pointwise and both `(X₁, X₂)` and
`(Y₁, X₂)` are bounded atomless PQD risks. -/
theorem monotonicityCounterexample_ccte_lt :
    let U := unitUniformMeasure.prod unitUniformMeasure
    copulaCondTailExpFun U (1 / 2) (1 / 2) monotonicityCounterexampleHigh Prod.snd = 7 ∧
    copulaCondTailExpFun U (1 / 2) (1 / 2) monotonicityCounterexampleLow Prod.snd = 43 / 4 ∧
    copulaCondTailExpFun U (1 / 2) (1 / 2) monotonicityCounterexampleHigh Prod.snd <
      copulaCondTailExpFun U (1 / 2) (1 / 2) monotonicityCounterexampleLow Prod.snd := by
  let U := unitUniformMeasure.prod unitUniformMeasure
  let E₂ := Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Set.Ioo (1 / 2 : ℝ) 1
  have h12 : unitUniformMeasure.real (Set.Ioo (1 / 2 : ℝ) 1) = 1 / 2 := by
    rw [unitUniformMeasure_real_Ioo (1 / 2) 1 (by norm_num) (by norm_num) le_rfl]; norm_num
  have hcct_low :
      copulaCondTailExpFun U (1 / 2) (1 / 2) monotonicityCounterexampleLow Prod.snd = 43 / 4 := by
    refine ccte_half_of_ae monotonicityCounterexampleLow E₂ (r := 1 / 4) (by norm_num) ?_
      (by rw [measureReal_unitProd_rect, h12]; norm_num) ?_
    · rw [rvValueAtRisk_low_half, rvValueAtRisk_snd_half]
      refine ae_mem_Ioo_unitProd.mono fun p hp ↦ ?_
      simp only [E₂, mem_ofPred_eq, mem_prod, mem_Ioo, monotonicityCounterexampleLow_apply]
      by_cases h1 : p.1 ≤ 1 / 2 <;> by_cases h2 : p.2 ≤ 1 / 2 <;>
        simp only [h1, h2, ↓reduceIte] <;>
        exact ⟨fun ⟨_, _⟩ ↦ ⟨⟨by linarith [hp.1.1], hp.1.2⟩, ⟨by linarith, hp.2.2⟩⟩,
          fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · rw [setIntegral_twoStrip_Ioo (1 / 2) 1 10 (by norm_num) (by norm_num) le_rfl _ fun u hu v hv ↦
          by simp only [monotonicityCounterexampleLow_apply, not_le.mpr hu.1, not_le.mpr hv.1,
            ↓reduceIte]]; norm_num
  have hcct_high :
      copulaCondTailExpFun U (1 / 2) (1 / 2) monotonicityCounterexampleHigh Prod.snd = 7 := by
    let E := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 / 2 : ℝ) 1
    let E₁ := Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (1 / 2 : ℝ) 1
    have hE_ae : (E : Set (ℝ × ℝ)) =ᵐ[U] E₁ ∪ E₂ := by
      have hae : ∀ᵐ p : ℝ × ℝ ∂U, p.1 ≠ (1 / 2 : ℝ) := ae_iff.mpr (by
        rw [show {a : ℝ × ℝ | ¬ a.1 ≠ (1 / 2 : ℝ)} = {(1 / 2 : ℝ)} ×ˢ Set.univ by ext; simp,
          Measure.prod_prod, measure_singleton, zero_mul])
      refine hae.mono fun p hp ↦ by
        simp only [E, E₁, E₂, mem_union, mem_prod, mem_Ioo]
        exact ⟨fun ⟨⟨h0, h1⟩, hv⟩ ↦ (lt_or_gt_of_ne hp).imp (fun h ↦ ⟨⟨h0, h⟩, hv⟩)
            (fun h ↦ ⟨⟨h, h1⟩, hv⟩), fun h ↦ h.elim (fun ⟨⟨h0, _⟩, hv⟩ ↦ ⟨⟨h0, by linarith⟩, hv⟩)
            (fun ⟨⟨_, h1⟩, hv⟩ ↦ ⟨⟨by linarith, h1⟩, hv⟩)⟩
    have hint_high := monotonicityCounterexample_pqd_and_regular.2.1
    refine ccte_half_of_ae monotonicityCounterexampleHigh E (r := 1 / 2) (by norm_num) ?_
      (by rw [measureReal_unitProd_rect, unitUniformMeasure_real_Ioo 0 1 le_rfl zero_le_one le_rfl,
        h12]; norm_num) ?_
    · rw [rvValueAtRisk_high_half, rvValueAtRisk_snd_half]
      refine ae_mem_Ioo_unitProd.mono fun p hp ↦ ?_
      simp only [E, mem_ofPred_eq, mem_prod, mem_Ioo, monotonicityCounterexampleHigh_apply]
      by_cases h1 : p.1 ≤ 1 / 2 <;> by_cases h2 : p.2 ≤ 1 / 2 <;>
        simp only [h1, h2, ↓reduceIte] <;>
        exact ⟨fun ⟨_, _⟩ ↦ ⟨hp.1, ⟨by linarith, hp.2.2⟩⟩,
          fun ⟨_, ⟨_, _⟩⟩ ↦ ⟨by linarith [hp.1.1], by linarith⟩⟩
    · rw [setIntegral_congr_set hE_ae, setIntegral_union
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.1.2 h2.1.1 : Disjoint E₁ E₂)
          (measurableSet_Ioo.prod measurableSet_Ioo) (hint_high.integrableOn (s := E₁))
          (hint_high.integrableOn (s := E₂)),
        setIntegral_twoStrip_Ioo 0 (1 / 2) 3 le_rfl (by norm_num) (by norm_num) _
          fun u hu v hv ↦ by simp only [monotonicityCounterexampleHigh_apply, hu.2.le,
            not_le.mpr hv.1, ↓reduceIte],
        setIntegral_twoStrip_Ioo (1 / 2) 1 10 (by norm_num) (by norm_num) le_rfl _
          fun u hu v hv ↦ by simp only [monotonicityCounterexampleHigh_apply, not_le.mpr hu.1,
            not_le.mpr hv.1, ↓reduceIte]]; norm_num
  exact ⟨hcct_high, hcct_low, by linarith⟩

/-- Fixing the associated risk `Prod.snd` and levels `(1 / 2, 1 / 2)`, the map
`X ↦ copulaCondTailExpFun (unitUniformMeasure.prod unitUniformMeasure) (1 / 2) (1 / 2) X Prod.snd`
is not monotone and hence fails coherence (`IsMonetaryRiskMeasure` and `IsCoherentRiskMeasure`). -/
theorem not_monotone_and_not_isCoherentRiskMeasure_ccte :
    let U := unitUniformMeasure.prod unitUniformMeasure
    let ρ : (ℝ × ℝ → ℝ) → ℝ := fun X ↦ copulaCondTailExpFun U (1 / 2) (1 / 2) X Prod.snd
    ¬ Monotone ρ ∧ ¬ IsMonetaryRiskMeasure (1 : ℝ × ℝ → ℝ) ρ ∧
      ¬ IsCoherentRiskMeasure (1 : ℝ × ℝ → ℝ) ρ := by
  intro U ρ
  have hnot : ¬ Monotone ρ := fun hmono ↦
    (hmono monotonicityCounterexampleLow_le_high).not_gt monotonicityCounterexample_ccte_lt.2.2
  exact ⟨hnot, fun hmon ↦ hnot hmon.monotone, fun hcoh ↦ hnot hcoh.monotone⟩

private lemma integrableOn_quantile_mul_one_sub_condCdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (C : Copula)
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun u ↦ (P.map X).quantile u * (1 - C.condCdf u t)) (Set.Ioo s 1) := by
  refine MeasureTheory.Integrable.mono (((Measure.integrableOn_quantile_iff (P.map X)).mpr
      ((integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX)).mono_set
      (Set.Ioo_subset_Ioo_left hs.1.le)) (((Measure.measurable_quantile _).mul
      (measurable_const.sub (C.measurable_condCdf_left t))).aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ ?_)
  have hm := (C.isUnitCdf_condCdf u).mem_Icc t
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hm.2)]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [hm.1])

/-- **Sharp monotonicity repair for CCTE (Erratum 1)**: when two pairs `(X₁, X₂)` and `(Y₁, Y₂)`
share the same bivariate copula `C` with positive tail survival `0 < C̄(1 - s, 1 - t)` and their
target marginals satisfy quantile dominance `(P₁.map X₁).quantile u ≤ (P₂.map Y₁).quantile u` on
`u ∈ (s, 1)` (in particular under first-order stochastic dominance), `CCTE` preserves order. -/
theorem copulaCondTailExpFun_mono_of_fixed_copula {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {X₁ X₂ : Ω₁ → ℝ} {Y₁ Y₂ : Ω₂ → ℝ}
    (hX₁ : Integrable X₁ P₁) (hX₂ : AEMeasurable X₂ P₁)
    (hY₁ : Integrable Y₁ P₂) (hY₂ : AEMeasurable Y₂ P₂)
    (hnoX₁ : NullSingletonClass (P₁.map X₁)) (hnoX₂ : NullSingletonClass (P₁.map X₂))
    (hnoY₁ : NullSingletonClass (P₂.map Y₁)) (hnoY₂ : NullSingletonClass (P₂.map Y₂))
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) {C : Copula}
    (hCX : ∀ x y : ℝ, jointCdf (P₁.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P₁.map X₁) x) (cdf (P₁.map X₂) y))
    (hCY : ∀ x y : ℝ, jointCdf (P₂.map fun ω ↦ (Y₁ ω, Y₂ ω)) x y =
      C.cdf (cdf (P₂.map Y₁) x) (cdf (P₂.map Y₂) y)) (hsurv : 0 < C.survival.cdf (1 - s) (1 - t))
    (hq : ∀ u ∈ Set.Ioo s 1, (P₁.map X₁).quantile u ≤ (P₂.map Y₁).quantile u) :
    copulaCondTailExpFun P₁ s t X₁ X₂ ≤ copulaCondTailExpFun P₂ s t Y₁ Y₂ := by
  rw [copulaCondTailExpFun_eq_integral_condCdf hX₁ hX₂ hnoX₁ hnoX₂ hs ht hCX hsurv,
    copulaCondTailExpFun_eq_integral_condCdf hY₁ hY₂ hnoY₁ hnoY₂ hs ht hCY hsurv]
  refine div_le_div_of_nonneg_right (setIntegral_mono_on
    (integrableOn_quantile_mul_one_sub_condCdf hX₁ C hs)
    (integrableOn_quantile_mul_one_sub_condCdf hY₁ C hs) measurableSet_Ioo fun u hu ↦
      mul_le_mul_of_nonneg_right (hq u hu)
        (sub_nonneg.mpr ((C.isUnitCdf_condCdf u).mem_Icc t).2)) hsurv.le

/-! ### 2. Erratum 2 (`CCTE-rev2014.tex` L301–311): PQD & NQD `CCTE` vs. `CTE` -/

/-- The `3 × 3` checkerboard weight matrix `(1/9) * [[1, 2, 0], [1, 0, 2], [1, 1, 1]]` producing
a positively quadrant dependent copula with `CCTE(1/3; 2/3) = 11 / 18 < 2 / 3 = CTE(1/3)`. -/
def pqdCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 9, 2 / 9, 0], ![1 / 9, 0, 2 / 9], ![1 / 9, 1 / 9, 1 / 9]]

/-- Definitional unfolding of `pqdCounterexampleMatrix`. -/
theorem pqdCounterexampleMatrix_def : pqdCounterexampleMatrix =
    Matrix.of ![![1 / 9, 2 / 9, 0], ![1 / 9, 0, 2 / 9], ![1 / 9, 1 / 9, 1 / 9]] := (rfl)

/-- Entrywise evaluation of `pqdCounterexampleMatrix`. -/
@[simp, grind =] theorem pqdCounterexampleMatrix_apply (i j : Fin 3) :
    pqdCounterexampleMatrix i j = (![![1 / 9, 2 / 9, 0], ![1 / 9, 0, 2 / 9],
      ![1 / 9, 1 / 9, 1 / 9]] : Fin 3 → Fin 3 → ℝ) i j := (rfl)

/-- `pqdCounterexampleMatrix` is a valid `3 × 3` checkerboard weight matrix. -/
theorem isCheckerboardWeightMatrix_pqdCounterexampleMatrix :
    IsCheckerboardWeightMatrix pqdCounterexampleMatrix := by
  rw [isCheckerboardWeightMatrix_iff]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> norm_num,
    fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num⟩

/-- The `3 × 3` checkerboard weight matrix `(1/9) * [[0, 1, 2], [2, 1, 0], [1, 1, 1]]` producing
a negatively quadrant dependent copula with `CCTE > CTE` both at `(1/3, 2/3)` and at `(1/3, 1/3)`.
-/
def nqdCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1 / 9, 2 / 9], ![2 / 9, 1 / 9, 0], ![1 / 9, 1 / 9, 1 / 9]]

/-- Definitional unfolding of `nqdCounterexampleMatrix`. -/
theorem nqdCounterexampleMatrix_def : nqdCounterexampleMatrix =
    Matrix.of ![![0, 1 / 9, 2 / 9], ![2 / 9, 1 / 9, 0], ![1 / 9, 1 / 9, 1 / 9]] := (rfl)

/-- Entrywise evaluation of `nqdCounterexampleMatrix`. -/
@[simp, grind =] theorem nqdCounterexampleMatrix_apply (i j : Fin 3) :
    nqdCounterexampleMatrix i j = (![![0, 1 / 9, 2 / 9], ![2 / 9, 1 / 9, 0],
      ![1 / 9, 1 / 9, 1 / 9]] : Fin 3 → Fin 3 → ℝ) i j := (rfl)

/-- `nqdCounterexampleMatrix` is a valid `3 × 3` checkerboard weight matrix. -/
theorem isCheckerboardWeightMatrix_nqdCounterexampleMatrix :
    IsCheckerboardWeightMatrix nqdCounterexampleMatrix := by
  rw [isCheckerboardWeightMatrix_iff]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> norm_num,
    fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num⟩

/-- The PQD `3 × 3` checkerboard copula refuting unconditional `PQD → CCTE ≥ CTE`. -/
def pqdCounterexampleCopula : Copula := Copula.checkerboardOfMatrix pqdCounterexampleMatrix
  isCheckerboardWeightMatrix_pqdCounterexampleMatrix

/-- Definitional unfolding of `pqdCounterexampleCopula`. -/
theorem pqdCounterexampleCopula_def : pqdCounterexampleCopula = Copula.checkerboardOfMatrix
    pqdCounterexampleMatrix isCheckerboardWeightMatrix_pqdCounterexampleMatrix := (rfl)

/-- Pointwise evaluation of `pqdCounterexampleCopula`. -/
@[simp, grind =] theorem pqdCounterexampleCopula_apply (u v : unitInterval) :
    pqdCounterexampleCopula u v = checkerboardFun pqdCounterexampleMatrix u v := by
  rw [pqdCounterexampleCopula_def, Copula.checkerboardOfMatrix_apply]

/-- The NQD `3 × 3` checkerboard copula refuting unconditional `NQD → CCTE ≤ CTE`. -/
def nqdCounterexampleCopula : Copula := Copula.checkerboardOfMatrix nqdCounterexampleMatrix
  isCheckerboardWeightMatrix_nqdCounterexampleMatrix

/-- Definitional unfolding of `nqdCounterexampleCopula`. -/
theorem nqdCounterexampleCopula_def : nqdCounterexampleCopula = Copula.checkerboardOfMatrix
    nqdCounterexampleMatrix isCheckerboardWeightMatrix_nqdCounterexampleMatrix := (rfl)

/-- Pointwise evaluation of `nqdCounterexampleCopula`. -/
@[simp, grind =] theorem nqdCounterexampleCopula_apply (u v : unitInterval) :
    nqdCounterexampleCopula u v = checkerboardFun nqdCounterexampleMatrix u v := by
  rw [nqdCounterexampleCopula_def, Copula.checkerboardOfMatrix_apply]

private lemma exists_cell_copulaGridPoint (m : ℕ) [NeZero m] (u : unitInterval) :
    ∃ k : Fin m, (copulaGridPoint m k.castSucc : ℝ) ≤ u ∧ (u : ℝ) ≤ copulaGridPoint m k.succ := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
  · refine ⟨⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩, ?_, ?_⟩
    · simp only [coe_copulaGridPoint, Fin.val_castSucc, hu1]
      exact (div_le_one hm).mpr (Nat.cast_le.mpr (Nat.sub_le m 1))
    · rw [show (⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ : Fin m).succ = Fin.last m from
        Fin.ext (Nat.sub_add_cancel (NeZero.pos m)), copulaGridPoint_last, Icc.coe_one, hu1]
  · have hn_le := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (unitInterval.nonneg u))
    have hn_lt1 := Nat.lt_floor_add_one ((m : ℝ) * u)
    have hmu : (⌊(m : ℝ) * u⌋₊ : ℝ) < m :=
      hn_le.trans_lt (by simpa using mul_lt_mul_of_pos_left hu1 hm)
    refine ⟨⟨⌊(m : ℝ) * u⌋₊, by exact_mod_cast hmu⟩, ?_, ?_⟩ <;>
      simp only [coe_copulaGridPoint, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    exacts [(div_le_iff₀ hm).mpr (by linarith), (le_div_iff₀ hm).mpr (by linarith)]

private lemma cellCoverage_affine_on_cell (m : ℕ) [NeZero m] (k : Fin m) (u : unitInterval)
    (hk0 : (copulaGridPoint m k.castSucc : ℝ) ≤ u)
    (hk1 : (u : ℝ) ≤ copulaGridPoint m k.succ) (i : Fin m) :
    let α : ℝ := (m : ℝ) * u - k
    (cellCoverage m i u : ℝ) = (1 - α) * (cellCoverage m i (copulaGridPoint m k.castSucc) : ℝ) +
      α * (cellCoverage m i (copulaGridPoint m k.succ) : ℝ) := by
  intro α; have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [coe_copulaGridPoint, Fin.val_castSucc, div_le_iff₀ hm] at hk0
  rw [coe_copulaGridPoint, Fin.val_succ, Nat.cast_add, Nat.cast_one, le_div_iff₀ hm] at hk1
  rw [cellCoverage_copulaGridPoint, cellCoverage_copulaGridPoint, coe_cellCoverage]
  rcases lt_trichotomy (i : ℕ) (k : ℕ) with hik | hik | hik
  · have hik' : (i : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hik
    simp only [Fin.val_castSucc, Fin.val_succ, hik, hik.trans (Nat.lt_succ_self _), ↓reduceIte,
      Icc.coe_one]; rw [Set.projIcc_of_right_le zero_le_one (by linarith)]; dsimp [α]; ring
  · simp only [Fin.val_castSucc, Fin.val_succ, hik, Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte,
      Icc.coe_zero, Icc.coe_one]
    rw [show (Set.projIcc 0 1 zero_le_one ((m : ℝ) * u - (k : ℕ)) : ℝ) = α from
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)]; ring
  · have hik' : (k : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hik
    simp only [(by rw [Fin.val_castSucc]; omega : ¬ (i : ℕ) < (k.castSucc : ℕ)),
      (by rw [Fin.val_succ]; omega : ¬ (i : ℕ) < (k.succ : ℕ)), ↓reduceIte, Icc.coe_zero]
    rw [Set.projIcc_of_le_left zero_le_one (by linarith)]; dsimp [α]; ring

private lemma checkerboardFun_sub_indep_affine (m : ℕ) [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) (u v : unitInterval) :
    ∃ (p₁ p₂ q₁ q₂ : Fin (m + 1)) (α β : ℝ), α ∈ Set.Icc (0 : ℝ) 1 ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧
      checkerboardFun A u v - (u : ℝ) * v =
        (1 - α) * ((1 - β) * (checkerboardFun A (copulaGridPoint m p₁) (copulaGridPoint m q₁) -
            (copulaGridPoint m p₁ : ℝ) * copulaGridPoint m q₁) +
          β * (checkerboardFun A (copulaGridPoint m p₁) (copulaGridPoint m q₂) -
            (copulaGridPoint m p₁ : ℝ) * copulaGridPoint m q₂)) +
        α * ((1 - β) * (checkerboardFun A (copulaGridPoint m p₂) (copulaGridPoint m q₁) -
            (copulaGridPoint m p₂ : ℝ) * copulaGridPoint m q₁) +
          β * (checkerboardFun A (copulaGridPoint m p₂) (copulaGridPoint m q₂) -
            (copulaGridPoint m p₂ : ℝ) * copulaGridPoint m q₂)) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  obtain ⟨k, hk0, hk1⟩ := exists_cell_copulaGridPoint m u
  obtain ⟨l, hl0, hl1⟩ := exists_cell_copulaGridPoint m v
  have hmem (z : unitInterval) (r : Fin m) (h0 : (copulaGridPoint m r.castSucc : ℝ) ≤ z)
      (h1 : (z : ℝ) ≤ copulaGridPoint m r.succ) : (m : ℝ) * z - r ∈ Set.Icc (0 : ℝ) 1 ∧
        (z : ℝ) = (1 - ((m : ℝ) * z - r)) * (copulaGridPoint m r.castSucc : ℝ) +
          ((m : ℝ) * z - r) * (copulaGridPoint m r.succ : ℝ) := by
    rw [coe_copulaGridPoint, Fin.val_castSucc, div_le_iff₀ hm] at h0
    rw [coe_copulaGridPoint, Fin.val_succ, Nat.cast_add, Nat.cast_one, le_div_iff₀ hm] at h1
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    simp only [coe_copulaGridPoint, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hm.ne']; ring
  obtain ⟨hα, hu_eq⟩ := hmem u k hk0 hk1; obtain ⟨hβ, hv_eq⟩ := hmem v l hl0 hl1
  let α := (m : ℝ) * u - k; let β := (m : ℝ) * v - l; let g := copulaGridPoint m
  let x (p : Fin (m + 1)) (i : Fin m) : ℝ := cellCoverage m i (g p)
  let y (q : Fin (m + 1)) (j : Fin m) : ℝ := cellCoverage m j (g q)
  have hrow (i j : Fin m) : A i j * (cellCoverage m i u : ℝ) * (cellCoverage m j v : ℝ) =
      (1 - α) * ((1 - β) * (A i j * x k.castSucc i * y l.castSucc j) +
        β * (A i j * x k.castSucc i * y l.succ j)) +
      α * ((1 - β) * (A i j * x k.succ i * y l.castSucc j) +
        β * (A i j * x k.succ i * y l.succ j)) := by
    rw [cellCoverage_affine_on_cell m k u hk0 hk1, cellCoverage_affine_on_cell m l v hl0 hl1]
    dsimp only [α, β, x, y, g]; ring
  have hcb : checkerboardFun A u v =
      (1 - α) * ((1 - β) * checkerboardFun A (g k.castSucc) (g l.castSucc) +
        β * checkerboardFun A (g k.castSucc) (g l.succ)) +
      α * ((1 - β) * checkerboardFun A (g k.succ) (g l.castSucc) +
        β * checkerboardFun A (g k.succ) (g l.succ)) := by
    simp only [checkerboardFun_def]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hrow i j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  refine ⟨k.castSucc, k.succ, l.castSucc, l.succ, α, β, hα, hβ, ?_⟩
  rw [hcb, hu_eq, hv_eq]; dsimp only [α, β, g]; ring

private lemma coe_cellCoverage_grid {m : ℕ} [NeZero m] (i : Fin m) (p : Fin (m + 1)) :
    (cellCoverage m i (copulaGridPoint m p) : ℝ) = if (i : ℕ) < (p : ℕ) then 1 else 0 := by
  rw [cellCoverage_copulaGridPoint]; split_ifs <;> simp

private lemma checkerboardFun3_grid (A : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 4) :
    checkerboardFun A (copulaGridPoint 3 p) (copulaGridPoint 3 q) =
      ∑ i : Fin 3, if (i : ℕ) < (p : ℕ) then
        (∑ j : Fin 3, if (j : ℕ) < (q : ℕ) then A i j else 0) else 0 := by
  rw [checkerboardFun_def]; simp_rw [coe_cellCoverage_grid]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : (i : ℕ) < (p : ℕ) <;> simp [hi]

private lemma checkerboard3_cdf_val {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCheckerboardWeightMatrix A) (p q : Fin 4) {x y v : ℝ}
    (hx : x = (p : ℝ) / 3) (hy : y = (q : ℝ) / 3) (hv : (∑ i : Fin 3, if (i : ℕ) < (p : ℕ) then
      (∑ j : Fin 3, if (j : ℕ) < (q : ℕ) then A i j else 0) else 0) = v) :
    (Copula.checkerboardOfMatrix A hA).cdf x y = v := by
  rw [hx, hy, ← show (copulaGridPoint 3 p : ℝ) = (p : ℝ) / 3 by simp,
    ← show (copulaGridPoint 3 q : ℝ) = (q : ℝ) / 3 by simp, Copula.cdf_coe,
    Copula.checkerboardOfMatrix_apply, checkerboardFun3_grid, hv]

private lemma checkerboard3_quadrant_sign {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCheckerboardWeightMatrix A) (s : ℝ)
    (hgrid : ∀ p q : Fin 4, p = 1 ∨ p = 2 → q = 1 ∨ q = 2 →
      0 ≤ s * (checkerboardFun A (copulaGridPoint 3 p) (copulaGridPoint 3 q) -
        (copulaGridPoint 3 p : ℝ) * copulaGridPoint 3 q)) :
    ∀ u v : unitInterval, 0 ≤ s * (checkerboardFun A u v - (u : ℝ) * v) := by
  let C := Copula.checkerboardOfMatrix A hA
  let d (p q : Fin 4) : ℝ := s * (checkerboardFun A (copulaGridPoint 3 p)
    (copulaGridPoint 3 q) - (copulaGridPoint 3 p : ℝ) * copulaGridPoint 3 q)
  have h0 : copulaGridPoint 3 ⟨0, by decide⟩ = 0 := copulaGridPoint_zero 3
  have h3 : copulaGridPoint 3 ⟨3, by decide⟩ = 1 := copulaGridPoint_last 3
  have hall (p q : Fin 4) : 0 ≤ d p q := by
    have hbd (h : C (copulaGridPoint 3 p) (copulaGridPoint 3 q) =
        (copulaGridPoint 3 p : ℝ) * copulaGridPoint 3 q) : 0 ≤ d p q := by
      dsimp only [d, C]; rw [← Copula.checkerboardOfMatrix_apply A hA, h, sub_self, mul_zero]
    fin_cases p <;> fin_cases q <;> first
    | exact hbd (by rw [h0, C.zero_left, Icc.coe_zero, zero_mul])
    | exact hbd (by rw [h0, C.zero_right, Icc.coe_zero, mul_zero])
    | exact hbd (by rw [h3, C.one_left, Icc.coe_one, one_mul])
    | exact hbd (by rw [h3, C.one_right, Icc.coe_one, mul_one])
    | exact hgrid _ _ (by decide) (by decide)
  intro u v; obtain ⟨p₁, p₂, q₁, q₂, α, β, hα, hβ, heq⟩ := checkerboardFun_sub_indep_affine 3 A u v
  rw [show s * (checkerboardFun A u v - (u : ℝ) * v) =
      (1 - α) * ((1 - β) * d p₁ q₁ + β * d p₁ q₂) + α * ((1 - β) * d p₂ q₁ + β * d p₂ q₂) by
    rw [heq]; dsimp [d]; ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (add_nonneg (mul_nonneg (sub_nonneg.mpr hβ.2)
    (hall p₁ q₁)) (mul_nonneg hβ.1 (hall p₁ q₂)))) (mul_nonneg hα.1 (add_nonneg (mul_nonneg
    (sub_nonneg.mpr hβ.2) (hall p₂ q₁)) (mul_nonneg hβ.1 (hall p₂ q₂))))

/-- `pqdCounterexampleCopula.measure` is positively quadrant dependent (`IsPosQuadrantDep` and
`IsPosQuadrantDepFun Prod.fst Prod.snd`). -/
theorem isPosQuadrantDep_pqdCounterexample :
    Copula.indep ≤ pqdCounterexampleCopula ∧ IsPosQuadrantDep pqdCounterexampleCopula.measure ∧
    IsPosQuadrantDepFun Prod.fst Prod.snd pqdCounterexampleCopula.measure := by
  have hle : Copula.indep ≤ pqdCounterexampleCopula := fun u v ↦ by
    rw [Copula.indep_apply, pqdCounterexampleCopula_apply, ← sub_nonneg]
    simpa only [one_mul] using checkerboard3_quadrant_sign
      isCheckerboardWeightMatrix_pqdCounterexampleMatrix 1 (fun p q hp hq ↦ by
        rw [one_mul, checkerboardFun3_grid]
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
          simp [Fin.sum_univ_three] <;> norm_num) u v
  have hpqd : IsPosQuadrantDep pqdCounterexampleCopula.measure :=
    isPosQuadrantDep_iff_indep_le_sklarCopula.mpr
      (by rwa [pqdCounterexampleCopula.sklarCopula_measure])
  exact ⟨hle, hpqd, isPosQuadrantDep_iff_fst_snd.mp hpqd⟩

/-- `nqdCounterexampleCopula.measure` is negatively quadrant dependent (`IsNegQuadrantDep` and
`IsNegQuadrantDepFun Prod.fst Prod.snd`). -/
theorem isNegQuadrantDep_nqdCounterexample :
    nqdCounterexampleCopula ≤ Copula.indep ∧ IsNegQuadrantDep nqdCounterexampleCopula.measure ∧
    IsNegQuadrantDepFun Prod.fst Prod.snd nqdCounterexampleCopula.measure := by
  have hle : nqdCounterexampleCopula ≤ Copula.indep := fun u v ↦ by
    rw [Copula.indep_apply, nqdCounterexampleCopula_apply, ← sub_nonpos]
    have hnn := checkerboard3_quadrant_sign
      isCheckerboardWeightMatrix_nqdCounterexampleMatrix (-1) (fun p q hp hq ↦ by
        rw [neg_one_mul, neg_sub, sub_nonneg, checkerboardFun3_grid]
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
          simp [Fin.sum_univ_three] <;> norm_num) u v
    linarith
  have hnqd : IsNegQuadrantDep nqdCounterexampleCopula.measure :=
    isNegQuadrantDep_iff_sklarCopula_le_indep.mpr
      (by rwa [nqdCounterexampleCopula.sklarCopula_measure])
  exact ⟨hle, hnqd, isNegQuadrantDep_iff_fst_snd.mp hnqd⟩

private lemma rvCte_fst_copulaMeasure (C : Copula) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    rvCte C.measure s Prod.fst = (1 + s) / 2 := by
  have hint_fst : Integrable Prod.fst C.measure := Integrable.of_bound
    measurable_fst.aestronglyMeasurable 1 (C.ae_mem_Icc_measure.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hp.1.1]; exact hp.1.2)
  have hmap : C.measure.map Prod.fst = unitUniformMeasure := C.fst_measure
  rw [rvCte_eq_inv_one_sub_mul_integral_quantile hint_fst (hmap ▸ inferInstance) hs, hmap,
    show (∫ u in Set.Ioo s 1, unitUniformMeasure.quantile u) = ∫ u in s..1, u by
      rw [intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
        quantile_unitUniformMeasure ⟨hs.1.trans hu.1, hu.2⟩, integral_id]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'; field_simp [h1s]; ring

private lemma checkerboard3_cdf_hasDerivAt {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCheckerboardWeightMatrix A) (k : Fin 3) {t x : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Ioo ((k : ℝ) / 3) (((k : ℝ) + 1) / 3)) :
    let t' : unitInterval := ⟨t, ht.1.le, ht.2.le⟩
    HasDerivAt (fun z ↦ (Copula.checkerboardOfMatrix A hA).cdf z t)
      (3 * ∑ j : Fin 3, A k j * (cellCoverage 3 j t' : ℝ)) x := by
  intro t'; let row (i : Fin 3) : ℝ := ∑ j : Fin 3, A i j * (cellCoverage 3 j t' : ℝ)
  let c₀ : ℝ := ∑ i : Fin 3, if (i : ℕ) < (k : ℕ) then row i else 0
  refine ((((hasDerivAt_id' x).const_mul (3 : ℝ)).sub_const (k : ℝ) |>.mul_const (row k)
    |>.const_add c₀).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  have hz1 : (k : ℝ) < 3 * z := by linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hz.1]
  have hz2 : 3 * z < (k : ℝ) + 1 := by linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hz.2]
  have hk3 : (k : ℝ) + 1 ≤ 3 := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by linarith⟩
  rw [Copula.cdf_of_mem_Icc _ hz_mem ⟨ht.1.le, ht.2.le⟩, Copula.checkerboardOfMatrix_apply,
    checkerboardFun_def]
  have hcov (i : Fin 3) : (cellCoverage 3 i ⟨z, hz_mem⟩ : ℝ) =
      (if (i : ℕ) < (k : ℕ) then (1 : ℝ) else 0) + (if i = k then (3 * z - k) else 0) := by
    rw [coe_cellCoverage]; change (Set.projIcc 0 1 zero_le_one ((3 : ℝ) * z - (i : ℕ)) : ℝ) = _
    rcases lt_trichotomy (i : ℕ) (k : ℕ) with hik | hik | hik
    · have hik' : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hik
      simp only [hik, Fin.ne_of_val_ne hik.ne, ↓reduceIte, add_zero]
      rw [Set.projIcc_of_right_le zero_le_one (by linarith)]
    · simp only [Fin.ext hik, Nat.lt_irrefl, ↓reduceIte, zero_add]
      rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
    · have hik' : (k : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hik
      simp only [not_lt_of_gt hik, Fin.ne_of_val_ne hik.ne', ↓reduceIte, add_zero]
      rw [Set.projIcc_of_le_left zero_le_one (by linarith)]
  have hs (i : Fin 3) : (∑ j : Fin 3, A i j * ((if (i : ℕ) < (k : ℕ) then (1 : ℝ) else 0) +
        (if i = k then 3 * z - k else 0)) * (cellCoverage 3 j t' : ℝ)) =
      (if (i : ℕ) < (k : ℕ) then row i else 0) + (if i = k then (3 * z - k) * row i else 0) := by
    by_cases h1 : (i : ℕ) < (k : ℕ) <;> by_cases h2 : i = k
    · subst h2; exact absurd h1 (lt_irrefl _)
    · simp only [ite_eq_left h1, ite_eq_right h2, add_zero, mul_one, row]
    · simp only [ite_eq_right h1, ite_eq_left h2, zero_add, row, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [ite_eq_right h1, ite_eq_right h2, add_zero, mul_zero, zero_mul,
        Finset.sum_const_zero]
  simp_rw [hcov]; rw [Finset.sum_congr rfl fun i _ ↦ hs i, Finset.sum_add_distrib]
  have hk : (∑ i : Fin 3, if i = k then (3 * z - k) * row i else 0) = (3 * z - k) * row k := by simp
  rw [hk]

private lemma ccte_checkerboard3_one_third_eval {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCheckerboardWeightMatrix A) (t : ℝ) (q : Fin 4) (ht_eq : t = (q : ℝ) / 3)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) {val_cdf val_surv val_ccte : ℝ}
    (hval_cdf : (∑ i : Fin 3, if (i : ℕ) < 1 then
      (∑ j : Fin 3, if (j : ℕ) < (q : ℕ) then A i j else 0) else 0) = val_cdf)
    (hsurv_eq : 1 - 1 / 3 - t + val_cdf = val_surv) (hsurv_pos : 0 < val_surv)
    (hval : ((1 / 6 : ℝ) * (1 - 3 * ∑ j : Fin 3, if (j : ℕ) < (q : ℕ) then A 1 j else 0) +
      (5 / 18 : ℝ) * (1 - 3 * ∑ j : Fin 3, if (j : ℕ) < (q : ℕ) then A 2 j else 0)) /
        val_surv = val_ccte) :
    copulaCondTailExpFun (Copula.checkerboardOfMatrix A hA).measure (1 / 3) t
        Prod.fst Prod.snd = val_ccte ∧
    rvCte (Copula.checkerboardOfMatrix A hA).measure (1 / 3) Prod.fst = 2 / 3 := by
  let C := Copula.checkerboardOfMatrix A hA; let t' : unitInterval := ⟨t, ht.1.le, ht.2.le⟩
  have ht'_eq : t' = copulaGridPoint 3 q := Subtype.ext (by simp [t', ht_eq])
  have hint_fst : Integrable Prod.fst C.measure := Integrable.of_bound
    measurable_fst.aestronglyMeasurable 1 (C.ae_mem_Icc_measure.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hp.1.1]; exact hp.1.2)
  have hmap₁ : C.measure.map Prod.fst = unitUniformMeasure := C.fst_measure
  have hmap₂ : C.measure.map Prod.snd = unitUniformMeasure := C.snd_measure
  have hC : ∀ x y : ℝ, jointCdf (C.measure.map fun p : ℝ × ℝ ↦ (p.1, p.2)) x y =
      C.cdf (cdf (C.measure.map Prod.fst) x) (cdf (C.measure.map Prod.snd) y) := fun x y ↦ by
    rw [show (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id from rfl, Measure.map_id, hmap₁, hmap₂,
      C.jointCdf_measure, copula_cdf_unitUniform_both]
  have hsurv : C.survival.cdf (1 - 1 / 3) (1 - t) = val_surv := by
    rw [copula_survival_cdf_one_sub _ ⟨by norm_num, by norm_num⟩ (Set.Ioo_subset_Icc_self ht),
      checkerboard3_cdf_val _ 1 q (by norm_num) ht_eq hval_cdf, hsurv_eq]
  let w : Fin 3 → ℝ := fun k ↦ 3 * ∑ j : Fin 3, A k j * (cellCoverage 3 j t' : ℝ)
  let Cu : ℝ → ℝ := fun u ↦ if u < 1 / 3 then w 0 else if u < 2 / 3 then w 1 else w 2
  have hsing (r : ℝ) : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1), u ≠ r :=
    ae_iff.mpr (measure_mono_null (fun u hu ↦ by simpa using hu) (measure_singleton r))
  have hderiv : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      HasDerivAt (fun x ↦ C.cdf x t) (Cu u) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hsing (1 / 3), hsing (2 / 3)] with u hu h1 h2
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · simp only [Cu, h1, ↓reduceIte]
      exact checkerboard3_cdf_hasDerivAt hA 0 ht ⟨by simp; linarith [hu.1], by simp; linarith⟩
    · rcases lt_or_gt_of_ne h2 with h2 | h2
      · simp only [Cu, not_lt_of_gt h1, h2, ↓reduceIte]
        exact checkerboard3_cdf_hasDerivAt hA 1 ht ⟨by simp; linarith, by simp; linarith⟩
      · simp only [Cu, not_lt_of_gt h1, not_lt_of_gt h2, ↓reduceIte]
        exact checkerboard3_cdf_hasDerivAt hA 2 ht
          ⟨by norm_num; linarith, by norm_num; linarith [hu.2]⟩
  have hsplit_ae : (Set.Ioo (1 / 3 : ℝ) 1 : Set ℝ) =ᵐ[volume]
      Set.Ioo (1 / 3 : ℝ) (2 / 3) ∪ Set.Ioo (2 / 3 : ℝ) 1 := ae_iff.mpr (measure_mono_null
    (t := {(2 / 3 : ℝ)}) (fun u hu ↦ by by_contra hne; exact hu ⟨fun ⟨h1, h2⟩ ↦
      (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩), fun h ↦ h.elim
      (fun ⟨h1, _⟩ ↦ ⟨h1, by linarith⟩) (fun ⟨_, h2⟩ ↦ ⟨by linarith, h2⟩)⟩) (measure_singleton _))
  have hw_eq (k : Fin 3) : 1 - w k =
      1 - 3 * ∑ j : Fin 3, if (j : ℕ) < (q : ℕ) then A k j else 0 := by
    simp only [w, ht'_eq, coe_cellCoverage_grid, mul_ite, mul_one, mul_zero]
  have hc (a b c : ℝ) (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
      (heq : ∀ u ∈ Set.Ioo a b, 1 - Cu u = c) :
      IntegrableOn (fun u ↦ (C.measure.map Prod.fst).quantile u * (1 - Cu u)) (Set.Ioo a b) ∧
      (∫ u in Set.Ioo a b, (C.measure.map Prod.fst).quantile u * (1 - Cu u)) =
        c * ((b ^ 2 - a ^ 2) / 2) := by
    have h : Set.EqOn (fun u ↦ (C.measure.map Prod.fst).quantile u * (1 - Cu u)) (fun u ↦ u * c)
        (Set.Ioo a b) := fun u hu ↦ by
      dsimp only; rw [hmap₁, quantile_unitUniformMeasure ⟨lt_of_le_of_lt h0 hu.1, hu.2.trans_le hb⟩,
        heq u hu]
    refine ⟨((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self).congr_fun h.symm measurableSet_Ioo, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioo h, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const, integral_id]; ring
  obtain ⟨hi1, hint1⟩ := hc (1 / 3) (2 / 3) (1 - w 1) (by norm_num) (by norm_num) (by norm_num)
    fun u hu ↦ by simp only [Cu, not_lt_of_gt hu.1, hu.2, ↓reduceIte]
  obtain ⟨hi2, hint2⟩ := hc (2 / 3) 1 (1 - w 2) (by norm_num) (by norm_num) le_rfl fun u hu ↦ by
    simp only [Cu, (by linarith [hu.1] : ¬ u < 1 / 3), not_lt_of_gt hu.1, ↓reduceIte]
  have hdisj : Disjoint (Set.Ioo (1 / 3 : ℝ) (2 / 3)) (Set.Ioo (2 / 3 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
  refine ⟨?_, by rw [rvCte_fst_copulaMeasure _ ⟨by norm_num, by norm_num⟩]; norm_num⟩
  rw [copulaCondTailExpFun_eq_integral_deriv hint_fst measurable_snd.aemeasurable
    (hmap₁ ▸ inferInstance) (hmap₂ ▸ inferInstance) ⟨by norm_num, by norm_num⟩ ht hC
    (hsurv.symm ▸ hsurv_pos) hderiv, setIntegral_congr_set hsplit_ae,
    setIntegral_union hdisj measurableSet_Ioo hi1 hi2,
    hint1, hint2, hw_eq 1, hw_eq 2, hsurv, ← hval]; ring

private lemma checkerboard3_thirds_values {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCheckerboardWeightMatrix A) {v1 v2 : ℝ} (hv1 : (∑ i : Fin 3, if (i : ℕ) < 1 then
      (∑ j : Fin 3, if (j : ℕ) < 2 then A i j else 0) else 0) = v1)
    (hv2 : (∑ i : Fin 3, if (i : ℕ) < 2 then
      (∑ j : Fin 3, if (j : ℕ) < 2 then A i j else 0) else 0) = v2) :
    let C := Copula.checkerboardOfMatrix A hA
    C.cdf (1 / 3) (2 / 3) = v1 ∧ C.cdf (2 / 3) (2 / 3) = v2 ∧ C.cdf 1 (2 / 3) = 2 / 3 ∧
    C.survival.cdf (1 - 1 / 3) (1 - 2 / 3) / (1 - 1 / 3) = 3 * v1 / 2 ∧
    C.survival.cdf (1 - 2 / 3) (1 - 2 / 3) / (1 - 2 / 3) = 3 * v2 - 1 := by
  intro C
  have h13 := checkerboard3_cdf_val hA 1 2 (x := 1 / 3) (y := 2 / 3) (by norm_num) (by norm_num) hv1
  have h23 := checkerboard3_cdf_val hA 2 2 (x := 2 / 3) (y := 2 / 3) (by norm_num) (by norm_num) hv2
  have h1 : C.cdf 1 (2 / 3) = 2 / 3 := by
    rw [C.cdf_of_one_le_left le_rfl, Set.projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩]
  refine ⟨h13, h23, h1, ?_, ?_⟩ <;>
    rw [copula_survival_cdf_one_sub _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩]
  exacts [by rw [h13]; ring, by rw [h23]; ring]

/-- **Erratum 2 counterexample (PQD)**: for `pqdCounterexampleCopula.measure` at
`s = 1 / 3 < 2 / 3 = t`, `(Prod.fst, Prod.snd)` is positively quadrant dependent, yet
`CCTE = 11 / 18 < 2 / 3 = CTE`. -/
theorem pqdCounterexample_ccte_lt_cte :
    copulaCondTailExpFun pqdCounterexampleCopula.measure (1 / 3) (2 / 3) Prod.fst Prod.snd =
      11 / 18 ∧ rvCte pqdCounterexampleCopula.measure (1 / 3) Prod.fst = 2 / 3 ∧
    copulaCondTailExpFun pqdCounterexampleCopula.measure (1 / 3) (2 / 3) Prod.fst Prod.snd <
      rvCte pqdCounterexampleCopula.measure (1 / 3) Prod.fst := by
  have hev := ccte_checkerboard3_one_third_eval isCheckerboardWeightMatrix_pqdCounterexampleMatrix
    (2 / 3) 2 (by norm_num) ⟨by norm_num, by norm_num⟩
    (val_cdf := 1 / 3) (val_surv := 1 / 3) (val_ccte := 11 / 18)
    (by simp [Fin.sum_univ_three]; norm_num) (by norm_num) (by norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)
  rw [← pqdCounterexampleCopula_def] at hev; exact ⟨hev.1, hev.2, by linarith⟩

/-- `pqdCounterexampleCopula` violates both slice-concavity (`ConcaveOn`) and right-tail
increasingness (`MonotoneOn`) on `[1 / 3, 1)` at `t = 2 / 3`, explaining why `CCTE < CTE` can
occur despite PQD. -/
theorem not_concaveOn_and_not_rti_pqdCounterexample :
    ¬ ConcaveOn ℝ (Set.Icc (1 / 3 : ℝ) 1) (fun u ↦ pqdCounterexampleCopula.cdf u (2 / 3)) ∧
    ¬ MonotoneOn (fun u ↦ pqdCounterexampleCopula.survival.cdf (1 - u) (1 - 2 / 3) / (1 - u))
        (Set.Ico (1 / 3 : ℝ) 1) := by
  obtain ⟨h13, h23, h1, hs1, hs2⟩ := checkerboard3_thirds_values
    isCheckerboardWeightMatrix_pqdCounterexampleMatrix (v1 := 1 / 3) (v2 := 4 / 9)
    (by simp [Fin.sum_univ_three]; norm_num) (by simp [Fin.sum_univ_three]; norm_num)
  rw [← pqdCounterexampleCopula_def] at h13 h23 h1 hs1 hs2
  refine ⟨fun hconc ↦ ?_, fun hmono ↦ ?_⟩
  · have hi := hconc.2 (show (1 / 3 : ℝ) ∈ Set.Icc (1 / 3) 1 by norm_num)
      (show (1 : ℝ) ∈ Set.Icc (1 / 3) 1 by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul,
      show (1 / 2 : ℝ) * (1 / 3) + (1 / 2 : ℝ) * 1 = 2 / 3 by norm_num, h13, h23, h1] at hi
    linarith
  · have hi := hmono (show (1 / 3 : ℝ) ∈ Set.Ico (1 / 3) 1 by norm_num)
      (show (2 / 3 : ℝ) ∈ Set.Ico (1 / 3) 1 by norm_num) (by norm_num)
    dsimp only at hi; linarith

/-- **Erratum 2 counterexample (NQD, `s < t`)**: for `nqdCounterexampleCopula.measure` at
`s = 1 / 3 < 2 / 3 = t`, `(Prod.fst, Prod.snd)` is negatively quadrant dependent, yet
`CCTE = 5 / 6 > 2 / 3 = CTE`. -/
theorem cte_lt_nqdCounterexample_ccte_lt :
    copulaCondTailExpFun nqdCounterexampleCopula.measure (1 / 3) (2 / 3) Prod.fst Prod.snd =
      5 / 6 ∧ rvCte nqdCounterexampleCopula.measure (1 / 3) Prod.fst = 2 / 3 ∧
    rvCte nqdCounterexampleCopula.measure (1 / 3) Prod.fst <
      copulaCondTailExpFun nqdCounterexampleCopula.measure (1 / 3) (2 / 3) Prod.fst Prod.snd := by
  have hev := ccte_checkerboard3_one_third_eval isCheckerboardWeightMatrix_nqdCounterexampleMatrix
    (2 / 3) 2 (by norm_num) ⟨by norm_num, by norm_num⟩
    (val_cdf := 1 / 9) (val_surv := 1 / 9) (val_ccte := 5 / 6)
    (by simp [Fin.sum_univ_three]) (by norm_num) (by norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)
  rw [← nqdCounterexampleCopula_def] at hev; exact ⟨hev.1, hev.2, by linarith⟩

/-- **Erratum 2 counterexample (NQD, `s = t`)**: even along the diagonal `s = t = 1 / 3`,
`nqdCounterexampleCopula.measure` satisfies `CCTE = 13 / 18 > 2 / 3 = CTE`. -/
theorem cte_lt_nqdCounterexample_ccte_diag :
    copulaCondTailExpFun nqdCounterexampleCopula.measure (1 / 3) (1 / 3) Prod.fst Prod.snd =
      13 / 18 ∧ rvCte nqdCounterexampleCopula.measure (1 / 3) Prod.fst = 2 / 3 ∧
    rvCte nqdCounterexampleCopula.measure (1 / 3) Prod.fst <
      copulaCondTailExpFun nqdCounterexampleCopula.measure (1 / 3) (1 / 3) Prod.fst Prod.snd := by
  have hev := ccte_checkerboard3_one_third_eval isCheckerboardWeightMatrix_nqdCounterexampleMatrix
    (1 / 3) 1 (by norm_num) ⟨by norm_num, by norm_num⟩
    (val_cdf := 0) (val_surv := 1 / 3) (val_ccte := 13 / 18)
    (by simp) (by norm_num) (by norm_num) (by simp; norm_num)
  rw [← nqdCounterexampleCopula_def] at hev; exact ⟨hev.1, hev.2, by linarith⟩

/-- `nqdCounterexampleCopula` violates slice-convexity (`ConvexOn`) and antitone survival ratios on
`[1 / 3, 1)` at `t = 2 / 3`. -/
theorem not_convexOn_and_not_antitone_nqdCounterexample :
    ¬ ConvexOn ℝ (Set.Icc (1 / 3 : ℝ) 1) (fun u ↦ nqdCounterexampleCopula.cdf u (2 / 3)) ∧
    ¬ AntitoneOn (fun u ↦ nqdCounterexampleCopula.survival.cdf (1 - u) (1 - 2 / 3) / (1 - u))
        (Set.Ico (1 / 3 : ℝ) 1) := by
  obtain ⟨h13, h23, h1, hs1, hs2⟩ := checkerboard3_thirds_values
    isCheckerboardWeightMatrix_nqdCounterexampleMatrix (v1 := 1 / 9) (v2 := 4 / 9)
    (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three]; norm_num)
  rw [← nqdCounterexampleCopula_def] at h13 h23 h1 hs1 hs2
  refine ⟨fun hconv ↦ ?_, fun hanti ↦ ?_⟩
  · have hi := hconv.2 (show (1 / 3 : ℝ) ∈ Set.Icc (1 / 3) 1 by norm_num)
      (show (1 : ℝ) ∈ Set.Icc (1 / 3) 1 by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul,
      show (1 / 2 : ℝ) * (1 / 3) + (1 / 2 : ℝ) * 1 = 2 / 3 by norm_num, h13, h23, h1] at hi
    linarith
  · have hi := hanti (show (1 / 3 : ℝ) ∈ Set.Ico (1 / 3) 1 by norm_num)
      (show (2 / 3 : ℝ) ∈ Set.Ico (1 / 3) 1 by norm_num) (by norm_num)
    dsimp only at hi; linarith

/-- **Sharp CTE–CCTE ordering repairs (Erratum 2)**: `CTE ≤ CCTE` holds under RTI or
slice-concavity of `u ↦ C(u, t)` on `[s, 1]`, and `CCTE ≤ CTE` holds under antitone survival ratios
or slice-convexity of `u ↦ C(u, t)` on `[s, 1]`. -/
theorem ccte_cte_sharp_repairs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hno₁ : NullSingletonClass (P.map X₁)) (hno₂ : NullSingletonClass (P.map X₂))
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) (hsurv : 0 < C.survival.cdf (1 - s) (1 - t)) :
    ((MonotoneOn (fun u ↦ C.survival.cdf (1 - u) (1 - t) / (1 - u)) (Set.Ico s 1) ∨
        ConcaveOn ℝ (Set.Icc s 1) (fun u ↦ C.cdf u t)) →
      rvCte P s X₁ ≤ copulaCondTailExpFun P s t X₁ X₂) ∧
    ((AntitoneOn (fun u ↦ C.survival.cdf (1 - u) (1 - t) / (1 - u)) (Set.Ico s 1) ∨
        ConvexOn ℝ (Set.Icc s 1) (fun u ↦ C.cdf u t)) →
      copulaCondTailExpFun P s t X₁ X₂ ≤ rvCte P s X₁) :=
  ⟨fun h ↦ h.elim (rvCte_le_copulaCondTailExpFun_of_rti hX₁ hX₂ hno₁ hno₂ hs ht hC hsurv)
      (rvCte_le_copulaCondTailExpFun_of_concaveOn hX₁ hX₂ hno₁ hno₂ hs ht hC hsurv),
    fun h ↦ h.elim (copulaCondTailExpFun_le_rvCte_of_antitone hX₁ hX₂ hno₁ hno₂ hs ht hC hsurv)
      (copulaCondTailExpFun_le_rvCte_of_convexOn hX₁ hX₂ hno₁ hno₂ hs ht hC hsurv)⟩

/-! ### 3. Erratum 3 (`CCTE-rev2014.tex` L359–361): Unrestricted 2D Tail Limits -/

private lemma tendsto_inv_add_two_atTop :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)).congr fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring

private lemma tendsto_half_inv_add_two_atTop :
    Tendsto (fun n : ℕ ↦ 1 / (2 * ((n : ℝ) + 2))) atTop (𝓝 (0 : ℝ)) := by
  simpa only [zero_div] using (tendsto_inv_add_two_atTop.div_const 2).congr
    fun n ↦ by rw [div_div, mul_comm]

private lemma inv_add_two_mem_Ioo (c : ℝ) (hc : 1 ≤ c) (n : ℕ) :
    1 / (c * ((n : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨div_pos one_pos (by nlinarith), (one_div_le_one_div_of_le (by norm_num)
    (by nlinarith : (2 : ℝ) ≤ c * ((n : ℝ) + 2))).trans_lt (by norm_num)⟩

private lemma not_tendsto_of_two_seqs {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    {a b : ℕ → ℝ × ℝ} (ha : Tendsto a atTop (𝓝 z)) (hb : Tendsto b atTop (𝓝 z))
    (haS : ∀ n, a n ∈ S) (hbS : ∀ n, b n ∈ S)
    (hfa : f ∘ a = fun _ ↦ (1 : ℝ)) (hfb : f ∘ b = fun _ ↦ (1 / 2 : ℝ)) :
    ¬ ∃ L : ℝ, Tendsto f (𝓝[S] z) (𝓝 L) := by
  rintro ⟨L, hL⟩
  linarith [tendsto_nhds_unique (hL.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ha (.of_forall haS))) (hfa ▸ tendsto_const_nhds),
    tendsto_nhds_unique (hL.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hb (.of_forall hbS))) (hfb ▸ tendsto_const_nhds)]

/-- **Erratum 3 counterexample (upper tail)**: the unrestricted bivariate limit of
`tildeLambdaU Copula.frechetUpper u v` as `(u, v) → (1, 1)` within `(0, 1)²` does not exist. -/
theorem not_exists_tendsto_tildeLambdaU_frechetUpper :
    ¬ ∃ L : ℝ, Tendsto (fun p : ℝ × ℝ ↦ tildeLambdaU Copula.frechetUpper
          (Set.projIcc 0 1 zero_le_one p.1) (Set.projIcc 0 1 zero_le_one p.2))
      (𝓝[Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1] (1, 1)) (𝓝 L) := by
  have hsub (c : ℝ) (hc : 1 ≤ c) (n : ℕ) : 1 - 1 / (c * ((n : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (inv_add_two_mem_Ioo c hc n).2, sub_lt_self 1 (inv_add_two_mem_Ioo c hc n).1⟩
  have hs1 (n : ℕ) : 1 - 1 / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := by simpa using hsub 1 le_rfl n
  have hs2 (n : ℕ) := hsub 2 (by norm_num) n
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_add_two_atTop
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_half_inv_add_two_atTop
  refine not_tendsto_of_two_seqs (a := fun n ↦ (1 - 1 / ((n : ℝ) + 2), 1 - 1 / ((n : ℝ) + 2)))
    (b := fun n ↦ (1 - 1 / (2 * ((n : ℝ) + 2)), 1 - 1 / ((n : ℝ) + 2)))
    (by simpa only [sub_zero] using h1.prodMk_nhds h1)
    (by simpa only [sub_zero] using h2.prodMk_nhds h1)
    (fun n ↦ ⟨hs1 n, hs1 n⟩) (fun n ↦ ⟨hs2 n, hs1 n⟩) ?_ ?_
  · ext n; have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    simp only [Function.comp_apply, tildeLambdaU_apply,
      Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self (hs1 n)),
      Copula.frechetUpper_apply, min_self]; field_simp [hn.ne']; ring
  · ext n; have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    simp only [Function.comp_apply, tildeLambdaU_apply,
      Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self (hs1 n)),
      Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self (hs2 n)), Copula.frechetUpper_apply]
    rw [min_eq_right (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one hn (by linarith)) 1)]
    field_simp [hn.ne']; ring

/-- **Erratum 3 counterexample (lower tail)**: the unrestricted bivariate limit of
`tildeLambdaL Copula.frechetUpper u v` as `(u, v) → (0, 0)` within `(0, 1)²` does not exist. -/
theorem not_exists_tendsto_tildeLambdaL_frechetUpper :
    ¬ ∃ L : ℝ, Tendsto (fun p : ℝ × ℝ ↦ tildeLambdaL Copula.frechetUpper
          (Set.projIcc 0 1 zero_le_one p.1) (Set.projIcc 0 1 zero_le_one p.2))
      (𝓝[Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1] (0, 0)) (𝓝 L) := by
  have hm1 (n : ℕ) : 1 / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa only [one_mul] using inv_add_two_mem_Ioo 1 le_rfl n
  have hm2 (n : ℕ) := inv_add_two_mem_Ioo 2 (by norm_num) n
  refine not_tendsto_of_two_seqs (a := fun n ↦ (1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 2)))
    (b := fun n ↦ (1 / (2 * ((n : ℝ) + 2)), 1 / ((n : ℝ) + 2)))
    (tendsto_inv_add_two_atTop.prodMk_nhds tendsto_inv_add_two_atTop)
    (tendsto_half_inv_add_two_atTop.prodMk_nhds tendsto_inv_add_two_atTop)
    (fun n ↦ ⟨hm1 n, hm1 n⟩) (fun n ↦ ⟨hm2 n, hm1 n⟩) ?_ ?_
  · ext n; have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    simp only [Function.comp_apply, tildeLambdaL_apply,
      Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self (hm1 n)),
      Copula.frechetUpper_apply, min_self]; exact div_self (one_div_ne_zero hn.ne')
  · ext n; have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    simp only [Function.comp_apply, tildeLambdaL_apply,
      Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self (hm1 n)),
      Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self (hm2 n)), Copula.frechetUpper_apply]
    rw [min_eq_left (div_le_div_of_nonneg_left zero_le_one hn (by linarith))]; field_simp [hn.ne']

/-- **Sharp upper-tail limit repair (Erratum 3)**: restricting `(u, v)` to the diagonal `u = v`
makes `tildeLambdaU C u u → c` as `u → 1⁻` equivalent to `C.HasUpperTailDep c`. -/
theorem tendsto_diag_tildeLambdaU_iff_hasUpperTailDep (C : Copula) (c : ℝ) :
    Tendsto (fun u : ℝ ↦
        tildeLambdaU C (Set.projIcc 0 1 zero_le_one u) (Set.projIcc 0 1 zero_le_one u))
      (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 c) ↔ C.HasUpperTailDep c := by
  rw [Copula.hasUpperTailDep_iff]
  refine tendsto_congr' (eventually_mem_nhdsWithin.mono fun u hu ↦ ?_)
  dsimp only; have hmem := Set.Ioo_subset_Icc_self hu
  rw [tildeLambdaU_diag C,
    C.upperTailQuotient_coe, C.upperTailQuotient_of_mem_Ioo hu, Set.projIcc_of_mem zero_le_one hmem]

/-- **Sharp lower-tail limit repair (Erratum 3)**: restricting `(u, v)` to the diagonal `u = v`
makes `tildeLambdaL C u u → c` as `u → 0⁺` equivalent to `C.HasLowerTailDep c`. -/
theorem tendsto_diag_tildeLambdaL_iff_hasLowerTailDep (C : Copula) (c : ℝ) :
    Tendsto (fun u : ℝ ↦
        tildeLambdaL C (Set.projIcc 0 1 zero_le_one u) (Set.projIcc 0 1 zero_le_one u))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 c) ↔ C.HasLowerTailDep c := by
  rw [Copula.hasLowerTailDep_iff]
  refine tendsto_congr' (eventually_mem_nhdsWithin.mono fun u hu ↦ ?_)
  dsimp only; have hmem := Set.Ioo_subset_Icc_self hu
  rw [tildeLambdaL_diag C,
    C.lowerTailQuotient_coe, C.lowerTailQuotient_of_mem_Ioo hu, Set.projIcc_of_mem zero_le_one hmem]

/-! ### 4. Erratum 4 (`CCTE-rev2014.tex` L438–469, Table 3 L775, Section 6 L1142–1144) -/

/-- For every `α > 0` and `s ∈ (0, 1)`, `valueAtRisk (lomaxMeasure α) s` differs by `- 1` from
`valueAtRisk (paretoMeasure 1 α) s`. -/
theorem valueAtRisk_lomaxMeasure_eq_sub_one {α : ℝ} (hα : 0 < α) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    valueAtRisk (lomaxMeasure α) s = valueAtRisk (paretoMeasure 1 α) s - 1 := by
  rw [valueAtRisk_lomaxMeasure hα hs, valueAtRisk_paretoMeasure hα hs]

/-- For every `α > 1` and `s ∈ (0, 1)`, `expectedShortfall (lomaxMeasure α) s` differs by `- 1` from
`expectedShortfall (paretoMeasure 1 α) s`. -/
theorem expectedShortfall_lomaxMeasure_eq_sub_one {α : ℝ} (hα : 1 < α) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    expectedShortfall (lomaxMeasure α) s = expectedShortfall (paretoMeasure 1 α) s - 1 := by
  rw [expectedShortfall_lomaxMeasure hα hs, expectedShortfall_paretoMeasure hα hs]

/-- Concrete VaR shift discrepancy at `α = 3 / 2, s = 9 / 10`: `lomaxMeasure (3 / 2)` does not
satisfy the Pareto Type I formula `(1 - s) ^ (-1 / α)`, whereas `paretoMeasure 1 (3 / 2)` does. -/
theorem valueAtRisk_lomaxMeasure_ne_paretoFormula :
    valueAtRisk (lomaxMeasure (3 / 2)) (9 / 10) ≠ (1 - (9 / 10 : ℝ)) ^ (-1 / (3 / 2 : ℝ)) ∧
    valueAtRisk (paretoMeasure 1 (3 / 2)) (9 / 10) = (1 - (9 / 10 : ℝ)) ^ (-1 / (3 / 2 : ℝ)) :=
  ⟨by rw [valueAtRisk_lomaxMeasure (by norm_num) ⟨by norm_num, by norm_num⟩]; linarith,
    valueAtRisk_paretoMeasure (by norm_num) ⟨by norm_num, by norm_num⟩⟩

/-- Concrete Expected Shortfall shift discrepancy at `α = 3 / 2, s = 9 / 10`:
`lomaxMeasure (3 / 2)` does not satisfy the Pareto Type I formula
`α * (1 - s) ^ (-1 / α) / (α - 1)`, whereas `paretoMeasure 1 (3 / 2)` does. -/
theorem expectedShortfall_lomaxMeasure_ne_paretoFormula :
    expectedShortfall (lomaxMeasure (3 / 2)) (9 / 10) ≠
      (3 / 2 : ℝ) * (1 - (9 / 10 : ℝ)) ^ (-1 / (3 / 2 : ℝ)) / (3 / 2 - 1) ∧
    expectedShortfall (paretoMeasure 1 (3 / 2)) (9 / 10) =
      (3 / 2 : ℝ) * (1 - (9 / 10 : ℝ)) ^ (-1 / (3 / 2 : ℝ)) / (3 / 2 - 1) :=
  ⟨by rw [expectedShortfall_lomaxMeasure (by norm_num) ⟨by norm_num, by norm_num⟩]; linarith,
    expectedShortfall_paretoMeasure (by norm_num) ⟨by norm_num, by norm_num⟩⟩

private lemma rpow_one_sub_nine_tenths :
    (1 - (9 / 10 : ℝ)) ^ (-(2 / 3 : ℝ)) = (10 : ℝ) ^ (2 / 3 : ℝ) := by
  rw [show (1 - (9 / 10 : ℝ)) = (10 : ℝ)⁻¹ by norm_num,
    Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]

private lemma expectedShortfall_pareto_three_halves :
    expectedShortfall (paretoMeasure 1 (3 / 2)) (9 / 10) = 3 * (10 : ℝ) ^ (2 / 3 : ℝ) := by
  rw [expectedShortfall_paretoMeasure (by norm_num) ⟨by norm_num, by norm_num⟩,
    show (-1 / (3 / 2 : ℝ)) = -(2 / 3 : ℝ) by norm_num, rpow_one_sub_nine_tenths]; ring

private lemma pareto_three_halves_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hmap : P.map X = paretoMeasure 1 (3 / 2)) :
    IsProbabilityMeasure (paretoMeasure 1 (3 / 2)) ∧ NullSingletonClass (P.map X) ∧
      Integrable X P :=
  ⟨isProbabilityMeasure_paretoMeasure one_pos (by norm_num),
    hmap ▸ nullSingletonClass_paretoMeasure 1 (3 / 2),
    (integrable_map_measure aestronglyMeasurable_id hX).mp
      (hmap ▸ (TauCeti.Probability.integrable_id_paretoMeasure_iff one_pos
        (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by norm_num))⟩

private lemma copulaMeasure_pareto_jointCdf (C : Copula) {α : ℝ} (hα : 0 < α) :
    let X₁ : ℝ × ℝ → ℝ := fun p ↦ (paretoMeasure 1 α).quantile p.1
    C.measure.map X₁ = paretoMeasure 1 α ∧ C.measure.map Prod.snd = unitUniformMeasure ∧
    ∀ x y : ℝ, jointCdf (C.measure.map fun p ↦ (X₁ p, p.2)) x y =
      C.cdf (cdf (C.measure.map X₁) x) (cdf (C.measure.map Prod.snd) y) := by
  intro X₁
  have _ : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure one_pos hα
  have hq : Measurable (paretoMeasure 1 α).quantile := Measure.measurable_quantile _
  have hmap₁ : C.measure.map X₁ = paretoMeasure 1 α := by
    rw [show X₁ = (paretoMeasure 1 α).quantile ∘ Prod.fst from rfl,
      ← Measure.map_map hq measurable_fst]
    change C.measure.fst.map (paretoMeasure 1 α).quantile = paretoMeasure 1 α
    rw [C.fst_measure, unitUniformMeasure_eq_Ioo, Measure.map_quantile_volume_Ioo]
  have hmap₂ : C.measure.map Prod.snd = unitUniformMeasure := C.snd_measure
  refine ⟨hmap₁, hmap₂, fun x y ↦ ?_⟩
  have hae : ∀ᵐ p : ℝ × ℝ ∂C.measure, p.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ u ∂C.measure.fst, u ∈ Set.Ioo (0 : ℝ) 1
    rw [C.fst_measure]; exact ae_mem_Ioo_unitUniformMeasure
  rw [jointCdf_def, map_measureReal_apply (f := fun p ↦ (X₁ p, p.2))
      ((hq.comp measurable_fst).prodMk measurable_snd) (measurableSet_Iic.prod measurableSet_Iic),
    measureReal_congr (t := Set.Iic (cdf (paretoMeasure 1 α) x) ×ˢ Set.Iic y)
      (hae.mono fun p hp ↦ by
        simp only [X₁, mem_preimage, mem_prod, mem_Iic]
        rw [Measure.quantile_le_iff (paretoMeasure 1 α) hp.1 hp.2]),
    ← jointCdf_def, C.jointCdf_measure, hmap₁, hmap₂, copula_cdf_unitUniform_right]

/-- **Table 3 (line 775) error**: for `paretoMeasure 1 (3 / 2)` at `s = t = 9 / 10`
under Gumbel–Hougaard (`θ = 10`), `13.765 < 3 * 10^(2/3) = CTE ≤ CCTE`, refuting the Table 3
entry `13.765`. -/
theorem gumbel_ten_ccte_gt_table3_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P)
    (hX₂ : AEMeasurable X₂ P) (hno₂ : NullSingletonClass (P.map X₂))
    (hmap₁ : P.map X₁ = paretoMeasure 1 (3 / 2))
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.gumbelHougaard 10 (by norm_num)).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    (13765 / 1000 : ℝ) < expectedShortfall (paretoMeasure 1 (3 / 2)) (9 / 10) ∧
    expectedShortfall (paretoMeasure 1 (3 / 2)) (9 / 10) ≤
      copulaCondTailExpFun P (9 / 10) (9 / 10) X₁ X₂ ∧
    (13765 / 1000 : ℝ) < copulaCondTailExpFun P (9 / 10) (9 / 10) X₁ X₂ := by
  obtain ⟨_, hno₁, hint₁⟩ := pareto_three_halves_integrable hX₁ hmap₁
  let C := Copula.gumbelHougaard 10 (by norm_num)
  have h910 : (9 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h910c : (9 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self h910
  have hsurv : 0 < C.survival.cdf (1 - 9 / 10) (1 - 9 / 10) := by
    rw [copula_survival_cdf_one_sub C h910c h910c, Copula.cdf_of_mem_Icc C h910c h910c]
    have hind := Copula.indep_le_gumbelHougaard (by norm_num : (1 : ℝ) ≤ 10) ⟨9 / 10, h910c⟩
      ⟨9 / 10, h910c⟩
    rw [Copula.indep_apply] at hind; linarith
  have hconc0 := Copula.concaveOn_gumbelHougaard_cdf_left (by norm_num : (1 : ℝ) ≤ 10) h910c
  have hsub : Set.Icc (9 / 10 : ℝ) 1 ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_left (by norm_num)
  have hcte_le := rvCte_le_copulaCondTailExpFun_of_concaveOn hint₁ hX₂ hno₁ hno₂ h910 h910 hC hsurv
    ⟨convex_Icc _ _, fun _ hx _ hy _ _ ha hb hab ↦ hconc0.2 (hsub hx) (hsub hy) ha hb hab⟩
  rw [rvCte_eq_rvExpectedShortfall hint₁ hno₁ h910, rvExpectedShortfall_apply, hmap₁] at hcte_le
  have h10 : (464 / 100 : ℝ) < (10 : ℝ) ^ (2 / 3 : ℝ) :=
    (pow_lt_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      (by norm_num : (3 : ℕ) ≠ 0)).mp
      (by rw [← Real.rpow_natCast ((10 : ℝ) ^ (2 / 3)) 3, ← Real.rpow_mul (by norm_num)]; norm_num)
  have hgt : (13765 / 1000 : ℝ) < expectedShortfall (paretoMeasure 1 (3 / 2)) (9 / 10) := by
    rw [expectedShortfall_pareto_three_halves]; linarith
  exact ⟨hgt, hcte_le, hgt.trans_le hcte_le⟩

/-- Concrete non-vacuity witness on `(Copula.gumbelHougaard 10 _).measure` realizing
`gumbel_ten_ccte_gt_table3_entry`. -/
theorem exists_gumbel_ten_pareto_ccte_gt_table3 :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P) (X₁ X₂ : ℝ × ℝ → ℝ),
      P.map X₁ = paretoMeasure 1 (3 / 2) ∧ NullSingletonClass (P.map X₂) ∧
      (∀ x y : ℝ, jointCdf (P.map fun p ↦ (X₁ p, X₂ p)) x y =
        (Copula.gumbelHougaard 10 (by norm_num)).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) ∧
      (13765 / 1000 : ℝ) < copulaCondTailExpFun P (9 / 10) (9 / 10) X₁ X₂ := by
  let C := Copula.gumbelHougaard 10 (by norm_num)
  obtain ⟨hmap₁, hmap₂, hC⟩ := copulaMeasure_pareto_jointCdf C (by norm_num : (0 : ℝ) < 3 / 2)
  have hno₂ : NullSingletonClass (C.measure.map Prod.snd) := hmap₂ ▸ inferInstance
  exact ⟨C.measure, inferInstance, _, Prod.snd, hmap₁, hno₂, hC,
    (gumbel_ten_ccte_gt_table3_entry ((Measure.measurable_quantile _).comp
      measurable_fst).aemeasurable measurable_snd.aemeasurable hno₂ hmap₁ hC).2.2⟩

private lemma fgm_pareto_three_halves_ccte_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P)
    (hX₂ : AEMeasurable X₂ P) (hno₂ : NullSingletonClass (P.map X₂))
    (hmap₁ : P.map X₁ = paretoMeasure 1 (3 / 2)) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.fgm θ hθ).cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y)) :
    copulaCondTailExpFun P (9 / 10) (9 / 10) X₁ X₂ =
      ((600 + 513 * θ) / (2 * (100 + 81 * θ))) * (10 : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨_, hno₁, hint₁⟩ := pareto_three_halves_integrable hX₁ hmap₁
  have hden_pos : 0 < 100 + 81 * θ := by linarith [hθ.1]
  have h910 : (9 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h910c : (9 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self h910
  have hsurv_eq : (Copula.fgm θ hθ).survival.cdf (1 - 9 / 10) (1 - 9 / 10) =
      (100 + 81 * θ) / 10000 := by
    rw [copula_survival_cdf_one_sub _ h910c h910c, Copula.cdf_of_mem_Icc _ h910c h910c,
      Copula.fgm_apply]; ring
  have hsurv : 0 < (Copula.fgm θ hθ).survival.cdf (1 - 9 / 10) (1 - 9 / 10) := by
    rw [hsurv_eq]; positivity
  let Cu : ℝ → ℝ := fun u ↦ 9 / 10 + θ * (9 / 10) * (1 - 2 * u) * (1 - 9 / 10)
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x ↦ (Copula.fgm θ hθ).cdf x (9 / 10)) (Cu u) u := fun u hu ↦ by
    have h2 := ((hasDerivAt_id' u).mul ((hasDerivAt_id' u).const_sub (1 : ℝ))).congr_deriv
      (by ring : 1 * (1 - u) + u * (-1) = 1 - 2 * u)
    refine ((((hasDerivAt_id' u).mul_const (9 / 10 : ℝ)).fun_add
        (h2.const_mul (θ * (9 / 10) * (1 - 9 / 10)))).congr_deriv
      (by dsimp [Cu]; ring)).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioo_mem_nhds hu.1 hu.2) fun x hx ↦ by
          dsimp only; rw [Copula.cdf_of_mem_Icc _ (Set.Ioo_subset_Icc_self hx) h910c,
            Copula.fgm_apply]; dsimp only [Pi.mul_apply]; ring)
  rw [copulaCondTailExpFun_eq_integral_deriv_of_forall hint₁ hX₂ hno₁ hno₂ h910 h910 hC hsurv
    hderiv]
  have hq_eq : ∀ u ∈ Set.Ioo (9 / 10 : ℝ) 1,
      (paretoMeasure 1 (3 / 2)).quantile u = (1 - u) ^ (-(2 / 3 : ℝ)) := fun u hu ↦ by
    rw [TauCeti.Probability.quantile_paretoMeasure one_pos (by norm_num)
      ⟨by linarith [hu.1], hu.2⟩, one_mul]; norm_num
  have hint1 : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-(2 / 3 : ℝ))) (Set.Ioo (9 / 10) 1) :=
    (((Measure.integrableOn_quantile_iff (paretoMeasure 1 (3 / 2))).mpr
      ((TauCeti.Probability.integrable_id_paretoMeasure_iff one_pos
        (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by norm_num))).mono_set
      (Set.Ioo_subset_Ioo_left (by norm_num))).congr_fun hq_eq measurableSet_Ioo
  have hint2 : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (1 / 3 : ℝ)) (Set.Ioo (9 / 10) 1) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const
      fun _ _ ↦ Or.inr (by norm_num)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hcongr : Set.EqOn (fun u ↦ (P.map X₁).quantile u * (1 - Cu u))
      (fun u ↦ (1 / 10 + (9 / 100) * θ) * (1 - u) ^ (-(2 / 3 : ℝ)) -
        ((9 / 50) * θ) * (1 - u) ^ (1 / 3 : ℝ)) (Set.Ioo (9 / 10) 1) := fun u hu ↦ by
    have hpow : (1 - u) ^ (-(2 / 3 : ℝ)) * (1 - u) = (1 - u) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add_one (sub_pos.mpr hu.2).ne']; norm_num
    dsimp only; rw [hmap₁, hq_eq u hu, ← hpow]; dsimp [Cu]; ring
  have hint_q1 : (∫ u in Set.Ioo (9 / 10 : ℝ) 1, (1 - u) ^ (-(2 / 3 : ℝ))) =
      (3 / 10 : ℝ) * (10 : ℝ) ^ (2 / 3 : ℝ) := by
    have h0 := expectedShortfall_pareto_three_halves
    rw [expectedShortfall_apply, setIntegral_congr_fun measurableSet_Ioo hq_eq] at h0; linarith
  have hint_q2 : (∫ u in Set.Ioo (9 / 10 : ℝ) 1, (1 - u) ^ (1 / 3 : ℝ)) =
      (3 / 400 : ℝ) * (10 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg (by norm_num)
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          fun _ _ ↦ Or.inr (by norm_num)))
        (fun u hu ↦ ((((hasDerivAt_id' u).const_sub (1 : ℝ)).rpow_const (p := 4 / 3)
          (Or.inl (sub_pos.mpr hu.2).ne')).const_mul (-(3 / 4 : ℝ))).congr_deriv
          (by rw [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num]; ring) :
          ∀ u ∈ Set.Ioo (9 / 10 : ℝ) 1,
            HasDerivAt (fun t ↦ -(3 / 4 : ℝ) * (1 - t) ^ (4 / 3 : ℝ)) ((1 - u) ^ (1 / 3 : ℝ)) u)
        (fun _ hu ↦ Real.rpow_nonneg (sub_pos.mpr hu.2).le _)]
    dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    rw [sub_self, Real.zero_rpow (by norm_num), mul_zero, zero_sub, neg_mul, neg_neg,
      show (4 / 3 : ℝ) = 2 + -(2 / 3 : ℝ) by norm_num, Real.rpow_add (by norm_num), Real.rpow_two,
      rpow_one_sub_nine_tenths]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_sub (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
    hint_q1, hint_q2, hsurv_eq]; field_simp [hden_pos.ne']; ring

/-- **Section 6 (`L1142–1144`) non-monotonicity counterexample**: for `paretoMeasure 1 (3 / 2)`
under FGM copulas at `s = t = 9 / 10`, increasing dependence from `θ₁ = 0` (`indep`) to `θ₂ = 1`
strictly **increases** `CCTE` from `3 * 10^(2/3)` to `(1113 / 362) * 10^(2/3)`, contradicting the
claim that `CCTE` becomes smaller as dependence increases. -/
theorem fgm_pareto_ccte_strictMono_theta {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {X₁ X₂ : Ω₁ → ℝ} {Y₁ Y₂ : Ω₂ → ℝ}
    (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₁) (hnoX₂ : NullSingletonClass (P₁.map X₂))
    (hY₁ : AEMeasurable Y₁ P₂) (hY₂ : AEMeasurable Y₂ P₂) (hnoY₂ : NullSingletonClass (P₂.map Y₂))
    (hmap₁ : P₁.map X₁ = paretoMeasure 1 (3 / 2)) (hmap₂ : P₂.map Y₁ = paretoMeasure 1 (3 / 2))
    (hC₁ : ∀ x y : ℝ, jointCdf (P₁.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      (Copula.fgm 0 ⟨by norm_num, by norm_num⟩).cdf (cdf (P₁.map X₁) x) (cdf (P₁.map X₂) y))
    (hC₂ : ∀ x y : ℝ, jointCdf (P₂.map fun ω ↦ (Y₁ ω, Y₂ ω)) x y =
      (Copula.fgm 1 ⟨by norm_num, by norm_num⟩).cdf (cdf (P₂.map Y₁) x) (cdf (P₂.map Y₂) y)) :
    copulaCondTailExpFun P₁ (9 / 10) (9 / 10) X₁ X₂ = 3 * (10 : ℝ) ^ (2 / 3 : ℝ) ∧
    copulaCondTailExpFun P₂ (9 / 10) (9 / 10) Y₁ Y₂ = (1113 / 362 : ℝ) * (10 : ℝ) ^ (2 / 3 : ℝ) ∧
    copulaCondTailExpFun P₁ (9 / 10) (9 / 10) X₁ X₂ <
      copulaCondTailExpFun P₂ (9 / 10) (9 / 10) Y₁ Y₂ := by
  have h1 : copulaCondTailExpFun P₁ (9 / 10) (9 / 10) X₁ X₂ = 3 * (10 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [fgm_pareto_three_halves_ccte_eq hX₁ hX₂ hnoX₂ hmap₁ (by norm_num) hC₁]; norm_num
  have h2 : copulaCondTailExpFun P₂ (9 / 10) (9 / 10) Y₁ Y₂ =
      (1113 / 362 : ℝ) * (10 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [fgm_pareto_three_halves_ccte_eq hY₁ hY₂ hnoY₂ hmap₂ (by norm_num) hC₂]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)⟩

/-- Concrete non-vacuity witness on `(Copula.fgm 0 _).measure` and `(Copula.fgm 1 _).measure`
realizing `fgm_pareto_ccte_strictMono_theta`. -/
theorem exists_fgm_pareto_ccte_strictMono_theta :
    ∃ (P₁ P₂ : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
      (X₁ X₂ Y₁ Y₂ : ℝ × ℝ → ℝ),
      P₁.map X₁ = paretoMeasure 1 (3 / 2) ∧ NullSingletonClass (P₁.map X₂) ∧
      P₂.map Y₁ = paretoMeasure 1 (3 / 2) ∧ NullSingletonClass (P₂.map Y₂) ∧
      (∀ x y : ℝ, jointCdf (P₁.map fun p ↦ (X₁ p, X₂ p)) x y =
        (Copula.fgm 0 ⟨by norm_num, by norm_num⟩).cdf (cdf (P₁.map X₁) x) (cdf (P₁.map X₂) y)) ∧
      (∀ x y : ℝ, jointCdf (P₂.map fun p ↦ (Y₁ p, Y₂ p)) x y =
        (Copula.fgm 1 ⟨by norm_num, by norm_num⟩).cdf (cdf (P₂.map Y₁) x) (cdf (P₂.map Y₂) y)) ∧
      copulaCondTailExpFun P₁ (9 / 10) (9 / 10) X₁ X₂ <
        copulaCondTailExpFun P₂ (9 / 10) (9 / 10) Y₁ Y₂ := by
  let C₁ := Copula.fgm 0 ⟨by norm_num, by norm_num⟩
  let C₂ := Copula.fgm 1 ⟨by norm_num, by norm_num⟩
  let Q : ℝ × ℝ → ℝ := fun p ↦ (paretoMeasure 1 (3 / 2)).quantile p.1
  have hQm : Measurable Q := (Measure.measurable_quantile _).comp measurable_fst
  obtain ⟨hm₁, hn₁, hC₁⟩ := copulaMeasure_pareto_jointCdf C₁ (by norm_num : (0 : ℝ) < 3 / 2)
  obtain ⟨hm₂, hn₂, hC₂⟩ := copulaMeasure_pareto_jointCdf C₂ (by norm_num : (0 : ℝ) < 3 / 2)
  exact ⟨C₁.measure, C₂.measure, inferInstance, inferInstance, Q, Prod.snd, Q, Prod.snd,
    hm₁, hn₁ ▸ inferInstance, hm₂, hn₂ ▸ inferInstance, hC₁, hC₂,
    (fgm_pareto_ccte_strictMono_theta hQm.aemeasurable measurable_snd.aemeasurable
      (hn₁ ▸ inferInstance) hQm.aemeasurable measurable_snd.aemeasurable (hn₂ ▸ inferInstance)
      hm₁ hm₂ hC₁ hC₂).2.2⟩

/-! ### 5. Erratum 5 (Appendix L1189–1195): Conditional Tail CDF Formula and Repair -/

/-- **Erratum 5 general refutation**: even after correcting `VaR_{X₁}(x)` to `F₁(x)`, the Appendix
formula `1 + (F₁(x) - C(F₁(x), t)) / C̄(1 - s, 1 - t)` strictly exceeds `1` whenever
`C(F₁(x), t) < F₁(x)` and `0 < C̄(1 - s, 1 - t)`, and therefore cannot equal a conditional
probability. -/
theorem condTailCdf_claimed_gt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℝ} {s t x : ℝ} {C : Copula}
    (hsurv : 0 < C.survival.cdf (1 - s) (1 - t))
    (hlt : C.cdf (cdf (P.map X₁) x) t < cdf (P.map X₁) x) :
    let claimed := 1 + (cdf (P.map X₁) x - C.cdf (cdf (P.map X₁) x) t) /
      C.survival.cdf (1 - s) (1 - t)
    1 < claimed ∧
    (P[|{ω | rvValueAtRisk P s X₁ < X₁ ω ∧ rvValueAtRisk P t X₂ < X₂ ω}]).real
      {ω | X₁ ω ≤ x} ≠ claimed := by
  intro claimed; have hgt1 : 1 < claimed := lt_add_of_pos_right 1 (div_pos (sub_pos.mpr hlt) hsurv)
  exact ⟨hgt1, fun heq ↦ absurd (heq ▸ measureReal_le_one) hgt1.not_ge⟩

/-- **Erratum 5 concrete counterexample**: under independent `Unif(0, 1)` risks at
`s = t = 1 / 2`, at `x = 1 / 2 = VaR_{X₁}(1 / 2)` the true conditional tail probability is `0`
while the Appendix expression equals `2`, and at `x = 3 / 4` the true conditional tail probability
is `1 / 2` while the Appendix expression equals `5 / 2`. -/
theorem condTailCdf_claimed_counterexample_indep :
    let U := unitUniformMeasure.prod unitUniformMeasure
    let claimed : ℝ → ℝ := fun x ↦
      1 + (cdf (U.map Prod.fst) x - Copula.indep.cdf (cdf (U.map Prod.fst) x) (1 / 2)) /
        Copula.indep.survival.cdf (1 - 1 / 2) (1 - 1 / 2)
    (U[|{p : ℝ × ℝ | rvValueAtRisk U (1 / 2) Prod.fst < p.1 ∧
        rvValueAtRisk U (1 / 2) Prod.snd < p.2}]).real {p | p.1 ≤ 1 / 2} = 0 ∧
    claimed (1 / 2) = 2 ∧
    (U[|{p : ℝ × ℝ | rvValueAtRisk U (1 / 2) Prod.fst < p.1 ∧
        rvValueAtRisk U (1 / 2) Prod.snd < p.2}]).real {p | p.1 ≤ 3 / 4} = 1 / 2 ∧
    claimed (3 / 4) = 5 / 2 := by
  intro U claimed
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h12c : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self h12
  have hmap_fst : U.map Prod.fst = unitUniformMeasure := Measure.fst_prod
  have hmap_snd : U.map Prod.snd = unitUniformMeasure := Measure.snd_prod
  have hvar1 : rvValueAtRisk U (1 / 2) Prod.fst = 1 / 2 := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, hmap_fst, quantile_unitUniformMeasure h12]
  have hsurv : Copula.indep.survival.cdf (1 - 1 / 2) (1 - 1 / 2) = 1 / 4 := by
    rw [copula_survival_cdf_one_sub _ h12c h12c, Copula.cdf_of_mem_Icc _ h12c h12c,
      Copula.indep_apply]; norm_num
  have hcc (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : claimed x = 1 + (x - x * (1 / 2)) / (1 / 4) := by
    have hfx : cdf unitUniformMeasure x = x := by
      rw [cdf_unitUniformMeasure, min_eq_left hx.2, max_eq_right hx.1]
    dsimp only [claimed]
    rw [hmap_fst, hfx, hsurv, Copula.cdf_of_mem_Icc _ hx h12c, Copula.indep_apply]
  refine ⟨?_, by rw [hcc _ h12c]; norm_num, ?_, by rw [hcc _ ⟨by norm_num, by norm_num⟩]; norm_num⟩
  · let S : Set (ℝ × ℝ) := {p | 1 / 2 < p.1 ∧ 1 / 2 < p.2}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
    rw [hvar1, rvValueAtRisk_snd_half]; change (U[|S]).real {p | p.1 ≤ 1 / 2} = 0
    rw [measureReal_def, ProbabilityTheory.cond_apply hS,
      (Set.eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ ↦ not_le_of_gt h1.1 h2 :
        S ∩ {p | p.1 ≤ 1 / 2} = ∅), measure_empty, mul_zero, ENNReal.toReal_zero]
  · have hC : ∀ x y : ℝ, jointCdf (U.map fun p : ℝ × ℝ ↦ (p.1, p.2)) x y =
        Copula.indep.cdf (cdf (U.map Prod.fst) x) (cdf (U.map Prod.snd) y) := fun x y ↦ by
      rw [show (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id from rfl, Measure.map_id, hmap_fst, hmap_snd,
        jointCdf_prod, copula_cdf_unitUniform_both, Copula.cdf_def, Copula.indep_apply,
        Set.coe_projIcc, Set.coe_projIcc, min_comm 1 x, min_comm 1 y,
        ← cdf_unitUniformMeasure, ← cdf_unitUniformMeasure]
    rw [condTailCdf_eq_sub_div_survival measurable_fst.aemeasurable measurable_snd.aemeasurable
        (hmap_fst ▸ inferInstance) (hmap_snd ▸ inferInstance) h12 h12 hC
        (by rw [hsurv]; norm_num) (by rw [hvar1]; norm_num),
      hmap_fst, cdf_unitUniformMeasure, hsurv,
      Copula.cdf_of_mem_Icc _ ⟨by norm_num, by norm_num⟩ h12c,
      Copula.cdf_of_mem_Icc _ h12c h12c, Copula.indep_apply, Copula.indep_apply]; norm_num

/-- **Sharp conditional tail CDF repair (Erratum 5)**: for `x ≤ VaR_{X₁}(s)`, the conditional
tail CDF vanishes identically, while for `VaR_{X₁}(s) < x` it equals
`((F₁(x) - C(F₁(x), t)) - (s - C(s, t))) / C̄(1 - s, 1 - t)`. -/
theorem condTailCdf_eq_piecewise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P)
    (hX₂ : AEMeasurable X₂ P) (hno₁ : NullSingletonClass (P.map X₁))
    (hno₂ : NullSingletonClass (P.map X₂)) {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf (P.map fun ω ↦ (X₁ ω, X₂ ω)) x y =
      C.cdf (cdf (P.map X₁) x) (cdf (P.map X₂) y))
    (hsurv : 0 < C.survival.cdf (1 - s) (1 - t)) (x : ℝ) :
    (P[|{ω | rvValueAtRisk P s X₁ < X₁ ω ∧ rvValueAtRisk P t X₂ < X₂ ω}]).real
        {ω | X₁ ω ≤ x} =
      if x ≤ rvValueAtRisk P s X₁ then 0
      else ((cdf (P.map X₁) x - C.cdf (cdf (P.map X₁) x) t) - (s - C.cdf s t)) /
        C.survival.cdf (1 - s) (1 - t) := by
  by_cases hx : x ≤ rvValueAtRisk P s X₁
  · simp only [hx, ↓reduceIte]
    let S' : Set Ω :=
      {ω | rvValueAtRisk P s X₁ < hX₁.mk X₁ ω ∧ rvValueAtRisk P t X₂ < hX₂.mk X₂ ω}
    have hS' : MeasurableSet S' := (measurableSet_lt measurable_const hX₁.measurable_mk).inter
      (measurableSet_lt measurable_const hX₂.measurable_mk)
    have hB' : ({ω | X₁ ω ≤ x} : Set Ω) =ᵐ[P[|S']] {ω | hX₁.mk X₁ ω ≤ x} := by
      change ∀ᵐ ω ∂P[|S'], (X₁ ω ≤ x) ↔ (hX₁.mk X₁ ω ≤ x)
      rw [ae_iff, ProbabilityTheory.cond_apply hS', measure_mono_null Set.inter_subset_right
        (ae_iff.mp (hX₁.ae_eq_mk.mono fun _ h ↦ by rw [h])), mul_zero]
    have hmt : S' ∩ {ω | hX₁.mk X₁ ω ≤ x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨⟨h1, _⟩, h2⟩ ↦ not_le_of_gt h1 (h2.trans hx)
    rw [cond_congr_ae (t := S') ((hX₁.ae_eq_mk.and hX₂.ae_eq_mk).mono fun _ ⟨h1, h2⟩ ↦
        by simp [S', h1, h2]), measureReal_congr hB', measureReal_def,
      ProbabilityTheory.cond_apply hS', hmt, measure_empty, mul_zero, ENNReal.toReal_zero]
  · simp only [hx, ↓reduceIte]
    exact condTailCdf_eq_sub_div_survival hX₁ hX₂ hno₁ hno₂ hs ht hC hsurv (lt_of_not_ge hx)

end Papers.arxiv_1205_4345

end
