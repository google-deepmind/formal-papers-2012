module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Yin, Hehu Xie, "Metric tensors for
   the interpolation error and its gradient in $L^p$ norm", arXiv:1201.1632 (v1),
   https://arxiv.org/abs/1201.1632. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1632.QuadraticInterpolation
public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import PaperLib.NumericalAnalysis.SimplexSpline.Volumetric
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Convex.FullSimplex
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Discrete and Continuous $L^p$ Norm Equivalence Lemmas (Yin–Xie, Section 2)

This module formalizes discrete $\ell^p$–$\ell^2$ and continuous simplicial $L^p$–$L^1$ norm
equivalence estimates from Section 2 of Yin–Xie (`arXiv:1201.1632v1`) for all dimensions `d : ℕ`
and all exponents `p ∈ (0, +∞]`, together with a concrete nondegenerate planar (`d = 2`) quadratic
bubble sanity check.

- **Main declarations**: `dnormUnder`, `dnormOver`, `dnormequi_lt_two`, `dnormequi_two_lt`,
  `dnormequi`, `agouzalConst`, `agouzalInvConst`, `tendsto_agouzalConst_atTop`,
  `tendsto_agouzalInvConst_atTop`, `integral_polyFunTwo_eq_centroid_add_points`,
  `integral_barycentricCoord_rpow`, `polyFunTwo_le_linear_majorant`, `cnormequi`,
  `cnormequi_toReal`, `bubbleQuadFun`, `bubbleQuadFun_linf_le_triangle`, and
  `bubbleQuadFun_lp_bounds`.
- **Source correspondence**:
  `Metric_tensors_for_the_interpolation_error_and_its_gradient_in_Lp_norm.tex`
  (`arXiv:1201.1632v1`), Lemma 2.1 (`(2.4)`–`(2.6)`) and Lemma 2.2 (`(2.7)`).

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1201_1632

open Filter Finset MeasureTheory Set WithLp
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Discrete $\ell^p$–$\ell^2$ Norm Equivalence -/

section DiscreteNormEquivalence

/-- Sharp lower constant `\underline{C}_p` in discrete $\ell^p$–$\ell^2$ norm equivalence:
`1` for `p ≤ 2` and `d ^ (1 / p - 1 / 2)` for `p > 2`. -/
noncomputable def dnormUnder (d : ℕ) (p : ℝ) : ℝ :=
  if p ≤ 2 then 1 else (d : ℝ) ^ (1 / p - 1 / 2)

/-- Unapplied definitional unfolding of `dnormUnder`. -/
theorem dnormUnder_def :
    dnormUnder = fun (d : ℕ) (p : ℝ) ↦ if p ≤ 2 then 1 else (d : ℝ) ^ (1 / p - 1 / 2) := by
  ext d p; rw [dnormUnder]

/-- Pointwise evaluation formula for `dnormUnder`. -/
@[simp]
theorem dnormUnder_apply (d : ℕ) (p : ℝ) :
    dnormUnder d p = if p ≤ 2 then 1 else (d : ℝ) ^ (1 / p - 1 / 2) := by rw [dnormUnder_def]

/-- Evaluation of `dnormUnder` for `p < 2`. -/
theorem dnormUnder_of_lt_two (d : ℕ) {p : ℝ} (hp : p < 2) : dnormUnder d p = 1 := by simp [hp.le]

/-- Evaluation of `dnormUnder` at `p = 2`. -/
theorem dnormUnder_two (d : ℕ) : dnormUnder d 2 = 1 := by simp

/-- Evaluation of `dnormUnder` for `2 < p`. -/
theorem dnormUnder_of_two_lt (d : ℕ) {p : ℝ} (hp : 2 < p) :
    dnormUnder d p = (d : ℝ) ^ (1 / p - 1 / 2) := by simp [not_le.mpr hp]

/-- Sharp upper constant `\overline{C}_p` in discrete $\ell^p$–$\ell^2$ norm equivalence:
`d ^ (1 / p - 1 / 2)` for `p < 2` and `1` for `2 ≤ p`. -/
noncomputable def dnormOver (d : ℕ) (p : ℝ) : ℝ :=
  if p < 2 then (d : ℝ) ^ (1 / p - 1 / 2) else 1

/-- Unapplied definitional unfolding of `dnormOver`. -/
theorem dnormOver_def :
    dnormOver = fun (d : ℕ) (p : ℝ) ↦ if p < 2 then (d : ℝ) ^ (1 / p - 1 / 2) else 1 := by
  ext d p; rw [dnormOver]

/-- Pointwise evaluation formula for `dnormOver`. -/
@[simp]
theorem dnormOver_apply (d : ℕ) (p : ℝ) :
    dnormOver d p = if p < 2 then (d : ℝ) ^ (1 / p - 1 / 2) else 1 := by rw [dnormOver_def]

/-- Evaluation of `dnormOver` for `p < 2`. -/
theorem dnormOver_of_lt_two (d : ℕ) {p : ℝ} (hp : p < 2) :
    dnormOver d p = (d : ℝ) ^ (1 / p - 1 / 2) := by simp [hp]

/-- Evaluation of `dnormOver` at `p = 2`. -/
theorem dnormOver_two (d : ℕ) : dnormOver d 2 = 1 := by simp

/-- Evaluation of `dnormOver` for `2 < p`. -/
theorem dnormOver_of_two_lt (d : ℕ) {p : ℝ} (hp : 2 < p) : dnormOver d p = 1 := by
  simp [hp.asymm]

private lemma sum_rpow_inv_le_of_le {d : ℕ} {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j) :
    (∑ j : Fin d, a j ^ s) ^ (1 / s) ≤ (∑ j : Fin d, a j ^ r) ^ (1 / r) := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  have hsum_nn : 0 ≤ ∑ j : Fin d, a j ^ r :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (ha j) r
  rcases eq_or_lt_of_le hsum_nn with h0 | hpos
  · have ha0 : ∀ j : Fin d, a j = 0 := fun j ↦ (Real.rpow_eq_zero (ha j) hr.ne').mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Real.rpow_nonneg (ha k) r).mp
        h0.symm j (Finset.mem_univ j))
    simp [ha0, Real.zero_rpow hs.ne', Real.zero_rpow hr.ne',
      Real.zero_rpow (inv_ne_zero hs.ne'), Real.zero_rpow (inv_ne_zero hr.ne')]
  · set S : ℝ := (∑ j : Fin d, a j ^ r) ^ (1 / r)
    have hS : 0 < S := Real.rpow_pos_of_pos hpos (1 / r)
    have hSr : S ^ r = ∑ j : Fin d, a j ^ r := by
      dsimp [S]; rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hr.ne', Real.rpow_one]
    have hle1 : ∀ j : Fin d, a j / S ≤ 1 := fun j ↦ div_le_one_of_le₀ (by
      have hterm := Real.rpow_le_rpow (Real.rpow_nonneg (ha j) r)
        (Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg (ha k) r) (Finset.mem_univ j))
        (by positivity : 0 ≤ 1 / r)
      rwa [← Real.rpow_mul (ha j), mul_one_div_cancel hr.ne', Real.rpow_one] at hterm) hS.le
    have hpow_le : ∀ j : Fin d, (a j / S) ^ s ≤ (a j / S) ^ r := fun j ↦ by
      rcases eq_or_lt_of_le (ha j) with hj0 | hjpos
      · simp [← hj0, Real.zero_rpow hs.ne', Real.zero_rpow hr.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge (div_pos hjpos hS) (hle1 j) hrs
    have hsum_le1 : (∑ j : Fin d, a j ^ s) / S ^ s ≤ 1 := by
      simp_rw [Finset.sum_div, ← Real.div_rpow (ha _) hS.le]
      calc ∑ j : Fin d, (a j / S) ^ s
          ≤ ∑ j : Fin d, (a j / S) ^ r := Finset.sum_le_sum fun j _ ↦ hpow_le j
        _ = 1 := by simp_rw [Real.div_rpow (ha _) hS.le, ← Finset.sum_div, hSr, div_self hpos.ne']
    calc (∑ j : Fin d, a j ^ s) ^ (1 / s)
        ≤ (S ^ s) ^ (1 / s) := Real.rpow_le_rpow
            (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (ha j) s)
            ((div_le_one (Real.rpow_pos_of_pos hS s)).mp hsum_le1) (by positivity)
      _ = S := by rw [← Real.rpow_mul hS.le, mul_one_div_cancel hs.ne', Real.rpow_one]

private lemma sum_rpow_inv_le_card_mul_of_le {d : ℕ} {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j) :
    (∑ j : Fin d, a j ^ r) ^ (1 / r) ≤
      (d : ℝ) ^ (1 / r - 1 / s) * (∑ j : Fin d, a j ^ s) ^ (1 / s) := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, one_div,
      Real.zero_rpow (inv_ne_zero hr.ne'), Real.zero_rpow (inv_ne_zero hs.ne'), mul_zero, le_rfl]
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
      (f := fun j : Fin d ↦ a j ^ r) ((one_le_div hr).mpr hrs)
      (fun j _ ↦ Real.rpow_nonneg (ha j) r)
    simp only [Finset.card_univ, Fintype.card_fin] at hpow
    simp_rw [← Real.rpow_mul (ha _), mul_div_cancel₀ _ hr.ne'] at hpow
    have hsr : 0 ≤ ∑ j : Fin d, a j ^ r := Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (ha j) r
    have hss : 0 ≤ ∑ j : Fin d, a j ^ s := Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (ha j) s
    have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hsr _) hpow (div_nonneg zero_le_one hs.le)
    rw [← Real.rpow_mul hsr, show s / r * (1 / s) = 1 / r by field_simp [hr.ne', hs.ne'],
      Real.mul_rpow (Real.rpow_nonneg hd_pos.le _) hss, ← Real.rpow_mul hd_pos.le,
      show (s / r - 1) * (1 / s) = 1 / r - 1 / s by field_simp [hr.ne', hs.ne']] at hraise
    exact hraise

/-- Discrete $\ell^p$–$\ell^2$ norm equivalence for `0 < p < 2` and nonnegative `a`:
`(∑ j, a j ^ 2) ^ (1 / 2) ≤ (∑ j, a j ^ p) ^ (1 / p)` and
`(∑ j, a j ^ p) ^ (1 / p) ≤ d ^ (1 / p - 1 / 2) * (∑ j, a j ^ 2) ^ (1 / 2)`. -/
theorem dnormequi_lt_two {d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j) :
    (∑ j : Fin d, a j ^ 2) ^ (1 / 2 : ℝ) ≤ (∑ j : Fin d, a j ^ p) ^ (1 / p) ∧
      (∑ j : Fin d, a j ^ p) ^ (1 / p) ≤
        (d : ℝ) ^ (1 / p - 1 / 2) * (∑ j : Fin d, a j ^ 2) ^ (1 / 2 : ℝ) := by
  have h1 := sum_rpow_inv_le_of_le hp0 hp2.le ha
  have h2 := sum_rpow_inv_le_card_mul_of_le hp0 hp2.le ha
  simp_rw [Real.rpow_two] at h1 h2; exact ⟨h1, h2⟩

/-- Discrete $\ell^p$–$\ell^2$ norm equivalence for `2 < p` and nonnegative `a`:
`d ^ (1 / p - 1 / 2) * (∑ j, a j ^ 2) ^ (1 / 2) ≤ (∑ j, a j ^ p) ^ (1 / p)` and
`(∑ j, a j ^ p) ^ (1 / p) ≤ (∑ j, a j ^ 2) ^ (1 / 2)`. -/
theorem dnormequi_two_lt {d : ℕ} {p : ℝ} (hp2 : 2 < p)
    {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j) :
    (d : ℝ) ^ (1 / p - 1 / 2) * (∑ j : Fin d, a j ^ 2) ^ (1 / 2 : ℝ) ≤
        (∑ j : Fin d, a j ^ p) ^ (1 / p) ∧
      (∑ j : Fin d, a j ^ p) ^ (1 / p) ≤ (∑ j : Fin d, a j ^ 2) ^ (1 / 2 : ℝ) := by
  have hp_pos : 0 < p := by linarith
  have hright := sum_rpow_inv_le_of_le (by norm_num : (0 : ℝ) < 2) hp2.le ha
  have hbase := sum_rpow_inv_le_card_mul_of_le (by norm_num : (0 : ℝ) < 2) hp2.le ha
  simp_rw [Real.rpow_two] at hright hbase
  refine ⟨?_, hright⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Real.zero_rpow (inv_ne_zero hp_pos.ne')]
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hmul := mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hd_pos.le (1 / p - 1 / 2))
    rw [← mul_assoc, ← Real.rpow_add hd_pos] at hmul
    simpa [sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul] using hmul

/-- Unified discrete $\ell^p$–$\ell^2$ norm equivalence for all `p > 0` and all `d : ℕ`. -/
theorem dnormequi {d : ℕ} {p : ℝ} (hp0 : 0 < p) {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j) :
    dnormUnder d p * (∑ j : Fin d, a j ^ 2) ^ (1 / 2 : ℝ) ≤
        (∑ j : Fin d, a j ^ p) ^ (1 / p) ∧
      (∑ j : Fin d, a j ^ p) ^ (1 / p) ≤
        dnormOver d p * (∑ j : Fin d, a j ^ 2) ^ (1 / 2 : ℝ) := by
  rcases lt_trichotomy p 2 with hp | rfl | hp
  · rw [dnormUnder_of_lt_two d hp, one_mul, dnormOver_of_lt_two d hp]
    exact dnormequi_lt_two hp0 hp ha
  · simp only [dnormUnder_two, dnormOver_two, one_mul, Real.rpow_two]; exact ⟨le_rfl, le_rfl⟩
  · rw [dnormUnder_of_two_lt d hp, dnormOver_of_two_lt d hp, one_mul]
    exact dnormequi_two_lt hp ha

end DiscreteNormEquivalence

/-! ### 2. Continuous $L^p$–$L^1$ Norm Equivalence on Simplices -/

section AgouzalVassilevskiConstants

/-- Agouzal–Vassilevski upper constant `C_p` in simplicial quadratic $L^p$–$L^1$ norm
equivalence for dimension `d : ℕ` and exponent `p : ℝ≥0∞`. -/
noncomputable def agouzalConst (d : ℕ) (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then (d + 1 : ℝ) * (d + 2 : ℝ)
  else if p.toReal ≤ 1 then 1
  else (d + 1 : ℝ) * (d + 2 : ℝ) *
    (((d.factorial : ℝ) / ∏ j : Fin d, (p.toReal + (j : ℕ) + 1)) ^ (1 / p.toReal))

/-- Unapplied definitional unfolding of `agouzalConst`. -/
theorem agouzalConst_def :
    agouzalConst = fun (d : ℕ) (p : ℝ≥0∞) ↦
      if p = ⊤ then (d + 1 : ℝ) * (d + 2 : ℝ)
      else if p.toReal ≤ 1 then 1
      else (d + 1 : ℝ) * (d + 2 : ℝ) *
        (((d.factorial : ℝ) / ∏ j : Fin d, (p.toReal + (j : ℕ) + 1)) ^ (1 / p.toReal)) := by
  ext d p; rw [agouzalConst]

/-- Pointwise evaluation formula for `agouzalConst`. -/
@[simp]
theorem agouzalConst_apply (d : ℕ) (p : ℝ≥0∞) :
    agouzalConst d p =
      if p = ⊤ then (d + 1 : ℝ) * (d + 2 : ℝ)
      else if p.toReal ≤ 1 then 1
      else (d + 1 : ℝ) * (d + 2 : ℝ) *
        (((d.factorial : ℝ) / ∏ j : Fin d, (p.toReal + (j : ℕ) + 1)) ^ (1 / p.toReal)) := by
  rw [agouzalConst_def]

/-- Evaluation of `agouzalConst` at `p = ⊤`. -/
theorem agouzalConst_top (d : ℕ) : agouzalConst d ⊤ = (d + 1 : ℝ) * (d + 2 : ℝ) := by simp

/-- Evaluation of `agouzalConst` for finite `p` with `p ≤ 1`. -/
theorem agouzalConst_of_le_one (d : ℕ) {p : ℝ≥0∞} (hp_top : p ≠ ⊤) (hp1 : p.toReal ≤ 1) :
    agouzalConst d p = 1 := by simp [hp_top, hp1]

/-- Evaluation of `agouzalConst` for finite `p` with `1 < p`. -/
theorem agouzalConst_of_one_lt (d : ℕ) {p : ℝ≥0∞} (hp_top : p ≠ ⊤) (hp1 : 1 < p.toReal) :
    agouzalConst d p =
      (d + 1 : ℝ) * (d + 2 : ℝ) *
        (((d.factorial : ℝ) / ∏ j : Fin d, (p.toReal + (j : ℕ) + 1)) ^ (1 / p.toReal)) := by
  simp [hp_top, not_le.mpr hp1]

/-- Agouzal–Vassilevski lower constant `C_{1/p}^{-1/p}` in simplicial quadratic $L^p$–$L^1$ norm
equivalence for dimension `d : ℕ` and exponent `p : ℝ≥0∞`. -/
noncomputable def agouzalInvConst (d : ℕ) (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 1
  else if 1 ≤ p.toReal then 1
  else (agouzalConst d (ENNReal.ofReal (1 / p.toReal))) ^ (-(1 / p.toReal))

/-- Unapplied definitional unfolding of `agouzalInvConst`. -/
theorem agouzalInvConst_def :
    agouzalInvConst = fun (d : ℕ) (p : ℝ≥0∞) ↦
      if p = ⊤ then 1
      else if 1 ≤ p.toReal then 1
      else (agouzalConst d (ENNReal.ofReal (1 / p.toReal))) ^ (-(1 / p.toReal)) := by
  ext d p; rw [agouzalInvConst]

/-- Pointwise evaluation formula for `agouzalInvConst`. -/
@[simp]
theorem agouzalInvConst_apply (d : ℕ) (p : ℝ≥0∞) :
    agouzalInvConst d p =
      if p = ⊤ then 1
      else if 1 ≤ p.toReal then 1
      else (agouzalConst d (ENNReal.ofReal (1 / p.toReal))) ^ (-(1 / p.toReal)) := by
  rw [agouzalInvConst_def]

/-- Strict positivity of `agouzalConst d p` for all `d` and `p`. -/
theorem agouzalConst_pos (d : ℕ) (p : ℝ≥0∞) : 0 < agouzalConst d p := by
  rw [agouzalConst_apply]; split_ifs with htop h1
  · positivity
  · positivity
  · have hprod : 0 < ∏ j : Fin d, (p.toReal + (j : ℕ) + 1) := Finset.prod_pos fun j _ ↦ by
      linarith [not_le.mp h1, (Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]
    have hpow := Real.rpow_pos_of_pos
      (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) hprod) (1 / p.toReal)
    positivity

/-- Strict positivity of `agouzalInvConst d p` for all `d` and `p`. -/
theorem agouzalInvConst_pos (d : ℕ) (p : ℝ≥0∞) : 0 < agouzalInvConst d p := by
  rw [agouzalInvConst_apply]; split_ifs <;>
    first | exact zero_lt_one | exact Real.rpow_pos_of_pos (agouzalConst_pos d _) _

private lemma tendsto_sum_fin {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun q ↦ ∑ i ∈ s, f i q) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Limit of `agouzalConst d q` as `q → +∞`: `C_∞ = (d + 1)(d + 2)`. -/
theorem tendsto_agouzalConst_atTop (d : ℕ) :
    Tendsto (fun q : ℝ ↦ agouzalConst d (ENNReal.ofReal q)) atTop (𝓝 (agouzalConst d ⊤)) := by
  rw [agouzalConst_top]
  have hlog (c : ℝ) : Tendsto (fun q : ℝ ↦ Real.log (q + c) / q) atTop (𝓝 0) := by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_atTop_add_const_right _ c tendsto_id)
    have h2 : Tendsto (fun q : ℝ ↦ 1 + c * q⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero)
    refine Tendsto.congr' ?_ (by simpa using h1.mul h2)
    filter_upwards [eventually_gt_atTop (max (0 : ℝ) (-c))] with q hq
    have hq0 : 0 < q := (max_lt_iff.mp hq).1
    have hqc : q + c ≠ 0 := by linarith [(max_lt_iff.mp hq).2]
    field_simp [hq0.ne', hqc]
  have hexp_lim : Tendsto (fun q : ℝ ↦
      (Real.log (d.factorial : ℝ) - ∑ j : Fin d, Real.log (q + (j : ℕ) + 1)) / q)
      atTop (𝓝 0) := by
    have ht1 : Tendsto (fun q : ℝ ↦ Real.log (d.factorial : ℝ) * q⁻¹) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds (x := Real.log (d.factorial : ℝ))).mul tendsto_inv_atTop_zero
    have ht2 := tendsto_sum_fin Finset.univ
      (fun (j : Fin d) q ↦ Real.log (q + ((j : ℕ) + 1 : ℝ)) / q) (fun _ ↦ 0)
      fun j _ ↦ hlog ((j : ℕ) + 1 : ℝ)
    refine Tendsto.congr (fun q ↦ ?_) (by simpa using ht1.sub ht2)
    simp only [sub_div, Finset.sum_div, add_assoc]; ring
  have hrpow_lim : Tendsto (fun q : ℝ ↦
      ((d.factorial : ℝ) / ∏ j : Fin d, (q + (j : ℕ) + 1)) ^ (1 / q)) atTop (𝓝 1) := by
    refine Tendsto.congr' ?_
      (by simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hexp_lim)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
    have hfac : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hterm : ∀ j : Fin d, (0 : ℝ) < q + (j : ℕ) + 1 := fun j ↦ by positivity
    have hprod : 0 < ∏ j : Fin d, (q + (j : ℕ) + 1) := Finset.prod_pos fun j _ ↦ hterm j
    rw [← Real.log_prod (fun j _ ↦ (hterm j).ne'), ← Real.log_div hfac.ne' hprod.ne',
      div_eq_mul_inv, Real.exp_mul, Real.exp_log (div_pos hfac hprod), one_div]
  refine Tendsto.congr' ?_ (by simpa only [mul_one] using tendsto_const_nhds.mul hrpow_lim)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
  rw [agouzalConst_of_one_lt d ENNReal.ofReal_ne_top
      (by rwa [ENNReal.toReal_ofReal (by linarith)]),
    ENNReal.toReal_ofReal (by linarith)]

/-- Limit of `agouzalInvConst d q` as `q → +∞`: `C_{1/∞} = 1`. -/
theorem tendsto_agouzalInvConst_atTop (d : ℕ) :
    Tendsto (fun q : ℝ ↦ agouzalInvConst d (ENNReal.ofReal q)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
  simp [ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (zero_le_one.trans hq), hq]

end AgouzalVassilevskiConstants

section QuadratureAndBeta

private lemma continuous_barycentricCoord {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    Continuous (fun x ↦ FiniteElement.barycentricCoord T i x) :=
  (contDiff_affineMap (FiniteElement.barycentricCoord T i) 0).continuous

private lemma barycentricCoord_mem_closedSimplex_nonneg {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ T.closedSimplex) (i : Fin (d + 1)) :
    0 ≤ FiniteElement.barycentricCoord T i x :=
  (FiniteElement.mem_closedSimplex_iff_barycentricCoord_nonneg T).mp hx i

private lemma barycentricCoord_mem_closedSimplex_le_one {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ T.closedSimplex) (i : Fin (d + 1)) :
    FiniteElement.barycentricCoord T i x ≤ 1 := by
  have hle := Finset.single_le_sum
    (fun j _ ↦ barycentricCoord_mem_closedSimplex_nonneg T hx j) (Finset.mem_univ i)
  rwa [FiniteElement.sum_barycentricCoord] at hle

private lemma eq_sum_barycentricCoord_smul {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ i : Fin (d + 1), FiniteElement.barycentricCoord T i x • T.points i := by
  have h1 := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw := (FiniteElement.simplexAffineBasis T).sum_coord_apply_eq_one x
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at h1
  simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_apply]
    using h1.symm

private lemma barycentricCoord_sum_smul {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {lam : Fin (d + 1) → ℝ}
    (hlam : ∑ i : Fin (d + 1), lam i = 1) (k : Fin (d + 1)) :
    FiniteElement.barycentricCoord T k (∑ i : Fin (d + 1), lam i • T.points i) = lam k := by
  have hcomb : ∑ i : Fin (d + 1), lam i • T.points i =
      Finset.univ.affineCombination ℝ (FiniteElement.simplexAffineBasis T) lam := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hlam]
    simp [FiniteElement.simplexAffineBasis_apply]
  rw [hcomb, FiniteElement.barycentricCoord_def]
  exact (FiniteElement.simplexAffineBasis T).coord_apply_combination_of_mem
    (Finset.mem_univ k) hlam

private lemma sum_smul_mem_closedSimplex {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {lam : Fin (d + 1) → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin (d + 1), lam i = 1) :
    (∑ i : Fin (d + 1), lam i • T.points i) ∈ T.closedSimplex := by
  rw [FiniteElement.mem_closedSimplex_iff_barycentricCoord_nonneg]
  intro k; rw [barycentricCoord_sum_smul T hsum k]; exact hnonneg k

private lemma quadraticFun_eval_affineCombination {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) (b : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    {lam : Fin (d + 1) → ℝ} (hlam : ∑ i : Fin (d + 1), lam i = 1) :
    let v := quadraticFun H b s
    let c : Fin (d + 1) → Fin (d + 1) → ℝ := fun i j ↦
      2 * v ((1 / 2 : ℝ) • (T.points i + T.points j)) - v (T.points i) - v (T.points j)
    v (∑ i : Fin (d + 1), lam i • T.points i) =
      ∑ i : Fin (d + 1), v (T.points i) * lam i +
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), c i j * lam i * lam j := by
  intro v c
  let B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y z ↦ y.ofLp ⬝ᵥ (H *ᵥ z.ofLp)
  have hB_symm : ∀ y z, B y z = B z y := fun y z ↦ by
    dsimp [B]; rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hH.eq]
  have hc_eq : ∀ i j : Fin (d + 1), c i j = (1 / 4 : ℝ) *
      (2 * B (T.points i) (T.points j) - B (T.points i) (T.points i) -
        B (T.points j) (T.points j)) := fun i j ↦ by
    have hBm : B ((1 / 2 : ℝ) • (T.points i + T.points j))
        ((1 / 2 : ℝ) • (T.points i + T.points j)) = (1 / 4 : ℝ) *
        (B (T.points i) (T.points i) + 2 * B (T.points i) (T.points j) +
          B (T.points j) (T.points j)) := by
      simp only [B, WithLp.ofLp_smul, WithLp.ofLp_add, smul_dotProduct, Matrix.mulVec_smul,
        dotProduct_smul, add_dotProduct, Matrix.mulVec_add, dotProduct_add, smul_eq_mul]
      have hsym := hB_symm (T.points j) (T.points i); dsimp [B] at hsym; linarith
    have him : ⟪b, (1 / 2 : ℝ) • (T.points i + T.points j)⟫_ℝ =
        (1 / 2 : ℝ) * (⟪b, T.points i⟫_ℝ + ⟪b, T.points j⟫_ℝ) := by
      rw [inner_smul_right, inner_add_right]
    simp only [c, v, quadraticFun_apply]
    change 2 * ((1 / 2 : ℝ) * B ((1 / 2 : ℝ) • (T.points i + T.points j))
        ((1 / 2 : ℝ) • (T.points i + T.points j)) +
        ⟪b, (1 / 2 : ℝ) • (T.points i + T.points j)⟫_ℝ + s) -
      ((1 / 2 : ℝ) * B (T.points i) (T.points i) + ⟪b, T.points i⟫_ℝ + s) -
      ((1 / 2 : ℝ) * B (T.points j) (T.points j) + ⟪b, T.points j⟫_ℝ + s) = _
    rw [hBm, him]; ring
  have hquad : B (∑ i, lam i • T.points i) (∑ i, lam i • T.points i) =
      ∑ i, ∑ j, lam i * lam j * B (T.points i) (T.points j) := by
    simp only [B, WithLp.ofLp_sum, WithLp.ofLp_smul, sum_dotProduct, smul_dotProduct,
      Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym := hB_symm (T.points j) (T.points i); dsimp [B] at hsym; rw [hsym]; ring
  have hlin : ⟪b, ∑ i, lam i • T.points i⟫_ℝ = ∑ i, lam i * ⟪b, T.points i⟫_ℝ := by
    rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ inner_smul_right _ _ _
  have hsum_c : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), c i j * lam i * lam j =
      (1 / 2 : ℝ) * ∑ i, ∑ j, lam i * lam j * B (T.points i) (T.points j) -
        (1 / 2 : ℝ) * ∑ i, lam i * B (T.points i) (T.points i) := by
    simp_rw [hc_eq]
    have hsplit : ∀ i j : Fin (d + 1), (1 / 4 : ℝ) * (2 * B (T.points i) (T.points j) -
        B (T.points i) (T.points i) - B (T.points j) (T.points j)) * lam i * lam j =
        (1 / 2 : ℝ) * (lam i * lam j * B (T.points i) (T.points j)) -
        (1 / 4 : ℝ) * (lam i * B (T.points i) (T.points i)) * lam j -
        (1 / 4 : ℝ) * lam i * (lam j * B (T.points j) (T.points j)) := fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hlam, mul_one]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hlam, mul_one]; ring
  have hv_sum : ∑ i : Fin (d + 1), v (T.points i) * lam i =
      (1 / 2 : ℝ) * ∑ i, lam i * B (T.points i) (T.points i) +
        ∑ i, lam i * ⟪b, T.points i⟫_ℝ + s := by
    have hs : ∑ i : Fin (d + 1), s * lam i = s := by rw [← Finset.mul_sum, hlam, mul_one]
    simp only [v, quadraticFun_apply, add_mul, Finset.sum_add_distrib, hs]
    congr 2
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [B]; ring
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  dsimp [v]; rw [quadraticFun_apply]
  change (1 / 2 : ℝ) * B (∑ i, lam i • T.points i) (∑ i, lam i • T.points i) +
      ⟪b, ∑ i, lam i • T.points i⟫_ℝ + s = _
  rw [hquad, hlin, hsum_c, hv_sum]; ring

private lemma integrableOn_fin_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) T.closedSimplex) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) T.closedSimplex := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_barycentricCoord_one {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    ∫ x in T.closedSimplex, FiniteElement.barycentricCoord T i x =
      volume.real T.closedSimplex / (d + 1 : ℝ) := by
  classical
  let μ : Fin (d + 1) → ℕ := fun k ↦ if k = i then 1 else 0
  have hfun : (fun x ↦ FiniteElement.barycentricCoord T i x) =
      fun x ↦ ∏ k : Fin (d + 1), FiniteElement.barycentricCoord T k x ^ μ k := by
    ext x; rw [Finset.prod_eq_single i (fun k _ hk ↦ by simp [μ, hk])
      (fun hi ↦ (hi (mem_univ i)).elim)]; simp [μ]
  have hprod : ∏ k : Fin (d + 1), ((μ k).factorial : ℝ) = 1 :=
    Finset.prod_eq_one fun k _ ↦ by by_cases hk : k = i <;> simp [μ, hk]
  rw [hfun, FiniteElement.integral_prod_barycentricCoord_pow_closedSimplex T μ,
    show ∑ k : Fin (d + 1), μ k = 1 by simp [μ], hprod, mul_one, add_comm 1 d,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)]

private lemma integral_barycentricCoord_mul_ne {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {i j : Fin (d + 1)} (hij : i ≠ j) :
    ∫ x in T.closedSimplex,
        FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T j x =
      volume.real T.closedSimplex / ((d + 1 : ℝ) * (d + 2 : ℝ)) := by
  classical
  let μ : Fin (d + 1) → ℕ := fun k ↦ (if k = i then 1 else 0) + (if k = j then 1 else 0)
  have hfun : (fun x ↦ FiniteElement.barycentricCoord T i x *
        FiniteElement.barycentricCoord T j x) =
      fun x ↦ ∏ k : Fin (d + 1), FiniteElement.barycentricCoord T k x ^ μ k := by
    ext x
    have hpair : ∏ k ∈ ({i, j} : Finset (Fin (d + 1))),
        FiniteElement.barycentricCoord T k x ^ μ k =
        FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T j x := by
      rw [Finset.prod_pair hij]; simp [μ, hij, hij.symm]
    rw [← hpair]
    exact Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ by
      have hki : k ≠ i := fun h ↦ hk (h ▸ mem_insert_self _ _)
      have hkj : k ≠ j := fun h ↦ hk (h ▸ mem_insert_of_mem (mem_singleton_self _))
      simp [μ, hki, hkj]
  have hprod : ∏ k : Fin (d + 1), ((μ k).factorial : ℝ) = 1 := Finset.prod_eq_one fun k _ ↦ by
    by_cases hki : k = i <;> by_cases hkj : k = j
    · exact (hij (hki.symm.trans hkj)).elim
    · subst hki; simp [μ, hij]
    · subst hkj; simp [μ, hij.symm]
    · simp [μ, hki, hkj]
  rw [hfun, FiniteElement.integral_prod_barycentricCoord_pow_closedSimplex T μ,
    show ∑ k : Fin (d + 1), μ k = 2 by simp [μ, Finset.sum_add_distrib], hprod, mul_one,
    show 2 + d = d + 2 by omega, Nat.factorial_succ (d + 1), Nat.factorial_succ d]
  push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)]; ring

/-- **Exact quadratic quadrature identity** on any nondegenerate `d`-simplex `T`: for every
`v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2`,
`∫ x in T.closedSimplex, v x` equals
`(|T| / ((d + 1) * (d + 2))) * (∑ i, v (T.points i) + (d + 1) ^ 2 * v T.centroid)`. -/
theorem integral_polyFunTwo_eq_centroid_add_points {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2) :
    ∫ x in T.closedSimplex, v x =
      (volume.real T.closedSimplex / ((d + 1 : ℝ) * (d + 2 : ℝ))) *
        (∑ i : Fin (d + 1), v (T.points i) + (d + 1 : ℝ) ^ 2 * v T.centroid) := by
  obtain ⟨H, b, s, hH, rfl⟩ := mem_polyFunSubmodule_two_iff_quadraticFun.mp hv
  let c : Fin (d + 1) → Fin (d + 1) → ℝ := fun i j ↦
    2 * quadraticFun H b s ((1 / 2 : ℝ) • (T.points i + T.points j)) -
      quadraticFun H b s (T.points i) - quadraticFun H b s (T.points j)
  have hcc : ∀ i, c i i = 0 := fun i ↦ by
    have hmid : (1 / 2 : ℝ) • (T.points i + T.points i) = T.points i := by
      rw [← two_smul ℝ (T.points i), smul_smul]; norm_num
    dsimp [c]; rw [hmid]; ring
  have hexp : ∀ x, quadraticFun H b s x = ∑ i : Fin (d + 1), quadraticFun H b s (T.points i) *
      FiniteElement.barycentricCoord T i x + ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      c i j * FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T j x :=
    fun x ↦ by
      have hx :=
        quadraticFun_eval_affineCombination T hH b s (FiniteElement.sum_barycentricCoord T x)
      dsimp at hx; rwa [← eq_sum_barycentricCoord_smul T x] at hx
  have hint_lin : ∀ i : Fin (d + 1), IntegrableOn (fun x ↦ quadraticFun H b s (T.points i) *
      FiniteElement.barycentricCoord T i x) T.closedSimplex := fun i ↦
    (continuous_const.mul (continuous_barycentricCoord T i)).continuousOn.integrableOn_compact
      T.isCompact_closedSimplex
  have hint_quad : ∀ i j : Fin (d + 1), IntegrableOn (fun x ↦ c i j *
      FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T j x)
      T.closedSimplex := fun i j ↦ ((continuous_const.mul (continuous_barycentricCoord T i)).mul
        (continuous_barycentricCoord T j)).continuousOn.integrableOn_compact
        T.isCompact_closedSimplex
  have hint_qs : ∀ i : Fin (d + 1), IntegrableOn (fun x ↦ ∑ j : Fin (d + 1),
      c i j * FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T j x)
      T.closedSimplex := fun i ↦ integrableOn_fin_sum Finset.univ T _ fun j _ ↦ hint_quad i j
  have hLHS : ∫ x in T.closedSimplex, quadraticFun H b s x =
      (volume.real T.closedSimplex / (d + 1 : ℝ)) *
        (∑ i : Fin (d + 1), quadraticFun H b s (T.points i)) +
      (volume.real T.closedSimplex / ((d + 1 : ℝ) * (d + 2 : ℝ))) *
        (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), c i j) := by
    rw [setIntegral_congr_fun T.measurableSet_closedSimplex fun x _ ↦ hexp x,
      integral_add (integrableOn_fin_sum Finset.univ T _ fun i _ ↦ hint_lin i)
        (integrableOn_fin_sum Finset.univ T _ fun i _ ↦ hint_qs i),
      integral_finsetSum Finset.univ fun i _ ↦ hint_lin i,
      integral_finsetSum Finset.univ fun i _ ↦ hint_qs i]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_barycentricCoord_one, mul_comm]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint_quad i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [mul_assoc]; rw [integral_const_mul]
      by_cases hij : i = j
      · subst hij; simp [hcc i]
      · rw [integral_barycentricCoord_mul_ne T hij, mul_comm]
  have hcent_lam : ∑ _i : Fin (d + 1), ((d : ℝ) + 1)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]; exact mul_inv_cancel₀ (by positivity)
  have hcent_pt : T.centroid = ∑ i : Fin (d + 1), ((d : ℝ) + 1)⁻¹ • T.points i := by
    rw [← FiniteElement.simplexBarycenter_def, FiniteElement.simplexBarycenter_eq_sum,
      Finset.smul_sum]
  have hcent_eval := quadraticFun_eval_affineCombination T hH b s hcent_lam
  dsimp at hcent_eval; rw [← hcent_pt] at hcent_eval
  have hc_sum : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), c i j =
      (d + 1 : ℝ) ^ 2 * quadraticFun H b s T.centroid -
        (d + 1 : ℝ) * ∑ i : Fin (d + 1), quadraticFun H b s (T.points i) := by
    have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
    have hmul := congrArg ((d + 1 : ℝ) ^ 2 * ·) hcent_eval
    simp only [mul_add, Finset.mul_sum] at hmul
    have hlin_c : (∑ i : Fin (d + 1), (d + 1 : ℝ) ^ 2 *
        (quadraticFun H b s (T.points i) * ((d : ℝ) + 1)⁻¹)) =
        (d + 1 : ℝ) * ∑ i : Fin (d + 1), quadraticFun H b s (T.points i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hd1]
    have hquad_c : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (d + 1 : ℝ) ^ 2 *
        (c i j * ((d : ℝ) + 1)⁻¹ * ((d : ℝ) + 1)⁻¹)) = ∑ i : Fin (d + 1), ∑ j, c i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by field_simp [hd1]
    rw [hlin_c, hquad_c] at hmul; linarith
  rw [hLHS, hc_sum]
  field_simp [show (d + 1 : ℝ) ≠ 0 by positivity, show (d + 2 : ℝ) ≠ 0 by positivity]; ring

private lemma integral_one_sub_sum_rpow_fullSimplex (m : ℕ) :
    ∀ {p : ℝ}, 0 ≤ p →
      ∫ u in TauCeti.fullSimplex m, (1 - ∑ i : Fin m, u i) ^ p =
        1 / ∏ j : Fin m, (p + (j : ℕ) + 1) := by
  induction m with
  | zero =>
    intro p _
    have hvol : volume.real (TauCeti.fullSimplex 0) = 1 := by
      simpa using TauCeti.volume_real_fullSimplex 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Real.one_rpow, setIntegral_const,
      smul_eq_mul, mul_one, hvol, Finset.prod_empty, div_one]
  | succ m ih =>
    intro p hp
    have hu : ∀ i : Fin (m + 1), Continuous fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦ u i :=
      fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).continuous
    have hsum_cont : Continuous fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦ ∑ i, u i := by fun_prop
    have hcont : Continuous fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (1 - ∑ i : Fin (m + 1), u i) ^ p :=
      (continuous_const.sub hsum_cont).rpow_const fun _ ↦ Or.inr hp
    rw [TauCeti.setIntegral_fullSimplex_eq_iterated
      (hcont.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex _)) 0]
    have hinner (y : Fin m → ℝ) (hy : y ∈ TauCeti.coordinateSimplex (Fin m)) :
        ∫ t in Icc 0 (1 - ∑ k, y k), (1 - ∑ i : Fin (m + 1),
          (toLp 2 (Fin.insertNth 0 t y) : EuclideanSpace ℝ (Fin (m + 1))) i) ^ p =
          (1 - ∑ k, y k) ^ (p + 1) / (p + 1) := by
      set S : ℝ := 1 - ∑ k, y k
      have hS : 0 ≤ S := sub_nonneg.mpr ((TauCeti.mem_coordinateSimplex _ _).1 hy).2
      have hfun : ∀ t : ℝ, (1 - ∑ i : Fin (m + 1),
          (toLp 2 (Fin.insertNth 0 t y) : EuclideanSpace ℝ (Fin (m + 1))) i) ^ p =
          (S - t) ^ p := fun t ↦ by
        rw [Fin.sum_univ_succ]; simp only [Fin.insertNth_zero]
        change (1 - (t + ∑ k : Fin m, y k)) ^ p = (S - t) ^ p
        rw [show 1 - (t + ∑ k : Fin m, y k) = S - t by dsimp [S]; ring]
      simp_rw [hfun]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ p) S, sub_self, sub_zero,
        integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
    rw [setIntegral_congr_fun (TauCeti.isClosed_coordinateSimplex _).measurableSet hinner,
      TauCeti.setIntegral_coordinateSimplex_eq_fullSimplex, integral_div, ih (by linarith),
      Fin.prod_univ_succ, div_div]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hprod_eq : ∏ j : Fin m, (p + 1 + (j : ℝ) + 1) =
        ∏ j : Fin m, (p + ((j : ℝ) + 1) + 1) := Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hprod_eq, mul_comm (p + 1)]

private lemma coordBarycentric_simplexMapAmbient_perm {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) (u : EuclideanSpace ℝ (Fin d)) :
    Affine.Simplex.coordBarycentric (TauCeti.simplexMapAmbient σ u) 0 =
      Affine.Simplex.coordBarycentric u (σ.symm 0) := by
  rw [Affine.Simplex.coordBarycentric_zero]
  have hcomp : ∀ j : Fin d,
      TauCeti.simplexMapAmbient σ u j = Affine.Simplex.coordBarycentric u (σ.symm j.succ) := by
    intro j; rw [TauCeti.simplexMapAmbient_apply]
    have hsum : (∑ k : Fin (d + 1) with σ k = j.succ,
        Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ m, u m) (fun m ↦ u m) k) =
        Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ m, u m) (fun m ↦ u m) (σ.symm j.succ) := by
      refine Finset.sum_eq_single (σ.symm j.succ) (fun k hk hne ↦ ?_) (fun hnot ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact (hne (σ.eq_symm_apply.mpr hk)).elim
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply,
          not_true_eq_false] at hnot
    rw [hsum]; cases σ.symm j.succ using Fin.cases with | zero => simp | succ m => simp
  simp_rw [hcomp]
  have htot : Affine.Simplex.coordBarycentric u (σ.symm 0) +
      ∑ j : Fin d, Affine.Simplex.coordBarycentric u (σ.symm j.succ) = 1 := by
    rw [← Fin.sum_univ_succ (f := fun k ↦ Affine.Simplex.coordBarycentric u (σ.symm k)),
      Equiv.sum_comp σ.symm (fun k ↦ Affine.Simplex.coordBarycentric u k),
      Affine.Simplex.sum_coordBarycentric]
  linarith

/-- **Simplicial real-power Beta integral** on any nondegenerate `d`-simplex `T`: for all
`i : Fin (d + 1)` and `0 < p`,
`∫ x in T.closedSimplex, barycentricCoord T i x ^ p = |T| * d! / ∏ j : Fin d, (p + j + 1)`. -/
theorem integral_barycentricCoord_rpow {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    {p : ℝ} (hp : 0 < p) :
    ∫ x in T.closedSimplex, FiniteElement.barycentricCoord T i x ^ p =
      volume.real T.closedSimplex * (d.factorial : ℝ) /
        ∏ j : Fin d, (p + (j : ℕ) + 1) := by
  have hpull : ∫ x in T.closedSimplex, FiniteElement.barycentricCoord T i x ^ p =
      |LinearMap.det T.coordLinear| *
        ∫ u in TauCeti.fullSimplex d, Affine.Simplex.coordBarycentric u i ^ p := by
    rw [← T.image_coordMap_fullSimplex,
      integral_image_eq_integral_abs_det_fderiv_smul volume (TauCeti.measurableSet_fullSimplex d)
        (fun u _ ↦ (T.hasFDerivAt_coordMap u).hasFDerivWithinAt) T.coordMap_injective.injOn]
    simp_rw [smul_eq_mul]; rw [integral_const_mul]; congr 1
    exact setIntegral_congr_fun (TauCeti.measurableSet_fullSimplex d) fun u _ ↦ by
      rw [FiniteElement.barycentricCoord_coordMap]
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 i
  have hperm : ∫ u in TauCeti.fullSimplex d, Affine.Simplex.coordBarycentric u i ^ p =
      ∫ u in TauCeti.fullSimplex d, (1 - ∑ j : Fin d, u j) ^ p := by
    have hcomp := ContinuousAffineMap.setIntegral_comp_of_image_eq volume
      (TauCeti.simplexMapAmbient σ)
      (TauCeti.isCompact_fullSimplex d).measure_lt_top.ne
      (TauCeti.image_simplexMapAmbient_perm σ)
      (fun (u : EuclideanSpace ℝ (Fin d)) ↦ (1 - ∑ j : Fin d, u j) ^ p)
    have hfun : (fun u : EuclideanSpace ℝ (Fin d) ↦ Affine.Simplex.coordBarycentric u i ^ p) =
        fun u ↦ (1 - ∑ j : Fin d, (TauCeti.simplexMapAmbient σ u) j) ^ p := by
      ext u
      have h0 : 1 - ∑ j : Fin d, (TauCeti.simplexMapAmbient σ u) j =
          Affine.Simplex.coordBarycentric (TauCeti.simplexMapAmbient σ u) 0 := rfl
      rw [h0, coordBarycentric_simplexMapAmbient_perm]; simp [σ]
    rw [hfun, hcomp]
  rw [hpull, hperm, integral_one_sub_sum_rpow_fullSimplex d hp.le,
    SimplexSpline.volume_real_closedSimplex]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)]

end QuadratureAndBeta

section LinearMajorant

private def shiftWeights {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) (t : ℝ) (a : Fin n) : ℝ :=
  lam a + (if a = i then t else if a = j then -t else 0)

private lemma sum_univ_mul_delta {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℝ) (φ : Fin n → ℝ) :
    ∑ a : Fin n, φ a * (if a = i then t else if a = j then -t else 0) = t * (φ i - φ j) := by
  have hsplit : ∀ a : Fin n, φ a * (if a = i then t else if a = j then -t else 0) =
      (if a = i then φ i * t else 0) + (if a = j then -(φ j * t) else 0) := fun a ↦ by
    by_cases hai : a = i
    · simp [hai, hij]
    · by_cases haj : a = j
      · simp [haj, hij.symm]
      · simp [hai, haj]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp; ring

private lemma sum_shiftWeights {n : ℕ} (lam : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    ∑ a : Fin n, shiftWeights lam i j t a = ∑ a : Fin n, lam a := by
  simp_rw [shiftWeights, Finset.sum_add_distrib]
  have hz := sum_univ_mul_delta hij t (fun _ ↦ (1 : ℝ))
  simp only [one_mul, sub_self, mul_zero] at hz
  rw [hz, add_zero]

private lemma shiftWeights_nonneg {n : ℕ} {lam : Fin n → ℝ} (hnn : ∀ a, 0 ≤ lam a)
    (i j a : Fin n) : 0 ≤ shiftWeights lam i j (-lam i) a := by
  dsimp [shiftWeights]; split_ifs with h1 h2
  · rw [h1]; linarith
  · linarith [hnn a, hnn i]
  · linarith [hnn a]

private lemma card_shiftWeights_zero {n : ℕ} {lam : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j)
    (hi : 0 < lam i) (hj : 0 < lam j) :
    (Finset.univ.filter fun a ↦ 0 < shiftWeights lam i j (-lam i) a).card ≤
      (Finset.univ.filter fun a ↦ 0 < lam a).card - 1 := by
  have hsub : (Finset.univ.filter fun a ↦ 0 < shiftWeights lam i j (-lam i) a) ⊆
      (Finset.univ.filter fun a ↦ 0 < lam a).erase i := by
    intro a ha; rw [Finset.mem_filter] at ha
    have hai : a ≠ i := by intro h; subst h; simp [shiftWeights] at ha
    refine Finset.mem_erase.mpr ⟨hai, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩⟩
    by_cases haj : a = j
    · subst haj; exact hj
    · simpa [shiftWeights, hai, haj] using ha.2
  have himem : i ∈ Finset.univ.filter fun a ↦ 0 < lam a :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem himem] at hle

private lemma weights_nonneg_of_lam_induction {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv_nonneg : ∀ x ∈ T.closedSimplex, 0 ≤ v x) (c : Fin (d + 1) → Fin (d + 1) → ℝ)
    (hc_symm : ∀ i j, c i j = c j i) (hc_diag : ∀ i, c i i = 0)
    (hv_rep : ∀ lam : Fin (d + 1) → ℝ, (∑ i, lam i = 1) →
      v (∑ i, lam i • T.points i) =
        ∑ i, v (T.points i) * lam i + ∑ i, ∑ j, c i j * lam i * lam j) :
    ∀ (k : ℕ) (lam : Fin (d + 1) → ℝ), (∀ i, 0 ≤ lam i) → (∑ i, lam i = 1) →
      (Finset.univ.filter fun i ↦ 0 < lam i).card ≤ k →
      0 ≤ ∑ i, v (T.points i) * lam i + ∑ i, ∑ j, min (c i j) 0 * lam i * lam j := by
  intro k; induction k with
  | zero =>
    intro lam hnn hsum hcard
    have hsupp := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hlam0 : ∀ i, lam i = 0 := fun i ↦ le_antisymm (not_lt.mp fun hi ↦ by
      have hm : i ∈ Finset.univ.filter fun j ↦ 0 < lam j := Finset.mem_filter.mpr ⟨mem_univ i, hi⟩
      rw [hsupp] at hm; exact Finset.notMem_empty i hm) (hnn i)
    simp [hlam0] at hsum
  | succ k ih =>
    intro lam hnn hsum hcard; classical
    let m : Fin (d + 1) → Fin (d + 1) → ℝ := fun a b ↦ min (c a b) 0
    let w : (Fin (d + 1) → ℝ) → ℝ := fun μ ↦
      ∑ a, v (T.points a) * μ a + ∑ a, ∑ b, m a b * μ a * μ b
    by_cases hex : ∃ i j : Fin (d + 1), i ≠ j ∧ 0 < lam i ∧ 0 < lam j ∧ 0 < c i j
    · obtain ⟨i, j, hij, hi, hj, hcij⟩ := hex
      have hm_ii : m i i = 0 := by simp [m, hc_diag]
      have hm_jj : m j j = 0 := by simp [m, hc_diag]
      have hm_ij : m i j = 0 := min_eq_right hcij.le
      have hm_ji : m j i = 0 := min_eq_right (hc_symm i j ▸ hcij).le
      have hw_aff : ∀ t : ℝ, w (shiftWeights lam i j t) =
          w lam + t * ((v (T.points i) - v (T.points j)) +
            (∑ b, m i b * lam b - ∑ b, m j b * lam b +
              (∑ a, m a i * lam a - ∑ a, m a j * lam a))) := fun t ↦ by
        let δ : Fin (d + 1) → ℝ := fun a ↦ if a = i then t else if a = j then -t else 0
        have hcross : ∑ a, ∑ b, m a b * δ a * δ b = 0 := by
          have hin : ∀ a, ∑ b, m a b * δ a * δ b = (t * (m a i - m a j)) * δ a := fun a ↦ by
            rw [sum_univ_mul_delta hij t (fun b ↦ m a b * δ a)]; ring
          rw [Finset.sum_congr rfl fun a _ ↦ hin a,
            sum_univ_mul_delta hij t (fun a ↦ t * (m a i - m a j))]
          simp [hm_ii, hm_jj, hm_ij, hm_ji]
        have hs1 : ∑ a, ∑ b, m a b * δ a * lam b =
            t * (∑ b, m i b * lam b - ∑ b, m j b * lam b) := by
          rw [Finset.sum_comm]
          have hin : ∀ b, ∑ a, m a b * δ a * lam b = t * (m i b * lam b - m j b * lam b) :=
            fun b ↦ by
              simp_rw [mul_right_comm (m _ b) (δ _) (lam b)]
              exact sum_univ_mul_delta hij t (fun a ↦ m a b * lam b)
          rw [Finset.sum_congr rfl fun b _ ↦ hin b, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hs2 : ∑ a, ∑ b, m a b * lam a * δ b =
            t * (∑ a, m a i * lam a - ∑ a, m a j * lam a) := by
          rw [Finset.sum_congr rfl fun a _ ↦ sum_univ_mul_delta hij t (fun b ↦ m a b * lam a),
            ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hlin : ∑ a, v (T.points a) * shiftWeights lam i j t a =
            ∑ a, v (T.points a) * lam a + t * (v (T.points i) - v (T.points j)) := by
          simp_rw [shiftWeights, mul_add, Finset.sum_add_distrib,
            sum_univ_mul_delta hij t (fun a ↦ v (T.points a))]
        have hexp : ∀ a b, m a b * shiftWeights lam i j t a * shiftWeights lam i j t b =
            m a b * lam a * lam b + m a b * δ a * lam b + m a b * lam a * δ b +
              m a b * δ a * δ b := fun a b ↦ by dsimp [shiftWeights, δ]; ring
        change ∑ a, v (T.points a) * shiftWeights lam i j t a +
            ∑ a, ∑ b, m a b * shiftWeights lam i j t a * shiftWeights lam i j t b = _
        simp_rw [hexp, Finset.sum_add_distrib, hcross, add_zero, hs1, hs2, hlin]
        dsimp [w]; ring
      let lam1 := shiftWeights lam i j (-lam i)
      let lam2 := shiftWeights lam j i (-lam j)
      have hw1 : 0 ≤ w lam1 := ih lam1 (shiftWeights_nonneg hnn i j)
        ((sum_shiftWeights lam hij _).trans hsum)
        ((card_shiftWeights_zero hij hi hj).trans (by omega))
      have hw2 : 0 ≤ w lam2 := ih lam2 (shiftWeights_nonneg hnn j i)
        ((sum_shiftWeights lam hij.symm _).trans hsum)
        ((card_shiftWeights_zero hij.symm hj hi).trans (by omega))
      have hlam2_eq : lam2 = shiftWeights lam i j (lam j) := by
        ext a; dsimp [lam2, shiftWeights]
        by_cases h1 : a = j <;> by_cases h2 : a = i <;> simp [h1, h2, hij, hij.symm]
      have hw_comb : lam j * w lam1 + lam i * w lam2 = (lam i + lam j) * w lam := by
        rw [hlam2_eq, hw_aff (-lam i), hw_aff (lam j)]; ring
      exact nonneg_of_mul_nonneg_right (by rw [← hw_comb]; positivity) (by linarith)
    · push Not at hex
      have hterm (a b : Fin (d + 1)) : m a b * lam a * lam b = c a b * lam a * lam b := by
        by_cases ha0 : 0 < lam a
        · by_cases hb0 : 0 < lam b
          · by_cases hab : a = b
            · subst hab; simp [m, hc_diag a]
            · exact congrArg (· * lam a * lam b) (min_eq_left (hex a b hab ha0 hb0))
          · simp [le_antisymm (not_lt.mp hb0) (hnn b)]
        · simp [le_antisymm (not_lt.mp ha0) (hnn a)]
      have hw_eq : w lam = v (∑ a, lam a • T.points a) := by
        dsimp [w]; simp_rw [hterm]; exact (hv_rep lam hsum).symm
      change 0 ≤ w lam; rw [hw_eq]; exact hv_nonneg _ (sum_smul_mem_closedSimplex T hnn hsum)

/-- **Linear majorant for nonnegative quadratic functions on a `d`-simplex `T`**:
there exist nonnegative weights `α : Fin (d + 1) → ℝ` such that `v x ≤ ∑ i, α i * λ_i(x)` on
`T.closedSimplex` and
`∑ i, α i ≤ (d + 1) * (d + 2) * (volume.real T.closedSimplex)⁻¹ * ∫_T v`. -/
theorem polyFunTwo_le_linear_majorant {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2)
    (hv_nonneg : ∀ x ∈ T.closedSimplex, 0 ≤ v x) :
    ∃ α : Fin (d + 1) → ℝ,
      (∀ i, 0 ≤ α i) ∧
      (∀ x ∈ T.closedSimplex,
        v x ≤ ∑ i : Fin (d + 1), α i * FiniteElement.barycentricCoord T i x) ∧
      ∑ i : Fin (d + 1), α i ≤
        (d + 1 : ℝ) * (d + 2 : ℝ) * (volume.real T.closedSimplex)⁻¹ *
          ∫ x in T.closedSimplex, v x := by
  obtain ⟨H, b, s, hH, rfl⟩ := mem_polyFunSubmodule_two_iff_quadraticFun.mp hv
  let vq := quadraticFun H b s
  let c : Fin (d + 1) → Fin (d + 1) → ℝ := fun i j ↦
    2 * vq ((1 / 2 : ℝ) • (T.points i + T.points j)) - vq (T.points i) - vq (T.points j)
  have hc_symm : ∀ i j, c i j = c j i := fun i j ↦ by dsimp [c]; rw [add_comm (T.points i)]; ring
  have hc_diag : ∀ i, c i i = 0 := fun i ↦ by
    have hmid : (1 / 2 : ℝ) • (T.points i + T.points i) = T.points i := by
      rw [← two_smul ℝ (T.points i), smul_smul]; norm_num
    dsimp [c]; rw [hmid]; ring
  have hv_rep : ∀ lam : Fin (d + 1) → ℝ, (∑ i, lam i = 1) →
      vq (∑ i, lam i • T.points i) =
        ∑ i, vq (T.points i) * lam i + ∑ i, ∑ j, c i j * lam i * lam j :=
    fun lam hlam ↦ quadraticFun_eval_affineCombination T hH b s hlam
  let α : Fin (d + 1) → ℝ := fun i ↦ vq (T.points i) + (1 / 2 : ℝ) * ∑ j, max (c i j) 0
  refine ⟨α, fun i ↦ add_nonneg (hv_nonneg _ (T.point_mem_closedSimplex i))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ le_max_right _ _)), ?_, ?_⟩
  · intro x hx
    let lam := fun i ↦ FiniteElement.barycentricCoord T i x
    have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ barycentricCoord_mem_closedSimplex_nonneg T hx i
    have hlam_sum : ∑ i, lam i = 1 := FiniteElement.sum_barycentricCoord T x
    have hpt := hv_rep lam hlam_sum
    dsimp only [vq] at hpt; rw [← eq_sum_barycentricCoord_smul T x] at hpt; rw [hpt]
    have hquad_le : ∑ i, ∑ j, c i j * lam i * lam j ≤
        ∑ i, ∑ j, max (c i j) 0 * ((1 / 4 : ℝ) * (lam i + lam j)) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [hc_diag i]
      · have hle1 : lam i + lam j ≤ 1 := by
          rw [← Finset.sum_pair hij]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun k _ _ ↦ hlam_nn k).trans hlam_sum.le
        have hlam_ij : lam i * lam j ≤ (1 / 4 : ℝ) * (lam i + lam j) := by
          nlinarith [sq_nonneg (lam i - lam j), add_nonneg (hlam_nn i) (hlam_nn j)]
        calc c i j * lam i * lam j
            ≤ max (c i j) 0 * (lam i * lam j) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _)
                (mul_nonneg (hlam_nn i) (hlam_nn j))
          _ ≤ max (c i j) 0 * ((1 / 4 : ℝ) * (lam i + lam j)) :=
              mul_le_mul_of_nonneg_left hlam_ij (le_max_right _ _)
    have hlin_eq : ∑ i, ∑ j, max (c i j) 0 * ((1 / 4 : ℝ) * (lam i + lam j)) =
        ∑ i, ((1 / 2 : ℝ) * ∑ j, max (c i j) 0) * lam i := by
      have hsplit : ∀ i j, max (c i j) 0 * ((1 / 4 : ℝ) * (lam i + lam j)) =
          (1 / 4 : ℝ) * max (c i j) 0 * lam i + (1 / 4 : ℝ) * max (c j i) 0 * lam j :=
        fun i j ↦ by rw [hc_symm i j]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hs1 : ∑ i, ∑ j, (1 / 4 : ℝ) * max (c i j) 0 * lam i =
          ∑ i, ((1 / 4 : ℝ) * ∑ j, max (c i j) 0) * lam i :=
        Finset.sum_congr rfl fun i _ ↦ by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hs2 : ∑ i, ∑ j, (1 / 4 : ℝ) * max (c j i) 0 * lam j =
          ∑ j, ((1 / 4 : ℝ) * ∑ i, max (c j i) 0) * lam j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hs1, hs2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc ∑ i, vq (T.points i) * lam i + ∑ i, ∑ j, c i j * lam i * lam j
        ≤ ∑ i, vq (T.points i) * lam i + ∑ i, ((1 / 2 : ℝ) * ∑ j, max (c i j) 0) * lam i :=
          add_le_add_right (hquad_le.trans hlin_eq.le) _
      _ = ∑ i, α i * lam i := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [α]; ring
  · let lam0 : Fin (d + 1) → ℝ := fun _ ↦ ((d : ℝ) + 1)⁻¹
    have hlam0_nn : ∀ i, 0 ≤ lam0 i := fun _ ↦ by positivity
    have hlam0_sum : ∑ i : Fin (d + 1), lam0 i = 1 := by
      simp only [lam0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]; exact mul_inv_cancel₀ (by positivity)
    have hw_nn := weights_nonneg_of_lam_induction T vq hv_nonneg c hc_symm hc_diag hv_rep
      (Finset.univ.filter fun i ↦ 0 < lam0 i).card lam0 hlam0_nn hlam0_sum le_rfl
    have hcent_pt : T.centroid = ∑ i : Fin (d + 1), lam0 i • T.points i := by
      rw [← FiniteElement.simplexBarycenter_def, FiniteElement.simplexBarycenter_eq_sum,
        Finset.smul_sum]
    have hcent_val := hv_rep lam0 hlam0_sum
    have hsplit : ∑ i, ∑ j, c i j * lam0 i * lam0 j =
        ∑ i, ∑ j, max (c i j) 0 * lam0 i * lam0 j +
          ∑ i, ∑ j, min (c i j) 0 * lam0 i * lam0 j := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [← add_mul, ← add_mul, max_add_min, add_zero]
    rw [← hcent_pt, hsplit] at hcent_val
    have hmax_le : ((d + 1 : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, max (c i j) 0 ≤ vq T.centroid := by
      have hfac : ∑ i, ∑ j, max (c i j) 0 * lam0 i * lam0 j =
          ((d + 1 : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, max (c i j) 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [lam0]; field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
      linarith
    have hmax_sum : ∑ i, ∑ j, max (c i j) 0 ≤ (d + 1 : ℝ) ^ 2 * vq T.centroid := by
      have hmul := mul_le_mul_of_nonneg_left hmax_le (by positivity : (0 : ℝ) ≤ (d + 1 : ℝ) ^ 2)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
    have hcent_nn : 0 ≤ vq T.centroid :=
      hv_nonneg _ (hcent_pt ▸ sum_smul_mem_closedSimplex T hlam0_nn hlam0_sum)
    have hα_sum : ∑ i : Fin (d + 1), α i =
        ∑ i, vq (T.points i) + (1 / 2 : ℝ) * ∑ i, ∑ j, max (c i j) 0 := by
      simp only [α, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hbound1 : ∑ i : Fin (d + 1), α i ≤
        ∑ i, vq (T.points i) + (d + 1 : ℝ) ^ 2 * vq T.centroid := by
      have hhalf : (1 / 2 : ℝ) * ∑ i, ∑ j, max (c i j) 0 ≤ (d + 1 : ℝ) ^ 2 * vq T.centroid :=
        (mul_le_mul_of_nonneg_left hmax_sum (by norm_num)).trans
          (by nlinarith [mul_nonneg (sq_nonneg (d + 1 : ℝ)) hcent_nn])
      linarith [hα_sum]
    refine hbound1.trans_eq ?_
    dsimp only [vq]; rw [integral_polyFunTwo_eq_centroid_add_points T hv]
    have hvp : 0 < volume.real T.closedSimplex := SimplexSpline.volume_real_closedSimplex_pos T
    field_simp [hvp.ne', show (d + 1 : ℝ) * (d + 2 : ℝ) ≠ 0 by positivity]

end LinearMajorant

section ContinuousNormEquivalence

private lemma ofReal_volume_real {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ENNReal.ofReal (volume.real T.closedSimplex) = volume T.closedSimplex :=
  ENNReal.ofReal_toReal T.isCompact_closedSimplex.measure_lt_top.ne

private lemma volume_closedSimplex_pos_and_ne_top {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < volume T.closedSimplex ∧ volume T.closedSimplex ≠ ∞ :=
  ⟨ofReal_volume_real T ▸ ENNReal.ofReal_pos.mpr (SimplexSpline.volume_real_closedSimplex_pos T),
    T.isCompact_closedSimplex.measure_lt_top.ne⟩

private lemma memLp_of_continuous {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict T.closedSimplex) := by
  have : IsFiniteMeasure (volume.restrict T.closedSimplex) :=
    ⟨by simpa using T.isCompact_closedSimplex.measure_lt_top⟩
  obtain ⟨C, hC⟩ := T.isCompact_closedSimplex.exists_bound_of_continuousOn hf_cont.continuousOn
  exact MemLp.of_bound hf_cont.aestronglyMeasurable C
    (by filter_upwards [ae_restrict_mem T.measurableSet_closedSimplex] with x hx; exact hC x hx)

private lemma eLpNorm_eq_ofReal_integral_of_nonneg {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x ∈ T.closedSimplex, 0 ≤ f x)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    eLpNorm f p (volume.restrict T.closedSimplex) =
      ENNReal.ofReal ((∫ x in T.closedSimplex, f x ^ p.toReal) ^ (1 / p.toReal)) := by
  rw [(memLp_of_continuous T hf_cont p).eLpNorm_eq_integral_rpow_norm hp0 hp_top, one_div]
  congr 2
  exact setIntegral_congr_fun T.measurableSet_closedSimplex fun x hx ↦ by
    rw [Real.norm_of_nonneg (hf_nn x hx)]

private lemma eLpNorm_one_eq_ofReal_integral_of_nonneg {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x ∈ T.closedSimplex, 0 ≤ f x) :
    eLpNorm f 1 (volume.restrict T.closedSimplex) =
      ENNReal.ofReal (∫ x in T.closedSimplex, f x) := by
  simpa using eLpNorm_eq_ofReal_integral_of_nonneg T hf_cont hf_nn one_ne_zero ENNReal.one_ne_top

private lemma cnormequi_upper_of_one_lt {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : ℝ≥0∞} (hp_top : p ≠ ⊤) (hp1 : 1 < p.toReal)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2)
    (hv_nonneg : ∀ x ∈ T.closedSimplex, 0 ≤ v x) :
    let μ := volume.restrict T.closedSimplex
    eLpNorm v p μ ≤ ENNReal.ofReal (agouzalConst d p) *
        (volume T.closedSimplex) ^ (1 / p.toReal - 1) * eLpNorm v 1 μ := by
  intro μ
  have hp_pos_real : 0 < p.toReal := lt_trans zero_lt_one hp1
  have hp_ge1 : 1 ≤ p := by
    rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp_ge1).ne'
  obtain ⟨α, hα_nn, hmaj, hα_sum⟩ := polyFunTwo_le_linear_majorant T hv hv_nonneg
  have hv_cont : Continuous v := (contDiff_of_mem_polyFunSubmodule_two hv 0).continuous
  let g : Fin (d + 1) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i x ↦ α i * FiniteElement.barycentricCoord T i x
  set B : ℝ≥0∞ := (volume T.closedSimplex) ^ (1 / p.toReal) *
    ENNReal.ofReal (((d.factorial : ℝ) / ∏ j : Fin d, (p.toReal + (j : ℕ) + 1)) ^ (1 / p.toReal))
  have hmono : eLpNorm v p μ ≤ eLpNorm (∑ i : Fin (d + 1), g i) p μ := by
    refine eLpNorm_mono_ae hv_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem T.measurableSet_closedSimplex] with x hx
    have hsum_nn : 0 ≤ (∑ i : Fin (d + 1), g i) x := by
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hα_nn i) (barycentricCoord_mem_closedSimplex_nonneg T hx i)
    rw [Real.norm_of_nonneg (hv_nonneg x hx), Real.norm_of_nonneg hsum_nn, Finset.sum_apply]
    exact hmaj x hx
  have hβ_const (i : Fin (d + 1)) :
      eLpNorm (fun x ↦ FiniteElement.barycentricCoord T i x) p μ = B := by
    rw [eLpNorm_eq_ofReal_integral_of_nonneg T (continuous_barycentricCoord T i)
        (fun _ hx ↦ barycentricCoord_mem_closedSimplex_nonneg T hx i) hp0 hp_top,
      integral_barycentricCoord_rpow T i hp_pos_real]
    have hvp : 0 < volume.real T.closedSimplex := SimplexSpline.volume_real_closedSimplex_pos T
    have hrn : 0 ≤ (d.factorial : ℝ) / ∏ j : Fin d, (p.toReal + (j : ℕ) + 1) := by positivity
    rw [mul_div_assoc, Real.mul_rpow hvp.le hrn, ENNReal.ofReal_mul (Real.rpow_nonneg hvp.le _),
      ← ENNReal.ofReal_rpow_of_pos hvp, ofReal_volume_real T]
  have hsum_eq : ∑ i : Fin (d + 1), eLpNorm (g i) p μ =
      ENNReal.ofReal (∑ i : Fin (d + 1), α i) * B := by
    have hterm (i : Fin (d + 1)) : eLpNorm (g i) p μ = ENNReal.ofReal (α i) * B := by
      change eLpNorm (α i • fun x ↦ FiniteElement.barycentricCoord T i x) p μ = _
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (hα_nn i), hβ_const i]
    simp_rw [hterm, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hα_nn i]
  have hbound_α : ENNReal.ofReal (∑ i : Fin (d + 1), α i) ≤
      ENNReal.ofReal ((d + 1 : ℝ) * (d + 2 : ℝ)) * (volume T.closedSimplex) ^ (-1 : ℝ) *
        eLpNorm v 1 μ := by
    have h1 := ENNReal.ofReal_le_ofReal hα_sum
    have hint_nn : 0 ≤ ∫ x in T.closedSimplex, v x :=
      setIntegral_nonneg T.measurableSet_closedSimplex hv_nonneg
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (SimplexSpline.volume_real_closedSimplex_pos T),
      ofReal_volume_real T, ← ENNReal.rpow_neg_one,
      ← eLpNorm_one_eq_ofReal_integral_of_nonneg T hv_cont hv_nonneg] at h1
  have hrpow_add :
      (volume T.closedSimplex) ^ (-1 : ℝ) * (volume T.closedSimplex) ^ (1 / p.toReal) =
        (volume T.closedSimplex) ^ (1 / p.toReal - 1) := by
    rw [← ENNReal.rpow_add _ _ (volume_closedSimplex_pos_and_ne_top T).1.ne'
      (volume_closedSimplex_pos_and_ne_top T).2, neg_add_eq_sub]
  refine ((hmono.trans (eLpNorm_sum_le hp_ge1)).trans hsum_eq.le).trans
    ((mul_le_mul_left hbound_α _).trans_eq ?_)
  conv_rhs => rw [agouzalConst_of_one_lt d hp_top hp1, ENNReal.ofReal_mul (by positivity)]
  dsimp only [B]; rw [← hrpow_add]; ring

private lemma cnormequi_lower_of_lt_one {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) (hp1 : p.toReal < 1)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2)
    (hv_nonneg : ∀ x ∈ T.closedSimplex, 0 ≤ v x) :
    let μ := volume.restrict T.closedSimplex
    ENNReal.ofReal (agouzalInvConst d p) *
        (volume T.closedSimplex) ^ (1 / p.toReal - 1) * eLpNorm v 1 μ ≤ eLpNorm v p μ := by
  intro μ
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  set r : ℝ := p.toReal; set q : ℝ≥0∞ := ENNReal.ofReal (1 / r)
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = 1 / r := ENNReal.toReal_ofReal (by positivity)
  have hq1 : 1 < q.toReal := by rw [hq_toReal]; exact (one_lt_div hr).mpr hp1
  have hv_cont : Continuous v := (contDiff_of_mem_polyFunSubmodule_two hv 0).continuous
  let vpos : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (v x) 0
  have hvpos_cont : Continuous vpos := hv_cont.max continuous_const
  have hvpos_nn (x) : 0 ≤ vpos x := le_max_right _ _
  let a : ℝ := r / (1 + r); let b : ℝ := 1 / (1 + r)
  let p₁ : ℝ := 1 + r; let q₁ : ℝ := (1 + r) / r
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [show 1 + r ≠ 0 by positivity]; ring
  have hpq₁ : p₁.HolderConjugate q₁ := Real.holderConjugate_iff.mpr
    ⟨by linarith, by dsimp [p₁, q₁]; field_simp [hr.ne', show 1 + r ≠ 0 by positivity]⟩
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq₁
    (ae_of_all μ fun x ↦ Real.rpow_nonneg (hvpos_nn x) a)
    (ae_of_all μ fun x ↦ Real.rpow_nonneg (hvpos_nn x) b)
    (memLp_of_continuous T (hvpos_cont.rpow_const fun _ ↦ Or.inr ha_pos.le) (ENNReal.ofReal p₁))
    (memLp_of_continuous T (hvpos_cont.rpow_const fun _ ↦ Or.inr hb_pos.le) (ENNReal.ofReal q₁))
  set I₁ : ℝ := ∫ x in T.closedSimplex, v x
  set Ir : ℝ := ∫ x in T.closedSimplex, v x ^ r
  set Iq : ℝ := ∫ x in T.closedSimplex, v x ^ (1 / r)
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg T.measurableSet_closedSimplex hv_nonneg
  have hpow_nn (s : ℝ) : 0 ≤ ∫ x in T.closedSimplex, v x ^ s :=
    setIntegral_nonneg T.measurableSet_closedSimplex
      fun x hx ↦ Real.rpow_nonneg (hv_nonneg x hx) s
  have hfg_eq : ∫ x in T.closedSimplex, vpos x ^ a * vpos x ^ b = I₁ :=
    setIntegral_congr_fun T.measurableSet_closedSimplex fun x hx ↦ by
      dsimp [vpos]; rw [max_eq_left (hv_nonneg x hx),
        ← Real.rpow_add' (hv_nonneg x hx) (by linarith), hab, Real.rpow_one]
  have hf_eq : ∫ x in T.closedSimplex, (vpos x ^ a) ^ p₁ = Ir :=
    setIntegral_congr_fun T.measurableSet_closedSimplex fun x hx ↦ by
      dsimp [vpos]; rw [max_eq_left (hv_nonneg x hx), ← Real.rpow_mul (hv_nonneg x hx),
        show a * p₁ = r by dsimp [a, p₁]; field_simp [show 1 + r ≠ 0 by positivity]]
  have hg_eq : ∫ x in T.closedSimplex, (vpos x ^ b) ^ q₁ = Iq :=
    setIntegral_congr_fun T.measurableSet_closedSimplex fun x hx ↦ by
      dsimp [vpos]; rw [max_eq_left (hv_nonneg x hx), ← Real.rpow_mul (hv_nonneg x hx),
        show b * q₁ = 1 / r by dsimp [b, q₁]; field_simp [hr.ne', show 1 + r ≠ 0 by positivity]]
  rw [hfg_eq, hf_eq, hg_eq] at hholder
  have hq_up := cnormequi_upper_of_one_lt T hq_top hq1 hv hv_nonneg
  have hq_lhs : eLpNorm v q μ = ENNReal.ofReal (Iq ^ r) := by
    have h := eLpNorm_eq_ofReal_integral_of_nonneg T hv_cont hv_nonneg
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' hq_top
    rwa [hq_toReal, one_div_one_div] at h
  set V : ℝ := volume.real T.closedSimplex
  have hvol_pos : 0 < V := SimplexSpline.volume_real_closedSimplex_pos T
  have hq_rhs : (volume T.closedSimplex) ^ (1 / q.toReal - 1) = ENNReal.ofReal (V ^ (r - 1)) := by
    rw [hq_toReal, one_div_one_div, ← ofReal_volume_real T, ENNReal.ofReal_rpow_of_pos hvol_pos]
  dsimp at hq_up
  rw [hq_lhs, hq_rhs, eLpNorm_one_eq_ofReal_integral_of_nonneg T hv_cont hv_nonneg] at hq_up
  set C : ℝ := agouzalConst d q
  have hC_pos : 0 < C := agouzalConst_pos d q
  have hq_real : Iq ^ r ≤ C * V ^ (r - 1) * I₁ := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hq_up
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hq_up
  rw [eLpNorm_eq_ofReal_integral_of_nonneg T hv_cont hv_nonneg hp0 hp_top,
    eLpNorm_one_eq_ofReal_integral_of_nonneg T hv_cont hv_nonneg, ← ofReal_volume_real T,
    ENNReal.ofReal_rpow_of_pos hvol_pos, ← ENNReal.ofReal_mul (agouzalInvConst_pos d p).le,
    ← ENNReal.ofReal_mul (mul_nonneg (agouzalInvConst_pos d p).le
      (Real.rpow_nonneg hvol_pos.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_lt_of_le hI₁_nn with hI0 | hIpos
  · have hI1_0 : ∫ x in T.closedSimplex, v x = 0 := hI0.symm
    rw [hI1_0, mul_zero]; exact Real.rpow_nonneg (hpow_nn r) _
  · have hpow1 : Ir ^ (1 / p₁) = (Ir ^ (1 / r)) ^ a := by
      rw [← Real.rpow_mul (hpow_nn r), show (1 / r) * a = 1 / p₁ by
        dsimp [a, p₁]; field_simp [hr.ne', show 1 + r ≠ 0 by positivity]]
    have hpow2 : Iq ^ (1 / q₁) = (Iq ^ r) ^ b := by
      rw [← Real.rpow_mul (hpow_nn (1 / r)), show r * b = 1 / q₁ by
        dsimp [b, q₁]; field_simp [hr.ne', show 1 + r ≠ 0 by positivity]]
    rw [hpow1, hpow2] at hholder
    have hstep1 : I₁ ≤ (Ir ^ (1 / r)) ^ a * (C * V ^ (r - 1) * I₁) ^ b :=
      hholder.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.rpow_nonneg (hpow_nn (1 / r)) r) hq_real hb_pos.le)
        (Real.rpow_nonneg (Real.rpow_nonneg (hpow_nn r) _) _))
    rw [Real.mul_rpow (by positivity) hI₁_nn] at hstep1
    have hIb_pos : 0 < I₁ ^ b := Real.rpow_pos_of_pos hIpos b
    have hstep2 : I₁ ^ a ≤ (Ir ^ (1 / r)) ^ a * (C * V ^ (r - 1)) ^ b := by
      have hdiv := div_le_div_of_nonneg_right hstep1 hIb_pos.le
      have hI₁_eq : I₁ / I₁ ^ b = I₁ ^ a := by
        rw [div_eq_iff hIb_pos.ne', ← Real.rpow_add hIpos, hab, Real.rpow_one]
      rwa [hI₁_eq, ← mul_assoc _ _ (I₁ ^ b), mul_div_cancel_right₀ _ hIb_pos.ne'] at hdiv
    have hstep3 :=
      Real.rpow_le_rpow (Real.rpow_nonneg hI₁_nn a) hstep2 (by positivity : 0 ≤ 1 / a)
    have hr_nn : 0 ≤ Ir ^ (1 / r) := Real.rpow_nonneg (hpow_nn r) _
    rw [← Real.rpow_mul hI₁_nn, mul_one_div_cancel ha_pos.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hr_nn _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul hr_nn, mul_one_div_cancel ha_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity), show b * (1 / a) = 1 / r by
        dsimp [a, b]; field_simp [hr.ne', show 1 + r ≠ 0 by positivity],
      Real.mul_rpow hC_pos.le (Real.rpow_nonneg hvol_pos.le _), ← Real.rpow_mul hvol_pos.le,
      show (r - 1) * (1 / r) = -(1 / r - 1) by field_simp [hr.ne']; ring] at hstep3
    have hinv_eq : agouzalInvConst d p = C ^ (-(1 / r)) := by
      rw [agouzalInvConst_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hp_top,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp1)]
    have hstep4 := mul_le_mul_of_nonneg_left hstep3 (mul_nonneg
      (Real.rpow_nonneg hC_pos.le (-(1 / r))) (Real.rpow_nonneg hvol_pos.le (1 / r - 1)))
    have hcancel : (C ^ (-(1 / r)) * V ^ (1 / r - 1)) *
        (Ir ^ (1 / r) * (C ^ (1 / r) * V ^ (-(1 / r - 1)))) = Ir ^ (1 / r) := by
      calc _ = Ir ^ (1 / r) * (C ^ (-(1 / r)) * C ^ (1 / r)) *
            (V ^ (1 / r - 1) * V ^ (-(1 / r - 1))) := by ring
        _ = Ir ^ (1 / r) := by
            rw [← Real.rpow_add hC_pos, neg_add_cancel, Real.rpow_zero,
              ← Real.rpow_add hvol_pos, add_neg_cancel, Real.rpow_zero, mul_one, mul_one]
    rw [hinv_eq]; rwa [hcancel] at hstep4

/-- Agouzal–Vassilevski simplicial $L^p$–$L^1$ norm equivalence (`ENNReal` form): for all
`d : ℕ`, all `p ∈ (0, +∞]`, and any nonnegative
`v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2` on a `d`-simplex `T`,
`C_{1/p}^{-1/p} * |T|^{1/p - 1} * ‖v‖_{L^1(T)} ≤ ‖v‖_{L^p(T)}` and
`‖v‖_{L^p(T)} ≤ C_p * |T|^{1/p - 1} * ‖v‖_{L^1(T)}`. -/
theorem cnormequi {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : ℝ≥0∞} (hp : 0 < p) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2)
    (hv_nonneg : ∀ x ∈ T.closedSimplex, 0 ≤ v x) :
    let μ := volume.restrict T.closedSimplex
    ENNReal.ofReal (agouzalInvConst d p) *
        (volume T.closedSimplex) ^ (1 / p.toReal - 1) * eLpNorm v 1 μ ≤ eLpNorm v p μ ∧
    eLpNorm v p μ ≤ ENNReal.ofReal (agouzalConst d p) *
        (volume T.closedSimplex) ^ (1 / p.toReal - 1) * eLpNorm v 1 μ := by
  intro μ
  have hv_cont : Continuous v := (contDiff_of_mem_polyFunSubmodule_two hv 0).continuous
  have hvol_pos : volume T.closedSimplex ≠ 0 := (volume_closedSimplex_pos_and_ne_top T).1.ne'
  have hvol_ne_top : volume T.closedSimplex ≠ ∞ := (volume_closedSimplex_pos_and_ne_top T).2
  by_cases hp_top : p = ⊤
  · subst hp_top
    have hlow : ENNReal.ofReal (agouzalInvConst d ⊤) *
        (volume T.closedSimplex) ^ (1 / (⊤ : ℝ≥0∞).toReal - 1) * eLpNorm v 1 μ ≤
        eLpNorm v ⊤ μ := by
      have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := v) (μ := μ)
        (p := 1) (q := ⊤) le_top zero_lt_one
      dsimp [μ] at hcomp
      simp only [Measure.restrict_apply_univ, one_div, inv_one, inv_zero, sub_zero,
        ENNReal.rpow_one] at hcomp
      have hmul := mul_le_mul_right hcomp ((volume T.closedSimplex) ^ (-1 : ℝ))
      have hvm : (volume T.closedSimplex) ^ (-1 : ℝ) * volume T.closedSimplex = 1 := by
        nth_rw 2 [← ENNReal.rpow_one (volume T.closedSimplex)]
        rw [← ENNReal.rpow_add _ _ hvol_pos hvol_ne_top, neg_add_cancel, ENNReal.rpow_zero]
      conv_rhs at hmul => rw [mul_comm (eLpNorm v ⊤ _), ← mul_assoc, hvm, one_mul]
      simpa [agouzalInvConst_apply, mul_comm ((volume T.closedSimplex) ^ (-1 : ℝ))] using hmul
    have hup : eLpNorm v ⊤ μ ≤ ENNReal.ofReal (agouzalConst d ⊤) *
        (volume T.closedSimplex) ^ (1 / (⊤ : ℝ≥0∞).toReal - 1) * eLpNorm v 1 μ := by
      obtain ⟨α, hα_nn, hmaj, hα_sum⟩ := polyFunTwo_le_linear_majorant T hv hv_nonneg
      rw [eLpNorm_exponent_top hv_cont.aestronglyMeasurable]
      have hbound : ∀ᵐ x ∂μ, ‖v x‖ ≤ ∑ i : Fin (d + 1), α i := by
        filter_upwards [ae_restrict_mem T.measurableSet_closedSimplex] with x hx
        rw [Real.norm_of_nonneg (hv_nonneg x hx)]
        refine (hmaj x hx).trans ?_
        calc ∑ i : Fin (d + 1), α i * FiniteElement.barycentricCoord T i x
            ≤ ∑ i : Fin (d + 1), α i * 1 := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left
                (barycentricCoord_mem_closedSimplex_le_one T hx i) (hα_nn i)
          _ = ∑ i : Fin (d + 1), α i := by simp
      refine (eLpNormEssSup_le_of_ae_bound hbound).trans ?_
      have h1 := ENNReal.ofReal_le_ofReal hα_sum
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (SimplexSpline.volume_real_closedSimplex_pos T),
        ofReal_volume_real T, ← ENNReal.rpow_neg_one,
        ← eLpNorm_one_eq_ofReal_integral_of_nonneg T hv_cont hv_nonneg] at h1
      simpa [agouzalConst_top] using h1
    exact ⟨hlow, hup⟩
  · by_cases hp1 : 1 < p.toReal
    · have hp_ge1 : 1 ≤ p := by
        rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hp1.le
      have hlow : ENNReal.ofReal (agouzalInvConst d p) *
          (volume T.closedSimplex) ^ (1 / p.toReal - 1) * eLpNorm v 1 μ ≤ eLpNorm v p μ := by
        have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := v) (μ := μ)
          (p := 1) (q := p) hp_ge1 zero_lt_one
        dsimp [μ] at hcomp; simp only [Measure.restrict_apply_univ, div_one] at hcomp
        have hmul := mul_le_mul_right hcomp ((volume T.closedSimplex) ^ (1 / p.toReal - 1))
        rw [mul_comm (eLpNorm v p _) ((volume T.closedSimplex) ^ (1 - 1 / p.toReal)),
          ← mul_assoc ((volume T.closedSimplex) ^ (1 / p.toReal - 1)),
          ← ENNReal.rpow_add _ _ hvol_pos hvol_ne_top,
          show (1 / p.toReal - 1) + (1 - 1 / p.toReal) = 0 by ring, ENNReal.rpow_zero,
          one_mul] at hmul
        have hC : agouzalInvConst d p = 1 := by simp [hp_top, hp1.le]
        rwa [hC, ENNReal.ofReal_one, one_mul]
      exact ⟨hlow, cnormequi_upper_of_one_lt T hp_top hp1 hv hv_nonneg⟩
    · have hp_le1_real : p.toReal ≤ 1 := not_lt.mp hp1
      have hp_le1 : p ≤ 1 := by
        rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hp_le1_real
      have hup : eLpNorm v p μ ≤ ENNReal.ofReal (agouzalConst d p) *
          (volume T.closedSimplex) ^ (1 / p.toReal - 1) * eLpNorm v 1 μ := by
        have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := v) (μ := μ)
          (p := p) (q := 1) hp_le1 hp
        dsimp [μ] at hcomp; simp only [Measure.restrict_apply_univ, div_one] at hcomp
        rw [agouzalConst_of_le_one d hp_top hp_le1_real, ENNReal.ofReal_one, one_mul,
          mul_comm ((volume T.closedSimplex) ^ (1 / p.toReal - 1))]
        exact hcomp
      refine ⟨?_, hup⟩
      rcases eq_or_lt_of_le hp_le1_real with hp_eq1 | hp_lt1
      · have hp_one : p = 1 := by rw [← ENNReal.ofReal_toReal hp_top, hp_eq1, ENNReal.ofReal_one]
        subst hp_one; simp [agouzalInvConst_apply]
      · exact cnormequi_lower_of_lt_one T hp.ne' hp_top hp_lt1 hv hv_nonneg

/-- Agouzal–Vassilevski simplicial $L^p$–$L^1$ norm equivalence (`.toReal` form): for all
`d : ℕ`, all `p ∈ (0, +∞]`, and any nonnegative
`v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2` on a `d`-simplex `T`,
`agouzalInvConst d p * |T|^{1/p - 1} * ‖v‖_{L^1(T)} ≤ ‖v‖_{L^p(T)}` and
`‖v‖_{L^p(T)} ≤ agouzalConst d p * |T|^{1/p - 1} * ‖v‖_{L^1(T)}`. -/
theorem cnormequi_toReal {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : ℝ≥0∞} (hp : 0 < p) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2)
    (hv_nonneg : ∀ x ∈ T.closedSimplex, 0 ≤ v x) :
    let μ := volume.restrict T.closedSimplex
    agouzalInvConst d p * (volume.real T.closedSimplex) ^ (1 / p.toReal - 1) *
        (eLpNorm v 1 μ).toReal ≤ (eLpNorm v p μ).toReal ∧
    (eLpNorm v p μ).toReal ≤
      agouzalConst d p * (volume.real T.closedSimplex) ^ (1 / p.toReal - 1) *
        (eLpNorm v 1 μ).toReal := by
  intro μ
  obtain ⟨hlow, hup⟩ := cnormequi T hp hv hv_nonneg
  have hv_cont : Continuous v := (contDiff_of_mem_polyFunSubmodule_two hv 0).continuous
  have hp_lt_top : eLpNorm v p μ ≠ ∞ := (memLp_of_continuous T hv_cont p).eLpNorm_lt_top.ne
  have h1_lt_top : eLpNorm v 1 μ ≠ ∞ := (memLp_of_continuous T hv_cont 1).eLpNorm_lt_top.ne
  have hrpow_ne_top : (volume T.closedSimplex) ^ (1 / p.toReal - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_ne_zero (volume_closedSimplex_pos_and_ne_top T).1.ne'
      (volume_closedSimplex_pos_and_ne_top T).2
  have hrpow_toReal : ((volume T.closedSimplex) ^ (1 / p.toReal - 1)).toReal =
      (volume.real T.closedSimplex) ^ (1 / p.toReal - 1) := by
    rw [← ENNReal.toReal_rpow, measureReal_def]
  have hlow_real := ENNReal.toReal_mono hp_lt_top hlow
  have hup_real := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrpow_ne_top) h1_lt_top) hup
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (agouzalInvConst_pos d p).le,
    hrpow_toReal] at hlow_real
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (agouzalConst_pos d p).le,
    hrpow_toReal] at hup_real
  exact ⟨hlow_real, hup_real⟩

end ContinuousNormEquivalence

/-! ### 3. Concrete Non-Degenerate `d = 2` Bubble Sanity Check -/

section BubbleSanityCheck

/-- Scaled quadratic edge bubble `4 * λ₀(x) * λ₁(x)` on a planar triangle `T`. -/
noncomputable def bubbleQuadFun (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * (FiniteElement.barycentricCoord T 0 x * FiniteElement.barycentricCoord T 1 x)

/-- Unapplied definitional unfolding of `bubbleQuadFun`. -/
theorem bubbleQuadFun_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    bubbleQuadFun T = fun x ↦
      4 * (FiniteElement.barycentricCoord T 0 x * FiniteElement.barycentricCoord T 1 x) := by
  ext x; rw [bubbleQuadFun]

/-- Pointwise evaluation formula for `bubbleQuadFun`. -/
@[simp]
theorem bubbleQuadFun_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    bubbleQuadFun T x =
      4 * (FiniteElement.barycentricCoord T 0 x * FiniteElement.barycentricCoord T 1 x) := by
  rw [bubbleQuadFun_def]

/-- `bubbleQuadFun T` belongs to `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2`. -/
theorem bubbleQuadFun_mem_polyFunSubmodule_two
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    bubbleQuadFun T ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2 := by
  rw [mem_polyFunSubmodule_two_iff_quadraticFun]
  let p0 := FiniteElement.barycentricCoord T 0
  let p1 := FiniteElement.barycentricCoord T 1
  let g0 := FiniteElement.affineGrad p0
  let g1 := FiniteElement.affineGrad p1
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ 4 * (g0 i * g1 j + g1 i * g0 j)
  have hH : H.IsSymm := by ext i j; simp only [H, Matrix.transpose_apply, Matrix.of_apply]; ring
  let b : EuclideanSpace ℝ (Fin 2) := (4 * p1 0) • g0 + (4 * p0 0) • g1
  refine ⟨H, b, 4 * (p0 0 * p1 0), hH, ?_⟩
  ext x
  have hp0 : p0 x = ⟪g0, x⟫_ℝ + p0 0 := by
    have hv := p0.map_vadd 0 x; simp only [vadd_eq_add, add_zero] at hv
    rw [FiniteElement.inner_affineGrad, hv, add_comm]
  have hp1 : p1 x = ⟪g1, x⟫_ℝ + p1 0 := by
    have hv := p1.map_vadd 0 x; simp only [vadd_eq_add, add_zero] at hv
    rw [FiniteElement.inner_affineGrad, hv, add_comm]
  have hquad : x.ofLp ⬝ᵥ (H *ᵥ x.ofLp) = 8 * ⟪g0, x⟫_ℝ * ⟪g1, x⟫_ℝ := by
    simp only [dotProduct, Matrix.mulVec, H, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]; ring
  have hlin : ⟪b, x⟫_ℝ = 4 * p1 0 * ⟪g0, x⟫_ℝ + 4 * p0 0 * ⟪g1, x⟫_ℝ := by
    simp only [b, inner_add_left, inner_smul_left, conj_trivial]
  rw [bubbleQuadFun_apply, quadraticFun_apply, hquad, hlin]
  change 4 * (p0 x * p1 x) = _; rw [hp0, hp1]; ring

/-- Nonnegativity of `bubbleQuadFun T` on `T.closedSimplex`. -/
theorem bubbleQuadFun_nonneg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    0 ≤ bubbleQuadFun T x := by
  rw [bubbleQuadFun_apply]
  exact mul_nonneg (by norm_num)
    (mul_nonneg (barycentricCoord_mem_closedSimplex_nonneg T hx 0)
      (barycentricCoord_mem_closedSimplex_nonneg T hx 1))

/-- Exact integral of `bubbleQuadFun T` over `T.closedSimplex`: `FiniteElement.triArea T / 3`. -/
theorem bubbleQuadFun_integral (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∫ x in T.closedSimplex, bubbleQuadFun T x = FiniteElement.triArea T / 3 := by
  rw [bubbleQuadFun_def T, integral_const_mul]
  have h11 := FiniteElement.integral_barycentricCoord_pow_mul T 1 1 0
  simp only [pow_one, pow_zero, mul_one] at h11; rw [h11]; norm_num; ring

/-- Concrete non-degenerate `d = 2` $L^\infty$ triangle check for `bubbleQuadFun T`:
`0 ≤ bubbleQuadFun T x ≤ 1` on `T.closedSimplex`, `eLpNorm (bubbleQuadFun T) ⊤ ≤ 1`, and
`bubbleQuadFun T ((1 / 2 : ℝ) • (T.points 0 + T.points 1)) = 1`. -/
theorem bubbleQuadFun_linf_le_triangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (∀ x ∈ T.closedSimplex, 0 ≤ bubbleQuadFun T x ∧ bubbleQuadFun T x ≤ 1) ∧
      eLpNorm (bubbleQuadFun T) ⊤ (volume.restrict T.closedSimplex) ≤ 1 ∧
      bubbleQuadFun T ((1 / 2 : ℝ) • (T.points 0 + T.points 1)) = 1 := by
  have hpt : ∀ x ∈ T.closedSimplex, 0 ≤ bubbleQuadFun T x ∧ bubbleQuadFun T x ≤ 1 := by
    intro x hx; refine ⟨bubbleQuadFun_nonneg T hx, ?_⟩; rw [bubbleQuadFun_apply]
    have h0 := barycentricCoord_mem_closedSimplex_nonneg T hx 0
    have h1 := barycentricCoord_mem_closedSimplex_nonneg T hx 1
    have h2 := barycentricCoord_mem_closedSimplex_nonneg T hx 2
    have hsum := FiniteElement.sum_barycentricCoord T x; rw [Fin.sum_univ_three] at hsum
    have h01 : FiniteElement.barycentricCoord T 0 x +
        FiniteElement.barycentricCoord T 1 x ≤ 1 := by linarith
    nlinarith [sq_nonneg (FiniteElement.barycentricCoord T 0 x -
      FiniteElement.barycentricCoord T 1 x)]
  have hcont : Continuous (bubbleQuadFun T) :=
    (contDiff_of_mem_polyFunSubmodule_two (bubbleQuadFun_mem_polyFunSubmodule_two T) 0).continuous
  have hlinf : eLpNorm (bubbleQuadFun T) ⊤ (volume.restrict T.closedSimplex) ≤ 1 := by
    rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
    have hbound : ∀ᵐ x ∂(volume.restrict T.closedSimplex), ‖bubbleQuadFun T x‖ ≤ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem T.measurableSet_closedSimplex] with x hx
      rw [Real.norm_of_nonneg (hpt x hx).1]; exact (hpt x hx).2
    simpa using eLpNormEssSup_le_of_ae_bound hbound
  have hmid : bubbleQuadFun T ((1 / 2 : ℝ) • (T.points 0 + T.points 1)) = 1 := by
    let w : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    have hcomb : (1 / 2 : ℝ) • (T.points 0 + T.points 1) = ∑ i : Fin 3, w i • T.points i := by
      rw [Fin.sum_univ_three]; simp [w, smul_add]
    have hlam : ∀ k : Fin 3,
        FiniteElement.barycentricCoord T k ((1 / 2 : ℝ) • (T.points 0 + T.points 1)) = w k :=
      fun k ↦ hcomb ▸ barycentricCoord_sum_smul T
        (by rw [Fin.sum_univ_three]; norm_num [w]) k
    rw [bubbleQuadFun_apply, hlam 0, hlam 1]; norm_num [w]
  exact ⟨hpt, hlinf, hmid⟩

/-- Concrete non-degenerate `d = 2` Agouzal–Vassilevski $L^p$–$L^1$ bounds for `bubbleQuadFun T`
across all `p ∈ (0, +∞]`. -/
theorem bubbleQuadFun_lp_bounds (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {p : ℝ≥0∞} (hp : 0 < p) :
    let μ := volume.restrict T.closedSimplex
    agouzalInvConst 2 p * (FiniteElement.triArea T) ^ (1 / p.toReal) / 3 ≤
        (eLpNorm (bubbleQuadFun T) p μ).toReal ∧
      (eLpNorm (bubbleQuadFun T) p μ).toReal ≤
        agouzalConst 2 p * (FiniteElement.triArea T) ^ (1 / p.toReal) / 3 := by
  intro μ
  have h := cnormequi_toReal T hp (bubbleQuadFun_mem_polyFunSubmodule_two T)
    (fun x hx ↦ bubbleQuadFun_nonneg T hx)
  have hcont : Continuous (bubbleQuadFun T) :=
    (contDiff_of_mem_polyFunSubmodule_two (bubbleQuadFun_mem_polyFunSubmodule_two T) 0).continuous
  have hL1 : (eLpNorm (bubbleQuadFun T) 1 μ).toReal = FiniteElement.triArea T / 3 := by
    rw [eLpNorm_one_eq_ofReal_integral_of_nonneg T hcont (fun x hx ↦ bubbleQuadFun_nonneg T hx),
      bubbleQuadFun_integral,
      ENNReal.toReal_ofReal (div_nonneg (FiniteElement.triArea_pos T).le (by norm_num))]
  have hpow : (volume.real T.closedSimplex) ^ (1 / p.toReal - 1) * (FiniteElement.triArea T / 3) =
      (FiniteElement.triArea T) ^ (1 / p.toReal) / 3 := by
    have hA_pos : 0 < FiniteElement.triArea T := FiniteElement.triArea_pos T
    rw [← FiniteElement.triArea_def, Real.rpow_sub hA_pos, Real.rpow_one]; field_simp [hA_pos.ne']
  dsimp at h; rw [hL1] at h; simp_rw [mul_assoc, hpow] at h
  simpa only [← mul_div_assoc] using h

end BubbleSanityCheck

end Papers.arxiv_1201_1632
