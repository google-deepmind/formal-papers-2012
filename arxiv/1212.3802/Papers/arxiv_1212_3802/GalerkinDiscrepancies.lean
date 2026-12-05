module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shiri, "Galerkin method for linear
   Integral-Algebraic Equations of index 1", arXiv:1212.3802 (v1),
   https://arxiv.org/abs/1212.3802. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1212_3802.GalerkinSystems

import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Discrepancy Counterexamples for Indirect and Substituted Galerkin Systems

Formalizes under standard Lean axioms the two explicit smooth index-$1$ discrepancy
counterexamples accompanying Section 3 of B. Shiri, *"Galerkin method for linear
Integral-Algebraic Equations of index 1"*, `arXiv:1212.3802v1`.

## Main declarations

* `printed_e3c_omitted_basis_discrepancy`: certifies that the printed equation `\label{e3c}`
  (omitting the test basis factor $V_{T_j}(t)$ on $-\int_0^T (f_2'(t) / k^{22}(t, t))\,dt$)
  fails on the exact solution $(x, y) = (0, -1)$ of $y(t) = -1$ on $[0, 1]$, which satisfies both
  `IsRepairedIndirectGalerkinCoeffSolution` and `IsInfGalerkinCoeffSolution`.
* `repaired_e3ac_not_equiv_inf_galerkin_discrepancy`: certifies that when the diagonal ratio
  $k^{21}(t, t) / k^{22}(t, t)$ is non-constant (specifically $k^{21}(t, s) = t$, $k^{22} \equiv 1$,
  $f_1(t) = t - 1/2$, $f_2 = 0$ on $[0, 1]$ at $n = 1$), `IsRepairedIndirectGalerkinCoeffSolution`
  and `IsInfGalerkinCoeffSolution` have disjoint solution sets.

## Source correspondence

* `galer.tex`, §3, `\label{e3c}` (line 193):
  `printed_e3c_omitted_basis_discrepancy`.
* `galer.tex`, §3, discrete `\label{INF}` equivalence claim
  (line 314): `repaired_e3ac_not_equiv_inf_galerkin_discrepancy`.
-/

public section

open Finset MeasureTheory Set intervalIntegral
open scoped InnerProductSpace

namespace Papers.arxiv_1212_3802

section GalerkinDiscrepancies

private lemma partialT_const_on_Icc {T : ℝ} (hT : 0 < T) (c : ℝ) {t s : ℝ}
    (hts : (t, s) ∈ iaeTriangle T) :
    partialT T (fun _ _ ↦ c) t s = 0 := by
  have hL : HasFDerivAt (Function.uncurry fun _ _ : ℝ ↦ c) (0 : ℝ × ℝ →L[ℝ] ℝ) (t, s) :=
    hasFDerivAt_const c (t, s)
  rw [partialT_eq_of_hasFDerivAt hT hts hL, zero_apply]

private lemma partialT_fst_on_Icc {T : ℝ} (hT : 0 < T) {t s : ℝ}
    (hts : (t, s) ∈ iaeTriangle T) :
    partialT T (fun τ _ ↦ τ) t s = 1 := by
  have hL : HasFDerivAt (Function.uncurry fun τ (_ : ℝ) ↦ τ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, s) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  rw [partialT_eq_of_hasFDerivAt hT hts hL, ContinuousLinearMap.coe_fst']

private lemma integral_partialT_const_zero {T : ℝ} (hT : 0 < T) (c d : ℝ) (i j : ℕ) :
    (∫ t in (0 : ℝ)..T,
      (∫ s in (0 : ℝ)..t, d * partialT T (fun _ _ ↦ c) t s * shiftedLegendreFun T i s) *
        shiftedLegendreFun T j t) = 0 := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) T,
      (∫ s in (0 : ℝ)..t, d * partialT T (fun _ _ ↦ c) t s * shiftedLegendreFun T i s) = 0 := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1]
    refine (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).trans
      (MeasureTheory.integral_zero ℝ ℝ)
    rw [partialT_const_on_Icc hT c (mem_iaeTriangle.mpr ⟨hs.1.le, hs.2, ht.2⟩)]
    ring
  rw [intervalIntegral.integral_of_le hT.le]
  refine (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_).trans
    (MeasureTheory.integral_zero ℝ ℝ)
  rw [hpt t (Ioc_subset_Icc_self ht), zero_mul]

private lemma shiftedLegendreFun_one_zero_eq_one (t : ℝ) : shiftedLegendreFun 1 0 t = 1 := by
  rw [shiftedLegendreFun_zero zero_lt_one t]
  simp

private lemma intervalIntegral_shiftedLegendreFun_one_zero :
    ∫ t in (0 : ℝ)..1, shiftedLegendreFun 1 0 t = 1 := by
  simp [shiftedLegendreFun_one_zero_eq_one]

private lemma intervalIntegral_shiftedLegendreFun_one_succ (j : ℕ) :
    ∫ t in (0 : ℝ)..1, shiftedLegendreFun 1 (j + 1) t = 0 := by
  have h := intervalIntegral_shiftedLegendreFun_mul zero_lt_one (j + 1) 0
  simpa [shiftedLegendreFun_one_zero_eq_one] using h

/-- **Counterexample for the unprojected forcing integral in `IsPrintedE3cEquation`.**
On `T = 1`, `n = 2`, `k₁₁ = k₁₂ = k₂₁ = 0`, `k₂₂ ≡ 1`, `f₁ = 0`, `f₂(t) = t`, all standing
hypotheses hold, the exact IAE solution `(x, y) = (0, -1)` coincides with the degree-1 shifted
Legendre expansion for `(![0, 0], ![-1, 0])`, and `(![0, 0], ![-1, 0])` satisfies both
`IsRepairedIndirectGalerkinCoeffSolution` and `IsInfGalerkinCoeffSolution`, yet fails
`IsPrintedE3cEquation` at `j = 1` (requiring `0 = -1`). -/
theorem printed_e3c_omitted_basis_discrepancy :
    let T : ℝ := 1
    let k₁₁ : ℝ → ℝ → ℝ := 0
    let k₁₂ : ℝ → ℝ → ℝ := 0
    let k₂₁ : ℝ → ℝ → ℝ := 0
    let k₂₂ : ℝ → ℝ → ℝ := fun _ _ ↦ (1 : ℝ)
    let f₁ : ℝ → ℝ := 0
    let f₂ : ℝ → ℝ := fun t ↦ t
    let cx : Fin 2 → ℝ := ![0, 0]
    let cy : Fin 2 → ℝ := ![-1, 0]
    ContinuousOn f₁ (Icc 0 T) ∧
      ContDiffOn ℝ 1 f₂ (Icc 0 T) ∧
      f₂ 0 = 0 ∧
      ContDiffOn ℝ 1 (Function.uncurry k₁₁) (iaeTriangle T) ∧
      ContDiffOn ℝ 1 (Function.uncurry k₁₂) (iaeTriangle T) ∧
      ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T) ∧
      ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T) ∧
      (∃ k₀ > 0, ∀ t ∈ Icc 0 T, |k₂₂ t t| ≥ k₀) ∧
      IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂
        (shiftedLegendreExpansion T cx) (shiftedLegendreExpansion T cy) ∧
      IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ∧
      IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ∧
      ¬ IsPrintedE3cEquation T k₂₁ k₂₂ f₂ cx cy := by
  dsimp only
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hdf₂ : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun t : ℝ ↦ t) (Icc 0 1) t = 1 := fun t ht ↦
    (hasDerivWithinAt_id t (Icc 0 1)).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hp22_int : ∀ i j : Fin 2,
      (∫ t in (0 : ℝ)..1,
        (∫ s in (0 : ℝ)..t,
          (1 / (1 : ℝ)) * partialT 1 (fun _ _ : ℝ ↦ (1 : ℝ)) t s * shiftedLegendreFun 1 i s) *
          shiftedLegendreFun 1 j t) = 0 := fun i j ↦
    integral_partialT_const_zero hT 1 (1 / 1) i.1 j.1
  have hrep : IsRepairedIndirectGalerkinCoeffSolution 1
      0 0 0 (fun _ _ ↦ (1 : ℝ)) 0 (fun t ↦ t) (![0, 0] : Fin 2 → ℝ) (![-1, 0] : Fin 2 → ℝ) := by
    rw [isRepairedIndirectGalerkinCoeffSolution_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j <;> simp
    · have hsum_x1 : (∑ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i * ∫ t in (0 : ℝ)..1,
          (∫ s in (0 : ℝ)..t, (1 / (1 : ℝ)) * partialT 1 (0 : ℝ → ℝ → ℝ) t s *
            shiftedLegendreFun 1 i s) * shiftedLegendreFun 1 j t) = 0 := by simp
      have hsum_x2 : (∑ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i * ∫ t in (0 : ℝ)..1,
          ((0 : ℝ → ℝ → ℝ) t t / (1 : ℝ)) * shiftedLegendreFun 1 i t *
            shiftedLegendreFun 1 j t) = 0 := by simp
      have hsum_y : (∑ i : Fin 2, (![-1, 0] : Fin 2 → ℝ) i * ∫ t in (0 : ℝ)..1,
          (∫ s in (0 : ℝ)..t, (1 / (1 : ℝ)) * partialT 1 (fun _ _ : ℝ ↦ (1 : ℝ)) t s *
            shiftedLegendreFun 1 i s) * shiftedLegendreFun 1 j t) = 0 := by
        rw [Fin.sum_univ_two]; simpa using hp22_int 0 j
      rw [hsum_x1, hsum_x2, hsum_y, sub_zero, sub_zero, sub_zero]
      have hcongr : (∫ t in (0 : ℝ)..1,
          (derivWithin (fun t : ℝ ↦ t) (Icc 0 1) t / (1 : ℝ)) * shiftedLegendreFun 1 j t) =
          ∫ t in (0 : ℝ)..1, shiftedLegendreFun 1 j t :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [hdf₂ t (uIcc_of_le hT.le ▸ ht), div_one, one_mul]
      rw [hcongr]
      fin_cases j
      · simp [intervalIntegral_shiftedLegendreFun_one_zero]
      · simp [intervalIntegral_shiftedLegendreFun_one_succ 0]
  have hinf : IsInfGalerkinCoeffSolution 1
      0 0 0 (fun _ _ ↦ (1 : ℝ)) 0 (fun t ↦ t) (![0, 0] : Fin 2 → ℝ) (![-1, 0] : Fin 2 → ℝ) :=
    (isRepairedIndirect_iff_isInfGalerkin_of_const_ratio hT continuousOn_const
      contDiffOn_id continuousOn_const continuousOn_const contDiffOn_const contDiffOn_const
      (fun _ _ ↦ one_ne_zero) ⟨0, fun _ _ ↦ by simp⟩ ![0, 0] ![-1, 0]).mp hrep
  refine ⟨continuousOn_const, contDiffOn_id, rfl, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, ⟨1, one_pos, fun _ _ ↦ by norm_num⟩, ?_, hrep, hinf, ?_⟩
  · rw [isSemiExplicitIAESolution_iff]
    refine ⟨continuousOn_shiftedLegendreExpansion 1 _,
      continuousOn_shiftedLegendreExpansion 1 _, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · simp [shiftedLegendreExpansion_apply, Fin.sum_univ_two]
    · have hsub : (fun s ↦ (0 : ℝ → ℝ → ℝ) t s * shiftedLegendreExpansion 1 ![0, 0] s +
          1 * shiftedLegendreExpansion 1 ![-1, 0] s) = fun _ ↦ (-1 : ℝ) := funext fun s ↦ by
        simp [shiftedLegendreExpansion_apply, Fin.sum_univ_two, shiftedLegendreFun_one_zero_eq_one]
      rw [hsub, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
  · intro hprint
    have hj1 := isPrintedE3cEquation_iff.mp hprint 1
    have hsum_x1 : (∑ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i * ∫ t in (0 : ℝ)..1,
        (∫ s in (0 : ℝ)..t, (1 / (1 : ℝ)) * partialT 1 (0 : ℝ → ℝ → ℝ) t s *
          shiftedLegendreFun 1 i s) * shiftedLegendreFun 1 (1 : Fin 2) t) = 0 := by simp
    have hsum_x2 : (∑ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i * ∫ t in (0 : ℝ)..1,
        ((0 : ℝ → ℝ → ℝ) t t / (1 : ℝ)) * shiftedLegendreFun 1 i t *
          shiftedLegendreFun 1 (1 : Fin 2) t) = 0 := by simp
    have hsum_y : (∑ i : Fin 2, (![-1, 0] : Fin 2 → ℝ) i * ∫ t in (0 : ℝ)..1,
        (∫ s in (0 : ℝ)..t, (1 / (1 : ℝ)) * partialT 1 (fun _ _ : ℝ ↦ (1 : ℝ)) t s *
          shiftedLegendreFun 1 i s) * shiftedLegendreFun 1 (1 : Fin 2) t) = 0 := by
      rw [Fin.sum_univ_two]; simpa using hp22_int 0 1
    rw [hsum_x1, hsum_x2, hsum_y, sub_zero, sub_zero, sub_zero] at hj1
    have hcongr : (∫ t in (0 : ℝ)..1, derivWithin (fun t : ℝ ↦ t) (Icc 0 1) t / 1) =
        ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by rw [hdf₂ t (uIcc_of_le hT.le ▸ ht), div_one]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hj1
    norm_num at hj1

/-- **Discrepancy A Counterexample 2 (variable diagonal ratio $k^{21}(t, t) / k^{22}(t, t)$).**
On `T = 1`, `n = 1`, `k₁₁ = k₁₂ = 0`, `k₂₁(t, s) = t`, `k₂₂ ≡ 1`, `f₁(t) = t - 1 / 2`, `f₂ = 0`,
all standing hypotheses hold, yet `IsRepairedIndirectGalerkinCoeffSolution` has unique `n = 1`
solution `(![0], ![0])`, whereas `IsInfGalerkinCoeffSolution` holds if and only if
`cx 0 = 0 ∧ cy 0 = -1 / 12` (so `(![0], ![0])` fails `IsInfGalerkinCoeffSolution`). -/
theorem repaired_e3ac_not_equiv_inf_galerkin_discrepancy :
    let T : ℝ := 1
    let k₁₁ : ℝ → ℝ → ℝ := 0
    let k₁₂ : ℝ → ℝ → ℝ := 0
    let k₂₁ : ℝ → ℝ → ℝ := fun t _ ↦ t
    let k₂₂ : ℝ → ℝ → ℝ := fun _ _ ↦ (1 : ℝ)
    let f₁ : ℝ → ℝ := fun t ↦ t - 1 / 2
    let f₂ : ℝ → ℝ := 0
    ContinuousOn f₁ (Icc 0 T) ∧
      ContDiffOn ℝ 1 f₂ (Icc 0 T) ∧
      f₂ 0 = 0 ∧
      ContDiffOn ℝ 1 (Function.uncurry k₁₁) (iaeTriangle T) ∧
      ContDiffOn ℝ 1 (Function.uncurry k₁₂) (iaeTriangle T) ∧
      ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T) ∧
      ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T) ∧
      (∃ k₀ > 0, ∀ t ∈ Icc 0 T, |k₂₂ t t| ≥ k₀) ∧
      IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ ![0] ![0] ∧
      (∀ cx cy : Fin 1 → ℝ,
        IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ↔
          cx 0 = 0 ∧ cy 0 = 0) ∧
      (∀ cx cy : Fin 1 → ℝ,
        IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ↔
          cx 0 = 0 ∧ cy 0 = -1 / 12) ∧
      ¬ IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ ![0] ![0] := by
  dsimp only
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hf1_cont : ContinuousOn (fun t : ℝ ↦ t - 1 / 2) (Icc 0 1) :=
    continuousOn_id.sub continuousOn_const
  have hk21_cd : ContDiffOn ℝ 1 (Function.uncurry fun t (_ : ℝ) ↦ t) (iaeTriangle 1) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffOn
  have hdf₂ : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (0 : ℝ → ℝ) (Icc 0 1) t = 0 := fun t ht ↦
    (hasDerivWithinAt_const t (Icc 0 1) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hint_id : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
    have h1 := integral_pow (a := (0 : ℝ)) (b := 1) 1
    simp only [pow_one] at h1
    linarith
  have hint_sq : (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 := by
    have h2 := integral_pow (a := (0 : ℝ)) (b := 1) 2
    linarith
  have hp21_int :
      (∫ t in (0 : ℝ)..1,
        (∫ s in (0 : ℝ)..t,
          (1 / (1 : ℝ)) * partialT 1 (fun τ _ ↦ τ) t s * shiftedLegendreFun 1 0 s) *
          shiftedLegendreFun 1 0 t) = 1 / 2 := by
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        (∫ s in (0 : ℝ)..t,
          (1 / (1 : ℝ)) * partialT 1 (fun τ _ ↦ τ) t s * shiftedLegendreFun 1 0 s) = t := by
      intro t ht
      rw [intervalIntegral.integral_of_le ht.1]
      have hcongr : Set.EqOn
          (fun s ↦ (1 / (1 : ℝ)) * partialT 1 (fun τ _ ↦ τ) t s * shiftedLegendreFun 1 0 s)
          (fun _ ↦ (1 : ℝ)) (Ioc 0 t) := fun s hs ↦ by
        change (1 / (1 : ℝ)) * partialT 1 (fun τ _ ↦ τ) t s * shiftedLegendreFun 1 0 s = 1
        rw [partialT_fst_on_Icc hT (mem_iaeTriangle.mpr ⟨hs.1.le, hs.2, ht.2⟩),
          shiftedLegendreFun_one_zero_eq_one]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const,
        MeasureTheory.measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1), smul_eq_mul]
      ring
    rw [intervalIntegral.integral_congr fun t ht ↦ by
      rw [hpt t (uIcc_of_le hT.le ▸ ht), shiftedLegendreFun_one_zero_eq_one, mul_one], hint_id]
  have hp22_int :
      (∫ t in (0 : ℝ)..1,
        (∫ s in (0 : ℝ)..t,
          (1 / (1 : ℝ)) * partialT 1 (fun _ _ : ℝ ↦ (1 : ℝ)) t s * shiftedLegendreFun 1 0 s) *
          shiftedLegendreFun 1 0 t) = 0 :=
    integral_partialT_const_zero hT 1 (1 / 1) 0 0
  have hf1_int : (∫ t in (0 : ℝ)..1, (t - 1 / 2) * shiftedLegendreFun 1 0 t) = 0 := by
    simp_rw [shiftedLegendreFun_one_zero_eq_one, mul_one]
    have hsp : (∫ t in (0 : ℝ)..1, (t - 1 / 2)) =
        (∫ t in (0 : ℝ)..1, t) - ∫ _t in (0 : ℝ)..1, (1 / 2 : ℝ) :=
      intervalIntegral.integral_sub (continuous_id.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)
    rw [hsp, hint_id, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hf2_int : (∫ t in (0 : ℝ)..1,
      (derivWithin (0 : ℝ → ℝ) (Icc 0 1) t / (1 : ℝ)) * shiftedLegendreFun 1 0 t) = 0 := by
    rw [intervalIntegral.integral_of_le hT.le]
    refine (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_).trans
      (MeasureTheory.integral_zero ℝ ℝ)
    rw [hdf₂ t (Ioc_subset_Icc_self ht), zero_div, zero_mul]
  have hk21_diag_int : (∫ t in (0 : ℝ)..1,
      (t / (1 : ℝ)) * shiftedLegendreFun 1 0 t * shiftedLegendreFun 1 0 t) = 1 / 2 := by
    simp_rw [shiftedLegendreFun_one_zero_eq_one, mul_one, div_one]
    exact hint_id
  have hrep_iff : ∀ cx cy : Fin 1 → ℝ,
      IsRepairedIndirectGalerkinCoeffSolution 1
        0 0 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) (fun t ↦ t - 1 / 2) 0 cx cy ↔
        cx 0 = 0 ∧ cy 0 = 0 := by
    intro cx cy
    rw [isRepairedIndirectGalerkinCoeffSolution_iff, Fin.forall_fin_one, Fin.forall_fin_one,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_one]
    simp only [Fin.val_zero, Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, mul_zero,
      add_zero]
    rw [hf1_int, hf2_int, hp21_int, hk21_diag_int, hp22_int]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hinf_iff : ∀ cx cy : Fin 1 → ℝ,
      IsInfGalerkinCoeffSolution 1
        0 0 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) (fun t ↦ t - 1 / 2) 0 cx cy ↔
        cx 0 = 0 ∧ cy 0 = -1 / 12 := by
    intro cx cy
    rw [isInfGalerkinCoeffSolution_iff, Fin.forall_fin_one, Fin.forall_fin_one]
    have h1_iff :
        ((∫ t in (0 : ℝ)..1,
          (shiftedLegendreExpansion 1 cx t -
            ∫ s in (0 : ℝ)..1,
              (infKernel11 0 t s * shiftedLegendreExpansion 1 cx s +
               infKernel12 0 t s * shiftedLegendreExpansion 1 cy s)) *
            shiftedLegendreFun 1 (↑0) t) =
          ∫ t in (0 : ℝ)..1, infRHS1 (fun t ↦ t - 1 / 2) t * shiftedLegendreFun 1 (↑0) t) ↔
        cx 0 = 0 := by
      have hrew := isInfGalerkin_fst_rewrite (k₁₁ := (0 : ℝ → ℝ → ℝ)) (k₁₂ := (0 : ℝ → ℝ → ℝ))
        (f₁ := fun t ↦ t - 1 / 2) hT continuousOn_const continuousOn_const cx cy 0
      simp only [Fin.val_zero, Fin.sum_univ_one, Pi.zero_apply, zero_mul,
        intervalIntegral.integral_zero, mul_zero, add_zero] at hrew
      rw [hf1_int] at hrew
      exact hrew
    have hexp_x : ∀ t, shiftedLegendreExpansion 1 cx t = cx 0 := fun t ↦ by
      simp [shiftedLegendreExpansion_apply, shiftedLegendreFun_one_zero_eq_one]
    have hexp_y : ∀ t, shiftedLegendreExpansion 1 cy t = cy 0 := fun t ↦ by
      simp [shiftedLegendreExpansion_apply, shiftedLegendreFun_one_zero_eq_one]
    have hker21_int : ∀ t ∈ Icc (0 : ℝ) 1,
        (∫ s in (0 : ℝ)..1,
          (infKernel21 1 0 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) t s *
            shiftedLegendreExpansion 1 cx s +
           infKernel22 1 0 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) t s *
            shiftedLegendreExpansion 1 cy s)) = -cx 0 * t := by
      intro t ht
      have hpiece : ∀ s ∈ Ioc (0 : ℝ) 1,
          (infKernel21 1 0 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) t s *
            shiftedLegendreExpansion 1 cx s +
           infKernel22 1 0 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) t s *
            shiftedLegendreExpansion 1 cy s) =
          Set.indicator (Iic t) (fun _ ↦ -cx 0) s := fun s hs ↦ by
        by_cases hst : s ≤ t
        · have hmem : s ∈ Iic t := hst
          rw [Set.indicator_of_mem hmem, infKernel21_apply, infKernel22_apply,
            partialT_fst_on_Icc hT (mem_iaeTriangle.mpr ⟨hs.1.le, hst, ht.2⟩),
            partialT_const_on_Icc hT 1 (mem_iaeTriangle.mpr ⟨hs.1.le, hst, ht.2⟩), hexp_x s]
          split_ifs
          · simp
        · have hnot : s ∉ Iic t := hst
          rw [Set.indicator_of_notMem hnot, infKernel21_apply, infKernel22_apply]
          split_ifs
          · ring
      have hinter : Icc (0 : ℝ) 1 ∩ Iic t = Icc 0 t := by
        ext s; exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans ht.2⟩, h2⟩⟩
      rw [intervalIntegral.integral_of_le hT.le,
        setIntegral_congr_fun measurableSet_Ioc hpiece,
        ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Iic,
        hinter, setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1), smul_eq_mul]
      ring
    have hL2_val :
        (∫ t in (0 : ℝ)..1,
          (shiftedLegendreExpansion 1 cy t -
            ∫ s in (0 : ℝ)..1,
              (infKernel21 1 0 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) t s *
                shiftedLegendreExpansion 1 cx s +
               infKernel22 1 0 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) t s *
                shiftedLegendreExpansion 1 cy s)) *
            shiftedLegendreFun 1 (↑0) t) = cy 0 + cx 0 / 2 := by
      have hcongr : (∫ t in (0 : ℝ)..1,
          (shiftedLegendreExpansion 1 cy t -
            ∫ s in (0 : ℝ)..1,
              (infKernel21 1 0 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) t s *
                shiftedLegendreExpansion 1 cx s +
               infKernel22 1 0 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) t s *
                shiftedLegendreExpansion 1 cy s)) *
            shiftedLegendreFun 1 (↑0) t) =
          ∫ t in (0 : ℝ)..1, (cy 0 + cx 0 * t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        change (shiftedLegendreExpansion 1 cy t -
            ∫ s in (0 : ℝ)..1,
              (infKernel21 1 0 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) t s *
                shiftedLegendreExpansion 1 cx s +
               infKernel22 1 0 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) t s *
                shiftedLegendreExpansion 1 cy s)) *
            shiftedLegendreFun 1 0 t = cy 0 + cx 0 * t
        rw [hexp_y t, hker21_int t (uIcc_of_le hT.le ▸ ht), shiftedLegendreFun_one_zero_eq_one]
        ring
      have hsplit_int : (∫ t in (0 : ℝ)..1, (cy 0 + cx 0 * t)) =
          (∫ _t in (0 : ℝ)..1, cy 0) + ∫ t in (0 : ℝ)..1, cx 0 * t :=
        intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
      rw [hcongr, hsplit_int, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
        intervalIntegral.integral_const_mul, hint_id]
      ring
    have hR2_val :
        (∫ t in (0 : ℝ)..1,
          infRHS2 1 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) (fun t ↦ t - 1 / 2) 0 t *
            shiftedLegendreFun 1 (↑0) t) = -1 / 12 := by
      have hcongr : (∫ t in (0 : ℝ)..1,
          infRHS2 1 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) (fun t ↦ t - 1 / 2) 0 t *
            shiftedLegendreFun 1 (↑0) t) =
          ∫ t in (0 : ℝ)..1, (-(t ^ 2) + (1 / 2) * t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        change infRHS2 1 (fun t _ ↦ t) (fun _ _ ↦ (1 : ℝ)) (fun t ↦ t - 1 / 2) 0 t *
            shiftedLegendreFun 1 0 t = -(t ^ 2) + (1 / 2) * t
        rw [infRHS2_apply, hdf₂ t (uIcc_of_le hT.le ▸ ht), shiftedLegendreFun_one_zero_eq_one]
        ring
      have hsplit_int : (∫ t in (0 : ℝ)..1, (-(t ^ 2) + (1 / 2) * t)) =
          (∫ t in (0 : ℝ)..1, -(t ^ 2)) + ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * t :=
        intervalIntegral.integral_add ((continuous_pow 2).neg.intervalIntegrable 0 1)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
      rw [hcongr, hsplit_int, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        hint_sq, hint_id]
      norm_num
    simp only [Fin.val_zero]
    rw [h1_iff, hL2_val, hR2_val]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, by linarith⟩
  refine ⟨hf1_cont, contDiffOn_const, rfl, contDiffOn_const, contDiffOn_const, hk21_cd,
    contDiffOn_const, ⟨1, one_pos, fun _ _ ↦ by norm_num⟩, (hrep_iff ![0] ![0]).mpr ⟨rfl, rfl⟩,
    hrep_iff, hinf_iff, ?_⟩
  intro hbad
  have hval := (hinf_iff ![0] ![0]).mp hbad
  norm_num at hval

end GalerkinDiscrepancies

end Papers.arxiv_1212_3802
