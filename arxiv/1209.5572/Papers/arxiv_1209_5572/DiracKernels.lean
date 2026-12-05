module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmedou Yahya ould Mohameden, Mohamed Vall
   Ould Moustapha, "An intertwining operator for the harmonic oscillator and the Dirac operator
   with application to the heat and wave kernels", arXiv:1209.5572 (v1),
   https://arxiv.org/abs/1209.5572. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5572.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dirac Heat and Wave Kernels (Section 3)

This module formalizes Section 3 (Propositions 3.1–3.2 and Theorem 3.3) of Mohameden and
Moustapha (`arXiv:1209.5572v1`) on canonical `Mathlib` and `PaperLib` carriers, under
standard Lean axioms:

1. **Proposition 3.1 (`main.tex:139-143`)**: existence and uniqueness of solutions to the Dirac
   heat Cauchy problem `(HD)`, strictly generalized to all `U₀ ∈ C^∞(ℝ)` (covering `C₀^∞(ℝ)`).
2. **Proposition 3.2 (`main.tex:145-162`)**: exact equivalence between the Tricomi form `(3.2)`
   and the complementary error function form `(3.2)'` of `W(t, X, X')`, verification of the
   wave equation `∂_t² W = ∂_X W` on the positive region `X > X'`, opposite-sign PDE
   `∂_t² W = -∂_X W` on `X < X'`, and a Case-2 disproof of the global claim across `X ≠ X'`.
3. **Theorem 3.3 (`main.tex:164-180`)**: non-vacuity of the `C₀^∞(ℝ)` standing hypotheses via
   `ContDiffBump`, proof of the initial limit conditions `V(t, X) → 0` and
   `∂_t V(t, X) → V₀(X)` as `t → 0⁺`, exact closed-form plateau formula for `V(t, X)`, and a
   Case-2 disproof showing that `diracWaveIntegral V₀` does not solve `(WD)` on `C₀^∞(ℝ)`.

## Source correspondence

* `main.tex` (`arXiv:1209.5572v1`):
  - Proposition 3.1 (`(3.1)`): `proposition_3_1_exists`, `proposition_3_1_unique`,
    `proposition_3_1`, `proposition_3_1_compact_nonvacuous`.
  - Proposition 3.2 (`(3.2)`, `(3.2)'`): `proposition_3_2_eq_erfc`, `proposition_3_2_deriv_t2`,
    `proposition_3_2_pde_right`, `proposition_3_2_pde_left_neg`, `proposition_3_2_disproof`,
    `proposition_3_2_standingHypotheses_nonvacuous`.
  - Theorem 3.3 (`(3.5)`): `theorem_3_3_standingHypotheses_nonvacuous`,
    `theorem_3_3_tendsto_zero`, `theorem_3_3_tendsto_div_t`,
    `diracWaveIntegral_eq_of_eq_one_on_Icc`, `theorem_3_3_disproof`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

namespace Papers.arxiv_1209_5572

/-! ### 1. Proposition 3.1: Dirac Heat Equation `(HD)` -/

/-- Existence part of Proposition 3.1: `U(t, X) = U₀(t + X)` solves `(HD)` whenever
`U₀ : ℝ → ℝ` is smooth (`C^∞`). -/
theorem proposition_3_1_exists {U₀ : ℝ → ℝ} (hU₀ : ContDiff ℝ ∞ U₀) :
    IsHeatDiracSol U₀ (fun t X ↦ U₀ (t + X)) := by
  rw [isHeatDiracSol_iff]
  have hU₀_diff : Differentiable ℝ U₀ := hU₀.differentiable (by simp)
  have hadd : Continuous (fun p : ℝ × ℝ ↦ p.1 + p.2) := continuous_fst.add continuous_snd
  refine ⟨(hU₀.continuous.comp hadd).continuousOn, ?_, ?_, ?_⟩
  · intro t _ X
    have hlin : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 + p.2) (t, X) :=
      differentiableAt_fst.add differentiableAt_snd
    exact (hU₀_diff (t + X)).comp (t, X) hlin
  · intro t _ X
    have hdt : HasDerivAt (fun s : ℝ ↦ U₀ (s + X)) (deriv U₀ (t + X)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s + X) 1 t := (hasDerivAt_id t).add_const X
      have h2 := (hU₀_diff (t + X)).hasDerivAt.comp t h1
      simpa only [Function.comp_def, mul_one] using h2
    have hdX : HasDerivAt (fun y : ℝ ↦ U₀ (t + y)) (deriv U₀ (t + X)) X := by
      have h1 : HasDerivAt (fun y : ℝ ↦ t + y) 1 X := (hasDerivAt_id X).const_add t
      have h2 := (hU₀_diff (t + X)).hasDerivAt.comp X h1
      simpa only [Function.comp_def, mul_one] using h2
    rw [diracOpReal_apply, hdt.deriv, hdX.deriv]
  · intro X
    simp

/-- Uniqueness part of Proposition 3.1: any solution `U` to `(HD)` with initial datum `U₀`
satisfies `U(t, X) = U₀(t + X)` for all `t ≥ 0` and `X ∈ ℝ`. -/
theorem proposition_3_1_unique {U₀ : ℝ → ℝ} {U : ℝ → ℝ → ℝ} (hU : IsHeatDiracSol U₀ U)
    {t : ℝ} (ht : 0 ≤ t) (X : ℝ) :
    U t X = U₀ (t + X) := by
  rw [isHeatDiracSol_iff] at hU
  rcases hU with ⟨hcont, hdiff, hpde, hinit⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hinit]
  · let g : ℝ → ℝ := fun s ↦ U s (t + X - s)
    have hg_cont : ContinuousOn g (Icc 0 t) := by
      have hmap : ContinuousOn (fun s : ℝ ↦ (s, t + X - s)) (Icc 0 t) :=
        (continuous_id.prodMk (continuous_const.sub continuous_id)).continuousOn
      refine hcont.comp hmap fun s hs ↦ ?_
      exact ⟨hs.1, trivial⟩
    have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := by
      intro s hs
      have hU_diff : DifferentiableAt ℝ (Function.uncurry U) (s, t + X - s) :=
        hdiff s hs.1 (t + X - s)
      let L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ (Function.uncurry U) (s, t + X - s)
      have hU_L : HasFDerivAt (Function.uncurry U) L (s, t + X - s) := hU_diff.hasFDerivAt
      have hf1 : HasFDerivAt (fun r : ℝ ↦ r) (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) s :=
        (hasDerivAt_id s).hasFDerivAt
      have hf2 : HasFDerivAt (fun r : ℝ ↦ t + X - r)
          (ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ)) s := by
        have hsub : HasDerivAt (fun r : ℝ ↦ t + X - r) (-1 : ℝ) s := by
          have h0 := (hasDerivAt_const s (t + X)).sub (hasDerivAt_id s)
          exact h0.congr_deriv (by ring)
        exact hsub.hasFDerivAt
      have hpair : HasFDerivAt (fun r : ℝ ↦ (r, t + X - r))
          ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
            (ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ))) s :=
        hf1.prodMk hf2
      have hcomp := (hU_L.comp s hpair).hasDerivAt
      have heq : (Function.uncurry U ∘ fun r : ℝ ↦ (r, t + X - r)) = g := rfl
      rw [heq] at hcomp
      have ht_d : HasDerivAt (fun r : ℝ ↦ U r (t + X - s)) (L ((1 : ℝ), (0 : ℝ))) s := by
        have hp : HasFDerivAt (fun r : ℝ ↦ (r, t + X - s))
            ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
              (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ))) s :=
          (hasDerivAt_id s).hasFDerivAt.prodMk (hasDerivAt_const s (t + X - s)).hasFDerivAt
        have h := (hU_L.comp s hp).hasDerivAt
        simpa [Function.comp_def, ContinuousLinearMap.prod_apply] using h
      have hx_d : HasDerivAt (fun y : ℝ ↦ U s y) (L ((0 : ℝ), (1 : ℝ))) (t + X - s) := by
        have hp : HasFDerivAt (fun y : ℝ ↦ (s, y))
            ((ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)).prod
              (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))) (t + X - s) :=
          (hasDerivAt_const (t + X - s) s).hasFDerivAt.prodMk
            (hasDerivAt_id (t + X - s)).hasFDerivAt
        have h := (hU_L.comp (t + X - s) hp).hasDerivAt
        simpa [Function.comp_def, ContinuousLinearMap.prod_apply] using h
      have hpde_s := hpde s hs.1 (t + X - s)
      rw [diracOpReal_apply, ht_d.deriv, hx_d.deriv] at hpde_s
      have hval : ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ))) (1 : ℝ) =
          ((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      refine hcomp.congr_deriv ?_
      change L (((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ))) (1 : ℝ)) = 0
      rw [hval, map_sub]
      linarith
    have hg_diff : DifferentiableOn ℝ g (Ioo 0 t) := fun s hs ↦
      (hg_deriv s hs).differentiableAt.differentiableWithinAt
    by_contra hne
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g ht_pos hg_cont hg_diff
    have hzero : deriv g c = 0 := (hg_deriv c hc).deriv
    rw [hzero, eq_comm, div_eq_zero_iff] at hslope
    rcases hslope with hsub | hden
    · have hgt : g t = g 0 := sub_eq_zero.mp hsub
      dsimp only [g] at hgt
      have hsub1 : t + X - t = X := by ring
      have hsub2 : t + X - 0 = t + X := by ring
      rw [hsub1, hsub2, hinit] at hgt
      exact hne hgt
    · linarith

/-- **Proposition 3.1**: the Dirac heat Cauchy problem `(HD)` has the unique solution
`U(t, X) = U₀(t + X)` on `[0, ∞) × ℝ` for every smooth `U₀ : ℝ → ℝ` (generalizing
`U₀ ∈ C₀^∞(ℝ)`). -/
theorem proposition_3_1 {U₀ : ℝ → ℝ} (hU₀ : ContDiff ℝ ∞ U₀) :
    IsHeatDiracSol U₀ (fun t X ↦ U₀ (t + X)) ∧
      ∀ U, IsHeatDiracSol U₀ U → ∀ t ≥ 0, ∀ X, U t X = U₀ (t + X) :=
  ⟨proposition_3_1_exists hU₀, fun _ hU _ ht X ↦ proposition_3_1_unique hU ht X⟩

/-- Non-vacuity witness for Proposition 3.1 on `C₀^∞(ℝ)` via `ContDiffBump`. -/
theorem proposition_3_1_compact_nonvacuous :
    ∃ U₀ : ℝ → ℝ, ContDiff ℝ ∞ U₀ ∧ HasCompactSupport U₀ ∧ U₀ 0 ≠ 0 ∧
      IsHeatDiracSol U₀ (fun t X ↦ U₀ (t + X)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, proposition_3_1_exists b.contDiff⟩
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
  exact one_ne_zero

/-! ### 2. Proposition 3.2: Dirac Wave Kernel, Positive-Side PDE, and Case-2 Disproof -/

private lemma erfcPaper_eq_tricomiU_one_three_halves_real {z : ℝ} (hz : 0 < z) :
    (erfcPaper z : ℂ) = (1 / 2 : ℂ) * (z : ℂ) * Complex.exp (-(z ^ 2 : ℝ) : ℂ) *
      Complex.tricomiU 1 (3 / 2 : ℂ) ((z ^ 2 : ℝ) : ℂ) := by
  have hz2 : 0 < ((z ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact sq_pos_of_pos hz
  rw [Complex.tricomiU_eq_kummerU (by norm_num) (3 / 2 : ℂ) hz2, Complex.kummerU_def,
    Complex.Gamma_one, inv_one, one_mul]
  have hreal_int :
      (∫ t in Ioi (0 : ℝ), Complex.exp (-((z ^ 2 : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ ((1 : ℂ) - 1) *
          (1 + (t : ℂ)) ^ ((3 / 2 : ℂ) - 1 - 1)) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-z ^ 2 * t) * (1 + t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    calc (∫ t in Ioi (0 : ℝ), Complex.exp (-((z ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
            (t : ℂ) ^ ((1 : ℂ) - 1) * (1 + (t : ℂ)) ^ ((3 / 2 : ℂ) - 1 - 1))
        = ∫ t in Ioi (0 : ℝ),
            ((Real.exp (-z ^ 2 * t) * (1 + t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          have h1t : 0 < 1 + t := by linarith
          rw [show (1 : ℂ) - 1 = 0 by ring, Complex.cpow_zero, mul_one,
            show (3 / 2 : ℂ) - 1 - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_one, ← Complex.ofReal_add,
            ← Complex.ofReal_cpow h1t.le, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
            ← Complex.ofReal_exp, ← Complex.ofReal_mul]
      _ = ((∫ t in Ioi (0 : ℝ),
            Real.exp (-z ^ 2 * t) * (1 + t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := integral_ofReal
  rw [hreal_int]
  have hreal : erfcPaper z = (1 / 2 : ℝ) * z * Real.exp (-z ^ 2) *
      ∫ t in Ioi (0 : ℝ), Real.exp (-z ^ 2 * t) * (1 + t) ^ (-(1 / 2 : ℝ)) := by
    rw [erfcPaper_apply]
    let φ : ℝ → ℝ := fun t ↦ z * Real.sqrt (1 + t)
    have him : φ '' Ioi 0 = Ioi z := by
      ext s
      simp only [mem_image, mem_Ioi, φ]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hsq : 1 < Real.sqrt (1 + t) := Real.lt_sqrt_of_sq_lt (by linarith)
        nlinarith
      · intro hs
        refine ⟨(s / z) ^ 2 - 1, ?_, ?_⟩
        · have h1 : 1 < s / z := (one_lt_div hz).mpr hs
          nlinarith
        · rw [add_sub_cancel, Real.sqrt_sq (div_pos (hz.trans hs) hz).le,
            mul_div_cancel₀ s hz.ne']
    have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivWithinAt φ (z / (2 * Real.sqrt (1 + t))) (Ioi 0) t := by
      intro t ht
      have h1t : 1 + t ≠ 0 := by linarith [mem_Ioi.mp ht]
      have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      have hd2 := ((Real.hasDerivAt_sqrt h1t).comp t hd1).const_mul z
      refine hd2.hasDerivWithinAt.congr_deriv ?_
      ring
    have hinj : InjOn φ (Ioi 0) := by
      intro t₁ ht₁ t₂ ht₂ h
      have hsq : Real.sqrt (1 + t₁) = Real.sqrt (1 + t₂) := mul_left_cancel₀ hz.ne' h
      have h12 : 1 + t₁ = 1 + t₂ := (Real.sqrt_inj (by linarith [mem_Ioi.mp ht₁])
        (by linarith [mem_Ioi.mp ht₂])).mp hsq
      linarith
    rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have h1t : 0 < 1 + t := by linarith
    have hpos : 0 ≤ z / (2 * Real.sqrt (1 + t)) := by positivity
    rw [smul_eq_mul, abs_of_nonneg hpos,
      show φ t ^ 2 = z ^ 2 * (1 + t) by
        dsimp only [φ]; rw [mul_pow, Real.sq_sqrt h1t.le],
      Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow]
    have hring : -(z ^ 2 * (1 + t)) = -z ^ 2 + -z ^ 2 * t := by ring
    rw [hring, Real.exp_add]
    ring
  have hc := congrArg Complex.ofReal hreal
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow] using hc

/-- Equivalence between the Tricomi confluent hypergeometric form `(3.2)` and the complementary
error function form `(3.2)'` of `diracWaveKernel` for `t > 0` and `X ≠ X'`. -/
theorem proposition_3_2_eq_erfc {t X X' : ℝ} (ht : 0 < t) (hne : X ≠ X') :
    diracWaveKernel t X X' = diracWaveKernelErfc t X X' := by
  rw [diracWaveKernel_def, diracWaveKernelErfc_def]
  have hdx : 0 < |X - X'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let s : ℝ := Real.sqrt (4 * |X - X'|)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let z : ℝ := t / s
  have hz : 0 < z := div_pos ht hs
  have hz_sq : z ^ 2 = t ^ 2 / (4 * |X - X'|) := by
    dsimp only [z, s]
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hid := congrArg Complex.re (erfcPaper_eq_tricomiU_one_three_halves_real hz)
  have hidR : erfcPaper z =
      (1 / 2 : ℝ) * z * Real.exp (-z ^ 2) *
        (Complex.tricomiU 1 (3 / 2 : ℂ) ((z ^ 2 : ℝ) : ℂ)).re := by
    have hneg_c : (-(z ^ 2 : ℝ) : ℂ) = ((-z ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hre1 : (1 / 2 : ℂ) * (z : ℂ) * Complex.exp (-(z ^ 2 : ℝ) : ℂ) *
          Complex.tricomiU 1 (3 / 2 : ℂ) ((z ^ 2 : ℝ) : ℂ) =
        (((1 / 2 : ℝ) * z * Real.exp (-z ^ 2) : ℝ) : ℂ) *
          Complex.tricomiU 1 (3 / 2 : ℂ) ((z ^ 2 : ℝ) : ℂ) := by
      have hexp : Complex.exp (-(z ^ 2 : ℝ) : ℂ) = (Real.exp (-z ^ 2) : ℂ) := by
        rw [hneg_c, Complex.ofReal_exp]
      rw [hexp]
      push_cast
      ring
    rw [hre1, Complex.re_ofReal_mul, Complex.ofReal_re] at hid
    exact hid
  have hpi : Real.sqrt (4 * Real.pi * |X - X'|) = Real.sqrt Real.pi * s := by
    dsimp only [s]
    rw [show 4 * Real.pi * |X - X'| = Real.pi * (4 * |X - X'|) by ring,
      Real.sqrt_mul Real.pi_pos.le]
  rw [hz_sq] at hidR
  have hneg : -t ^ 2 / (4 * |X - X'|) = -(t ^ 2 / (4 * |X - X'|)) := by ring
  rw [hneg, hpi]
  have hre_z : (Complex.tricomiU 1 (3 / 2 : ℂ) ((t ^ 2 / (4 * |X - X'|) : ℝ) : ℂ)).re =
      2 / z * Real.exp (t ^ 2 / (4 * |X - X'|)) * erfcPaper z := by
    have he := Real.exp_ne_zero (t ^ 2 / (4 * |X - X'|))
    rw [hidR, Real.exp_neg]
    field_simp [hz.ne', he]
  rw [hre_z]
  change t / (Real.sqrt Real.pi * s) * Real.exp (-(t ^ 2 / (4 * |X - X'|))) *
      (2 / (t / s) * Real.exp (t ^ 2 / (4 * |X - X'|)) * erfcPaper (t / s)) =
    2 / Real.sqrt Real.pi * erfcPaper (t / s)
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have he : Real.exp (t ^ 2 / (4 * |X - X'|)) ≠ 0 := Real.exp_ne_zero _
  rw [Real.exp_neg]
  field_simp [ht.ne', hs.ne', hpi0, he]

private lemma hasDerivAt_diracWaveKernelErfc_t {t X X' : ℝ} (_ht : 0 < t) (hne : X ≠ X') :
    HasDerivAt (fun s ↦ diracWaveKernelErfc s X X')
      (-(2 / (Real.sqrt Real.pi * Real.sqrt (4 * |X - X'|))) *
        Real.exp (-t ^ 2 / (4 * |X - X'|))) t := by
  have hdx : 0 < |X - X'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let r : ℝ := Real.sqrt (4 * |X - X'|)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hfun : (fun s ↦ diracWaveKernelErfc s X X') =
      fun s ↦ (2 / Real.sqrt Real.pi) * erfcPaper (s / r) :=
    funext fun s ↦ diracWaveKernelErfc_def s X X'
  rw [hfun]
  have hd_arg : HasDerivAt (fun s : ℝ ↦ s / r) (1 / r) t := by
    simpa using (hasDerivAt_id t).div_const r
  have hd := ((hasDerivAt_erfcPaper (t / r)).comp t hd_arg).const_mul (2 / Real.sqrt Real.pi)
  refine hd.congr_deriv ?_
  have hsq : (t / r) ^ 2 = t ^ 2 / (4 * |X - X'|) := by
    dsimp only [r]
    rw [div_pow, Real.sq_sqrt (by positivity)]
  rw [show -(t / r) ^ 2 = -t ^ 2 / (4 * |X - X'|) by rw [hsq]; ring]
  ring

private lemma hasDerivAt_diracWaveKernel_t {t X X' : ℝ} (ht : 0 < t) (hne : X ≠ X') :
    HasDerivAt (fun s ↦ diracWaveKernel s X X')
      (-(2 / (Real.sqrt Real.pi * Real.sqrt (4 * |X - X'|))) *
        Real.exp (-t ^ 2 / (4 * |X - X'|))) t := by
  have hev : (fun s ↦ diracWaveKernel s X X') =ᶠ[𝓝 t]
      fun s ↦ diracWaveKernelErfc s X X' := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact proposition_3_2_eq_erfc hs hne
  exact (hasDerivAt_diracWaveKernelErfc_t ht hne).congr_of_eventuallyEq hev

/-- Exact second time derivative of `diracWaveKernel` for `t > 0` and `X ≠ X'`:
`∂_t² W(t, X, X') = t / (2 √π |X - X'|^(3/2)) * exp (-t² / (4 |X - X'|))`. -/
theorem proposition_3_2_deriv_t2 {t X X' : ℝ} (ht : 0 < t) (hne : X ≠ X') :
    deriv (deriv fun s ↦ diracWaveKernel s X X') t =
      t / (2 * Real.sqrt Real.pi * |X - X'| ^ (3 / 2 : ℝ)) *
        Real.exp (-t ^ 2 / (4 * |X - X'|)) := by
  have hdx : 0 < |X - X'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let r : ℝ := Real.sqrt (4 * |X - X'|)
  have hev : (deriv fun s ↦ diracWaveKernel s X X') =ᶠ[𝓝 t]
      fun s ↦ -(2 / (Real.sqrt Real.pi * r)) * Real.exp (-s ^ 2 / (4 * |X - X'|)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_diracWaveKernel_t hs hne).deriv
  have hd_arg : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (4 * |X - X'|))
      (-2 * t / (4 * |X - X'|)) t := by
    have h1 := ((hasDerivAt_pow 2 t).neg).div_const (4 * |X - X'|)
    refine h1.congr_deriv ?_
    ring
  have hd := (hd_arg.exp.const_mul (-(2 / (Real.sqrt Real.pi * r)))).congr_of_eventuallyEq hev
  rw [hd.deriv]
  have hr_eq : r = 2 * Real.sqrt |X - X'| := by
    dsimp only [r]
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hpow : |X - X'| ^ (3 / 2 : ℝ) = |X - X'| * Real.sqrt |X - X'| := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hdx, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hr_eq, hpow]
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs0 : Real.sqrt |X - X'| ≠ 0 := (Real.sqrt_pos.mpr hdx).ne'
  field_simp [hpi0, hs0, hdx.ne']
  ring

private lemma hasDerivAt_diracWaveKernelErfc_x {t X X' : ℝ} (_ht : 0 < t) (hne : X ≠ X') :
    HasDerivAt (fun y ↦ diracWaveKernelErfc t y X')
      ((X - X') / |X - X'| *
        (t / (2 * Real.sqrt Real.pi * |X - X'| ^ (3 / 2 : ℝ)) *
          Real.exp (-t ^ 2 / (4 * |X - X'|)))) X := by
  have hdx : 0 < |X - X'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hfun : (fun y ↦ diracWaveKernelErfc t y X') =
      fun y ↦ (2 / Real.sqrt Real.pi) * erfcPaper (t / Real.sqrt (4 * |y - X'|)) :=
    funext fun y ↦ diracWaveKernelErfc_def t y X'
  rw [hfun]
  have hd_sub : HasDerivAt (fun y : ℝ ↦ y - X') 1 X := (hasDerivAt_id X).sub_const X'
  have hd_abs : HasDerivAt (fun y : ℝ ↦ |y - X'|) ((X - X') / |X - X'|) X := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub_neg : X - X' < 0 := sub_neg.mpr hlt
      have hev : (fun y : ℝ ↦ |y - X'|) =ᶠ[𝓝 X] fun y : ℝ ↦ -(y - X') := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        exact abs_of_neg (sub_neg.mpr hy)
      refine (hd_sub.neg.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_neg hsub_neg]
      field_simp [sub_ne_zero.mpr hne]
    · have hsub_pos : 0 < X - X' := sub_pos.mpr hgt
      have hev : (fun y : ℝ ↦ |y - X'|) =ᶠ[𝓝 X] fun y : ℝ ↦ y - X' := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        exact abs_of_pos (sub_pos.mpr hy)
      refine (hd_sub.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_pos hsub_pos]
      field_simp [sub_ne_zero.mpr hne]
  have hd_sqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (4 * |y - X'|))
      ((4 * ((X - X') / |X - X'|)) / (2 * Real.sqrt (4 * |X - X'|))) X := by
    have h4 : HasDerivAt (fun y : ℝ ↦ 4 * |y - X'|) (4 * ((X - X') / |X - X'|)) X :=
      hd_abs.const_mul 4
    have hne4 : 4 * |X - X'| ≠ 0 := by positivity
    have hsqrt := (Real.hasDerivAt_sqrt hne4).comp X h4
    refine hsqrt.congr_deriv ?_
    ring
  have hsqrt_ne : Real.sqrt (4 * |X - X'|) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hd_arg : HasDerivAt (fun y : ℝ ↦ t / Real.sqrt (4 * |y - X'|))
      (-t * ((4 * ((X - X') / |X - X'|)) / (2 * Real.sqrt (4 * |X - X'|))) /
        Real.sqrt (4 * |X - X'|) ^ 2) X := by
    have hinv := hd_sqrt.inv hsqrt_ne
    have hmul := hinv.const_mul t
    refine (hmul.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
    ring
  have hd := ((hasDerivAt_erfcPaper (t / Real.sqrt (4 * |X - X'|))).comp X hd_arg).const_mul
    (2 / Real.sqrt Real.pi)
  refine hd.congr_deriv ?_
  have hsq : Real.sqrt (4 * |X - X'|) ^ 2 = 4 * |X - X'| := Real.sq_sqrt (by positivity)
  have harg_sq : -(t / Real.sqrt (4 * |X - X'|)) ^ 2 = -t ^ 2 / (4 * |X - X'|) := by
    rw [div_pow, hsq]; ring
  have hpow : |X - X'| ^ (3 / 2 : ℝ) = |X - X'| * Real.sqrt |X - X'| := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hdx, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h4eq : Real.sqrt (4 * |X - X'|) = 2 * Real.sqrt |X - X'| := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs0 : Real.sqrt |X - X'| ≠ 0 := (Real.sqrt_pos.mpr hdx).ne'
  rw [harg_sq, hpow, hsq, h4eq]
  field_simp [hpi0, hs0, hdx.ne']

private lemma hasDerivAt_diracWaveKernel_x {t X X' : ℝ} (ht : 0 < t) (hne : X ≠ X') :
    HasDerivAt (fun y ↦ diracWaveKernel t y X')
      ((X - X') / |X - X'| *
        (t / (2 * Real.sqrt Real.pi * |X - X'| ^ (3 / 2 : ℝ)) *
          Real.exp (-t ^ 2 / (4 * |X - X'|)))) X := by
  have hev : (fun y ↦ diracWaveKernel t y X') =ᶠ[𝓝 X]
      fun y ↦ diracWaveKernelErfc t y X' := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [Iio_mem_nhds hlt] with y hy
      exact proposition_3_2_eq_erfc ht hy.ne
    · filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact proposition_3_2_eq_erfc ht hy.ne'
  exact (hasDerivAt_diracWaveKernelErfc_x ht hne).congr_of_eventuallyEq hev

/-- Positive-side PDE in Proposition 3.2: on the half-space `X > X'`, `W(t, X, X')` satisfies
`∂_t² W(t, X, X') = ∂_X W(t, X, X')`. -/
theorem proposition_3_2_pde_right {t X X' : ℝ} (ht : 0 < t) (hgt : X' < X) :
    deriv (deriv fun s ↦ diracWaveKernel s X X') t =
      diracOpReal (fun y ↦ diracWaveKernel t y X') X := by
  have hne : X ≠ X' := hgt.ne'
  rw [proposition_3_2_deriv_t2 ht hne, diracOpReal_apply,
    (hasDerivAt_diracWaveKernel_x ht hne).deriv]
  have hpos : 0 < X - X' := sub_pos.mpr hgt
  rw [abs_of_pos hpos, div_self hpos.ne', one_mul]

/-- Negative-side PDE in Proposition 3.2: on `X < X'`, `∂_t² W(t, X, X') = -∂_X W(t, X, X')`. -/
theorem proposition_3_2_pde_left_neg {t X X' : ℝ} (ht : 0 < t) (hlt : X < X') :
    deriv (deriv fun s ↦ diracWaveKernel s X X') t =
      -diracOpReal (fun y ↦ diracWaveKernel t y X') X := by
  have hne : X ≠ X' := hlt.ne
  rw [proposition_3_2_deriv_t2 ht hne, diracOpReal_apply,
    (hasDerivAt_diracWaveKernel_x ht hne).deriv]
  have hneg : X - X' < 0 := sub_neg.mpr hlt
  rw [abs_of_neg hneg, div_neg_eq_neg_div, div_self (sub_ne_zero.mpr hne)]
  ring

/-- **Case 2 Disproof of Proposition 3.2**: `diracWaveKernel` fails `∂_t² W = ∂_X W` across the
full non-diagonal locus `t > 0, X ≠ X'` (specifically at `(t, X, X') = (1, 0, 1)` where
`∂_t² W > 0` while `∂_X W = -∂_t² W < 0`). -/
theorem proposition_3_2_disproof :
    ¬ (∀ (t X X' : ℝ), 0 < t → X ≠ X' →
      deriv (deriv fun s ↦ diracWaveKernel s X X') t =
        diracOpReal (fun y ↦ diracWaveKernel t y X') X) := by
  intro h
  have hpde := h 1 0 1 one_pos zero_ne_one
  have hneg := proposition_3_2_pde_left_neg (t := 1) (X := 0) (X' := 1) one_pos zero_lt_one
  have hval := proposition_3_2_deriv_t2 (t := 1) (X := 0) (X' := 1) one_pos zero_ne_one
  have hpos : 0 < deriv (deriv fun s ↦ diracWaveKernel s 0 1) 1 := by
    rw [hval]
    positivity
  linarith

/-- Non-vacuity witness for Proposition 3.2's standing hypotheses `t > 0 ∧ X ≠ X'`. -/
theorem proposition_3_2_standingHypotheses_nonvacuous :
    ∃ t X X' : ℝ, 0 < t ∧ X ≠ X' :=
  ⟨1, 0, 1, one_pos, zero_ne_one⟩

/-! ### 3. Theorem 3.3: Initial Conditions, Plateau Formula, and Case-2 Disproof -/

/-- Non-vacuity witness for Theorem 3.3's standing hypotheses (`V₀ ∈ C₀^∞(ℝ)` with `V₀ ≡ 1` on
`[-1, 1]` and `V₀ 0 ≠ 0`), constructed from `ContDiffBump`. -/
theorem theorem_3_3_standingHypotheses_nonvacuous :
    ∃ V₀ : ℝ → ℝ, ContDiff ℝ ∞ V₀ ∧ HasCompactSupport V₀ ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, V₀ x = 1) ∧ V₀ 0 ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ?_⟩
  · intro x hx
    refine b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact hx
  · rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
    exact one_ne_zero

private lemma diracWaveKernelErfc_nonneg {t X X' : ℝ} :
    0 ≤ diracWaveKernelErfc t X X' := by
  rw [diracWaveKernelErfc_def]
  exact mul_nonneg (by positivity) (erfcPaper_pos _).le

private lemma diracWaveKernelErfc_le_one {t X X' : ℝ} (ht : 0 ≤ t) :
    diracWaveKernelErfc t X X' ≤ 1 := by
  rw [diracWaveKernelErfc_def]
  have h0 : 0 ≤ t / Real.sqrt (4 * |X - X'|) := div_nonneg ht (Real.sqrt_nonneg _)
  have herfc := erfcPaper_le_of_nonneg h0
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc 2 / Real.sqrt Real.pi * erfcPaper (t / Real.sqrt (4 * |X - X'|))
      ≤ 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) := by gcongr
    _ = 1 := by field_simp [hpi]

private lemma continuousOn_diracWaveKernelErfc_Ioo (t X a b : ℝ) (hX : X ∉ Ioo a b) :
    ContinuousOn (fun X' ↦ diracWaveKernelErfc t X X') (Ioo a b) := by
  have heq : (fun X' ↦ diracWaveKernelErfc t X X') =
      fun X' ↦ (2 / Real.sqrt Real.pi) *
        ((Real.sqrt Real.pi / 2) * TauCeti.Real.erfc (t / Real.sqrt (4 * |X - X'|))) :=
    funext fun X' ↦ by rw [diracWaveKernelErfc_def, erfcPaper_eq_tauCeti_erfc]
  rw [heq]
  have hsqrt : ContinuousOn (fun X' : ℝ ↦ Real.sqrt (4 * |X - X'|)) (Ioo a b) :=
    (continuous_const.mul (continuous_const.sub continuous_id).abs).continuousOn.sqrt
  have hdiv : ContinuousOn (fun X' : ℝ ↦ t / Real.sqrt (4 * |X - X'|)) (Ioo a b) := by
    refine continuousOn_const.div₀ hsqrt fun X' hX' ↦ ?_
    have hne : X - X' ≠ 0 := fun h ↦ hX (sub_eq_zero.mp h ▸ hX')
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  exact (continuousOn_const.mul (continuousOn_const.mul
    (TauCeti.Real.continuous_erfc.comp_continuousOn' hdiv)))

private lemma integrableOn_diracWaveKernelErfc_mul {V₀ : ℝ → ℝ} (hV₀ : Continuous V₀)
    {t : ℝ} (ht : 0 < t) (X : ℝ) :
    IntegrableOn (fun X' ↦ diracWaveKernelErfc t X X' * V₀ X')
      (Ioo (X - t / 2) (X + t / 2)) := by
  have hleft : ContinuousOn (fun X' ↦ diracWaveKernelErfc t X X' * V₀ X') (Ioo (X - t / 2) X) :=
    (continuousOn_diracWaveKernelErfc_Ioo t X (X - t / 2) X fun h ↦ lt_irrefl X h.2).mul
      hV₀.continuousOn
  have hright : ContinuousOn (fun X' ↦ diracWaveKernelErfc t X X' * V₀ X') (Ioo X (X + t / 2)) :=
    (continuousOn_diracWaveKernelErfc_Ioo t X X (X + t / 2) fun h ↦ lt_irrefl X h.1).mul
      hV₀.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hV₀.continuousOn : ContinuousOn V₀ (Icc (X - t / 2) (X + t / 2)))
  have hI_left : IntegrableOn (fun X' ↦ diracWaveKernelErfc t X X' * V₀ X')
      (Ioo (X - t / 2) X) := by
    refine IntegrableOn.of_bound ?_ (hleft.aestronglyMeasurable measurableSet_Ioo) (max M 0) ?_
    · rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with X' hX'
      have hmem : X' ∈ Icc (X - t / 2) (X + t / 2) :=
        ⟨hX'.1.le, hX'.2.le.trans (by linarith)⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg diracWaveKernelErfc_nonneg]
      calc diracWaveKernelErfc t X X' * |V₀ X'|
          ≤ 1 * M := mul_le_mul (diracWaveKernelErfc_le_one ht.le)
            (by simpa [Real.norm_eq_abs] using hM X' hmem) (abs_nonneg _) zero_le_one
        _ ≤ max M 0 := by simp
  have hI_right : IntegrableOn (fun X' ↦ diracWaveKernelErfc t X X' * V₀ X')
      (Ioo X (X + t / 2)) := by
    refine IntegrableOn.of_bound ?_ (hright.aestronglyMeasurable measurableSet_Ioo) (max M 0) ?_
    · rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with X' hX'
      have hmem : X' ∈ Icc (X - t / 2) (X + t / 2) :=
        ⟨(by linarith : X - t / 2 ≤ X).trans hX'.1.le, hX'.2.le⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg diracWaveKernelErfc_nonneg]
      calc diracWaveKernelErfc t X X' * |V₀ X'|
          ≤ 1 * M := mul_le_mul (diracWaveKernelErfc_le_one ht.le)
            (by simpa [Real.norm_eq_abs] using hM X' hmem) (abs_nonneg _) zero_le_one
        _ ≤ max M 0 := by simp
  have hae : Ioo (X - t / 2) (X + t / 2) =ᵐ[volume]
      Ioo (X - t / 2) X ∪ Ioo X (X + t / 2) := by
    have hsplit : Ioo (X - t / 2) (X + t / 2) \ {X} = Ioo (X - t / 2) X ∪ Ioo X (X + t / 2) := by
      ext y
      simp only [Set.mem_sdiff, mem_Ioo, mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨hgt, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, h2.trans (by linarith)⟩, h2.ne⟩
        · exact ⟨⟨(by linarith : X - t / 2 < X).trans h1, h2⟩, h1.ne'⟩
    rw [← hsplit]
    have hnull : volume (Ioo (X - t / 2) (X + t / 2) ∩ {X}) = 0 :=
      measure_mono_null Set.inter_subset_right (measure_singleton X)
    exact (sdiff_ae_eq_self.mpr hnull).symm
  exact (hI_left.union hI_right).congr_set_ae hae

private lemma diracWaveIntegral_eq_erfc {V₀ : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (X : ℝ) :
    diracWaveIntegral V₀ t X =
      ∫ X' in Ioo (X - t / 2) (X + t / 2), diracWaveKernelErfc t X X' * V₀ X' := by
  rw [diracWaveIntegral_def]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have hcompl : ∀ᵐ X' ∂volume, X' ≠ X := by
    rw [ae_iff]
    simp
  filter_upwards [hcompl] with X' hne _
  rw [proposition_3_2_eq_erfc ht hne.symm]

/-- First initial condition of Theorem 3.3: `V(t, X) → 0` as `t → 0⁺` for every continuous
`V₀ : ℝ → ℝ` and every `X ∈ ℝ`. -/
theorem theorem_3_3_tendsto_zero {V₀ : ℝ → ℝ} (hV₀ : Continuous V₀) (X : ℝ) :
    Tendsto (fun t ↦ diracWaveIntegral V₀ t X) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hV₀.continuousOn : ContinuousOn V₀ (Icc (X - 1) (X + 1)))
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (min 2 (ε / M')) := by
    have hmin : 0 < min 2 (ε / M') := lt_min zero_lt_two (div_pos hε hM')
    filter_upwards [Ioo_mem_nhdsGT hmin] with t ht
    exact ht
  filter_upwards [hδ] with t ht
  rw [Real.dist_eq, sub_zero, diracWaveIntegral_eq_erfc ht.1 X]
  have hnorm : ‖∫ X' in Ioo (X - t / 2) (X + t / 2), diracWaveKernelErfc t X X' * V₀ X'‖ ≤
      M' * volume.real (Ioo (X - t / 2) (X + t / 2)) := by
    refine norm_setIntegral_le_of_norm_le_const
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) fun X' hX' ↦ ?_
    have hmem : X' ∈ Icc (X - 1) (X + 1) := by
      have ht2 : t < 2 := ht.2.trans_le (min_le_left _ _)
      exact ⟨by linarith [hX'.1], by linarith [hX'.2]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg diracWaveKernelErfc_nonneg]
    calc diracWaveKernelErfc t X X' * |V₀ X'|
        ≤ 1 * M := mul_le_mul (diracWaveKernelErfc_le_one ht.1.le)
          (by simpa [Real.norm_eq_abs] using hM X' hmem) (abs_nonneg _) zero_le_one
      _ ≤ M' := by simp [M']
  have hvol : volume.real (Ioo (X - t / 2) (X + t / 2)) = t := by
    rw [Real.volume_real_Ioo]
    have hsub : X + t / 2 - (X - t / 2) = t := by ring
    rw [hsub, max_eq_left ht.1.le]
  rw [hvol] at hnorm
  have hlt : M' * t < ε := by
    have htε : t < ε / M' := ht.2.trans_le (min_le_right _ _)
    exact (lt_div_iff₀' hM').mp htε
  exact lt_of_le_of_lt hnorm hlt

private lemma erfcPaper_tendsto_atTop :
    Tendsto erfcPaper atTop (𝓝 0) := by
  have heq : erfcPaper = fun z ↦ (Real.sqrt Real.pi / 2) * TauCeti.Real.erfc z :=
    funext erfcPaper_eq_tauCeti_erfc
  rw [heq]
  simpa using TauCeti.Real.tendsto_erfc_atTop.const_mul (Real.sqrt Real.pi / 2)

private lemma diracWaveKernelErfc_tendsto_one (X : ℝ) :
    Tendsto (fun t : ℝ ↦ (∫ X' in Ioo (X - t / 2) (X + t / 2), diracWaveKernelErfc t X X') / t)
      (𝓝[>] 0) (𝓝 1) := by
  have hres : ∀ t : ℝ, 0 < t →
      (∫ X' in Ioo (X - t / 2) (X + t / 2), diracWaveKernelErfc t X X') / t =
        ∫ s in Ioo (-1 : ℝ) 1, (1 / Real.sqrt Real.pi) *
          erfcPaper (Real.sqrt (t / 2) / Real.sqrt |s|) := by
    intro t ht
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun X' ↦ diracWaveKernelErfc t X X') (a := -1) (b := 1) (c := t / 2)
      (half_pos ht).ne' X
    have hleft : t / 2 * (-1 : ℝ) + X = X - t / 2 := by ring
    have hright : t / 2 * (1 : ℝ) + X = X + t / 2 := by ring
    rw [hleft, hright] at hcomp
    have hle1 : (-1 : ℝ) ≤ 1 := by norm_num
    have hle2 : X - t / 2 ≤ X + t / 2 := by linarith
    rw [intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle2,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, smul_eq_mul] at hcomp
    have hcomp' : ∫ X' in Ioo (X - t / 2) (X + t / 2), diracWaveKernelErfc t X X' =
        (t / 2) * ∫ s in Ioo (-1 : ℝ) 1, diracWaveKernelErfc t X (t / 2 * s + X) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (half_pos ht).ne', one_mul]
    rw [hcomp']
    have hscale : ((t / 2) * ∫ s in Ioo (-1 : ℝ) 1, diracWaveKernelErfc t X (t / 2 * s + X)) / t =
        (1 / 2) * ∫ s in Ioo (-1 : ℝ) 1, diracWaveKernelErfc t X (t / 2 * s + X) := by
      field_simp [ht.ne']
    rw [hscale, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [diracWaveKernelErfc_def]
    have hsub : |X - (t / 2 * s + X)| = (t / 2) * |s| := by
      rw [show X - (t / 2 * s + X) = -(t / 2 * s) by ring, abs_neg, abs_mul,
        abs_of_pos (half_pos ht)]
    have harg : t / Real.sqrt (4 * |X - (t / 2 * s + X)|) =
        Real.sqrt (t / 2) / Real.sqrt |s| := by
      rw [hsub, show 4 * (t / 2 * |s|) = 2 * t * |s| by ring]
      have hsq : Real.sqrt (2 * t * |s|) = Real.sqrt (2 * t) * Real.sqrt |s| :=
        Real.sqrt_mul (by positivity) |s|
      have hsqrt_t : Real.sqrt (2 * t) = 2 * Real.sqrt (t / 2) := by
        have h1 : 2 * t = 2 ^ 2 * (t / 2) := by ring
        rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      rw [hsq, hsqrt_t]
      have hsqrt_pos : Real.sqrt (t / 2) ≠ 0 := (Real.sqrt_pos.mpr (half_pos ht)).ne'
      have hdiv : t = 2 * Real.sqrt (t / 2) ^ 2 := by
        rw [Real.sq_sqrt (half_pos ht).le]; ring
      rw [hdiv]
      by_cases hs0 : Real.sqrt |s| = 0
      · simp [hs0]
      · have hsq_pos : Real.sqrt (2 * Real.sqrt (t / 2) ^ 2 / 2) = Real.sqrt (t / 2) := by
          rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sqrt_sq (Real.sqrt_nonneg _)]
        rw [hsq_pos]
        field_simp [hsqrt_pos, hs0]
    rw [harg]
    ring
  have hlim : Tendsto (fun t : ℝ ↦ ∫ s in Ioo (-1 : ℝ) 1,
        (1 / Real.sqrt Real.pi) * erfcPaper (Real.sqrt (t / 2) / Real.sqrt |s|))
      (𝓝[>] 0) (𝓝 1) := by
    have hconst : (1 : ℝ) = ∫ _s in Ioo (-1 : ℝ) 1, (1 / 2 : ℝ) := by
      rw [setIntegral_const, Real.volume_real_Ioo, show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num,
        max_eq_left (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul]
      norm_num
    have hfun_meas : ∀ t : ℝ, AEStronglyMeasurable
        (fun s : ℝ ↦ (1 / Real.sqrt Real.pi) * erfcPaper (Real.sqrt (t / 2) / Real.sqrt |s|))
        (volume.restrict (Ioo (-1 : ℝ) 1)) := by
      intro t
      have heq : (fun s : ℝ ↦ (1 / Real.sqrt Real.pi) *
            erfcPaper (Real.sqrt (t / 2) / Real.sqrt |s|)) =
          fun s : ℝ ↦ (1 / Real.sqrt Real.pi) *
            ((Real.sqrt Real.pi / 2) * TauCeti.Real.erfc (Real.sqrt (t / 2) / Real.sqrt |s|)) :=
        funext fun s ↦ by rw [erfcPaper_eq_tauCeti_erfc]
      rw [heq]
      refine Measurable.aestronglyMeasurable ?_
      exact measurable_const.mul (measurable_const.mul (TauCeti.Real.continuous_erfc.measurable.comp
        (measurable_const.div (continuous_abs.measurable.sqrt))))
    have hbound_int : IntegrableOn (fun _s : ℝ ↦ (1 / 2 : ℝ)) (Ioo (-1 : ℝ) 1) := by
      refine integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hbound : ∀ t : ℝ, ∀ᵐ s ∂volume.restrict (Ioo (-1 : ℝ) 1),
        ‖(1 / Real.sqrt Real.pi) * erfcPaper (Real.sqrt (t / 2) / Real.sqrt |s|)‖ ≤ 1 / 2 := by
      intro t
      refine ae_of_all _ fun s ↦ ?_
      have hpos1 : 0 < erfcPaper (Real.sqrt (t / 2) / Real.sqrt |s|) := erfcPaper_pos _
      have hnn : 0 ≤ Real.sqrt (t / 2) / Real.sqrt |s| :=
        div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hle : erfcPaper (Real.sqrt (t / 2) / Real.sqrt |s|) ≤ Real.sqrt Real.pi / 2 :=
        erfcPaper_le_of_nonneg hnn
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hpos1.le]
      calc (1 / Real.sqrt Real.pi) * erfcPaper (Real.sqrt (t / 2) / Real.sqrt |s|)
          ≤ (1 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) := by gcongr
        _ = 1 / 2 := by field_simp [hpi]
    have hpt : ∀ᵐ s ∂volume.restrict (Ioo (-1 : ℝ) 1),
        Tendsto (fun t : ℝ ↦ (1 / Real.sqrt Real.pi) *
          erfcPaper (Real.sqrt (t / 2) / Real.sqrt |s|)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have hnz : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by
        rw [ae_iff]
        simp
      filter_upwards [ae_restrict_of_ae hnz] with s (hs0 : s ≠ 0)
      have hs_pos : 0 < Real.sqrt |s| := Real.sqrt_pos.mpr (abs_pos.mpr hs0)
      have hsqrt_t : Tendsto (fun t : ℝ ↦ Real.sqrt (t / 2)) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ ↦ t / 2) (𝓝 0) (𝓝 (0 / 2)) :=
          continuous_id.div_const 2 |>.continuousAt.tendsto
        rw [zero_div] at h0
        have h1 := h0.sqrt
        rw [Real.sqrt_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hdiv_t : Tendsto (fun t : ℝ ↦ Real.sqrt (t / 2) / Real.sqrt |s|) (𝓝[>] 0) (𝓝 0) := by
        simpa using hsqrt_t.div_const (Real.sqrt |s|)
      have herfc_t : Tendsto (fun t : ℝ ↦ erfcPaper (Real.sqrt (t / 2) / Real.sqrt |s|))
          (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi / 2)) := by
        have hcont : Continuous erfcPaper := by
          have heq : erfcPaper = fun z ↦ (Real.sqrt Real.pi / 2) * TauCeti.Real.erfc z :=
            funext erfcPaper_eq_tauCeti_erfc
          rw [heq]
          exact continuous_const.mul TauCeti.Real.continuous_erfc
        have hlim0 := (hcont.continuousAt (x := 0)).tendsto.comp hdiv_t
        change Tendsto (fun t ↦ erfcPaper (Real.sqrt (t / 2) / Real.sqrt |s|))
          (𝓝[>] 0) (𝓝 (erfcPaper 0)) at hlim0
        rwa [erfcPaper_zero] at hlim0
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hmul := herfc_t.const_mul (1 / Real.sqrt Real.pi)
      rwa [show (1 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = (1 / 2 : ℝ) by
        field_simp [hpi]] at hmul
    have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (1 / 2 : ℝ)) (Eventually.of_forall hfun_meas)
      (Eventually.of_forall hbound) hbound_int hpt
    rwa [← hconst] at hdom
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (hres t ht).symm

/-- Second initial condition of Theorem 3.3: `V(t, X) / t → V₀(X)` as `t → 0⁺` for every
continuous `V₀ : ℝ → ℝ` and every `X ∈ ℝ`. -/
theorem theorem_3_3_tendsto_div_t {V₀ : ℝ → ℝ} (hV₀ : Continuous V₀) (X : ℝ) :
    Tendsto (fun t ↦ diracWaveIntegral V₀ t X / t) (𝓝[>] 0) (𝓝 (V₀ X)) := by
  have h1 : Tendsto (fun t ↦ (∫ X' in Ioo (X - t / 2) (X + t / 2),
      diracWaveKernelErfc t X X') / t * V₀ X) (𝓝[>] 0) (𝓝 (1 * V₀ X)) :=
    (diracWaveKernelErfc_tendsto_one X).mul_const (V₀ X)
  rw [one_mul] at h1
  have hdiff : Tendsto (fun t ↦ diracWaveIntegral V₀ t X / t -
      (∫ X' in Ioo (X - t / 2) (X + t / 2), diracWaveKernelErfc t X X') / t * V₀ X)
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ε' : ℝ := ε / 2
    have hε' : 0 < ε' := half_pos hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hV₀.continuousAt (x := X)) ε' hε'
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 2 * δ)] with t (ht : t ∈ Ioo 0 (2 * δ))
    rw [Real.dist_eq, sub_zero, diracWaveIntegral_eq_erfc ht.1 X]
    have hK_int : IntegrableOn (fun X' ↦ diracWaveKernelErfc t X X')
        (Ioo (X - t / 2) (X + t / 2)) := by
      have h1 := integrableOn_diracWaveKernelErfc_mul (V₀ := fun _ ↦ (1 : ℝ)) continuous_const
        ht.1 X
      simpa only [mul_one] using h1
    have hKV_int : IntegrableOn (fun X' ↦ diracWaveKernelErfc t X X' * V₀ X')
        (Ioo (X - t / 2) (X + t / 2)) :=
      integrableOn_diracWaveKernelErfc_mul hV₀ ht.1 X
    have hKC_int : IntegrableOn (fun X' ↦ diracWaveKernelErfc t X X' * V₀ X)
        (Ioo (X - t / 2) (X + t / 2)) := hK_int.mul_const (V₀ X)
    have hmul : (∫ X' in Ioo (X - t / 2) (X + t / 2), diracWaveKernelErfc t X X') / t * V₀ X =
        (∫ X' in Ioo (X - t / 2) (X + t / 2), diracWaveKernelErfc t X X' * V₀ X) / t := by
      rw [div_mul_eq_mul_div, ← integral_mul_const (V₀ X)]
    rw [hmul, ← sub_div, ← integral_sub hKV_int hKC_int, abs_div, abs_of_pos ht.1]
    have hnorm : ‖∫ X' in Ioo (X - t / 2) (X + t / 2),
          (diracWaveKernelErfc t X X' * V₀ X' - diracWaveKernelErfc t X X' * V₀ X)‖ ≤
        ε' * volume.real (Ioo (X - t / 2) (X + t / 2)) := by
      refine norm_setIntegral_le_of_norm_le_const
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) fun X' hX' ↦ ?_
      have hdist : dist X' X < δ := by
        rw [Real.dist_eq, abs_lt]
        have hlt2 : t / 2 < δ := by linarith [ht.2]
        constructor <;> linarith [hX'.1, hX'.2]
      have hV := hcont hdist
      rw [Real.dist_eq] at hV
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg diracWaveKernelErfc_nonneg]
      calc diracWaveKernelErfc t X X' * |V₀ X' - V₀ X|
          ≤ 1 * ε' := mul_le_mul (diracWaveKernelErfc_le_one ht.1.le) hV.le (abs_nonneg _)
            zero_le_one
        _ = ε' := one_mul ε'
    have hvol : volume.real (Ioo (X - t / 2) (X + t / 2)) = t := by
      rw [Real.volume_real_Ioo]
      have hsub : X + t / 2 - (X - t / 2) = t := by ring
      rw [hsub, max_eq_left ht.1.le]
    rw [Real.norm_eq_abs, hvol] at hnorm
    have hdiv_le : |∫ X' in Ioo (X - t / 2) (X + t / 2),
        (diracWaveKernelErfc t X X' * V₀ X' - diracWaveKernelErfc t X X' * V₀ X)| / t ≤ ε' :=
      (div_le_iff₀ ht.1).mpr hnorm
    exact lt_of_le_of_lt hdiv_le (half_lt_self hε)
  simpa using h1.add hdiff

private lemma erfcPaper_antideriv_hasDerivAt {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt
      (fun u : ℝ ↦ (u + t ^ 2 / 2) * erfcPaper (t / (2 * Real.sqrt u)) -
        (t * Real.sqrt u / 2) * Real.exp (-t ^ 2 / (4 * u)))
      (erfcPaper (t / (2 * Real.sqrt y))) y := by
  have hy0 : y ≠ 0 := hy.ne'
  have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt u) (1 / (2 * Real.sqrt y)) y :=
    Real.hasDerivAt_sqrt hy0
  have hsqrt_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have h2sqrt_ne : 2 * Real.sqrt y ≠ 0 := by positivity
  have harg : HasDerivAt (fun u : ℝ ↦ t / (2 * Real.sqrt u))
      (-(t / (4 * y * Real.sqrt y))) y := by
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * Real.sqrt u) (2 * (1 / (2 * Real.sqrt y))) y :=
      hsqrt.const_mul 2
    have hdiv := hden.inv h2sqrt_ne |>.const_mul t
    refine (hdiv.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
    have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
    field_simp [hsqrt_ne]
    nlinarith [hsq]
  have herfc : HasDerivAt (fun u : ℝ ↦ erfcPaper (t / (2 * Real.sqrt u)))
      (-Real.exp (-(t / (2 * Real.sqrt y)) ^ 2) * (-(t / (4 * y * Real.sqrt y)))) y :=
    (hasDerivAt_erfcPaper (t / (2 * Real.sqrt y))).comp y harg
  have hlin : HasDerivAt (fun u : ℝ ↦ u + t ^ 2 / 2) 1 y :=
    (hasDerivAt_id y).add_const (t ^ 2 / 2)
  have hpart1 := hlin.mul herfc
  have hexp_arg : HasDerivAt (fun u : ℝ ↦ -t ^ 2 / (4 * u)) (t ^ 2 / (4 * y ^ 2)) y := by
    have h4 : HasDerivAt (fun u : ℝ ↦ 4 * u) 4 y := by
      simpa using (hasDerivAt_id y).const_mul 4
    have hinv := (h4.inv (by positivity)).const_mul (-t ^ 2)
    refine (hinv.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
    field_simp [hy0]
  have hpart2_left : HasDerivAt (fun u : ℝ ↦ t * Real.sqrt u / 2)
      (t / (4 * Real.sqrt y)) y := by
    refine ((hsqrt.const_mul t).div_const 2).congr_deriv ?_
    ring
  have hpart2 := hpart2_left.mul hexp_arg.exp
  refine (hpart1.sub hpart2).congr_deriv ?_
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have harg_sq : -(t / (2 * Real.sqrt y)) ^ 2 = -t ^ 2 / (4 * y) := by
    rw [div_pow, mul_pow, hsq]; ring
  rw [harg_sq, show -t ^ 2 / (4 * y) = -(t ^ 2 / (4 * y)) by ring]
  field_simp [hy0, hsqrt_ne]
  rw [hsq]
  ring

private lemma integral_erfcPaper_Ioo_zero {t : ℝ} (ht : 0 < t) :
    ∫ y in Ioo (0 : ℝ) (t / 2), erfcPaper (t / (2 * Real.sqrt y)) =
      (t / 2 + t ^ 2 / 2) * erfcPaper (Real.sqrt (t / 2)) -
        t ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2) * Real.exp (-t / 2) := by
  let F : ℝ → ℝ := fun u ↦ (u + t ^ 2 / 2) * erfcPaper (t / (2 * Real.sqrt u)) -
    (t * Real.sqrt u / 2) * Real.exp (-t ^ 2 / (4 * u))
  have hf_int :
      IntervalIntegrable (fun y ↦ erfcPaper (t / (2 * Real.sqrt y))) volume 0 (t / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (half_pos ht).le]
    have hcont : ContinuousOn (fun y ↦ erfcPaper (t / (2 * Real.sqrt y))) (Ioo 0 (t / 2)) := by
      have heq : (fun y ↦ erfcPaper (t / (2 * Real.sqrt y))) =
          fun y ↦ (Real.sqrt Real.pi / 2) * TauCeti.Real.erfc (t / (2 * Real.sqrt y)) :=
        funext fun y ↦ erfcPaper_eq_tauCeti_erfc _
      rw [heq]
      refine continuousOn_const.mul (TauCeti.Real.continuous_erfc.comp_continuousOn' ?_)
      refine continuousOn_const.div₀ (continuousOn_const.mul continuousOn_id.sqrt) fun y hy ↦ ?_
      exact (mul_pos two_pos (Real.sqrt_pos.mpr hy.1)).ne'
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (hcont.aestronglyMeasurable measurableSet_Ioo) (Real.sqrt Real.pi / 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
    have hnn : 0 ≤ t / (2 * Real.sqrt y) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (erfcPaper_pos _).le]
    exact erfcPaper_le_of_nonneg hnn
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have harg_top : Tendsto (fun u : ℝ ↦ t / (2 * Real.sqrt u)) (𝓝[>] 0) atTop := by
      have hsq : Tendsto (fun u : ℝ ↦ 2 * Real.sqrt u) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun u : ℝ ↦ 2 * Real.sqrt u) (𝓝 0) (𝓝 0) := by
            simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.const_mul 2
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
          exact mul_pos two_pos (Real.sqrt_pos.mpr hu)
      have hinv := hsq.inv_tendsto_nhdsGT_zero
      have hmul := hinv.const_mul_atTop ht
      simpa [div_eq_mul_inv] using hmul
    have herfc0 : Tendsto (fun u : ℝ ↦ erfcPaper (t / (2 * Real.sqrt u))) (𝓝[>] 0) (𝓝 0) :=
      erfcPaper_tendsto_atTop.comp harg_top
    have hlin0 : Tendsto (fun u : ℝ ↦ u + t ^ 2 / 2) (𝓝[>] 0) (𝓝 (t ^ 2 / 2)) := by
      have h0 : Tendsto (fun u : ℝ ↦ u + t ^ 2 / 2) (𝓝 0) (𝓝 (0 + t ^ 2 / 2)) :=
        (continuous_id.add continuous_const).continuousAt.tendsto
      rw [zero_add] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hterm1 : Tendsto (fun u : ℝ ↦ (u + t ^ 2 / 2) * erfcPaper (t / (2 * Real.sqrt u)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hlin0.mul herfc0
    have hsqrt0 : Tendsto (fun u : ℝ ↦ t * Real.sqrt u / 2) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ t * Real.sqrt u / 2) (𝓝 0) (𝓝 (t * Real.sqrt 0 / 2)) :=
        ((continuous_const.mul Real.continuous_sqrt).div_const 2).continuousAt.tendsto
      rw [Real.sqrt_zero, mul_zero, zero_div] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hterm2 : Tendsto (fun u : ℝ ↦ (t * Real.sqrt u / 2) * Real.exp (-t ^ 2 / (4 * u)))
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by simpa using hsqrt0)
      · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        exact mul_nonneg (by positivity) (Real.exp_pos _).le
      · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity)
    simpa [F] using hterm1.sub hterm2
  have hlim_end : Tendsto F (𝓝[<] (t / 2)) (𝓝 (F (t / 2))) := by
    have hcont : ContinuousAt F (t / 2) := by
      have h1 : ContinuousAt (fun u : ℝ ↦ u + t ^ 2 / 2) (t / 2) := by fun_prop
      have h2 : ContinuousAt (fun u : ℝ ↦ erfcPaper (t / (2 * Real.sqrt u))) (t / 2) := by
        have heq : (fun u : ℝ ↦ erfcPaper (t / (2 * Real.sqrt u))) =
            fun u ↦ (Real.sqrt Real.pi / 2) * TauCeti.Real.erfc (t / (2 * Real.sqrt u)) :=
          funext fun u ↦ erfcPaper_eq_tauCeti_erfc _
        rw [heq]
        refine continuousAt_const.mul (TauCeti.Real.continuous_erfc.continuousAt.comp ?_)
        refine continuousAt_const.div
          (continuousAt_const.mul (Real.continuous_sqrt.continuousAt)) ?_
        exact (mul_pos two_pos (Real.sqrt_pos.mpr (half_pos ht))).ne'
      have h3 : ContinuousAt (fun u : ℝ ↦ t * Real.sqrt u / 2) (t / 2) :=
        ((continuousAt_const.mul Real.continuous_sqrt.continuousAt).div_const 2)
      have h4 : ContinuousAt (fun u : ℝ ↦ Real.exp (-t ^ 2 / (4 * u))) (t / 2) := by
        refine Real.continuous_exp.continuousAt.comp ?_
        refine continuousAt_const.div (continuousAt_const.mul continuousAt_id) ?_
        exact (mul_pos (by norm_num) (half_pos ht)).ne'
      exact (h1.mul h2).sub (h3.mul h4)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (half_pos ht)
    (fun y hy ↦ erfcPaper_antideriv_hasDerivAt ht hy.1) hf_int hlim0 hlim_end
  rw [intervalIntegral.integral_of_le (half_pos ht).le,
    integral_Ioc_eq_integral_Ioo, sub_zero] at hftc
  rw [hftc]
  dsimp only [F]
  have harg_eq : t / (2 * Real.sqrt (t / 2)) = Real.sqrt (t / 2) := by
    have hs : Real.sqrt (t / 2) ≠ 0 := (Real.sqrt_pos.mpr (half_pos ht)).ne'
    have ht_eq : t = 2 * Real.sqrt (t / 2) ^ 2 := by
      rw [Real.sq_sqrt (half_pos ht).le]; ring
    conv_lhs => arg 1; rw [ht_eq]
    field_simp [hs]
  have hexp_eq : -t ^ 2 / (4 * (t / 2)) = -t / 2 := by
    field_simp [ht.ne']
    ring
  have hpow_eq : t * Real.sqrt (t / 2) / 2 = t ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2) := by
    rw [Real.sqrt_div ht.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht,
      Real.rpow_one, Real.sqrt_eq_rpow]
    ring
  rw [harg_eq, hexp_eq, hpow_eq]

/-- Closed-form plateau formula for `diracWaveIntegral`: whenever `V₀ ≡ 1` on `[-1, 1]`,
for `0 < t < 1` and `|X| < 1 / 2`, `diracWaveIntegral V₀ t X` is independent of `X` and equals
`(4 / √π) * ((t / 2 + t² / 2) * erfcPaper (√(t / 2)) - t^(3/2) / (2√2) * exp (-t / 2))`. -/
theorem diracWaveIntegral_eq_of_eq_one_on_Icc {V₀ : ℝ → ℝ}
    (hV₀ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, V₀ x = 1) {t X : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hX : |X| < 1 / 2) :
    diracWaveIntegral V₀ t X =
      (4 / Real.sqrt Real.pi) *
        ((t / 2 + t ^ 2 / 2) * erfcPaper (Real.sqrt (t / 2)) -
          t ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2) * Real.exp (-t / 2)) := by
  rw [diracWaveIntegral_eq_erfc ht0 X]
  have hV_eq : ∀ X' ∈ Ioo (X - t / 2) (X + t / 2),
      diracWaveKernelErfc t X X' * V₀ X' = diracWaveKernelErfc t X X' := by
    intro X' hX'
    have hmem : X' ∈ Icc (-1 : ℝ) 1 := by
      have habs := abs_lt.mp hX
      exact ⟨by linarith [hX'.1], by linarith [hX'.2]⟩
    rw [hV₀ X' hmem, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioo hV_eq]
  have htrans : ∫ X' in Ioo (X - t / 2) (X + t / 2), diracWaveKernelErfc t X X' =
      ∫ y in Ioo (-(t / 2)) (t / 2), (2 / Real.sqrt Real.pi) *
        erfcPaper (t / (2 * Real.sqrt |y|)) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun X' ↦ diracWaveKernelErfc t X X') (a := -(t / 2)) (b := t / 2) X
    rw [neg_add_eq_sub, add_comm (t / 2) X] at hcomp
    have hle1 : -(t / 2) ≤ t / 2 := by linarith
    have hle2 : X - t / 2 ≤ X + t / 2 := by linarith
    rw [intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle2,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    rw [diracWaveKernelErfc_def]
    have hsub : |X - (y + X)| = |y| := by
      rw [show X - (y + X) = -y by ring, abs_neg]
    have hsqrt : Real.sqrt (4 * |y|) = 2 * Real.sqrt |y| := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hsub, hsqrt]
  rw [htrans]
  have hae_split : Ioo (-(t / 2)) (t / 2) =ᵐ[volume] Ioo (-(t / 2)) 0 ∪ Ioo 0 (t / 2) := by
    have hsplit : Ioo (-(t / 2)) (t / 2) \ {(0 : ℝ)} = Ioo (-(t / 2)) 0 ∪ Ioo 0 (t / 2) := by
      ext y
      simp only [Set.mem_sdiff, mem_Ioo, mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨hgt, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, h2.trans (half_pos ht0)⟩, h2.ne⟩
        · exact ⟨⟨(neg_lt_zero.mpr (half_pos ht0)).trans h1, h2⟩, h1.ne'⟩
    rw [← hsplit]
    have hnull : volume (Ioo (-(t / 2)) (t / 2) ∩ {(0 : ℝ)}) = 0 :=
      measure_mono_null Set.inter_subset_right (measure_singleton (0 : ℝ))
    exact (sdiff_ae_eq_self.mpr hnull).symm
  have hI_pos : IntegrableOn (fun y ↦ (2 / Real.sqrt Real.pi) *
      erfcPaper (t / (2 * Real.sqrt |y|))) (Ioo 0 (t / 2)) := by
    have hcont : ContinuousOn (fun y : ℝ ↦ (2 / Real.sqrt Real.pi) *
        erfcPaper (t / (2 * Real.sqrt |y|))) (Ioo 0 (t / 2)) := by
      have heq : (fun y : ℝ ↦ (2 / Real.sqrt Real.pi) * erfcPaper (t / (2 * Real.sqrt |y|))) =
          fun y ↦ (2 / Real.sqrt Real.pi) *
            ((Real.sqrt Real.pi / 2) * TauCeti.Real.erfc (t / (2 * Real.sqrt |y|))) :=
        funext fun y ↦ by rw [erfcPaper_eq_tauCeti_erfc]
      rw [heq]
      refine continuousOn_const.mul (continuousOn_const.mul
        (TauCeti.Real.continuous_erfc.comp_continuousOn' ?_))
      refine continuousOn_const.div₀
        (continuousOn_const.mul continuousOn_id.abs.sqrt) fun y hy ↦ ?_
      exact (mul_pos two_pos (Real.sqrt_pos.mpr (abs_pos.mpr hy.1.ne'))).ne'
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (hcont.aestronglyMeasurable measurableSet_Ioo) 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
    have h0 : 0 ≤ t / (2 * Real.sqrt |y|) := by positivity
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpos : 0 ≤ (2 / Real.sqrt Real.pi) * erfcPaper (t / (2 * Real.sqrt |y|)) :=
      mul_nonneg (by positivity) (erfcPaper_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    calc (2 / Real.sqrt Real.pi) * erfcPaper (t / (2 * Real.sqrt |y|))
        ≤ (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) := by
          gcongr; exact erfcPaper_le_of_nonneg h0
      _ = 1 := by field_simp [hpi]
  have hI_neg : IntegrableOn (fun y ↦ (2 / Real.sqrt Real.pi) *
      erfcPaper (t / (2 * Real.sqrt |y|))) (Ioo (-(t / 2)) 0) := by
    have hcont : ContinuousOn (fun y : ℝ ↦ (2 / Real.sqrt Real.pi) *
        erfcPaper (t / (2 * Real.sqrt |y|))) (Ioo (-(t / 2)) 0) := by
      have heq : (fun y : ℝ ↦ (2 / Real.sqrt Real.pi) * erfcPaper (t / (2 * Real.sqrt |y|))) =
          fun y ↦ (2 / Real.sqrt Real.pi) *
            ((Real.sqrt Real.pi / 2) * TauCeti.Real.erfc (t / (2 * Real.sqrt |y|))) :=
        funext fun y ↦ by rw [erfcPaper_eq_tauCeti_erfc]
      rw [heq]
      refine continuousOn_const.mul (continuousOn_const.mul
        (TauCeti.Real.continuous_erfc.comp_continuousOn' ?_))
      refine continuousOn_const.div₀
        (continuousOn_const.mul continuousOn_id.abs.sqrt) fun y hy ↦ ?_
      exact (mul_pos two_pos (Real.sqrt_pos.mpr (abs_pos.mpr hy.2.ne))).ne'
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (hcont.aestronglyMeasurable measurableSet_Ioo) 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
    have h0 : 0 ≤ t / (2 * Real.sqrt |y|) := by positivity
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpos : 0 ≤ (2 / Real.sqrt Real.pi) * erfcPaper (t / (2 * Real.sqrt |y|)) :=
      mul_nonneg (by positivity) (erfcPaper_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    calc (2 / Real.sqrt Real.pi) * erfcPaper (t / (2 * Real.sqrt |y|))
        ≤ (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) := by
          gcongr; exact erfcPaper_le_of_nonneg h0
      _ = 1 := by field_simp [hpi]
  have hdisj : Disjoint (Ioo (-(t / 2)) 0) (Ioo 0 (t / 2)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
  rw [setIntegral_congr_set hae_split,
    setIntegral_union hdisj measurableSet_Ioo hI_neg hI_pos]
  have hsymm : ∫ y in Ioo (-(t / 2)) 0,
        (2 / Real.sqrt Real.pi) * erfcPaper (t / (2 * Real.sqrt |y|)) =
      ∫ y in Ioo 0 (t / 2),
        (2 / Real.sqrt Real.pi) * erfcPaper (t / (2 * Real.sqrt |y|)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun y ↦ (2 / Real.sqrt Real.pi) * erfcPaper (t / (2 * Real.sqrt |y|)))
      (a := 0) (b := t / 2)
    rw [neg_zero] at hcomp
    rw [intervalIntegral.integral_of_le (half_pos ht0).le,
      intervalIntegral.integral_of_le (by linarith : -(t / 2) ≤ 0),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hcomp
    have hcomp' : ∫ y in Ioo (-(t / 2)) 0,
          (2 / Real.sqrt Real.pi) * erfcPaper (t / (2 * Real.sqrt |y|)) =
        ∫ y in Ioo 0 (t / 2),
          (2 / Real.sqrt Real.pi) * erfcPaper (t / (2 * Real.sqrt |-y|)) := hcomp.symm
    rw [hcomp']
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    rw [abs_neg]
  rw [hsymm, ← two_mul]
  have hpos_eq : ∫ y in Ioo 0 (t / 2),
        (2 / Real.sqrt Real.pi) * erfcPaper (t / (2 * Real.sqrt |y|)) =
      (2 / Real.sqrt Real.pi) * ∫ y in Ioo 0 (t / 2), erfcPaper (t / (2 * Real.sqrt y)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    rw [abs_of_pos hy.1]
  rw [hpos_eq, integral_erfcPaper_Ioo_zero ht0]
  ring

private lemma plateau_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ (4 / Real.sqrt Real.pi) *
        ((s / 2 + s ^ 2 / 2) * erfcPaper (Real.sqrt (s / 2)) -
          s ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2) * Real.exp (-s / 2)))
      ((4 / Real.sqrt Real.pi) *
        ((1 / 2 + t) * erfcPaper (Real.sqrt (t / 2)) -
          Real.sqrt (t / 2) * Real.exp (-t / 2))) t := by
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s / 2))
      (1 / (4 * Real.sqrt (t / 2))) t := by
    have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have hd := (Real.hasDerivAt_sqrt (half_pos ht).ne').comp t hhalf
    refine hd.congr_deriv ?_
    ring
  have herfc : HasDerivAt (fun s : ℝ ↦ erfcPaper (Real.sqrt (s / 2)))
      (-Real.exp (-t / 2) / (4 * Real.sqrt (t / 2))) t := by
    have hd := (hasDerivAt_erfcPaper (Real.sqrt (t / 2))).comp t hsqrt
    refine hd.congr_deriv ?_
    rw [Real.sq_sqrt (half_pos ht).le, show -(t / 2) = -t / 2 by ring]
    ring
  have hlin : HasDerivAt (fun s : ℝ ↦ s / 2 + s ^ 2 / 2) (1 / 2 + t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
      ring
    exact h1.add h2
  have hterm1 := hlin.mul herfc
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2))
      (3 / 4 * Real.sqrt (t / 2)) t := by
    have hp := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl ht.ne')).div_const
      (2 * Real.sqrt 2)
    refine hp.congr_deriv ?_
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_div ht.le]
    ring
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2)) (-1 / 2 * Real.exp (-t / 2)) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2) t := by
      simpa using ((hasDerivAt_id t).neg).div_const 2
    exact (ha.exp).congr_deriv (by ring)
  have hterm2 := hpow.mul hexp
  have hsub := (hterm1.sub hterm2).const_mul (4 / Real.sqrt Real.pi)
  refine hsub.congr_deriv ?_
  have hs : Real.sqrt (t / 2) ≠ 0 := (Real.sqrt_pos.mpr (half_pos ht)).ne'
  have hsq : Real.sqrt (t / 2) ^ 2 = t / 2 := Real.sq_sqrt (half_pos ht).le
  have hpow_eq : t ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2) = t * Real.sqrt (t / 2) / 2 := by
    rw [Real.sqrt_div ht.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  rw [hpow_eq]
  let u := Real.sqrt (t / 2)
  have hu : u ≠ 0 := hs
  have hsq2 : t = 2 * u ^ 2 := by dsimp [u]; rw [hsq]; ring
  have h1 (e : ℝ) : (t / 2 + t ^ 2 / 2) * (-e / (4 * u)) -
      (3 / 4 * u * e + t * u / 2 * (-1 / 2 * e)) = -(u * e) := by
    field_simp [hu]
    rw [hsq2]
    ring
  congr 1
  linarith [h1 (Real.exp (-t / 2))]

private lemma plateau_deriv_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ (4 / Real.sqrt Real.pi) *
        ((1 / 2 + s) * erfcPaper (Real.sqrt (s / 2)) -
          Real.sqrt (s / 2) * Real.exp (-s / 2)))
      ((4 / Real.sqrt Real.pi) *
        (erfcPaper (Real.sqrt (t / 2)) -
          3 / (8 * Real.sqrt (t / 2)) * Real.exp (-t / 2))) t := by
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s / 2))
      (1 / (4 * Real.sqrt (t / 2))) t := by
    have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have hd := (Real.hasDerivAt_sqrt (half_pos ht).ne').comp t hhalf
    refine hd.congr_deriv ?_
    ring
  have herfc : HasDerivAt (fun s : ℝ ↦ erfcPaper (Real.sqrt (s / 2)))
      (-Real.exp (-t / 2) / (4 * Real.sqrt (t / 2))) t := by
    have hd := (hasDerivAt_erfcPaper (Real.sqrt (t / 2))).comp t hsqrt
    refine hd.congr_deriv ?_
    rw [Real.sq_sqrt (half_pos ht).le, show -(t / 2) = -t / 2 by ring]
    ring
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 / 2 + s) 1 t :=
    (hasDerivAt_id t).const_add (1 / 2 : ℝ)
  have hterm1 := hlin.mul herfc
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2)) (-1 / 2 * Real.exp (-t / 2)) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2) t := by
      simpa using ((hasDerivAt_id t).neg).div_const 2
    exact (ha.exp).congr_deriv (by ring)
  have hterm2 := hsqrt.mul hexp
  have hsub := (hterm1.sub hterm2).const_mul (4 / Real.sqrt Real.pi)
  refine hsub.congr_deriv ?_
  have hs : Real.sqrt (t / 2) ≠ 0 := (Real.sqrt_pos.mpr (half_pos ht)).ne'
  have hsq : Real.sqrt (t / 2) ^ 2 = t / 2 := Real.sq_sqrt (half_pos ht).le
  let u := Real.sqrt (t / 2)
  have hu : u ≠ 0 := hs
  have hsq2 : t = 2 * u ^ 2 := by dsimp [u]; rw [hsq]; ring
  have hsimp (c e : ℝ) : 1 * c + (1 / 2 + t) * (-e / (4 * u)) -
      (1 / (4 * u) * e + u * (-1 / 2 * e)) = c - 3 / (8 * u) * e := by
    field_simp [hu]
    rw [hsq2]
    ring
  congr 1
  exact hsimp (erfcPaper u) (Real.exp (-t / 2))

/-- **Case 2 Disproof of Theorem 3.3**: the integral formula `diracWaveIntegral V₀` does not
satisfy the wave Cauchy problem `(WD)` for every `V₀ ∈ C₀^∞(ℝ)`. Specifically, for a smooth
compactly supported bump function `V₀ ≡ 1` on `[-1, 1]`, at `(t, X) = (1 / 8, 0)` we have
`∂_X V = 0` while `∂_t² V = (4 / √π) (Erfc(1/4) - (3/2) exp(-1/16)) < 0`. -/
theorem theorem_3_3_disproof :
    ¬ (∀ V₀ : ℝ → ℝ, ContDiff ℝ ∞ V₀ → HasCompactSupport V₀ →
      IsWaveDiracSol V₀ (diracWaveIntegral V₀)) := by
  intro h
  obtain ⟨V₀, hV₀_cd, hV₀_supp, hV₀_one, _⟩ := theorem_3_3_standingHypotheses_nonvacuous
  have hsol := h V₀ hV₀_cd hV₀_supp
  rw [isWaveDiracSol_iff] at hsol
  have hpde := hsol.2.1 (1 / 8) (by norm_num) 0
  have hX_const : (fun y ↦ diracWaveIntegral V₀ (1 / 8) y) =ᶠ[𝓝 0]
      fun _ ↦ diracWaveIntegral V₀ (1 / 8) 0 := by
    have hmem : Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with y hy
    have hy_abs : |y| < 1 / 2 := abs_lt.mpr hy
    have h0_abs : |(0 : ℝ)| < 1 / 2 := by norm_num
    rw [diracWaveIntegral_eq_of_eq_one_on_Icc hV₀_one (by norm_num) (by norm_num) hy_abs,
      diracWaveIntegral_eq_of_eq_one_on_Icc hV₀_one (by norm_num) (by norm_num) h0_abs]
  have hdX : diracOpReal (fun y ↦ diracWaveIntegral V₀ (1 / 8) y) 0 = 0 := by
    rw [diracOpReal_apply, hX_const.deriv_eq, deriv_const]
  rw [hdX] at hpde
  let P : ℝ → ℝ := fun s ↦ (4 / Real.sqrt Real.pi) *
    ((s / 2 + s ^ 2 / 2) * erfcPaper (Real.sqrt (s / 2)) -
      s ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2) * Real.exp (-s / 2))
  let P' : ℝ → ℝ := fun s ↦ (4 / Real.sqrt Real.pi) *
    ((1 / 2 + s) * erfcPaper (Real.sqrt (s / 2)) -
      Real.sqrt (s / 2) * Real.exp (-s / 2))
  have hd_eq : (deriv fun s ↦ diracWaveIntegral V₀ s 0) =ᶠ[𝓝 (1 / 8)] P' := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1)]
      with s hs
    have hloc : (fun r ↦ diracWaveIntegral V₀ r 0) =ᶠ[𝓝 s] P := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact diracWaveIntegral_eq_of_eq_one_on_Icc hV₀_one hr.1 hr.2 (by norm_num)
    exact ((plateau_hasDerivAt hs.1).congr_of_eventuallyEq hloc).deriv
  have hd2 := ((plateau_deriv_hasDerivAt (by norm_num : (0 : ℝ) < 1 / 8)).congr_of_eventuallyEq
    hd_eq).deriv
  rw [hpde] at hd2
  have hsqrt16 : Real.sqrt ((1 / 8 : ℝ) / 2) = 1 / 4 := by
    rw [show (1 / 8 : ℝ) / 2 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt16, show (3 : ℝ) / (8 * (1 / 4 : ℝ)) = 3 / 2 by norm_num,
    show -(1 / 8 : ℝ) / 2 = -(1 / 16 : ℝ) by norm_num] at hd2
  have herfc_ub : erfcPaper (1 / 4) < 1 := by
    have hle := erfcPaper_le_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hpi : Real.sqrt Real.pi < 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_lt_sqrt Real.pi_pos.le (by norm_num [Real.pi_lt_four])
    linarith
  have hexp_lb : 15 / 16 ≤ Real.exp (-(1 / 16 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 16 : ℝ))
    linarith
  have hpi_pos : 0 < 4 / Real.sqrt Real.pi := div_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos)
  have hneg_factor : erfcPaper (1 / 4) - (3 / 2 : ℝ) * Real.exp (-(1 / 16 : ℝ)) < 0 := by
    linarith
  have hprod_neg : 4 / Real.sqrt Real.pi *
      (erfcPaper (1 / 4) - (3 / 2 : ℝ) * Real.exp (-(1 / 16 : ℝ))) < 0 :=
    mul_neg_of_pos_of_neg hpi_pos hneg_factor
  linarith [hd2]

end Papers.arxiv_1209_5572
