module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisong Yang, Ruifeng Zhang, "Existence of
   Optical Vortices", arXiv:1209.1449 (v1), https://arxiv.org/abs/1209.1449. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import Papers.arxiv_1209_1449.VortexSpace

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Compact Embeddings, Weak Lower Semicontinuity, and Density in `VortexSpace`

Pointwise and strong weighted-$L^p$ convergence from weak convergence in `VortexSpace R`, weak
sequential lower semicontinuity of the weighted $H^1$ norms and action functional, stability
under `u ↦ |u|`, and density of $C^\infty_c(0, R)$ in `VortexSpace R`.

## Main declarations

- `evalCLM`, `weightedDerivCLM`, `weightedValCLM`: continuous linear maps on `VortexSpace R`.
- `tendsto_apply_of_tendsto_toWeakSpace`, `tendsto_beamPower_of_tendsto_toWeakSpace`,
  `tendsto_integral_mul_abs_rpow_sub_of_tendsto_toWeakSpace`,
  `tendsto_integral_mul_pot_sq_of_tendsto_toWeakSpace`,
  `tendsto_integral_mul_pow_four_of_tendsto_toWeakSpace`,
  `tendsto_integral_cubic_diff_of_tendsto_toWeakSpace`,
  `tendsto_integral_cubic_mul_of_tendsto_toWeakSpace`: weak-to-pointwise and $L^p$ convergence.
- `integral_mul_deriv_sq_le_liminf`, `integral_sq_div_le_liminf`,
  `actionFunctional_le_liminf_of_tendsto_toWeakSpace`: weak sequential lower semicontinuity.
- `VortexSpace.abs`, `VortexSpace.beamPower_abs_vortex`, `VortexSpace.norm_abs_le`,
  `VortexSpace.actionFunctional_abs_le`: pointwise absolute value in `VortexSpace R`.
- `VortexSpace.ofCompactC1`, `VortexSpace.eq_zero_of_inner_smoothCompact_eq_zero`,
  `VortexSpace.exists_seq_smoothCompact_tendsto`: embedding and density of $C^\infty_c(0, R)$.

## Source correspondence

Formalizes the radial compactness, lower semicontinuity, symmetrization (`I(|u|) ≤ I(u)`), and
density ingredients of `arXiv:1209.1449v1` (`main.tex`),
Sections 2–3 (`(2.13)`–`(2.22)`, `(3.1)`–`(3.10)`), proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Interval

namespace Papers.arxiv_1209_1449

/-! ### Continuous linear maps on `VortexSpace R` -/

/-- Pointwise evaluation functional `u ↦ u r` as a continuous linear map `VortexSpace R →L[ℝ] ℝ`
for $r \in [0, R]$ ($R > 0$). -/
def evalCLM {R : ℝ} (hR : 0 < R) (r : ℝ) (hr : r ∈ Icc 0 R) : VortexSpace R →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u r
      map_add' := fun u v ↦ u.add_apply v r
      map_smul' := fun c u ↦ by simp [u.smul_apply] }
    1 fun u ↦ by simpa [Real.norm_eq_abs, one_mul] using u.abs_apply_le_norm hR hr

/-- Pointwise action of `evalCLM`. -/
@[simp]
theorem evalCLM_apply {R : ℝ} (hR : 0 < R) (r : ℝ) (hr : r ∈ Icc 0 R) (u : VortexSpace R) :
    evalCLM hR r hr u = u r :=
  LinearMap.mkContinuous_apply _ 1 _ u

/-- Operator norm bound `‖evalCLM hR r hr‖ ≤ 1`. -/
theorem norm_evalCLM_le {R : ℝ} (hR : 0 < R) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖evalCLM hR r hr‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma lp_vortex_eq_zero_of_nonpos {R : ℝ} (hR : R ≤ 0)
    (f : Lp ℝ 2 (vortexMeasure R)) : f = 0 :=
  Lp.ext <| ae_iff.mpr <| by
    change (volume.restrict (Ioo 0 R)) _ = 0
    rw [Ioo_eq_empty (not_lt.mpr hR), Measure.restrict_empty]; rfl

private lemma norm_weightedDeriv_le (R : ℝ) (u : VortexSpace R) : ‖u.weightedDeriv‖ ≤ ‖u‖ := by
  rcases le_or_gt R 0 with hR | hR
  · simp [lp_vortex_eq_zero_of_nonpos hR u.weightedDeriv]
  · have hi2 : 0 ≤ ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r :=
      intervalIntegral.integral_nonneg hR.le fun _ hr ↦ div_nonneg (sq_nonneg _) hr.1
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [u.norm_weightedDeriv_sq hR, u.norm_sq_eq_add_integrals hR]; linarith

private lemma norm_weightedVal_le (R : ℝ) (u : VortexSpace R) : ‖u.weightedVal‖ ≤ ‖u‖ := by
  rcases le_or_gt R 0 with hR | hR
  · simp [lp_vortex_eq_zero_of_nonpos hR u.weightedVal]
  · have hi1 : 0 ≤ ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 :=
      intervalIntegral.integral_nonneg hR.le fun _ hr ↦ mul_nonneg hr.1 (sq_nonneg _)
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [u.norm_weightedVal_sq hR, u.norm_sq_eq_add_integrals hR]; linarith

/-- Weighted radial derivative projection `u ↦ u.weightedDeriv` as a continuous linear map. -/
def weightedDerivCLM (R : ℝ) : VortexSpace R →L[ℝ] Lp ℝ 2 (vortexMeasure R) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.weightedDeriv
      map_add' := fun u v ↦ u.weightedDeriv_add v
      map_smul' := fun c u ↦ by simp [u.weightedDeriv_smul] }
    1 fun u ↦ by dsimp; exact (norm_weightedDeriv_le R u).trans_eq (one_mul _).symm

/-- Pointwise action of `weightedDerivCLM`. -/
@[simp]
theorem weightedDerivCLM_apply (R : ℝ) (u : VortexSpace R) :
    weightedDerivCLM R u = u.weightedDeriv :=
  LinearMap.mkContinuous_apply _ 1 _ u

/-- Operator norm bound `‖weightedDerivCLM R‖ ≤ 1`. -/
theorem norm_weightedDerivCLM_le (R : ℝ) : ‖weightedDerivCLM R‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Weighted value projection `u ↦ u.weightedVal` as a continuous linear map. -/
def weightedValCLM (R : ℝ) : VortexSpace R →L[ℝ] Lp ℝ 2 (vortexMeasure R) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.weightedVal
      map_add' := fun u v ↦ u.weightedVal_add v
      map_smul' := fun c u ↦ by simp [u.weightedVal_smul] }
    1 fun u ↦ by dsimp; exact (norm_weightedVal_le R u).trans_eq (one_mul _).symm

/-- Pointwise action of `weightedValCLM`. -/
@[simp]
theorem weightedValCLM_apply (R : ℝ) (u : VortexSpace R) :
    weightedValCLM R u = u.weightedVal :=
  LinearMap.mkContinuous_apply _ 1 _ u

/-- Operator norm bound `‖weightedValCLM R‖ ≤ 1`. -/
theorem norm_weightedValCLM_le (R : ℝ) : ‖weightedValCLM R‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ### Weak-to-pointwise and strong weighted $L^p$ convergence -/

/-- Weak convergence in `VortexSpace R` implies pointwise convergence on `[0, R]`. -/
theorem tendsto_apply_of_tendsto_toWeakSpace {R : ℝ} (hR : 0 < R)
    {u : ℕ → VortexSpace R} {u₀ : VortexSpace R}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (VortexSpace R) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (VortexSpace R) u₀)))
    {r : ℝ} (hr : r ∈ Icc 0 R) : Tendsto (fun k ↦ u k r) atTop (𝓝 (u₀ r)) := by
  simpa only [evalCLM_apply] using
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw (evalCLM hR r hr)

private lemma exists_norm_bound_of_tendsto_toWeakSpace {R : ℝ}
    {u : ℕ → VortexSpace R} {u₀ : VortexSpace R}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (VortexSpace R) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (VortexSpace R) u₀))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖u k‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  exact ⟨max C 0, le_max_right _ _, fun k ↦ (hC _ (mem_range_self k)).trans (le_max_left _ _)⟩

private lemma tendsto_intervalIntegral_of_uniform_bound {R : ℝ} (hR : 0 < R)
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℝ}
    (hF_cont : ∀ k, ContinuousOn (F k) (Icc 0 R))
    (hF_bdd : ∀ k, ∀ r ∈ Icc 0 R, |F k r| ≤ B)
    (hF_lim : ∀ r ∈ Icc 0 R, Tendsto (fun k ↦ F k r) atTop (𝓝 (f r))) :
    Tendsto (fun k ↦ ∫ r in (0 : ℝ)..R, F k r) atTop (𝓝 (∫ r in (0 : ℝ)..R, f r)) :=
  intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ B)
    (Eventually.of_forall fun k ↦ by
      rw [uIoc_of_le hR.le]
      exact ((hF_cont k).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Eventually.of_forall fun k ↦ Eventually.of_forall fun r hr ↦ by
      rw [uIoc_of_le hR.le] at hr
      simpa only [Real.norm_eq_abs] using hF_bdd k r (Ioc_subset_Icc_self hr))
    intervalIntegrable_const
    (Eventually.of_forall fun r hr ↦ by
      rw [uIoc_of_le hR.le] at hr; exact hF_lim r (Ioc_subset_Icc_self hr))

/-- Weak convergence in `VortexSpace R` implies strong $L^p((0, R), r\,dr)$ convergence for every
$p > 0$. -/
theorem tendsto_integral_mul_abs_rpow_sub_of_tendsto_toWeakSpace {R : ℝ} (hR : 0 < R)
    {p : ℝ} (hp : 0 < p) {u : ℕ → VortexSpace R} {u₀ : VortexSpace R}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (VortexSpace R) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (VortexSpace R) u₀))) :
    Tendsto (fun k ↦ ∫ r in (0 : ℝ)..R, r * |u k r - u₀ r| ^ p) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_tendsto_toWeakSpace hw
  simpa using tendsto_intervalIntegral_of_uniform_bound hR
    (F := fun k r ↦ r * |u k r - u₀ r| ^ p) (f := fun _ ↦ 0) (B := R * (C + ‖u₀‖) ^ p)
    (fun k ↦ continuousOn_id.mul
      ((((u k).continuousOn_Icc hR).sub (u₀.continuousOn_Icc hR)).abs.rpow_const
        fun _ _ ↦ Or.inr hp.le))
    (fun k r hr ↦ by
      have hsub : |u k r - u₀ r| ≤ C + ‖u₀‖ := (abs_sub _ _).trans
        (add_le_add (((u k).abs_apply_le_norm hR hr).trans (hC k)) (u₀.abs_apply_le_norm hR hr))
      rw [abs_of_nonneg (mul_nonneg hr.1 (Real.rpow_nonneg (abs_nonneg _) p))]
      exact mul_le_mul hr.2 (Real.rpow_le_rpow (abs_nonneg _) hsub hp.le)
        (Real.rpow_nonneg (abs_nonneg _) p) hR.le)
    (fun r hr ↦ by
      have hsub : Tendsto (fun k ↦ u k r - u₀ r) atTop (𝓝 0) := by
        simpa only [sub_self] using
          (tendsto_apply_of_tendsto_toWeakSpace hR hw hr).sub_const (u₀ r)
      have hp' := ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).continuousAt.tendsto).comp
        hsub
      simpa only [Function.comp_def, abs_zero, Real.zero_rpow hp.ne', mul_zero] using
        tendsto_const_nhds.mul hp')

/-- Weak convergence in `VortexSpace R` preserves the beam power functional $P$. -/
theorem tendsto_beamPower_of_tendsto_toWeakSpace {R : ℝ} (hR : 0 < R)
    {u : ℕ → VortexSpace R} {u₀ : VortexSpace R}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (VortexSpace R) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (VortexSpace R) u₀))) :
    Tendsto (fun k ↦ beamPower R (u k)) atTop (𝓝 (beamPower R u₀)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_tendsto_toWeakSpace hw
  simpa only [beamPower_def] using tendsto_const_nhds.mul
    (tendsto_intervalIntegral_of_uniform_bound hR
      (F := fun k r ↦ r * (u k r) ^ 2) (f := fun r ↦ r * (u₀ r) ^ 2) (B := R * C ^ 2)
    (fun k ↦ continuousOn_id.mul (((u k).continuousOn_Icc hR).pow 2))
    (fun k r hr ↦ by
      have hur := ((u k).abs_apply_le_norm hR hr).trans (hC k)
      rw [abs_of_nonneg (mul_nonneg hr.1 (sq_nonneg _))]
      exact mul_le_mul hr.2 ((sq_abs (u k r)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hur 2)
        (sq_nonneg _) hR.le)
    (fun r hr ↦ tendsto_const_nhds.mul ((tendsto_apply_of_tendsto_toWeakSpace hR hw hr).pow 2)))

/-- Weak convergence in `VortexSpace R` preserves the potential quadratic integral
$\int_0^R r V(r) u(r)^2 \, dr$ for continuous $V$ on $[0, R]$. -/
theorem tendsto_integral_mul_pot_sq_of_tendsto_toWeakSpace {R : ℝ} (hR : 0 < R)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 R)) {u : ℕ → VortexSpace R} {u₀ : VortexSpace R}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (VortexSpace R) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (VortexSpace R) u₀))) :
    Tendsto (fun k ↦ ∫ r in (0 : ℝ)..R, r * V r * (u k r) ^ 2) atTop
      (𝓝 (∫ r in (0 : ℝ)..R, r * V r * (u₀ r) ^ 2)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_tendsto_toWeakSpace hw
  refine tendsto_intervalIntegral_of_uniform_bound hR
    (F := fun k r ↦ r * V r * (u k r) ^ 2) (f := fun r ↦ r * V r * (u₀ r) ^ 2)
    (B := R * potAbsMax V R * C ^ 2)
    (fun k ↦ (continuousOn_id.mul hV).mul (((u k).continuousOn_Icc hR).pow 2))
    (fun k r hr ↦ by
      have hur := ((u k).abs_apply_le_norm hR hr).trans (hC k)
      rw [abs_mul, abs_mul, abs_of_nonneg hr.1, abs_of_nonneg (sq_nonneg (u k r))]
      exact mul_le_mul (mul_le_mul hr.2 (abs_le_potAbsMax hV hr) (abs_nonneg _) hR.le)
        ((sq_abs (u k r)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hur 2)
        (sq_nonneg _) (mul_nonneg hR.le (potAbsMax_nonneg hR.le hV)))
    (fun r hr ↦ tendsto_const_nhds.mul ((tendsto_apply_of_tendsto_toWeakSpace hR hw hr).pow 2))

private lemma pow_four_abs (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]

/-- Weak convergence in `VortexSpace R` preserves $\int_0^R r u(r)^4 \, dr$. -/
theorem tendsto_integral_mul_pow_four_of_tendsto_toWeakSpace {R : ℝ} (hR : 0 < R)
    {u : ℕ → VortexSpace R} {u₀ : VortexSpace R}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (VortexSpace R) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (VortexSpace R) u₀))) :
    Tendsto (fun k ↦ ∫ r in (0 : ℝ)..R, r * (u k r) ^ 4) atTop
      (𝓝 (∫ r in (0 : ℝ)..R, r * (u₀ r) ^ 4)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_tendsto_toWeakSpace hw
  refine tendsto_intervalIntegral_of_uniform_bound hR
    (F := fun k r ↦ r * (u k r) ^ 4) (f := fun r ↦ r * (u₀ r) ^ 4) (B := R * C ^ 4)
    (fun k ↦ continuousOn_id.mul (((u k).continuousOn_Icc hR).pow 4))
    (fun k r hr ↦ by
      have hur := ((u k).abs_apply_le_norm hR hr).trans (hC k)
      rw [abs_of_nonneg (mul_nonneg hr.1 (by positivity)), ← pow_four_abs (u k r)]
      exact mul_le_mul hr.2 (pow_le_pow_left₀ (abs_nonneg _) hur 4) (by positivity) hR.le)
    (fun r hr ↦ tendsto_const_nhds.mul ((tendsto_apply_of_tendsto_toWeakSpace hR hw hr).pow 4))

/-- Strong convergence of the cubic remainder
$\int_0^R r |(u_k^3 - u_0^3)(u_k - u_0)| \, dr \to 0$ from weak convergence in `VortexSpace R`. -/
theorem tendsto_integral_cubic_diff_of_tendsto_toWeakSpace {R : ℝ} (hR : 0 < R)
    {u : ℕ → VortexSpace R} {u₀ : VortexSpace R}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (VortexSpace R) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (VortexSpace R) u₀))) :
    Tendsto (fun k ↦ ∫ r in (0 : ℝ)..R, r * |((u k r) ^ 3 - (u₀ r) ^ 3) * (u k r - u₀ r)|)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_tendsto_toWeakSpace hw
  simpa only [intervalIntegral.integral_zero] using tendsto_intervalIntegral_of_uniform_bound hR
    (F := fun k r ↦ r * |((u k r) ^ 3 - (u₀ r) ^ 3) * (u k r - u₀ r)|) (f := fun _ ↦ 0)
    (B := R * ((C ^ 3 + ‖u₀‖ ^ 3) * (C + ‖u₀‖)))
    (fun k ↦ continuousOn_id.mul
      (((((u k).continuousOn_Icc hR).pow 3).sub ((u₀.continuousOn_Icc hR).pow 3)).mul
        (((u k).continuousOn_Icc hR).sub (u₀.continuousOn_Icc hR))).abs)
    (fun k r hr ↦ by
      have huk := ((u k).abs_apply_le_norm hR hr).trans (hC k)
      have hu0 := u₀.abs_apply_le_norm hR hr
      have hcub : |(u k r) ^ 3 - (u₀ r) ^ 3| ≤ C ^ 3 + ‖u₀‖ ^ 3 := (abs_sub _ _).trans (by
        simpa [abs_pow] using add_le_add (pow_le_pow_left₀ (abs_nonneg _) huk 3)
          (pow_le_pow_left₀ (abs_nonneg _) hu0 3))
      have hprod := mul_le_mul hcub ((abs_sub _ _).trans (add_le_add huk hu0)) (abs_nonneg _)
        (by positivity)
      rw [← abs_mul] at hprod; rw [abs_of_nonneg (mul_nonneg hr.1 (abs_nonneg _))]
      exact mul_le_mul hr.2 hprod (abs_nonneg _) hR.le)
    (fun r hr ↦ by
      have ht := tendsto_apply_of_tendsto_toWeakSpace hR hw hr
      simpa using tendsto_const_nhds.mul
        (((ht.pow 3).sub_const ((u₀ r) ^ 3)).mul (ht.sub_const (u₀ r))).abs)

/-- Weak convergence in `VortexSpace R` preserves $\int_0^R r u(r)^3 v(r) \, dr$ for every
$v \in \mathrm{VortexSpace}(R)$. -/
theorem tendsto_integral_cubic_mul_of_tendsto_toWeakSpace {R : ℝ} (hR : 0 < R)
    (v : VortexSpace R) {u : ℕ → VortexSpace R} {u₀ : VortexSpace R}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (VortexSpace R) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (VortexSpace R) u₀))) :
    Tendsto (fun k ↦ ∫ r in (0 : ℝ)..R, r * (u k r) ^ 3 * v r) atTop
      (𝓝 (∫ r in (0 : ℝ)..R, r * (u₀ r) ^ 3 * v r)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_tendsto_toWeakSpace hw
  refine tendsto_intervalIntegral_of_uniform_bound hR
    (F := fun k r ↦ r * (u k r) ^ 3 * v r) (f := fun r ↦ r * (u₀ r) ^ 3 * v r)
    (B := R * C ^ 3 * ‖v‖)
    (fun k ↦ (continuousOn_id.mul (((u k).continuousOn_Icc hR).pow 3)).mul
      (v.continuousOn_Icc hR))
    (fun k r hr ↦ by
      have huk := ((u k).abs_apply_le_norm hR hr).trans (hC k)
      rw [abs_mul, abs_mul, abs_of_nonneg hr.1, abs_pow]
      exact mul_le_mul (mul_le_mul hr.2 (pow_le_pow_left₀ (abs_nonneg _) huk 3)
        (by positivity) hR.le) (v.abs_apply_le_norm hR hr) (abs_nonneg _)
        (mul_nonneg hR.le (by positivity)))
    (fun r hr ↦ (tendsto_const_nhds.mul
      ((tendsto_apply_of_tendsto_toWeakSpace hR hw hr).pow 3)).mul_const (v r))

/-! ### Weak sequential lower semicontinuity -/

private lemma tendsto_toWeakSpace_comp_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) {u : ℕ → E} {x : E}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto (fun k ↦ toWeakSpace ℝ F (T (u k))) atTop (𝓝 (toWeakSpace ℝ F (T x))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw ⊢; exact fun g ↦ hw (g.comp T)

/-- Weak sequential lower semicontinuity of $\int_0^R r (u')^2 \, dr$. -/
theorem integral_mul_deriv_sq_le_liminf {R : ℝ} (hR : 0 < R)
    {u : ℕ → VortexSpace R} {u₀ : VortexSpace R}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (VortexSpace R) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (VortexSpace R) u₀))) :
    (∫ r in (0 : ℝ)..R, r * (deriv u₀ r) ^ 2) ≤
      liminf (fun k ↦ ∫ r in (0 : ℝ)..R, r * (deriv (u k) r) ^ 2) atTop := by
  have h := TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace (p := 2) (by norm_num)
    (tendsto_toWeakSpace_comp_clm (weightedDerivCLM R) hw)
  simpa only [Real.rpow_two, weightedDerivCLM_apply, VortexSpace.norm_weightedDeriv_sq hR] using h

/-- Weak sequential lower semicontinuity of $\int_0^R \frac{u^2}{r} \, dr$. -/
theorem integral_sq_div_le_liminf {R : ℝ} (hR : 0 < R)
    {u : ℕ → VortexSpace R} {u₀ : VortexSpace R}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (VortexSpace R) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (VortexSpace R) u₀))) :
    (∫ r in (0 : ℝ)..R, (u₀ r) ^ 2 / r) ≤
      liminf (fun k ↦ ∫ r in (0 : ℝ)..R, (u k r) ^ 2 / r) atTop := by
  have h := TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace (p := 2) (by norm_num)
    (tendsto_toWeakSpace_comp_clm (weightedValCLM R) hw)
  simpa only [Real.rpow_two, weightedValCLM_apply, VortexSpace.norm_weightedVal_sq hR] using h

private lemma actionFunctional_eq_split {R : ℝ} (hR : 0 < R) (n : ℤ)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 R)) (s : ℝ) (u : VortexSpace R) :
    actionFunctional R n V s u = (1 / 2 : ℝ) *
      ((∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) +
        (n : ℝ) ^ 2 * (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) -
        (∫ r in (0 : ℝ)..R, r * V r * (u r) ^ 2) -
        s * (1 / 2 : ℝ) * (∫ r in (0 : ℝ)..R, r * (u r) ^ 4)) := by
  have h1 : IntervalIntegrable (fun r ↦ r * (deriv u r) ^ 2) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr (u.integrableOn_mul_deriv_sq hR)
  have h2 : IntervalIntegrable (fun r ↦ ((n : ℝ) ^ 2 / r) * (u r) ^ 2) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
      ((u.integrableOn_sq_div.const_mul ((n : ℝ) ^ 2)).congr (Eventually.of_forall fun _ ↦ by
        ring))
  have h3 : IntervalIntegrable (fun r ↦ r * V r * (u r) ^ 2) volume 0 R :=
    ((continuousOn_id.mul hV).mul ((u.continuousOn_Icc hR).pow 2)).intervalIntegrable_of_Icc hR.le
  have h4 : IntervalIntegrable (fun r ↦ s * (r / 2) * (u r) ^ 4) volume 0 R :=
    ((continuousOn_const.mul (continuousOn_id.div_const 2)).mul
      ((u.continuousOn_Icc hR).pow 4)).intervalIntegrable_of_Icc hR.le
  rw [actionFunctional_def]; congr 1
  rw [intervalIntegral.integral_sub ((h1.add h2).sub h3) h4,
    intervalIntegral.integral_sub (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    ← intervalIntegral.integral_const_mul ((n : ℝ) ^ 2),
    ← intervalIntegral.integral_const_mul (s * (1 / 2 : ℝ))]
  congr 1
  · congr 2; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  · exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Weak sequential lower semicontinuity of the constrained action functional $I$. -/
theorem actionFunctional_le_liminf_of_tendsto_toWeakSpace {R : ℝ} (hR : 0 < R) (n : ℤ)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 R)) (s : ℝ)
    {u : ℕ → VortexSpace R} {u₀ : VortexSpace R}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (VortexSpace R) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (VortexSpace R) u₀))) :
    actionFunctional R n V s u₀ ≤
      liminf (fun k ↦ actionFunctional R n V s (u k)) atTop := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_tendsto_toWeakSpace hw
  let a : ℕ → ℝ := fun k ↦ ∫ r in (0 : ℝ)..R, r * (deriv (u k) r) ^ 2
  let b : ℕ → ℝ := fun k ↦ ∫ r in (0 : ℝ)..R, (u k r) ^ 2 / r
  have ha_nn k : 0 ≤ a k :=
    intervalIntegral.integral_nonneg hR.le fun _ hr ↦ mul_nonneg hr.1 (sq_nonneg _)
  have hb_nn k : 0 ≤ b k :=
    intervalIntegral.integral_nonneg hR.le fun _ hr ↦ div_nonneg (sq_nonneg _) hr.1
  have hab_le k : a k ≤ C ^ 2 ∧ b k ≤ C ^ 2 := by
    have := (u k).norm_sq_eq_add_integrals hR
    have := pow_le_pow_left₀ (norm_nonneg _) (hC k) 2
    exact ⟨by linarith [hb_nn k], by linarith [ha_nn k]⟩
  have hc_lim := tendsto_integral_mul_pot_sq_of_tendsto_toWeakSpace hR hV hw
  have hd_lim := (tendsto_integral_mul_pow_four_of_tendsto_toWeakSpace hR hw).const_mul
    (s * (1 / 2 : ℝ))
  obtain ⟨Mc, hMc⟩ := hc_lim.isBoundedUnder_ge
  obtain ⟨Md, hMd⟩ := hd_lim.isBoundedUnder_ge
  have hf_cob : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ actionFunctional R n V s (u k)) := by
    refine IsBoundedUnder.isCoboundedUnder_ge
      ⟨(1 / 2 : ℝ) * (C ^ 2 + (n : ℝ) ^ 2 * C ^ 2 - Mc - Md), eventually_map.mpr ?_⟩
    filter_upwards [eventually_map.mp hMc, eventually_map.mp hMd] with k hck hdk
    rw [actionFunctional_eq_split hR n hV s (u k)]
    have hmul : (n : ℝ) ^ 2 * b k ≤ (n : ℝ) ^ 2 * C ^ 2 :=
      mul_le_mul_of_nonneg_left (hab_le k).2 (sq_nonneg _)
    dsimp only [a, b] at hmul hck hdk hab_le ⊢; linarith [(hab_le k).1]
  refine le_of_forall_pos_le_add fun ε hε ↦ sub_le_iff_le_add.mp (le_liminf_of_le hf_cob ?_)
  let η : ℝ := 2 * ε / ((n : ℝ) ^ 2 + 3)
  have hη : 0 < η := by positivity
  have hden : (n : ℝ) ^ 2 + 3 ≠ 0 := by positivity
  have hε_eq : (1 / 2 : ℝ) * (η + (n : ℝ) ^ 2 * η + η + η) = ε := by
    dsimp only [η]; field_simp [hden]; ring
  have ha_ev := eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (sub_lt_self _ hη) (integral_mul_deriv_sq_le_liminf hR hw))
    ⟨0, eventually_map.mpr (Eventually.of_forall ha_nn)⟩
  have hb_ev := eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (sub_lt_self _ hη) (integral_sq_div_le_liminf hR hw))
    ⟨0, eventually_map.mpr (Eventually.of_forall hb_nn)⟩
  filter_upwards [ha_ev, hb_ev, hc_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη)),
    hd_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))] with k hak hbk hck hdk
  rw [actionFunctional_eq_split hR n hV s u₀, actionFunctional_eq_split hR n hV s (u k)]
  have hmul : (n : ℝ) ^ 2 * ((∫ r in (0 : ℝ)..R, (u₀ r) ^ 2 / r) - η) ≤ (n : ℝ) ^ 2 * b k :=
    mul_le_mul_of_nonneg_left hbk.le (sq_nonneg _)
  dsimp only [a, b] at hak hbk hck hdk hmul ⊢; linarith [hε_eq, hmul]

/-! ### Absolute value in `VortexSpace R` -/

namespace VortexSpace

private lemma deriv_abs_sq_le {R r : ℝ} (hR : 0 < R) (u : VortexSpace R) (hr : r ∈ Ioo 0 R) :
    (deriv (fun x ↦ |u x|) r) ^ 2 ≤ (deriv u r) ^ 2 := by
  have hcont := (u.continuousOn_Icc hR).continuousAt (Icc_mem_nhds hr.1 hr.2)
  have habs : |deriv (fun x ↦ |u x|) r| ≤ |deriv u r| := by
    rcases lt_trichotomy (u r) 0 with hneg | hzero | hpos
    · have hev : (fun x ↦ |u x|) =ᶠ[𝓝 r] -(u : ℝ → ℝ) :=
        (hcont.eventually (Iio_mem_nhds hneg)).mono fun x hx ↦ abs_of_neg hx
      rw [hev.deriv_eq, deriv.neg, abs_neg]
    · have hmin : IsLocalMin (fun x ↦ |u x|) r := Eventually.of_forall fun x ↦ by
        dsimp only; rw [hzero, abs_zero]; exact _root_.abs_nonneg _
      rw [hmin.deriv_eq_zero, abs_zero]; exact _root_.abs_nonneg _
    · have hev : (fun x ↦ |u x|) =ᶠ[𝓝 r] u :=
        (hcont.eventually (Ioi_mem_nhds hpos)).mono fun x hx ↦ abs_of_pos hx
      rw [hev.deriv_eq]
  have hle := abs_le.mp habs
  simpa only [sq_abs] using sq_le_sq' hle.1 hle.2

/-- Pointwise absolute value `r ↦ |u r|` as an element of `VortexSpace R`. -/
def abs {R : ℝ} (hR : 0 < R) (u : VortexSpace R) : VortexSpace R :=
  ofLocalAC (fun r ↦ |u r|) (by rw [u.apply_R, abs_zero])
    (fun a ha ↦ (lipschitzWith_one_norm (E := ℝ)).comp_absolutelyContinuousOnInterval
      (u.absolutelyContinuousOnInterval_of_pos ha.1 ha.2.le le_rfl))
    (by
      have hm : volume.restrict (Ioc 0 R) = vortexMeasure R :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      have hint : Integrable (fun r ↦ r * (deriv u r) ^ 2) (vortexMeasure R) := by
        rw [← hm]; exact u.integrableOn_mul_deriv_sq hR
      rw [IntegrableOn, hm]
      refine hint.mono' (continuous_id.aestronglyMeasurable.mul
        ((aestronglyMeasurable_deriv (fun x ↦ |u x|) (vortexMeasure R)).pow 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.1.le (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (deriv_abs_sq_le hR u hr) hr.1.le)
    (by simpa only [sq_abs] using u.integrableOn_sq_div)

/-- Pointwise evaluation of `VortexSpace.abs`. -/
@[simp]
theorem abs_apply {R : ℝ} (hR : 0 < R) (u : VortexSpace R) (r : ℝ) : u.abs hR r = |u r| := by
  by_cases hr : r ∈ Ioc 0 R
  · exact ofLocalAC_apply _ _ _ _ _ hr
  · rw [apply_of_notMem _ hr, apply_of_notMem _ hr, abs_zero]

/-- Nonnegativity of `VortexSpace.abs`. -/
theorem abs_nonneg {R : ℝ} (hR : 0 < R) (u : VortexSpace R) (r : ℝ) : 0 ≤ u.abs hR r := by
  rw [abs_apply]; exact _root_.abs_nonneg (u r)

/-- Taking the absolute value in `VortexSpace R` preserves `beamPower`. -/
theorem beamPower_abs_vortex {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    beamPower R (u.abs hR) = beamPower R u := by
  simp only [beamPower_def]; congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦ by simp [abs_apply]

/-- Taking the absolute value does not increase the Hilbert norm: `‖u.abs hR‖ ≤ ‖u‖`. -/
theorem norm_abs_le {R : ℝ} (hR : 0 < R) (u : VortexSpace R) : ‖u.abs hR‖ ≤ ‖u‖ := by
  have h1 : ∫ r in (0 : ℝ)..R, r * (deriv (u.abs hR) r) ^ 2 ≤
      ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 := by
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hm : volume.restrict (Ioo 0 R) = volume.restrict (Ioc 0 R) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    refine integral_mono_ae (by rw [hm]; exact (u.abs hR).integrableOn_mul_deriv_sq hR)
      (by rw [hm]; exact u.integrableOn_mul_deriv_sq hR) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Filter.EventuallyEq.deriv_eq (Eventually.of_forall (u.abs_apply hR))]
    exact mul_le_mul_of_nonneg_left (deriv_abs_sq_le hR u hr) hr.1.le
  have h2 : ∫ r in (0 : ℝ)..R, (u.abs hR r) ^ 2 / r = ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp [abs_apply]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [(u.abs hR).norm_sq_eq_add_integrals hR, u.norm_sq_eq_add_integrals hR, h2]; linarith

/-- Taking the absolute value does not increase the action functional:
`actionFunctional R n V s (u.abs hR) ≤ actionFunctional R n V s u`. -/
theorem actionFunctional_abs_le {R : ℝ} (hR : 0 < R) (n : ℤ) (V : ℝ → ℝ) (s : ℝ)
    (u : VortexSpace R) :
    actionFunctional R n V s (u.abs hR) ≤ actionFunctional R n V s u := by
  let f₁ : ℝ → ℝ := fun r ↦ r * (deriv (u.abs hR) r) ^ 2
  let f₂ : ℝ → ℝ := fun r ↦ r * (deriv u r) ^ 2
  let g : ℝ → ℝ := fun r ↦
    ((n : ℝ) ^ 2 / r) * (u r) ^ 2 - r * V r * (u r) ^ 2 - s * (r / 2) * (u r) ^ 4
  have hf₁ : IntervalIntegrable f₁ volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
      ((u.abs hR).integrableOn_mul_deriv_sq hR)
  have hf₂ : IntervalIntegrable f₂ volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr (u.integrableOn_mul_deriv_sq hR)
  rw [actionFunctional_def, actionFunctional_def,
    show (fun r ↦ r * (deriv (u.abs hR) r) ^ 2 + ((n : ℝ) ^ 2 / r) * (u.abs hR r) ^ 2 -
        r * V r * (u.abs hR r) ^ 2 - s * (r / 2) * (u.abs hR r) ^ 4) = fun r ↦ f₁ r + g r from
      funext fun r ↦ by simp only [f₁, g, abs_apply, sq_abs, pow_four_abs]; ring,
    show (fun r ↦ r * (deriv u r) ^ 2 + ((n : ℝ) ^ 2 / r) * (u r) ^ 2 - r * V r * (u r) ^ 2 -
        s * (r / 2) * (u r) ^ 4) = fun r ↦ f₂ r + g r from
      funext fun r ↦ by simp only [f₂, g]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hg : IntervalIntegrable g volume 0 R
  · refine intervalIntegral.integral_mono_ae_restrict hR.le (hf₁.add hg) (hf₂.add hg) ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    refine add_le_add ?_ le_rfl
    dsimp only [f₁, f₂]
    rw [Filter.EventuallyEq.deriv_eq (Eventually.of_forall (u.abs_apply hR))]
    exact mul_le_mul_of_nonneg_left (deriv_abs_sq_le hR u hr) hr.1.le
  · rw [intervalIntegral.integral_undef fun hsum ↦ hg (by simpa using hsum.sub hf₁),
      intervalIntegral.integral_undef fun hsum ↦ hg (by simpa using hsum.sub hf₂)]

/-! ### Compactly supported $C^1$ / $C^\infty$ functions and density -/

private lemma continuous_sq_div_of_tsupport_subset {R : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ Ioo 0 R) :
    Continuous (fun r ↦ (φ r) ^ 2 / r) := continuous_iff_continuousAt.mpr fun r ↦ by
  rcases eq_or_ne r 0 with rfl | hr0
  · have h0 : (0 : ℝ) ∉ tsupport φ := fun h ↦ (hsupp h).1.ne rfl
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 0] fun x ↦ (φ x) ^ 2 / x :=
      (notMem_tsupport_iff_eventuallyEq.mp h0).mono fun x hx ↦ by simp [hx]
    exact continuousAt_const.congr hev
  · exact (hφ.continuous.continuousAt.pow 2).div continuousAt_id hr0

/-- Embed a $C^1$ function $\varphi$ with `tsupport φ ⊆ Ioo 0 R` into `VortexSpace R`. -/
def ofCompactC1 {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ Ioo 0 R) : VortexSpace R :=
  ofLocalAC φ (image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp h).2.ne rfl)
    (fun _ _ ↦ hφ.contDiffOn.absolutelyContinuousOnInterval)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      ((continuous_id.mul ((hφ.continuous_deriv (by simp)).pow 2)).intervalIntegrable 0 R))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      ((continuous_sq_div_of_tsupport_subset hφ hsupp).intervalIntegrable 0 R))

/-- Pointwise agreement of `ofCompactC1` with `φ` everywhere on `ℝ`. -/
@[simp]
theorem ofCompactC1_apply {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ Ioo 0 R) (r : ℝ) : ofCompactC1 hR hφ hsupp r = φ r := by
  by_cases hr : r ∈ Icc 0 R
  · exact ofLocalAC_apply_Icc _
      (image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp h).1.ne rfl) _ _ _ _ hr
  · rw [apply_of_notMem _ (fun h ↦ hr (Ioc_subset_Icc_self h)),
      image_eq_zero_of_notMem_tsupport fun h ↦ hr (Ioo_subset_Icc_self (hsupp h))]

/-- Pointwise derivative agreement of `ofCompactC1` with `deriv φ` everywhere on `ℝ`. -/
@[simp]
theorem deriv_ofCompactC1 {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ Ioo 0 R) (r : ℝ) : deriv (ofCompactC1 hR hφ hsupp) r = deriv φ r := by
  rw [show (ofCompactC1 hR hφ hsupp : ℝ → ℝ) = φ from funext (ofCompactC1_apply hR hφ hsupp)]

private lemma integrableOn_mul_deriv_Ioo {R : ℝ} (hR : 0 < R) (v : VortexSpace R) :
    IntegrableOn (fun r ↦ r * deriv v r) (Ioo 0 R) := by
  have : IsFiniteMeasure (vortexMeasure R) := ⟨by
    change (volume.restrict (Ioo 0 R)) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hsqrt : MemLp (fun r : ℝ ↦ Real.sqrt r) 2 (vortexMeasure R) := by
    refine MemLp.of_bound Real.continuous_sqrt.aestronglyMeasurable (Real.sqrt R) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r)]; exact Real.sqrt_le_sqrt hr.2.le
  refine (hsqrt.integrable_mul (Lp.memLp v.weightedDeriv)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, v.ae_deriv_eq_weightedDeriv_div_sqrt hR] with
    r hr hdv
  simp only [Pi.mul_apply, hdv]; field_simp [(Real.sqrt_pos.mpr hr.1).ne']
  rw [Real.sq_sqrt hr.1.le, mul_comm]

private lemma exists_subinterval_tsupport_subset {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    (hsupp : tsupport φ ⊆ Ioo 0 R) :
    ∃ a b : ℝ, 0 < a ∧ a < R / 2 ∧ R / 2 < b ∧ b < R ∧ tsupport φ ⊆ Ioo a b := by
  obtain ⟨ε₀, hε₀, hball0⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun h ↦ (hsupp h).1.ne rfl)
  obtain ⟨ε₁, hε₁, hballR⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun h ↦ (hsupp h).2.ne rfl)
  refine ⟨min (ε₀ / 2) (R / 4), max (R - ε₁ / 2) (3 * R / 4),
    lt_min (half_pos hε₀) (by linarith), (min_le_right _ _).trans_lt (by linarith),
    (by linarith : R / 2 < 3 * R / 4).trans_le (le_max_right _ _),
    max_lt (by linarith) (by linarith), fun x hx ↦ ?_⟩
  have hx0 := hsupp hx
  have hx_ge : ε₀ ≤ x := by_contra fun _ ↦ hball0 (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0.1]; linarith) hx
  have hx_le : x ≤ R - ε₁ := by_contra fun _ ↦ hballR (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hx0.2]) hx
  exact ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith),
    lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩

/-- If $v \in \mathrm{VortexSpace}(R)$ is orthogonal to every $C^\infty_c(0, R)$ test function,
then $v = 0$. -/
theorem eq_zero_of_inner_smoothCompact_eq_zero {R : ℝ} (hR : 0 < R) {v : VortexSpace R}
    (hv : ∀ (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo 0 R),
      ⟪v, ofCompactC1 hR (hφ.of_le (by simp)) hsupp⟫_ℝ = 0) :
    v = 0 := by
  let a₀ : ℝ := R / 2
  have ha₀ : a₀ ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  let Ψ : ℝ → ℝ := fun r ↦ ∫ s in a₀..r, v s / s
  have hv_div_cont : ContinuousOn (fun s ↦ v s / s) (Ioo 0 R) :=
    ((v.continuousOn_Icc hR).mono Ioo_subset_Icc_self).div continuousOn_id fun s hs ↦ hs.1.ne'
  have hv_div_int x (hx : x ∈ Ioo 0 R) y (hy : y ∈ Ioo 0 R) :
      IntervalIntegrable (fun s ↦ v s / s) volume x y :=
    (hv_div_cont.mono (ordConnected_Ioo.uIcc_subset hx hy)).intervalIntegrable
  have hΨ_deriv r (hr : r ∈ Ioo 0 R) : HasDerivAt Ψ (v r / r) r :=
    intervalIntegral.integral_hasDerivAt_right (hv_div_int a₀ ha₀ r hr)
      (hv_div_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hv_div_cont.continuousAt (isOpen_Ioo.mem_nhds hr))
  have hΨ_cont : ContinuousOn Ψ (Ioo 0 R) := fun r hr ↦
    (hΨ_deriv r hr).continuousAt.continuousWithinAt
  have hdb : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo 0 R →
      ∫ r, deriv φ r • (r * deriv v r - Ψ r) = 0 := by
    intro φ hφ hsupp
    obtain ⟨a, b, ha0, ha_mid, hb_mid, hbR, hab_supp⟩ :=
      exists_subinterval_tsupport_subset hR hsupp
    have hab : a ≤ b := (ha_mid.trans hb_mid).le
    have haI : a ∈ Ioo 0 R := ⟨ha0, ha_mid.trans (hb_mid.trans hbR)⟩
    have hbI : b ∈ Ioo 0 R := ⟨(ha0.trans ha_mid).trans hb_mid, hbR⟩
    have hφ0 r (hr : r ∉ Ioo a b) : φ r = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hr (hab_supp h)
    have hdφ0 r (hr : r ∉ Ioo a b) : deriv φ r = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hr (hab_supp (tsupport_deriv_subset h))
    have hinner := (v.inner_eq_integral hR _).symm.trans (hv φ hφ hsupp)
    have hinner_ab : ∫ r in a..b, (r * deriv v r * deriv φ r + (v r / r) * φ r) = 0 := by
      rw [← hinner, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hR.le,
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) (fun r hr ↦ by
          simp [hφ0 r fun h ↦ hr ⟨h.1, h.2.le⟩, hdφ0 r fun h ↦ hr ⟨h.1, h.2.le⟩]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 R) (fun r hr ↦ by
          have hn : r ∉ Ioo a b := fun h ↦ hr ⟨ha0.trans h.1, (h.2.trans hbR).le⟩
          simp [hφ0 r hn, hdφ0 r hn])]
      congr 1; ext r; simp only [ofCompactC1_apply, deriv_ofCompactC1]; ring
    have hΨ_ac : AbsolutelyContinuousOnInterval Ψ a b := by
      refine ((contDiffOn_const (c := Ψ a)).absolutelyContinuousOnInterval.add
        ((hv_div_int a haI b hbI).absolutelyContinuousOnInterval_intervalIntegral
          left_mem_uIcc)).congr fun r hr ↦ ?_
      rw [uIcc_of_le hab] at hr
      exact intervalIntegral.integral_add_adjacent_intervals
        (hv_div_int a₀ ha₀ a haI) (hv_div_int a haI r ⟨ha0.trans_le hr.1, hr.2.trans_lt hbR⟩)
    have hibp := hΨ_ac.integral_mul_deriv_eq_deriv_mul
      ((hφ.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval)
    have hdΨ : ∫ r in a..b, deriv Ψ r * φ r = ∫ r in a..b, (v r / r) * φ r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hab] at hr; rw [(hΨ_deriv r ⟨ha0.trans_le hr.1, hr.2.trans_lt hbR⟩).deriv]
    rw [hφ0 a fun h ↦ h.1.ne rfl, hφ0 b fun h ↦ h.2.ne rfl,
      mul_zero, mul_zero, sub_self, zero_sub, hdΨ] at hibp
    have hdφ_cont : ContinuousOn (deriv φ) (Icc a b) :=
      (hφ.continuous_deriv (by simp)).continuousOn
    have h1 : IntervalIntegrable (fun r ↦ r * deriv v r * deriv φ r) volume a b :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (by
        rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact (integrableOn_mul_deriv_Ioo hR v).mono_set fun x hx ↦
          ⟨ha0.trans hx.1, hx.2.trans hbR⟩)).mul_continuousOn ((uIcc_of_le hab).symm ▸ hdφ_cont)
    have h2 : IntervalIntegrable (fun r ↦ (v r / r) * φ r) volume a b :=
      ((hv_div_cont.mono (ordConnected_Ioo.uIcc_subset haI hbI)).mul
        hφ.continuous.continuousOn).intervalIntegrable
    have h3 : IntervalIntegrable (fun r ↦ Ψ r * deriv φ r) volume a b :=
      ((hΨ_cont.mono (ordConnected_Ioo.uIcc_subset haI hbI)).mul
        ((uIcc_of_le hab).symm ▸ hdφ_cont)).intervalIntegrable
    rw [intervalIntegral.integral_add h1 h2, (show ∫ r in a..b, (v r / r) * φ r =
      -∫ r in a..b, Ψ r * deriv φ r from by linarith [hibp])] at hinner_ab
    simp_rw [smul_eq_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) (fun r hr ↦ by
        simp [hdφ0 r fun h ↦ hr ⟨h.1, h.2.le⟩]),
      ← intervalIntegral.integral_of_le hab,
      show (fun r ↦ deriv φ r * (r * deriv v r - Ψ r)) =
        fun r ↦ r * deriv v r * deriv φ r - Ψ r * deriv φ r from funext fun _ ↦ by ring,
      intervalIntegral.integral_sub h1 h3]
    linarith
  have hf_loc : LocallyIntegrableOn (fun r ↦ r * deriv v r - Ψ r) (Ioo 0 R) :=
    (integrableOn_mul_deriv_Ioo hR v).locallyIntegrableOn.sub
      (hΨ_cont.locallyIntegrableOn measurableSet_Ioo)
  obtain ⟨c, hc_ae⟩ := hf_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hdb
  have hdv_ae : (fun r ↦ deriv v r) =ᵐ[vortexMeasure R] fun r ↦ (Ψ r + c) / r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hc_ae] with r hr hcr
    change r * deriv v r - Ψ r = c at hcr; field_simp [hr.1.ne']; linarith
  have hv_int_eq r (hr : r ∈ Ioo 0 R) : v r = v a₀ + ∫ t in a₀..r, (Ψ t + c) / t := by
    have hac : AbsolutelyContinuousOnInterval v a₀ r := (le_total a₀ r).elim
      (fun har ↦ v.absolutelyContinuousOnInterval_of_pos ha₀.1 har hr.2.le)
      fun hra ↦ (v.absolutelyContinuousOnInterval_of_pos hr.1 hra ha₀.2.le).symm
    have hint2 : ∫ t in a₀..r, deriv v t = ∫ t in a₀..r, (Ψ t + c) / t :=
      intervalIntegral.integral_congr_ae (by
        rw [← ae_restrict_iff' measurableSet_uIoc]
        exact ae_restrict_of_ae_restrict_of_subset
          (uIoc_subset_uIcc.trans (ordConnected_Ioo.uIcc_subset ha₀ hr)) hdv_ae)
    linarith [hac.integral_deriv_eq_sub]
  have hrhs_cont : ContinuousOn (fun t ↦ (Ψ t + c) / t) (Ioo 0 R) :=
    (hΨ_cont.add continuousOn_const).div continuousOn_id fun t ht ↦ ht.1.ne'
  have hv_deriv r (hr : r ∈ Ioo 0 R) : HasDerivAt v ((Ψ r + c) / r) r := by
    have hnhds : Ioo 0 R ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    exact ((intervalIntegral.integral_hasDerivAt_right
      ((hrhs_cont.mono (ordConnected_Ioo.uIcc_subset ha₀ hr)).intervalIntegrable)
      (hrhs_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hrhs_cont.continuousAt hnhds)).const_add (v a₀)).congr_of_eventuallyEq
      (Eventually.mono hnhds hv_int_eq)
  let Q : ℝ → ℝ := fun r ↦ r * (Ψ r + c) - r * v r
  have hQ_deriv r (hr : r ∈ Ioo 0 R) : HasDerivAt Q 0 r := by
    refine (((hasDerivAt_id r).mul ((hΨ_deriv r hr).add_const c)).sub
      ((hasDerivAt_id r).mul (hv_deriv r hr))).congr_deriv ?_
    dsimp only [id_eq]; field_simp [hr.1.ne']; ring
  obtain ⟨C₁, hC₁⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr ↦ (hQ_deriv r hr).differentiableAt.differentiableWithinAt)
    fun r hr ↦ (hQ_deriv r hr).deriv
  let W : ℝ → ℝ := fun r ↦ v r / r + (C₁ / 2) / r ^ 2
  have hW_deriv r (hr : r ∈ Ioo 0 R) : HasDerivAt W 0 r := by
    have hr0 := hr.1.ne'; have hQr := hC₁ r hr
    refine (((hv_deriv r hr).div (hasDerivAt_id r) hr0).add
      ((hasDerivAt_const r (C₁ / 2)).div ((hasDerivAt_id r).pow 2)
        (pow_ne_zero 2 hr0))).congr_deriv ?_
    dsimp only [Pi.pow_apply, id_eq]; norm_num; field_simp [hr0]; linarith [hQr]
  obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr ↦ (hW_deriv r hr).differentiableAt.differentiableWithinAt)
    fun r hr ↦ (hW_deriv r hr).deriv
  set B : ℝ := -(C₁ / 2)
  have hv_form r (hr : r ∈ Ioo 0 R) : r * v r = A * r ^ 2 + B := by
    have hWr : v r / r + (C₁ / 2) / r ^ 2 = A := hA r hr
    field_simp [hr.1.ne'] at hWr; dsimp only [B]; linarith [congrArg (· / 2) hWr]
  have hB0 : B = 0 := by
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 R] 0 := nhdsWithin_le_iff.mpr
      (mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, hR, fun _ hx ↦ ⟨hx.2.le, hx.1.le⟩⟩)
    have ht_lhs : Tendsto (fun r ↦ r * v r) (𝓝[>] 0) (𝓝 0) := by
      simpa [v.apply_zero] using (((continuous_id : Continuous fun r : ℝ ↦ r).tendsto 0).mono_left
        nhdsWithin_le_nhds).mul
        ((v.continuousOn_Icc hR 0 (left_mem_Icc.mpr hR.le)).mono_left hsub)
    have ht_rhs : Tendsto (fun r ↦ A * r ^ 2 + B) (𝓝[>] 0) (𝓝 B) := by
      simpa using ((by fun_prop : Continuous fun r : ℝ ↦ A * r ^ 2 + B).tendsto 0).mono_left
        nhdsWithin_le_nhds
    exact (tendsto_nhds_unique (ht_lhs.congr' (Eventually.mono (Ioo_mem_nhdsGT hR) hv_form))
      ht_rhs).symm
  have hv_lin r (hr : r ∈ Ioo 0 R) : v r = A * r := by
    have h := hv_form r hr; rw [hB0, add_zero] at h; exact mul_left_cancel₀ hr.1.ne' (by linarith)
  have hA0 : A = 0 := by
    have hsub : 𝓝[<] R ≤ 𝓝[Icc 0 R] R := nhdsWithin_le_iff.mpr
      (mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hR, fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩⟩)
    have ht_lhs : Tendsto v (𝓝[<] R) (𝓝 0) := by
      simpa [v.apply_R] using (v.continuousOn_Icc hR R (right_mem_Icc.mpr hR.le)).mono_left hsub
    have ht_rhs : Tendsto (fun r ↦ A * r) (𝓝[<] R) (𝓝 (A * R)) :=
      ((by fun_prop : Continuous fun r : ℝ ↦ A * r).tendsto R).mono_left nhdsWithin_le_nhds
    exact (mul_eq_zero.mp (tendsto_nhds_unique ht_rhs
      (ht_lhs.congr' (Eventually.mono (Ioo_mem_nhdsLT hR) hv_lin)))).resolve_right hR.ne'
  exact v.ext_fun hR fun r hr ↦ by rw [hv_lin r hr, hA0, zero_mul, zero_apply]

private def smoothCompactSubmodule {R : ℝ} (hR : 0 < R) : Submodule ℝ (VortexSpace R) where
  carrier := { v | ∃ (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo 0 R),
    v = ofCompactC1 hR (hφ.of_le (by simp)) hsupp }
  zero_mem' := ⟨0, contDiff_const, by simp, ext_fun hR fun _ _ ↦ by simp⟩
  add_mem' {u₁ u₂} := fun ⟨φ₁, hφ₁, hs₁, h1⟩ ⟨φ₂, hφ₂, hs₂, h2⟩ ↦
    ⟨φ₁ + φ₂, hφ₁.add hφ₂, (tsupport_add _ _).trans (union_subset hs₁ hs₂),
      ext_fun hR fun _ _ ↦ by simp [h1, h2, add_apply]⟩
  smul_mem' c {u} := fun ⟨φ, hφ, hs, hu⟩ ↦
    ⟨fun r ↦ c * φ r, contDiff_const.mul hφ, tsupport_mul_subset_right.trans hs,
      ext_fun hR fun _ _ ↦ by simp [hu, smul_apply]⟩

/-- Every element of `VortexSpace R` is the norm limit of a sequence in $C^\infty_c(0, R)$. -/
theorem exists_seq_smoothCompact_tendsto {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ∃ (φ : ℕ → ℝ → ℝ) (hφ : ∀ m, ContDiff ℝ ∞ (φ m) ∧ tsupport (φ m) ⊆ Ioo 0 R),
      Tendsto (fun m ↦ ofCompactC1 hR ((hφ m).1.of_le (by simp)) (hφ m).2) atTop (𝓝 u) := by
  let K := smoothCompactSubmodule hR
  have hK_orth : Kᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv ↦
    eq_zero_of_inner_smoothCompact_eq_zero hR fun φ hφ hsupp ↦
      (K.mem_orthogonal' v).mp hv _ ⟨φ, hφ, hsupp, rfl⟩
  have hu_mem : u ∈ closure (K : Set (VortexSpace R)) := by
    change u ∈ (K.topologicalClosure : Set (VortexSpace R))
    rw [Submodule.topologicalClosure_eq_top_iff.mpr hK_orth]; trivial
  obtain ⟨x, hxK, hx_lim⟩ := mem_closure_iff_seq_limit.mp hu_mem
  choose φ hφ hx_eq using fun m ↦ show ∃ φ : ℝ → ℝ, ∃ h : ContDiff ℝ ∞ φ ∧
      tsupport φ ⊆ Ioo 0 R, x m = ofCompactC1 hR (h.1.of_le (by simp)) h.2 from
    let ⟨φ, hφ, hs, h⟩ := hxK m; ⟨φ, ⟨hφ, hs⟩, h⟩
  exact ⟨φ, hφ, by simpa only [← hx_eq] using hx_lim⟩

end VortexSpace

end Papers.arxiv_1209_1449

end
