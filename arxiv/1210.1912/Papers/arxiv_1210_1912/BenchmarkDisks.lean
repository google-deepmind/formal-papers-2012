module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. C. Yen, R. E. Taam, Ken H. C. Yeh, K. C.
   Chang (compiled TeX: K. C. Jea), "Self-gravitational force calculation of infinitesimally thin
   gaseous disks", arXiv:1210.1912 (v1), https://arxiv.org/abs/1210.1912, DOI:
   https://doi.org/10.1016/j.jcp.2012.08.003. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1210_1912.Defs

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Benchmark Disks, Error Norms, and Dyadic Convergence Orders

Formalization of the $L^1$, $L^2$, and $L^\infty$ domain error norms, experimental dyadic
convergence order, and planar benchmark disk families (Schulz $D_2$, superposed $D_{2,2}$, and
logarithmic spiral $\Sigma_{LS}$) from C. C. Yen, R. E. Taam, K. H. C. Yeh, and K. C. Jea,
"Self-gravitational force calculation of infinitesimally thin gaseous disks" (`arXiv:1210.1912v1`),
under standard Lean axioms.

## Source correspondence

* **Section 5.1 (lines 732–744, 803–805)**: `eLpNorm_sub_one_restrict`,
  `toReal_eLpNorm_sub_one_restrict`, `eLpNorm_sub_two_restrict`, `toReal_eLpNorm_sub_two_restrict`,
  `eLpNorm_sub_top_restrict`, `dyadicOrder`, `dyadicOrder_const_mul_rpow`,
  `logb_div_example1_dx_rpow`, `tendsto_dyadicOrder_of_tendsto_ratio`.
* **Section 5.1, Example 1 (lines 751–810, 878–879) & `\label{DPGBC}`**: `d2SurfaceDensity`,
  `d2Potential`, `d2RadialForce`, `d2SurfaceDensity_of_le`, `d2SurfaceDensity_nonneg`,
  `d2SurfaceDensity_zero`, `integral_mul_d2SurfaceDensity`, `continuous_d2SurfaceDensity`,
  `continuousOn_d2SurfaceDensity`, `contDiffAt_d2SurfaceDensity_cartesian`,
  `contDiffAt_d2SurfaceDensity_origin`, `hasDerivAt_d2SurfaceDensity_of_mem_Ioo`,
  `deriv_d2SurfaceDensity_of_mem_Ioo`, `hasDerivAt_d2SurfaceDensity_edge`,
  `deriv_deriv_d2SurfaceDensity_of_mem_Ioo`, `tendsto_deriv_deriv_d2SurfaceDensity_edge`,
  `tendsto_abs_deriv_deriv_d2SurfaceDensity_edge`, `continuous_d2Potential`,
  `continuous_d2RadialForce`, `hasDerivAt_d2Potential`, `hasDerivWithinAt_d2Potential_Ici`,
  `tendsto_mul_d2Potential_atTop`, `tendsto_d2Potential_atTop`, `d2SurfaceDensityPrinted`,
  `d2SurfaceDensityPrinted_radicand_neg`, `d2SurfaceDensityPrinted_nonpos_and_ne`,
  `d2PotentialInteriorPrinted`, `d2PotentialExteriorPrinted`, `d2PotentialPrinted_ne_at_edge`,
  `neg_deriv_d2PotentialInteriorPrinted_ne_force`.
* **Section 5.1, Example 2 (lines 925–938)**: `d22SurfaceDensity`, `d22Potential`, `d22ForceX`,
  `d22ForceY`, `d22SurfaceDensity_nonneg`, `d22SurfaceDensity_eq_zero_of_not_mem_box`,
  `d22SurfaceDensity_eq_zero_of_not_mem_unitSquare`, `d22SurfaceDensity_neg_fst`,
  `d22SurfaceDensity_neg_snd`, `d22SurfaceDensity_non_axisymmetric`, `hasDerivAt_d22Potential_x`,
  `hasDerivAt_d22Potential_y`.
* **Section 5.1, Example 3 (lines 996–1010)**: `logSpiralDensity`, `exp_le_logSpiralDensity`,
  `logSpiralDensity_le_three_mul_exp`, `logSpiralDensity_pos`, `tendsto_logSpiralDensity_atTop`,
  `logSpiralDensity_add_pi`, `logSpiralDensity_non_axisymmetric`.

## Formalization notes

* Section 5.1, Example 1 (`\Sigma_{D_2}`, line 758) prints $\sigma_0 (1 - R/\alpha^2)^{3/2}$
  instead of $\sigma_0 (1 - R^2/\alpha^2)^{3/2}$: at $\alpha = 1/4$, $R = 1/8 < \alpha$,
  $1 - R/\alpha^2 = -1 < 0$ (`d2SurfaceDensityPrinted_radicand_neg`,
  `d2SurfaceDensityPrinted_nonpos_and_ne`).
* Section 5.1, Example 1 (`\Phi_{D_2}`, lines 769–772) prints an extra $R$ in the interior
  prefactor and $32\alpha$ instead of $32\alpha^3$ in the exterior prefactor; the branches disagree
  at $R = \alpha = 1/4$ (`d2PotentialPrinted_ne_at_edge`) and
  $-\partial_R \Phi_{D_2,\mathrm{int}}^{\mathrm{printed}} \neq F_{R,D_2}$
  (`neg_deriv_d2PotentialInteriorPrinted_ne_force`).
-/

public section

open scoped Topology ENNReal ContDiff Real
open MeasureTheory Filter Set
open Real (arcsin exp cos logb)

namespace Papers.arxiv_1210_1912

/-! ### Domain $L^1$, $L^2$, $L^\infty$ Error Norms and Experimental Dyadic Order -/

section ErrorNormsAndDyadicOrder

/-- Extended $L^1$ error norm on $\Omega$ for an integrable residual. -/
theorem eLpNorm_sub_one_restrict {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hfg : IntegrableOn (f - g) Ω volume) :
    eLpNorm (f - g) 1 (volume.restrict Ω) = ENNReal.ofReal (∫ p in Ω, |f p - g p|) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hfg.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hfg]; simp_rw [Pi.sub_apply, Real.norm_eq_abs]
/-- Real-valued $L^1$ error norm identity on $\Omega$. -/
theorem toReal_eLpNorm_sub_one_restrict {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hfg : AEStronglyMeasurable (f - g) (volume.restrict Ω)) :
    (eLpNorm (f - g) 1 (volume.restrict Ω)).toReal = ∫ p in Ω, |f p - g p| := by
  rw [eLpNorm_one_eq_lintegral_eNorm hfg, ← integral_norm_eq_lintegral_eNorm hfg]
  simp_rw [Pi.sub_apply, Real.norm_eq_abs]
/-- Extended $L^2$ error norm identity on $\Omega$. -/
theorem eLpNorm_sub_two_restrict {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hfg : AEStronglyMeasurable (f - g) (volume.restrict Ω)) :
    eLpNorm (f - g) 2 (volume.restrict Ω) =
      (∫⁻ p in Ω, ‖f p - g p‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  simpa [Pi.sub_apply] using eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤) hfg
/-- Real-valued $L^2$ error norm identity for a square-integrable residual (`MemLp`, $p = 2$). -/
theorem toReal_eLpNorm_sub_two_restrict {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hfg : MemLp (f - g) 2 (volume.restrict Ω)) :
    (eLpNorm (f - g) 2 (volume.restrict Ω)).toReal = √(∫ p in Ω, |f p - g p| ^ 2) := by
  rw [eLpNorm_sub_two_restrict hfg.aestronglyMeasurable, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  congr 1
  have hmeas : AEStronglyMeasurable (fun p ↦ |f p - g p| ^ 2) (volume.restrict Ω) :=
    (continuous_pow 2).comp_aestronglyMeasurable hfg.aestronglyMeasurable.norm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hmeas]
  congr 1; refine lintegral_congr fun p ↦ ?_
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
    Real.rpow_ofNat]
/-- Extended $L^\infty$ error norm identity on $\Omega$ via `eLpNormEssSup`. -/
theorem eLpNorm_sub_top_restrict {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hfg : AEStronglyMeasurable (f - g) (volume.restrict Ω)) :
    eLpNorm (f - g) ⊤ (volume.restrict Ω) = eLpNormEssSup (f - g) (volume.restrict Ω) :=
  eLpNorm_exponent_top hfg

/-- Experimental dyadic order of accuracy $\log_2(E(2^{k-1}) / E(2^k))$. -/
noncomputable def dyadicOrder (E : ℕ → ℝ) (k : ℕ) : ℝ := logb 2 (E (2 ^ (k - 1)) / E (2 ^ k))
theorem dyadicOrder_def (E : ℕ → ℝ) :
    dyadicOrder E = fun k ↦ logb 2 (E (2 ^ (k - 1)) / E (2 ^ k)) := by rfl
@[simp, grind =] theorem dyadicOrder_apply (E : ℕ → ℝ) (k : ℕ) :
    dyadicOrder E k = logb 2 (E (2 ^ (k - 1)) / E (2 ^ k)) := by rfl

/-- Exact power-law errors $E(N) = C N^{-r}$ ($C > 0$, $k \ge 1$) have `dyadicOrder E k = r`. -/
theorem dyadicOrder_const_mul_rpow {C r : ℝ} {k : ℕ} (hC : 0 < C) (hk : 1 ≤ k) :
    dyadicOrder (fun N ↦ C * (N : ℝ) ^ (-r)) k = r := by
  rw [dyadicOrder_apply]; set A : ℝ := ((2 ^ (k - 1) : ℕ) : ℝ)
  have hA_pos : 0 < A := by positivity
  have hcast : ((2 ^ k : ℕ) : ℝ) = A * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast, Real.mul_rpow hA_pos.le zero_le_two]
  have hAr_ne : A ^ (-r) ≠ 0 := (Real.rpow_pos_of_pos hA_pos (-r)).ne'; have hC_ne : C ≠ 0 := hC.ne'
  rw [show C * A ^ (-r) / (C * (A ^ (-r) * (2 : ℝ) ^ (-r))) = ((2 : ℝ) ^ (-r))⁻¹ by field_simp,
    Real.rpow_neg zero_le_two, inv_inv, Real.logb_rpow zero_lt_two (by norm_num)]
/-- Mesh-size errors $C (\Delta x)^r$ ($C > 0$, $k \ge 1$) on `CartesianGrid.example1` give $r$. -/
theorem logb_div_example1_dx_rpow {C r : ℝ} {k : ℕ} (hC : 0 < C) (hk : 1 ≤ k) :
    logb 2 ((C * (CartesianGrid.example1 (k - 1)).dx ^ r) /
      (C * (CartesianGrid.example1 k).dx ^ r)) = r := by
  have hdx : ∀ m : ℕ,
      (CartesianGrid.example1 m).dx ^ r = (2 : ℝ) ^ r * ((2 ^ m : ℕ) : ℝ) ^ (-r) := fun m ↦ by
    rw [CartesianGrid.example1_dx, div_eq_mul_inv, Real.mul_rpow zero_le_two (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Nat.cast_ofNat,
      ← Nat.cast_pow]
  rw [hdx (k - 1), hdx k, ← mul_assoc, ← mul_assoc]
  exact dyadicOrder_const_mul_rpow (mul_pos hC (Real.rpow_pos_of_pos zero_lt_two r)) hk
/-- Asymptotic convergence of `dyadicOrder E k` to $r$ when $E(2^{k-1}) / E(2^k) \to 2^r$. -/
theorem tendsto_dyadicOrder_of_tendsto_ratio {E : ℕ → ℝ} {r : ℝ}
    (h : Tendsto (fun k ↦ E (2 ^ (k - 1)) / E (2 ^ k)) atTop (𝓝 ((2 : ℝ) ^ r))) :
    Tendsto (dyadicOrder E) atTop (𝓝 r) := by
  simpa only [dyadicOrder_def, Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)] using
    h.logb (b := 2) (Real.rpow_pos_of_pos zero_lt_two r).ne'

end ErrorNormsAndDyadicOrder

/-! ### Schulz $D_2$ Finite Disk and Analytical Potential-Force Pair -/

section SchulzD2Disk

/-- Exact surface density $\Sigma_{D_2}(R; \alpha) = \sigma_0 (1 - R^2 / \alpha^2)^{3/2}$ for
$R < \alpha$. -/
noncomputable def d2SurfaceDensity (σ₀ α R : ℝ) : ℝ :=
  if R < α then σ₀ * (1 - R ^ 2 / α ^ 2) ^ ((3 : ℝ) / 2) else 0
theorem d2SurfaceDensity_def (σ₀ α : ℝ) : d2SurfaceDensity σ₀ α =
    fun R ↦ if R < α then σ₀ * (1 - R ^ 2 / α ^ 2) ^ ((3 : ℝ) / 2) else 0 := by rfl
@[simp, grind =] theorem d2SurfaceDensity_apply (σ₀ α R : ℝ) : d2SurfaceDensity σ₀ α R =
    if R < α then σ₀ * (1 - R ^ 2 / α ^ 2) ^ ((3 : ℝ) / 2) else 0 := by rfl

/-- Exact planar gravitational potential $\Phi_{D_2}(R, 0; \alpha)$ of the Schulz $D_2$ disk. -/
noncomputable def d2Potential (σ₀ G α R : ℝ) : ℝ :=
  if R ≤ α then -(3 * π ^ 2 * σ₀ * G / (64 * α ^ 3)) * (8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4)
  else -(3 * π * σ₀ * G / (32 * α ^ 3)) * ((8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4) *
    arcsin (α / R) + 3 * α * (2 * α ^ 2 - R ^ 2) * √(R ^ 2 - α ^ 2))
theorem d2Potential_def (σ₀ G α : ℝ) : d2Potential σ₀ G α = fun R ↦
    if R ≤ α then -(3 * π ^ 2 * σ₀ * G / (64 * α ^ 3)) * (8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4)
    else -(3 * π * σ₀ * G / (32 * α ^ 3)) * ((8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4) *
      arcsin (α / R) + 3 * α * (2 * α ^ 2 - R ^ 2) * √(R ^ 2 - α ^ 2)) := by rfl
@[simp, grind =] theorem d2Potential_apply (σ₀ G α R : ℝ) : d2Potential σ₀ G α R =
    if R ≤ α then -(3 * π ^ 2 * σ₀ * G / (64 * α ^ 3)) * (8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4)
    else -(3 * π * σ₀ * G / (32 * α ^ 3)) * ((8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4) *
      arcsin (α / R) + 3 * α * (2 * α ^ 2 - R ^ 2) * √(R ^ 2 - α ^ 2)) := by rfl

/-- Exact planar radial gravitational force $F_{R,D_2}(R, 0; \alpha)$ of the Schulz $D_2$ disk. -/
noncomputable def d2RadialForce (σ₀ G α R : ℝ) : ℝ :=
  if R ≤ α then -(3 * π ^ 2 * σ₀ * R * G / (16 * α ^ 3)) * (4 * α ^ 2 - 3 * R ^ 2)
  else -(3 * π * σ₀ * G / (8 * α ^ 3)) * (R * (4 * α ^ 2 - 3 * R ^ 2) * arcsin (α / R) -
    α * (2 * α ^ 2 - 3 * R ^ 2) * √(1 - α ^ 2 / R ^ 2))
theorem d2RadialForce_def (σ₀ G α : ℝ) : d2RadialForce σ₀ G α = fun R ↦
    if R ≤ α then -(3 * π ^ 2 * σ₀ * R * G / (16 * α ^ 3)) * (4 * α ^ 2 - 3 * R ^ 2)
    else -(3 * π * σ₀ * G / (8 * α ^ 3)) * (R * (4 * α ^ 2 - 3 * R ^ 2) * arcsin (α / R) -
      α * (2 * α ^ 2 - 3 * R ^ 2) * √(1 - α ^ 2 / R ^ 2)) := by rfl
@[simp, grind =] theorem d2RadialForce_apply (σ₀ G α R : ℝ) : d2RadialForce σ₀ G α R =
    if R ≤ α then -(3 * π ^ 2 * σ₀ * R * G / (16 * α ^ 3)) * (4 * α ^ 2 - 3 * R ^ 2)
    else -(3 * π * σ₀ * G / (8 * α ^ 3)) * (R * (4 * α ^ 2 - 3 * R ^ 2) * arcsin (α / R) -
      α * (2 * α ^ 2 - 3 * R ^ 2) * √(1 - α ^ 2 / R ^ 2)) := by rfl

/-- `d2SurfaceDensity` vanishes outside $R < \alpha$. -/
theorem d2SurfaceDensity_of_le {σ₀ α R : ℝ} (hR : α ≤ R) : d2SurfaceDensity σ₀ α R = 0 := by
  rw [d2SurfaceDensity_apply, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hR)]
/-- Nonnegativity of `d2SurfaceDensity σ₀ α R` for $\alpha > 0$, $\sigma_0 \ge 0$, $R \ge 0$. -/
theorem d2SurfaceDensity_nonneg {σ₀ α R : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ₀) (hR : 0 ≤ R) :
    0 ≤ d2SurfaceDensity σ₀ α R := by
  rw [d2SurfaceDensity_apply]; split_ifs with hlt
  · exact mul_nonneg hσ (Real.rpow_nonneg
      (by rw [sub_nonneg, div_le_one (sq_pos_of_pos hα)]; exact sq_le_sq' (by linarith) hlt.le) _)
  · exact le_rfl
/-- Central value `d2SurfaceDensity σ₀ α 0 = σ₀` for $\alpha > 0$. -/
theorem d2SurfaceDensity_zero {σ₀ α : ℝ} (hα : 0 < α) : d2SurfaceDensity σ₀ α 0 = σ₀ := by
  rw [d2SurfaceDensity_apply, ite_eq_left_iff.mpr fun h ↦ absurd hα h]; simp

private lemma hasDerivAt_one_sub_sq_div (α R : ℝ) :
    HasDerivAt (fun t ↦ 1 - t ^ 2 / α ^ 2) (-2 * R / α ^ 2) R :=
  ((hasDerivAt_const R (1 : ℝ)).sub (((hasDerivAt_id' R).pow 2).div_const (α ^ 2))).congr_deriv
    (by push_cast; ring)
private lemma one_sub_sq_div_pos {α R : ℝ} (hα : 0 < α) (hR : R ∈ Ioo (-α) α) :
    0 < 1 - R ^ 2 / α ^ 2 := by
  rw [sub_pos, div_lt_one (sq_pos_of_pos hα)]; exact sq_lt_sq' hR.1 hR.2

/-- Exact total mass $2\pi \int_0^\alpha R\, \Sigma_{D_2}(R; \alpha)\, dR = \frac{2\pi}{5}\sigma_0
\alpha^2$ ($\alpha > 0$). -/
theorem integral_mul_d2SurfaceDensity {σ₀ α : ℝ} (hα : 0 < α) :
    2 * π * (∫ R in (0 : ℝ)..α, R * d2SurfaceDensity σ₀ α R) = (2 * π / 5) * σ₀ * α ^ 2 := by
  let g : ℝ → ℝ := fun R ↦ R * (σ₀ * (1 - R ^ 2 / α ^ 2) ^ ((3 : ℝ) / 2))
  let F : ℝ → ℝ := fun R ↦ -(σ₀ * α ^ 2 / 5) * (1 - R ^ 2 / α ^ 2) ^ ((5 : ℝ) / 2)
  have hcongr : ∫ R in (0 : ℝ)..α, R * d2SurfaceDensity σ₀ α R = ∫ R in (0 : ℝ)..α, g R := by
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hα.le]
    filter_upwards [show ∀ᵐ R ∂volume, R ≠ α by rw [ae_iff]; simp] with R hRne hRmem
    exact congrArg (R * ·) (ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hRmem.2 hRne) h)
  have hc_base : Continuous fun R : ℝ ↦ 1 - R ^ 2 / α ^ 2 :=
    continuous_const.sub ((continuous_pow 2).div_const _)
  have hcont_g : Continuous g :=
    continuous_id.mul (continuous_const.mul (hc_base.rpow_const fun _ ↦ Or.inr (by norm_num)))
  have hcont_F : Continuous F :=
    continuous_const.mul (hc_base.rpow_const fun _ ↦ Or.inr (by norm_num))
  have hderiv : ∀ R ∈ Ioo (0 : ℝ) α, HasDerivAt F (g R) R := fun R hR ↦ by
    have hpos := one_sub_sq_div_pos hα ⟨by linarith [hR.1], hR.2⟩
    refine (((hasDerivAt_one_sub_sq_div α R).rpow_const (p := (5 : ℝ) / 2)
      (Or.inl hpos.ne')).const_mul (-(σ₀ * α ^ 2 / 5))).congr_deriv ?_
    dsimp only [g]; rw [show ((5 : ℝ) / 2 - 1) = (3 : ℝ) / 2 by norm_num]
    have hα_ne : α ≠ 0 := hα.ne'; field_simp
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hα hderiv
    (hcont_g.intervalIntegrable 0 α) hcont_F.continuousAt.continuousWithinAt
    hcont_F.continuousAt.continuousWithinAt]
  simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    Real.one_rpow, div_self (sq_pos_of_pos hα).ne', sub_self]
  rw [Real.zero_rpow (by norm_num)]; ring

/-- Continuity of `d2SurfaceDensity σ₀ α` on $\mathbb{R}$ for $\alpha > 0$. -/
theorem continuous_d2SurfaceDensity {σ₀ α : ℝ} (hα : 0 < α) :
    Continuous (d2SurfaceDensity σ₀ α) := by
  have heq : d2SurfaceDensity σ₀ α =
      fun R ↦ if α ≤ R then 0 else σ₀ * (1 - R ^ 2 / α ^ 2) ^ ((3 : ℝ) / 2) := by
    ext R; rw [d2SurfaceDensity_apply]; by_cases h : R < α <;> simp [h, not_le.mpr, not_lt.mp]
  rw [heq]; refine Continuous.if_le continuous_const
    (continuous_const.mul ((continuous_const.sub ((continuous_pow 2).div_const _)).rpow_const
      fun _ ↦ Or.inr (by norm_num))) continuous_const continuous_id fun R hR ↦ ?_
  rw [← hR, div_self (sq_pos_of_pos hα).ne', sub_self, Real.zero_rpow (by norm_num), mul_zero]
/-- Continuity of `d2SurfaceDensity σ₀ α` on $[0, \infty)$ for $\alpha > 0$. -/
theorem continuousOn_d2SurfaceDensity {σ₀ α : ℝ} (hα : 0 < α) :
    ContinuousOn (d2SurfaceDensity σ₀ α) (Ici 0) := (continuous_d2SurfaceDensity hα).continuousOn

/-- Cartesian $C^\infty$ smoothness of $(x, y) \mapsto \Sigma_{D_2}(\sqrt{x^2 + y^2}; \alpha)$ for
$x^2 + y^2 < \alpha^2$. -/
theorem contDiffAt_d2SurfaceDensity_cartesian {σ₀ α : ℝ} {p : ℝ × ℝ} (hα : 0 < α)
    (hp : p.1 ^ 2 + p.2 ^ 2 < α ^ 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ d2SurfaceDensity σ₀ α √(q.1 ^ 2 + q.2 ^ 2)) p := by
  let g : ℝ × ℝ → ℝ := fun q ↦ 1 - (q.1 ^ 2 + q.2 ^ 2) / α ^ 2
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_const.sub (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const _)
  have hg_pos : 0 < g p := by simp only [g, sub_pos, div_lt_one (sq_pos_of_pos hα)]; exact hp
  have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ ↦ σ₀) p := contDiffAt_const
  have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ ↦ (3 : ℝ) / 2) p := contDiffAt_const
  refine (hc1.mul (hg.contDiffAt.rpow hc2 hg_pos.ne')).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    continuous_const).mem_nhds hp] with q (hq : q.1 ^ 2 + q.2 ^ 2 < α ^ 2)
  have hlt : √(q.1 ^ 2 + q.2 ^ 2) < α := by
    rw [← Real.sqrt_sq hα.le]; exact Real.sqrt_lt_sqrt (by positivity) hq
  simp only [d2SurfaceDensity_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, g,
    Real.sq_sqrt (by positivity : 0 ≤ q.1 ^ 2 + q.2 ^ 2)]
/-- Cartesian $C^\infty$ smoothness of the $D_2$ surface density at the origin $(0, 0)$. -/
theorem contDiffAt_d2SurfaceDensity_origin {σ₀ α : ℝ} (hα : 0 < α) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ d2SurfaceDensity σ₀ α √(q.1 ^ 2 + q.2 ^ 2)) (0, 0) :=
  contDiffAt_d2SurfaceDensity_cartesian hα (by simpa using sq_pos_of_pos hα)

/-- First radial derivative of `d2SurfaceDensity σ₀ α` on $(-\alpha, \alpha)$. -/
theorem hasDerivAt_d2SurfaceDensity_of_mem_Ioo {σ₀ α R : ℝ} (hα : 0 < α) (hR : R ∈ Ioo (-α) α) :
    HasDerivAt (d2SurfaceDensity σ₀ α)
      (-(3 * σ₀ * R / α ^ 2) * (1 - R ^ 2 / α ^ 2) ^ ((1 : ℝ) / 2)) R := by
  refine ((((hasDerivAt_one_sub_sq_div α R).rpow_const (p := (3 : ℝ) / 2)
    (Or.inl (one_sub_sq_div_pos hα hR).ne')).const_mul σ₀).congr_deriv
    (by rw [show ((3 : ℝ) / 2 - 1) = (1 : ℝ) / 2 by norm_num]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hR.2] with t ht using ite_eq_left_iff.mpr fun h ↦ absurd ht h
/-- Pointwise formula for `deriv (d2SurfaceDensity σ₀ α) R` on $(-\alpha, \alpha)$. -/
theorem deriv_d2SurfaceDensity_of_mem_Ioo {σ₀ α R : ℝ} (hα : 0 < α) (hR : R ∈ Ioo (-α) α) :
    deriv (d2SurfaceDensity σ₀ α) R =
      -(3 * σ₀ * R / α ^ 2) * (1 - R ^ 2 / α ^ 2) ^ ((1 : ℝ) / 2) :=
  (hasDerivAt_d2SurfaceDensity_of_mem_Ioo hα hR).deriv
/-- First radial derivative of `d2SurfaceDensity σ₀ α` vanishes at the edge $R = \alpha$. -/
theorem hasDerivAt_d2SurfaceDensity_edge {σ₀ α : ℝ} (hα : 0 < α) :
    HasDerivAt (d2SurfaceDensity σ₀ α) 0 α := by
  let g : ℝ → ℝ := fun R ↦
    if α ≤ R then 0 else -(3 * σ₀ * R / α ^ 2) * (1 - R ^ 2 / α ^ 2) ^ ((1 : ℝ) / 2)
  have hg_cont : Continuous g := Continuous.if_le continuous_const
    ((((continuous_const.mul continuous_id).div_const _).neg).mul
      ((continuous_const.sub ((continuous_pow 2).div_const _)).rpow_const
        fun _ ↦ Or.inr (by norm_num))) continuous_const continuous_id fun R hR ↦ by
      rw [← hR, div_self (sq_pos_of_pos hα).ne', sub_self, Real.zero_rpow (by norm_num), mul_zero]
  have hleft : HasDerivWithinAt (d2SurfaceDensity σ₀ α) (g α) (Iic α) α := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo (-α) α)
      (fun R hR ↦ (hasDerivAt_d2SurfaceDensity_of_mem_Ioo hα hR).differentiableAt
        |>.differentiableWithinAt) (continuous_d2SurfaceDensity hα).continuousAt.continuousWithinAt
      (Ioo_mem_nhdsLT (neg_lt_self hα)) ((tendsto_inf_left hg_cont.continuousAt).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_self hα)] with R hR
    rw [deriv_d2SurfaceDensity_of_mem_Ioo hα hR]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hR.2)
  have hright : HasDerivWithinAt (d2SurfaceDensity σ₀ α) 0 (Ici α) α :=
    (hasDerivWithinAt_const α (Ici α) (0 : ℝ)).congr
      (fun _ ht ↦ d2SurfaceDensity_of_le ht) (d2SurfaceDensity_of_le le_rfl)
  rw [show g α = 0 by simp [g]] at hleft; simpa using hleft.union hright

/-- Exact second radial derivative of `d2SurfaceDensity σ₀ α` on $(-\alpha, \alpha)$. -/
theorem deriv_deriv_d2SurfaceDensity_of_mem_Ioo {σ₀ α R : ℝ} (hα : 0 < α) (hR : R ∈ Ioo (-α) α) :
    deriv (deriv (d2SurfaceDensity σ₀ α)) R =
      -(3 * σ₀ / α ^ 2) * (1 - 2 * R ^ 2 / α ^ 2) / √(1 - R ^ 2 / α ^ 2) := by
  have hpos := one_sub_sq_div_pos hα hR
  have heq : deriv (d2SurfaceDensity σ₀ α) =ᶠ[𝓝 R]
      fun t ↦ -(3 * σ₀ / α ^ 2) * (t * √(1 - t ^ 2 / α ^ 2)) := by
    filter_upwards [Ioo_mem_nhds hR.1 hR.2] with t ht
    rw [deriv_d2SurfaceDensity_of_mem_Ioo hα ht, ← Real.sqrt_eq_rpow]; ring
  have hd_sqrt : HasDerivAt (fun t ↦ √(1 - t ^ 2 / α ^ 2))
      ((-2 * R / α ^ 2) / (2 * √(1 - R ^ 2 / α ^ 2))) R :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp R (hasDerivAt_one_sub_sq_div α R)).congr_deriv (by ring)
  have hd_prod : HasDerivAt (fun t ↦ t * √(1 - t ^ 2 / α ^ 2))
      ((1 - 2 * R ^ 2 / α ^ 2) / √(1 - R ^ 2 / α ^ 2)) R := by
    refine ((hasDerivAt_id' R).mul hd_sqrt).congr_deriv ?_
    have hα_ne : α ^ 2 ≠ 0 := (sq_pos_of_pos hα).ne'
    have hs_ne : √(1 - R ^ 2 / α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'; field_simp
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (sq_lt_sq' hR.1 hR.2).le) (sq_nonneg α))]
    field_simp; ring
  exact (((hd_prod.const_mul (-(3 * σ₀ / α ^ 2))).congr_deriv (by ring)).congr_of_eventuallyEq
    heq).deriv
/-- For $\sigma_0 > 0$ and $\alpha > 0$, $\partial_R^2 \Sigma_{D_2}(R; \alpha) \to +\infty$ as
$R \to \alpha^-$. -/
theorem tendsto_deriv_deriv_d2SurfaceDensity_edge {σ₀ α : ℝ} (hσ : 0 < σ₀) (hα : 0 < α) :
    Tendsto (deriv (deriv (d2SurfaceDensity σ₀ α))) (𝓝[<] α) atTop := by
  have hnum : Tendsto (fun R : ℝ ↦ -(3 * σ₀ / α ^ 2) * (1 - 2 * R ^ 2 / α ^ 2))
      (𝓝[<] α) (𝓝 (3 * σ₀ / α ^ 2)) := by
    have hc : Continuous fun R : ℝ ↦ -(3 * σ₀ / α ^ 2) * (1 - 2 * R ^ 2 / α ^ 2) := by fun_prop
    have ht : Tendsto (fun R : ℝ ↦ -(3 * σ₀ / α ^ 2) * (1 - 2 * R ^ 2 / α ^ 2)) (𝓝[<] α)
        (𝓝 (-(3 * σ₀ / α ^ 2) * (1 - 2 * α ^ 2 / α ^ 2))) := tendsto_inf_left hc.continuousAt
    rwa [show -(3 * σ₀ / α ^ 2) * (1 - 2 * α ^ 2 / α ^ 2) = 3 * σ₀ / α ^ 2 by
      have : α ^ 2 ≠ 0 := (sq_pos_of_pos hα).ne'; field_simp; ring] at ht
  have hden : Tendsto (fun R : ℝ ↦ √(1 - R ^ 2 / α ^ 2)) (𝓝[<] α) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun R : ℝ ↦ √(1 - R ^ 2 / α ^ 2) :=
        Real.continuous_sqrt.comp (by fun_prop)
      rw [show (0 : ℝ) = √(1 - α ^ 2 / α ^ 2) by
        rw [div_self (sq_pos_of_pos hα).ne', sub_self, Real.sqrt_zero]]
      exact tendsto_inf_left hc.continuousAt
    · filter_upwards [Ioo_mem_nhdsLT (neg_lt_self hα)] with R hR
      exact Real.sqrt_pos.mpr (one_sub_sq_div_pos hα hR)
  refine (Filter.Tendsto.pos_mul_atTop (by positivity) hnum
    (tendsto_inv_nhdsGT_zero.comp hden)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_self hα)] with R hR
  dsimp only [Function.comp_def]
  rw [← div_eq_mul_inv, deriv_deriv_d2SurfaceDensity_of_mem_Ioo hα hR]
/-- For $\sigma_0 \neq 0$ and $\alpha > 0$, $|\partial_R^2 \Sigma_{D_2}(R; \alpha)| \to +\infty$
as $R \to \alpha^-$. -/
theorem tendsto_abs_deriv_deriv_d2SurfaceDensity_edge {σ₀ α : ℝ} (hσ : σ₀ ≠ 0) (hα : 0 < α) :
    Tendsto (fun R ↦ |deriv (deriv (d2SurfaceDensity σ₀ α)) R|) (𝓝[<] α) atTop := by
  refine (tendsto_deriv_deriv_d2SurfaceDensity_edge (abs_pos.mpr hσ) hα).congr' ?_
  have hcut : α / √2 < α := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    have hs : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    nlinarith
  filter_upwards [Ioo_mem_nhdsLT hcut] with R hR
  have h0 : 0 < α / √2 := by positivity
  have hmem : R ∈ Ioo (-α) α := ⟨by linarith [hR.1], hR.2⟩
  rw [deriv_deriv_d2SurfaceDensity_of_mem_Ioo hα hmem,
    deriv_deriv_d2SurfaceDensity_of_mem_Ioo hα hmem]
  have h2R : 1 - 2 * R ^ 2 / α ^ 2 < 0 := by
    have hsq : (α / √2) ^ 2 < R ^ 2 := by nlinarith [h0, hR.1]
    rw [div_pow, Real.sq_sqrt zero_le_two] at hsq
    rw [sub_lt_zero, lt_div_iff₀ (sq_pos_of_pos hα)]; linarith
  have hfac_pos : 0 < -(3 / α ^ 2) * (1 - 2 * R ^ 2 / α ^ 2) / √(1 - R ^ 2 / α ^ 2) :=
    div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) h2R)
      (Real.sqrt_pos.mpr (one_sub_sq_div_pos hα hmem))
  rw [show -(3 * σ₀ / α ^ 2) * (1 - 2 * R ^ 2 / α ^ 2) / √(1 - R ^ 2 / α ^ 2) =
    σ₀ * (-(3 / α ^ 2) * (1 - 2 * R ^ 2 / α ^ 2) / √(1 - R ^ 2 / α ^ 2)) by ring,
    abs_mul, abs_of_pos hfac_pos]; ring

private noncomputable def d2PotInt (σ₀ G α R : ℝ) : ℝ :=
  -(3 * π ^ 2 * σ₀ * G / (64 * α ^ 3)) * (8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4)
private noncomputable def d2PotExt (σ₀ G α R : ℝ) : ℝ :=
  -(3 * π * σ₀ * G / (32 * α ^ 3)) * ((8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4) * arcsin (α / R) +
    3 * α * (2 * α ^ 2 - R ^ 2) * √(R ^ 2 - α ^ 2))
private noncomputable def d2ForceInt (σ₀ G α R : ℝ) : ℝ :=
  -(3 * π ^ 2 * σ₀ * R * G / (16 * α ^ 3)) * (4 * α ^ 2 - 3 * R ^ 2)
private noncomputable def d2ForceExt (σ₀ G α R : ℝ) : ℝ :=
  -(3 * π * σ₀ * G / (8 * α ^ 3)) * (R * (4 * α ^ 2 - 3 * R ^ 2) * arcsin (α / R) -
    α * (2 * α ^ 2 - 3 * R ^ 2) * √(1 - α ^ 2 / R ^ 2))
/-- Continuity of `d2Potential σ₀ G α` on $\mathbb{R}$ for $\alpha > 0$. -/
theorem continuous_d2Potential {σ₀ G α : ℝ} (hα : 0 < α) : Continuous (d2Potential σ₀ G α) := by
  have hcont_in : Continuous (d2PotInt σ₀ G α) := by unfold d2PotInt; fun_prop
  have hcont_ext : ContinuousOn (d2PotExt σ₀ G α) {R | α ≤ R} := by
    unfold d2PotExt; refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
    · exact (Continuous.continuousOn (by fun_prop)).mul (Real.continuous_arcsin.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun R hR ↦ (lt_of_lt_of_le hα hR).ne'))
    · exact (Continuous.continuousOn (by fun_prop)).mul
        (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
  refine continuous_if_le continuous_id continuous_const hcont_in.continuousOn hcont_ext fun R hR ↦
    by subst hR; simp only [div_self hα.ne', Real.arcsin_one, sub_self, Real.sqrt_zero, mul_zero,
      add_zero]; ring
/-- Continuity of `d2RadialForce σ₀ G α` on $\mathbb{R}$ for $\alpha > 0$. -/
theorem continuous_d2RadialForce {σ₀ G α : ℝ} (hα : 0 < α) : Continuous (d2RadialForce σ₀ G α) := by
  have hcont_in : Continuous (d2ForceInt σ₀ G α) := by unfold d2ForceInt; fun_prop
  have hcont_ext : ContinuousOn (d2ForceExt σ₀ G α) {R | α ≤ R} := by
    unfold d2ForceExt; refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
    · exact (Continuous.continuousOn (by fun_prop)).mul (Real.continuous_arcsin.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun R hR ↦ (lt_of_lt_of_le hα hR).ne'))
    · exact (Continuous.continuousOn (by fun_prop)).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub
          (continuousOn_const.div (continuous_pow 2).continuousOn fun R hR ↦
            (sq_pos_of_pos (lt_of_lt_of_le hα hR)).ne')))
  refine continuous_if_le continuous_id continuous_const hcont_in.continuousOn hcont_ext fun R hR ↦
    by subst hR; simp only [div_self hα.ne', div_self (sq_pos_of_pos hα).ne', Real.arcsin_one,
      sub_self, Real.sqrt_zero, mul_zero, sub_zero]; ring

private lemma hasDerivAt_d2PotExt {σ₀ G α R : ℝ} (hα : 0 < α) (hR : α < R) :
    HasDerivAt (d2PotExt σ₀ G α) (-d2ForceExt σ₀ G α R) R := by
  have hR_pos : 0 < R := lt_trans hα hR
  have hsub_pos : 0 < R ^ 2 - α ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hR)
  have hd_P : HasDerivAt (fun t ↦ 8 * α ^ 4 - 8 * α ^ 2 * t ^ 2 + 3 * t ^ 4)
      (-16 * α ^ 2 * R + 12 * R ^ 3) R :=
    (((hasDerivAt_const R (8 * α ^ 4)).sub (((hasDerivAt_id' R).pow 2).const_mul (8 * α ^ 2))).add
      (((hasDerivAt_id' R).pow 4).const_mul 3)).congr_deriv (by push_cast; ring)
  have hd_div : HasDerivAt (fun t ↦ α / t) (-α / R ^ 2) R := by
    simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_inv hR_pos.ne').const_mul α)
  have hd_asin := (Real.hasDerivAt_arcsin (by linarith [div_pos hα hR_pos] : α / R ≠ -1)
    ((div_lt_one hR_pos).mpr hR).ne).comp R hd_div
  have hd_Q : HasDerivAt (fun t ↦ 3 * α * (2 * α ^ 2 - t ^ 2)) (-6 * α * R) R :=
    (((hasDerivAt_const R (2 * α ^ 2)).sub ((hasDerivAt_id' R).pow 2)).const_mul
      (3 * α)).congr_deriv (by push_cast; ring)
  have hd_sqrt : HasDerivAt (fun t ↦ √(t ^ 2 - α ^ 2)) (R / √(R ^ 2 - α ^ 2)) R :=
    ((Real.hasDerivAt_sqrt hsub_pos.ne').comp R
      (((hasDerivAt_id' R).pow 2).sub_const (α ^ 2))).congr_deriv (by push_cast; ring)
  refine (((hd_P.mul hd_asin).add (hd_Q.mul hd_sqrt)).const_mul
    (-(3 * π * σ₀ * G / (32 * α ^ 3)))).congr_deriv ?_
  dsimp only [d2ForceExt, Function.comp_def]
  have hs1 : √(1 - (α / R) ^ 2) = √(R ^ 2 - α ^ 2) / R := by
    rw [show 1 - (α / R) ^ 2 = (R ^ 2 - α ^ 2) / R ^ 2 by
      have : R ^ 2 ≠ 0 := (sq_pos_of_pos hR_pos).ne'; rw [div_pow]; field_simp,
      Real.sqrt_div hsub_pos.le, Real.sqrt_sq hR_pos.le]
  rw [hs1, ← div_pow, hs1]; have := hR_pos.ne'; have := hα.ne'
  have hs_ne : √(R ^ 2 - α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  field_simp; ring_nf; rw [Real.sq_sqrt hsub_pos.le]; ring
/-- Exact potential-force derivative $-\partial_R \Phi_{D_2} = F_{R,D_2}$ for $\alpha > 0$ on
$\mathbb{R}$. -/
theorem hasDerivAt_d2Potential {σ₀ G α : ℝ} (hα : 0 < α) (R : ℝ) :
    HasDerivAt (d2Potential σ₀ G α) (-d2RadialForce σ₀ G α R) R := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := α) (g := fun y ↦ -d2RadialForce σ₀ G α y)
    (fun y hy ↦ ?_) (continuous_d2Potential hα).continuousAt
    (continuous_d2RadialForce hα).neg.continuousAt R
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hd_in : HasDerivAt (d2PotInt σ₀ G α) (-d2ForceInt σ₀ G α y) y :=
      ((((hasDerivAt_const y (8 * α ^ 4)).sub (((hasDerivAt_id' y).pow 2).const_mul
        (8 * α ^ 2))).add (((hasDerivAt_id' y).pow 4).const_mul 3)).const_mul
        (-(3 * π ^ 2 * σ₀ * G / (64 * α ^ 3)))).congr_deriv
        (by dsimp only [d2ForceInt]; push_cast; ring)
    rw [d2RadialForce_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    refine hd_in.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht using ite_eq_left_iff.mpr fun h ↦ absurd ht.le h
  · rw [d2RadialForce_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    refine (hasDerivAt_d2PotExt hα hgt).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with t ht using
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)
/-- Radial potential-force derivative restricted to $[0, \infty)$ for $\alpha > 0$. -/
theorem hasDerivWithinAt_d2Potential_Ici {σ₀ G α : ℝ} (hα : 0 < α) (R : ℝ) :
    HasDerivWithinAt (d2Potential σ₀ G α) (-d2RadialForce σ₀ G α R) (Ici 0) R :=
  (hasDerivAt_d2Potential hα R).hasDerivWithinAt

private noncomputable def d2AuxM (u : ℝ) : ℝ := (2 * u ^ 2 - 1) * arcsin u + u * √(1 - u ^ 2)
private noncomputable def d2AuxN (u : ℝ) : ℝ :=
  (8 * u ^ 4 - 8 * u ^ 2 + 3) * arcsin u + (6 * u ^ 3 - 3 * u) * √(1 - u ^ 2)
private lemma hasDerivAt_sqrt_one_sub_sq {u : ℝ} (hpos : 0 < 1 - u ^ 2) :
    HasDerivAt (fun t ↦ √(1 - t ^ 2)) (-u / √(1 - u ^ 2)) u :=
  ((Real.hasDerivAt_sqrt hpos.ne').comp u
    ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).pow 2))).congr_deriv (by push_cast; ring)
private lemma hasDerivAt_d2AuxM {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt d2AuxM (4 * u * arcsin u) u := by
  have hpos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hs_ne : √(1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 - 1) (4 * u) u :=
    ((((hasDerivAt_id' u).pow 2).const_mul 2).sub_const 1).congr_deriv (by push_cast; ring)
  refine ((hd1.mul (Real.hasDerivAt_arcsin (by linarith [hu.1]) hu.2.ne)).add
    ((hasDerivAt_id' u).mul (hasDerivAt_sqrt_one_sub_sq hpos))).congr_deriv ?_
  field_simp; ring_nf; rw [Real.sq_sqrt hpos.le]; ring
private lemma hasDerivAt_d2AuxN {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt d2AuxN (16 * u * d2AuxM u) u := by
  have hpos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hs_ne : √(1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hdP : HasDerivAt (fun t ↦ 8 * t ^ 4 - 8 * t ^ 2 + 3) (32 * u ^ 3 - 16 * u) u :=
    (((((hasDerivAt_id' u).pow 4).const_mul 8).sub
      (((hasDerivAt_id' u).pow 2).const_mul 8)).add_const 3).congr_deriv (by push_cast; ring)
  have hdQ : HasDerivAt (fun t ↦ 6 * t ^ 3 - 3 * t) (18 * u ^ 2 - 3) u :=
    ((((hasDerivAt_id' u).pow 3).const_mul 6).sub
      ((hasDerivAt_id' u).const_mul 3)).congr_deriv (by push_cast; ring)
  refine ((hdP.mul (Real.hasDerivAt_arcsin (by linarith [hu.1]) hu.2.ne)).add
    (hdQ.mul (hasDerivAt_sqrt_one_sub_sq hpos))).congr_deriv ?_
  dsimp only [d2AuxM]; field_simp; ring_nf; rw [Real.sq_sqrt hpos.le]; ring
private lemma tendsto_d2AuxN_div_pow_five :
    Tendsto (fun u ↦ d2AuxN u / u ^ 5) (𝓝[>] 0) (𝓝 (64 / 15)) := by
  have hd0 : HasDerivAt arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (by norm_num : (0 : ℝ) ≠ -1) (by norm_num : (0 : ℝ) ≠ 1)
  have hasin : Tendsto (fun u ↦ arcsin u / u) (𝓝[>] 0) (𝓝 1) := by
    simpa [zero_add, sub_zero, smul_eq_mul, inv_mul_eq_div] using hd0.tendsto_slope_zero_right
  have hM : Tendsto (fun u ↦ d2AuxM u / u ^ 3) (𝓝[>] 0) (𝓝 (4 / 3)) := by
    refine HasDerivAt.lhopital_zero_right_on_Ico (f' := fun u ↦ 4 * u * arcsin u)
      (g' := fun u ↦ 3 * u ^ 2) zero_lt_one (fun u hu ↦ hasDerivAt_d2AuxM hu)
      (fun u _ ↦ ((hasDerivAt_id' u).pow 3).congr_deriv (by push_cast; ring))
      (by unfold d2AuxM; fun_prop) (by fun_prop)
      (fun u hu ↦ by have := hu.1; positivity) (by simp [d2AuxM]) (by simp) ?_
    have h1 : Tendsto (fun u : ℝ ↦ (4 : ℝ) / 3 * (arcsin u / u)) (𝓝[>] 0) (𝓝 (4 / 3)) := by
      simpa using hasin.const_mul ((4 : ℝ) / 3)
    refine h1.congr' ?_; filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have := hu.ne'; field_simp
  refine HasDerivAt.lhopital_zero_right_on_Ico (f' := fun u ↦ 16 * u * d2AuxM u)
    (g' := fun u ↦ 5 * u ^ 4) zero_lt_one (fun u hu ↦ hasDerivAt_d2AuxN hu)
    (fun u _ ↦ ((hasDerivAt_id' u).pow 5).congr_deriv (by push_cast; ring))
    (by unfold d2AuxN; fun_prop) (by fun_prop)
    (fun u hu ↦ by have := hu.1; positivity) (by simp [d2AuxN]) (by simp) ?_
  have h2 := hM.const_mul ((16 : ℝ) / 5)
  rw [show ((16 : ℝ) / 5) * (4 / 3) = 64 / 15 by norm_num] at h2
  refine h2.congr' ?_; filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  have := hu.ne'; field_simp
/-- Far-field Newtonian monopole law $\lim_{R \to \infty} R\, \Phi_{D_2} =
-\frac{2\pi}{5} G \sigma_0 \alpha^2$ ($\alpha > 0$). -/
theorem tendsto_mul_d2Potential_atTop {σ₀ G α : ℝ} (hα : 0 < α) :
    Tendsto (fun R ↦ R * d2Potential σ₀ G α R) atTop (𝓝 (-(2 * π / 5) * G * σ₀ * α ^ 2)) := by
  have hu : Tendsto (fun R : ℝ ↦ α / R) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.div_atTop tendsto_id,
      by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using div_pos hα hR⟩
  have hlim := (tendsto_d2AuxN_div_pow_five.comp hu).const_mul (-(3 * π * σ₀ * G * α ^ 2 / 32))
  rw [show -(3 * π * σ₀ * G * α ^ 2 / 32) * (64 / 15) = -(2 * π / 5) * G * σ₀ * α ^ 2 by ring]
    at hlim
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop α] with R (hR : α < R)
  have hR_pos : 0 < R := lt_trans hα hR
  rw [d2Potential_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hR)]
  dsimp only [Function.comp_def, d2AuxN]
  have hsqrt : √(1 - (α / R) ^ 2) = √(R ^ 2 - α ^ 2) / R := by
    rw [show 1 - (α / R) ^ 2 = (R ^ 2 - α ^ 2) / R ^ 2 by
      have : R ^ 2 ≠ 0 := (sq_pos_of_pos hR_pos).ne'; rw [div_pow]; field_simp,
      Real.sqrt_div (sub_nonneg.mpr (sq_le_sq' (by linarith) hR.le)), Real.sqrt_sq hR_pos.le]
  rw [hsqrt]; have := hR_pos.ne'; have := hα.ne'; field_simp; ring
/-- Asymptotic boundary decay $\lim_{R \to \infty} \Phi_{D_2}(R, 0; \alpha) = 0$ ($\alpha > 0$). -/
theorem tendsto_d2Potential_atTop {σ₀ G α : ℝ} (hα : 0 < α) :
    Tendsto (d2Potential σ₀ G α) atTop (𝓝 0) := by
  have hp : Tendsto (fun R : ℝ ↦ (R * d2Potential σ₀ G α R) * R⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_mul_d2Potential_atTop hα).mul tendsto_inv_atTop_zero
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; have := hR.ne'; field_simp

/-! #### Discrepancy Witnesses for Printed $D_2$ Formulas -/

/-- Printed surface-density formula $\sigma_0 (1 - R / \alpha^2)^{3/2}$ ($R < \alpha$). -/
noncomputable def d2SurfaceDensityPrinted (σ₀ α R : ℝ) : ℝ :=
  if R < α then σ₀ * (1 - R / α ^ 2) ^ ((3 : ℝ) / 2) else 0
theorem d2SurfaceDensityPrinted_def (σ₀ α : ℝ) : d2SurfaceDensityPrinted σ₀ α =
    fun R ↦ if R < α then σ₀ * (1 - R / α ^ 2) ^ ((3 : ℝ) / 2) else 0 := by rfl
@[simp, grind =] theorem d2SurfaceDensityPrinted_apply (σ₀ α R : ℝ) :
    d2SurfaceDensityPrinted σ₀ α R =
      if R < α then σ₀ * (1 - R / α ^ 2) ^ ((3 : ℝ) / 2) else 0 := by rfl
/-- At $\alpha = 1/4$ and $R = 1/8 < \alpha$, the printed radicand $1 - R / \alpha^2 = -1 < 0$. -/
theorem d2SurfaceDensityPrinted_radicand_neg :
    1 - (1 / 8 : ℝ) / (1 / 4 : ℝ) ^ 2 < 0 := by norm_num
/-- At $\sigma_0 = 1$, $\alpha = 1/4$, $R = 1/8$, `d2SurfaceDensityPrinted` is non-positive while
`d2SurfaceDensity` is strictly positive. -/
theorem d2SurfaceDensityPrinted_nonpos_and_ne :
    d2SurfaceDensityPrinted 1 (1 / 4) (1 / 8) ≤ 0 ∧ 0 < d2SurfaceDensity 1 (1 / 4) (1 / 8) ∧
      d2SurfaceDensityPrinted 1 (1 / 4) (1 / 8) ≠ d2SurfaceDensity 1 (1 / 4) (1 / 8) := by
  have hprint : d2SurfaceDensityPrinted 1 (1 / 4) (1 / 8) = 0 := by
    rw [d2SurfaceDensityPrinted_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h,
      show (1 : ℝ) - (1 / 8 : ℝ) / (1 / 4 : ℝ) ^ 2 = -1 by norm_num, one_mul,
      Real.rpow_def_of_neg (by norm_num : (-1 : ℝ) < 0),
      show (3 : ℝ) / 2 * π = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero,
      mul_zero]
  have htrue : 0 < d2SurfaceDensity 1 (1 / 4) (1 / 8) := by
    rw [d2SurfaceDensity_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, one_mul]
    exact Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨hprint.le, htrue, fun heq ↦ htrue.ne' (heq.symm.trans hprint)⟩

/-- Printed interior branch of the $D_2$ potential (containing an extra factor of $R$). -/
noncomputable def d2PotentialInteriorPrinted (σ₀ G α R : ℝ) : ℝ :=
  -(3 * π ^ 2 * σ₀ * R * G / (64 * α ^ 3)) * (8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4)
theorem d2PotentialInteriorPrinted_def (σ₀ G α : ℝ) : d2PotentialInteriorPrinted σ₀ G α =
    fun R ↦ -(3 * π ^ 2 * σ₀ * R * G / (64 * α ^ 3)) *
      (8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4) := by rfl
@[simp, grind =] theorem d2PotentialInteriorPrinted_apply (σ₀ G α R : ℝ) :
    d2PotentialInteriorPrinted σ₀ G α R =
      -(3 * π ^ 2 * σ₀ * R * G / (64 * α ^ 3)) * (8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4) := by
  rfl
/-- Printed exterior branch of the $D_2$ potential (with $32\alpha$ instead of $32\alpha^3$). -/
noncomputable def d2PotentialExteriorPrinted (σ₀ G α R : ℝ) : ℝ :=
  -(3 * π * σ₀ * G / (32 * α)) * ((8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4) * arcsin (α / R) +
    3 * α * (2 * α ^ 2 - R ^ 2) * √(R ^ 2 - α ^ 2))
theorem d2PotentialExteriorPrinted_def (σ₀ G α : ℝ) : d2PotentialExteriorPrinted σ₀ G α = fun R ↦
    -(3 * π * σ₀ * G / (32 * α)) * ((8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4) * arcsin (α / R) +
      3 * α * (2 * α ^ 2 - R ^ 2) * √(R ^ 2 - α ^ 2)) := by rfl
@[simp, grind =] theorem d2PotentialExteriorPrinted_apply (σ₀ G α R : ℝ) :
    d2PotentialExteriorPrinted σ₀ G α R = -(3 * π * σ₀ * G / (32 * α)) *
      ((8 * α ^ 4 - 8 * α ^ 2 * R ^ 2 + 3 * R ^ 4) * arcsin (α / R) +
        3 * α * (2 * α ^ 2 - R ^ 2) * √(R ^ 2 - α ^ 2)) := by rfl
/-- Printed interior and exterior potential branches fail to match at $R = \alpha = 1/4$. -/
theorem d2PotentialPrinted_ne_at_edge :
    d2PotentialInteriorPrinted 1 1 (1 / 4) (1 / 4) ≠
      d2PotentialExteriorPrinted 1 1 (1 / 4) (1 / 4) := by
  simp only [d2PotentialInteriorPrinted_apply, d2PotentialExteriorPrinted_apply,
    div_self (by norm_num : (1 / 4 : ℝ) ≠ 0), Real.arcsin_one, sub_self, Real.sqrt_zero, mul_zero,
    add_zero]; intro h; linarith [sq_pos_of_pos Real.pi_pos]
/-- Negated derivative of `d2PotentialInteriorPrinted` disagrees with `d2RadialForce` at $R=1/8$. -/
theorem neg_deriv_d2PotentialInteriorPrinted_ne_force :
    -deriv (d2PotentialInteriorPrinted 1 1 (1 / 4)) (1 / 8) ≠
      d2RadialForce 1 1 (1 / 4) (1 / 8) := by
  have hd : HasDerivAt (d2PotentialInteriorPrinted 1 1 (1 / 4)) (-141 * π ^ 2 / 4096) (1 / 8) := by
    have heq : d2PotentialInteriorPrinted 1 1 (1 / 4) = fun R : ℝ ↦
        -(3 * π ^ 2 / 32) * R + (3 * π ^ 2 / 2) * R ^ 3 - 9 * π ^ 2 * R ^ 5 := by
      ext R; simp only [d2PotentialInteriorPrinted_apply]; ring
    rw [heq]; exact (((((hasDerivAt_id' (1 / 8 : ℝ)).const_mul (-(3 * π ^ 2 / 32))).add
      (((hasDerivAt_id' (1 / 8 : ℝ)).pow 3).const_mul (3 * π ^ 2 / 2))).sub
      (((hasDerivAt_id' (1 / 8 : ℝ)).pow 5).const_mul (9 * π ^ 2)))).congr_deriv
      (by push_cast; ring)
  rw [hd.deriv, d2RadialForce_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h]
  intro heq; ring_nf at heq; linarith [sq_pos_of_pos Real.pi_pos]

end SchulzD2Disk

/-! ### Non-Axisymmetric Superposed $D_{2,2}$ Disk -/

section SuperposedD22Disk

/-- Surface density $\Sigma_{D_{2,2}}$ of two superposed $D_2$ disks centered at $(\pm 1/4, 0)$. -/
noncomputable def d22SurfaceDensity (σ₀ α : ℝ) (p : ℝ × ℝ) : ℝ :=
  d2SurfaceDensity σ₀ α √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2) +
    d2SurfaceDensity σ₀ α √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2)
theorem d22SurfaceDensity_def (σ₀ α : ℝ) : d22SurfaceDensity σ₀ α = fun p ↦
    d2SurfaceDensity σ₀ α √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2) +
      d2SurfaceDensity σ₀ α √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2) := by rfl
@[simp, grind =] theorem d22SurfaceDensity_apply (σ₀ α : ℝ) (p : ℝ × ℝ) :
    d22SurfaceDensity σ₀ α p = d2SurfaceDensity σ₀ α √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2) +
      d2SurfaceDensity σ₀ α √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2) := by rfl
/-- Planar gravitational potential $\Phi_{D_{2,2}}$ of the superposed $D_{2,2}$ disk. -/
noncomputable def d22Potential (σ₀ G α : ℝ) (p : ℝ × ℝ) : ℝ :=
  d2Potential σ₀ G α √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2) +
    d2Potential σ₀ G α √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2)
theorem d22Potential_def (σ₀ G α : ℝ) : d22Potential σ₀ G α = fun p ↦
    d2Potential σ₀ G α √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2) +
      d2Potential σ₀ G α √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2) := by rfl
@[simp, grind =] theorem d22Potential_apply (σ₀ G α : ℝ) (p : ℝ × ℝ) :
    d22Potential σ₀ G α p = d2Potential σ₀ G α √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2) +
      d2Potential σ₀ G α √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2) := by rfl
/-- Analytical $x$-force of the superposed $D_{2,2}$ disk away from $(\pm 1/4, 0)$. -/
noncomputable def d22ForceX (σ₀ G α : ℝ) (p : ℝ × ℝ) : ℝ :=
  d2RadialForce σ₀ G α √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2) *
      ((p.1 - 1 / 4) / √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2)) +
    d2RadialForce σ₀ G α √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2) *
      ((p.1 + 1 / 4) / √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2))
theorem d22ForceX_def (σ₀ G α : ℝ) : d22ForceX σ₀ G α = fun p ↦
    d2RadialForce σ₀ G α √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2) *
        ((p.1 - 1 / 4) / √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2)) +
      d2RadialForce σ₀ G α √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2) *
        ((p.1 + 1 / 4) / √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2)) := by rfl
@[simp, grind =] theorem d22ForceX_apply (σ₀ G α : ℝ) (p : ℝ × ℝ) : d22ForceX σ₀ G α p =
    d2RadialForce σ₀ G α √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2) *
        ((p.1 - 1 / 4) / √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2)) +
      d2RadialForce σ₀ G α √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2) *
        ((p.1 + 1 / 4) / √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2)) := by rfl
/-- Analytical $y$-force of the superposed $D_{2,2}$ disk away from $(\pm 1/4, 0)$. -/
noncomputable def d22ForceY (σ₀ G α : ℝ) (p : ℝ × ℝ) : ℝ :=
  d2RadialForce σ₀ G α √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2) * (p.2 / √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2)) +
    d2RadialForce σ₀ G α √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2) * (p.2 / √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2))
theorem d22ForceY_def (σ₀ G α : ℝ) : d22ForceY σ₀ G α = fun p ↦
    d2RadialForce σ₀ G α √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2) * (p.2 / √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2)) +
      d2RadialForce σ₀ G α √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2) *
        (p.2 / √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2)) := by rfl
@[simp, grind =] theorem d22ForceY_apply (σ₀ G α : ℝ) (p : ℝ × ℝ) : d22ForceY σ₀ G α p =
    d2RadialForce σ₀ G α √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2) * (p.2 / √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2)) +
      d2RadialForce σ₀ G α √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2) *
        (p.2 / √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2)) := by rfl

/-- Nonnegativity of `d22SurfaceDensity σ₀ α p` for $\alpha > 0$ and $\sigma_0 \ge 0$. -/
theorem d22SurfaceDensity_nonneg {σ₀ α : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ₀) (p : ℝ × ℝ) :
    0 ≤ d22SurfaceDensity σ₀ α p :=
  add_nonneg (d2SurfaceDensity_nonneg hα hσ (Real.sqrt_nonneg _))
    (d2SurfaceDensity_nonneg hα hσ (Real.sqrt_nonneg _))
/-- At $\alpha = 1/4$, `d22SurfaceDensity` vanishes outside $[-1/2, 1/2] \times [-1/4, 1/4]$. -/
theorem d22SurfaceDensity_eq_zero_of_not_mem_box {σ₀ : ℝ} {p : ℝ × ℝ}
    (hp : p ∉ Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 4 : ℝ) (1 / 4)) :
    d22SurfaceDensity σ₀ (1 / 4) p = 0 := by
  simp only [mem_prod, mem_Icc, not_and_or, not_le] at hp
  have h1 : (1 / 4 : ℝ) ≤ √((p.1 - 1 / 4) ^ 2 + p.2 ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rcases hp with (hx | hx) | (hy | hy) <;> nlinarith [sq_nonneg (p.1 - 1 / 4), sq_nonneg p.2]
  have h2 : (1 / 4 : ℝ) ≤ √((p.1 + 1 / 4) ^ 2 + p.2 ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rcases hp with (hx | hx) | (hy | hy) <;> nlinarith [sq_nonneg (p.1 + 1 / 4), sq_nonneg p.2]
  rw [d22SurfaceDensity_apply, d2SurfaceDensity_of_le h1, d2SurfaceDensity_of_le h2, add_zero]
/-- At $\alpha = 1/4$, `d22SurfaceDensity` vanishes outside $[-1, 1] \times [-1, 1]$. -/
theorem d22SurfaceDensity_eq_zero_of_not_mem_unitSquare {σ₀ : ℝ} {p : ℝ × ℝ}
    (hp : p ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    d22SurfaceDensity σ₀ (1 / 4) p = 0 :=
  d22SurfaceDensity_eq_zero_of_not_mem_box fun h ↦ hp
    ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
/-- Reflection symmetry of `d22SurfaceDensity` in $x$. -/
theorem d22SurfaceDensity_neg_fst (σ₀ α : ℝ) (p : ℝ × ℝ) :
    d22SurfaceDensity σ₀ α (-p.1, p.2) = d22SurfaceDensity σ₀ α p := by
  simp only [d22SurfaceDensity_apply]; rw [show (-p.1 - 1 / 4) ^ 2 = (p.1 + 1 / 4) ^ 2 by ring,
    show (-p.1 + 1 / 4) ^ 2 = (p.1 - 1 / 4) ^ 2 by ring, add_comm]
/-- Reflection symmetry of `d22SurfaceDensity` in $y$. -/
theorem d22SurfaceDensity_neg_snd (σ₀ α : ℝ) (p : ℝ × ℝ) :
    d22SurfaceDensity σ₀ α (p.1, -p.2) = d22SurfaceDensity σ₀ α p := by
  simp only [d22SurfaceDensity_apply, neg_sq]
/-- Non-axisymmetry of `d22SurfaceDensity` for $\sigma_0 \neq 0$ at $\alpha = 1/4$. -/
theorem d22SurfaceDensity_non_axisymmetric {σ₀ : ℝ} (hσ : σ₀ ≠ 0) :
    d22SurfaceDensity σ₀ (1 / 4) (1 / 4, 0) ≠ d22SurfaceDensity σ₀ (1 / 4) (0, 1 / 4) := by
  have h_axis : d22SurfaceDensity σ₀ (1 / 4) (1 / 4, 0) = σ₀ := by
    rw [d22SurfaceDensity_apply, show √(((1 / 4 : ℝ) - 1 / 4) ^ 2 + (0 : ℝ) ^ 2) = 0 by norm_num,
      d2SurfaceDensity_zero (by norm_num),
      d2SurfaceDensity_of_le (Real.le_sqrt_of_sq_le (by norm_num)), add_zero]
  have h_perp : d22SurfaceDensity σ₀ (1 / 4) (0, 1 / 4) = 0 := by
    rw [d22SurfaceDensity_apply, d2SurfaceDensity_of_le (Real.le_sqrt_of_sq_le (by norm_num)),
      d2SurfaceDensity_of_le (Real.le_sqrt_of_sq_le (by norm_num)), add_zero]
  rw [h_axis, h_perp]; exact hσ

private lemma sq_add_sq_pos_of_ne {x y x₀ : ℝ} (hne : (x, y) ≠ (x₀, 0)) :
    0 < (x - x₀) ^ 2 + y ^ 2 := by
  by_contra hle; push Not at hle
  exact hne (Prod.ext (sub_eq_zero.mp (by nlinarith [sq_nonneg (x - x₀), sq_nonneg y]))
    (by nlinarith [sq_nonneg (x - x₀), sq_nonneg y]))
private lemma hasDerivAt_shifted_d2Potential_x {σ₀ G α x₀ x y : ℝ} (hα : 0 < α)
    (hne : (x, y) ≠ (x₀, 0)) :
    HasDerivAt (fun t ↦ d2Potential σ₀ G α √((t - x₀) ^ 2 + y ^ 2))
      (-(d2RadialForce σ₀ G α √((x - x₀) ^ 2 + y ^ 2) *
        ((x - x₀) / √((x - x₀) ^ 2 + y ^ 2)))) x := by
  have hpos := sq_add_sq_pos_of_ne hne
  have hd_r : HasDerivAt (fun t ↦ √((t - x₀) ^ 2 + y ^ 2)) ((x - x₀) / √((x - x₀) ^ 2 + y ^ 2)) x :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp x
      ((((hasDerivAt_id' x).sub_const x₀).pow 2).add_const (y ^ 2))).congr_deriv
      (by push_cast; ring)
  exact ((hasDerivAt_d2Potential (σ₀ := σ₀) (G := G) hα _).comp x hd_r).congr_deriv (by ring)
private lemma hasDerivAt_shifted_d2Potential_y {σ₀ G α x₀ x y : ℝ} (hα : 0 < α)
    (hne : (x, y) ≠ (x₀, 0)) :
    HasDerivAt (fun t ↦ d2Potential σ₀ G α √((x - x₀) ^ 2 + t ^ 2))
      (-(d2RadialForce σ₀ G α √((x - x₀) ^ 2 + y ^ 2) * (y / √((x - x₀) ^ 2 + y ^ 2)))) y := by
  have hpos := sq_add_sq_pos_of_ne hne
  have hd_r : HasDerivAt (fun t ↦ √((x - x₀) ^ 2 + t ^ 2)) (y / √((x - x₀) ^ 2 + y ^ 2)) y :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp y
      ((hasDerivAt_const y ((x - x₀) ^ 2)).add ((hasDerivAt_id' y).pow 2))).congr_deriv
      (by push_cast; ring)
  exact ((hasDerivAt_d2Potential (σ₀ := σ₀) (G := G) hα _).comp y hd_r).congr_deriv (by ring)
/-- Exact $x$-partial potential-force gradient $\partial_x \Phi_{D_{2,2}} = -F_{x,D_{2,2}}$ away
from $(\pm 1/4, 0)$. -/
theorem hasDerivAt_d22Potential_x {σ₀ G α x y : ℝ} (hα : 0 < α)
    (h₁ : (x, y) ≠ (1 / 4, 0)) (h₂ : (x, y) ≠ (-1 / 4, 0)) :
    HasDerivAt (fun t ↦ d22Potential σ₀ G α (t, y)) (-d22ForceX σ₀ G α (x, y)) x := by
  have hd₁ := hasDerivAt_shifted_d2Potential_x (σ₀ := σ₀) (G := G) hα h₁
  have hd₂ : HasDerivAt (fun t ↦ d2Potential σ₀ G α √((t + 1 / 4) ^ 2 + y ^ 2))
      (-(d2RadialForce σ₀ G α √((x + 1 / 4) ^ 2 + y ^ 2) *
        ((x + 1 / 4) / √((x + 1 / 4) ^ 2 + y ^ 2)))) x :=
    ((hasDerivAt_shifted_d2Potential_x (σ₀ := σ₀) (G := G) hα h₂).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only; rw [show (t + 1 / 4) ^ 2 = (t - -1 / 4) ^ 2
        by ring])).congr_deriv (by rw [show x - -1 / 4 = x + 1 / 4 by ring])
  exact (hd₁.add hd₂).congr_deriv (by simp only [d22ForceX_apply]; ring)
/-- Exact $y$-partial potential-force gradient $\partial_y \Phi_{D_{2,2}} = -F_{y,D_{2,2}}$ away
from $(\pm 1/4, 0)$. -/
theorem hasDerivAt_d22Potential_y {σ₀ G α x y : ℝ} (hα : 0 < α)
    (h₁ : (x, y) ≠ (1 / 4, 0)) (h₂ : (x, y) ≠ (-1 / 4, 0)) :
    HasDerivAt (fun t ↦ d22Potential σ₀ G α (x, t)) (-d22ForceY σ₀ G α (x, y)) y := by
  have hd₁ := hasDerivAt_shifted_d2Potential_y (σ₀ := σ₀) (G := G) hα h₁
  have hd₂ : HasDerivAt (fun t ↦ d2Potential σ₀ G α √((x + 1 / 4) ^ 2 + t ^ 2))
      (-(d2RadialForce σ₀ G α √((x + 1 / 4) ^ 2 + y ^ 2) * (y / √((x + 1 / 4) ^ 2 + y ^ 2)))) y :=
    ((hasDerivAt_shifted_d2Potential_y (σ₀ := σ₀) (G := G) hα h₂).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only; rw [show (x + 1 / 4) ^ 2 = (x - -1 / 4) ^ 2
        by ring])).congr_deriv (by rw [show (x - -1 / 4) ^ 2 = (x + 1 / 4) ^ 2 by ring])
  exact (hd₁.add hd₂).congr_deriv (by simp only [d22ForceY_apply]; ring)

end SuperposedD22Disk

/-! ### Non-Axisymmetric Two-Arm Logarithmic Spiral Disk $\Sigma_{LS}$ -/

section LogarithmicSpiralDisk

/-- Surface density $\Sigma_{LS}(r, \theta) = e^{-2 r^2} (2 + \cos(2\theta + 16 r))$. -/
noncomputable def logSpiralDensity (r θ : ℝ) : ℝ := exp (-2 * r ^ 2) * (2 + cos (2 * θ + 16 * r))
theorem logSpiralDensity_def :
    logSpiralDensity = fun r θ ↦ exp (-2 * r ^ 2) * (2 + cos (2 * θ + 16 * r)) := by rfl
@[simp, grind =] theorem logSpiralDensity_apply (r θ : ℝ) :
    logSpiralDensity r θ = exp (-2 * r ^ 2) * (2 + cos (2 * θ + 16 * r)) := by rfl
/-- Gaussian lower envelope bound $e^{-2 r^2} \le \Sigma_{LS}(r, \theta)$. -/
theorem exp_le_logSpiralDensity (r θ : ℝ) : exp (-2 * r ^ 2) ≤ logSpiralDensity r θ := by
  rw [logSpiralDensity_apply]
  nlinarith [Real.exp_pos (-2 * r ^ 2), Real.neg_one_le_cos (2 * θ + 16 * r)]
/-- Gaussian upper envelope bound $\Sigma_{LS}(r, \theta) \le 3 e^{-2 r^2}$. -/
theorem logSpiralDensity_le_three_mul_exp (r θ : ℝ) :
    logSpiralDensity r θ ≤ 3 * exp (-2 * r ^ 2) := by
  rw [logSpiralDensity_apply]
  nlinarith [Real.exp_pos (-2 * r ^ 2), Real.cos_le_one (2 * θ + 16 * r)]
/-- Strict positivity $0 < \Sigma_{LS}(r, \theta)$ everywhere. -/
theorem logSpiralDensity_pos (r θ : ℝ) : 0 < logSpiralDensity r θ :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_le_logSpiralDensity r θ)
/-- Rapid Gaussian decay $\lim_{r \to \infty} \Sigma_{LS}(r, \theta) = 0$. -/
theorem tendsto_logSpiralDensity_atTop (θ : ℝ) :
    Tendsto (fun r ↦ logSpiralDensity r θ) atTop (𝓝 0) := by
  have hbot : Tendsto (fun r : ℝ ↦ -2 * r ^ 2) atTop atBot := by
    simpa [neg_mul] using
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) (tendsto_pow_atTop (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul 3)
    (fun r ↦ (logSpiralDensity_pos r θ).le) (fun r ↦ logSpiralDensity_le_three_mul_exp r θ)
/-- Two-arm $\pi$-periodicity $\Sigma_{LS}(r, \theta + \pi) = \Sigma_{LS}(r, \theta)$. -/
theorem logSpiralDensity_add_pi (r θ : ℝ) : logSpiralDensity r (θ + π) = logSpiralDensity r θ := by
  simp only [logSpiralDensity_apply, show 2 * (θ + π) + 16 * r = (2 * θ + 16 * r) + 2 * π by ring,
    Real.cos_add_two_pi]
/-- Genuine non-axisymmetry $\Sigma_{LS}(1, 0) \neq \Sigma_{LS}(1, \pi / 2)$. -/
theorem logSpiralDensity_non_axisymmetric : logSpiralDensity 1 0 ≠ logSpiralDensity 1 (π / 2) := by
  have hcos16_neg : cos 16 < 0 := by
    rw [show (16 : ℝ) = ((16 - 5 * π + π) + 2 * π) + 2 * π by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_pi]
    have hlo : 3.14 < π := Real.pi_gt_d2; have hhi : π < 3.15 := Real.pi_lt_d2
    linarith [Real.cos_pos_of_mem_Ioo (x := 16 - 5 * π) ⟨by linarith, by linarith⟩]
  simp only [logSpiralDensity_apply, mul_zero, zero_add, mul_one]
  rw [show 2 * (π / 2) + 16 = 16 + π by ring, Real.cos_add_pi]
  intro heq; nlinarith [Real.exp_pos (-2 * (1 : ℝ) ^ 2)]

end LogarithmicSpiralDisk

end Papers.arxiv_1210_1912
