module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorsten Prustel, Martin
   Meier-Schellersheim, "Note on an integral expression for the average lifetime of the bound
   state in 2D", arXiv:1210.1265 (v1), https://arxiv.org/abs/1210.1265. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.IsmailStieltjes
public import Papers.arxiv_1210_1265.Integrability
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Section 2 (Part 1): Twofold Laplace Transforms and Ismail's Stieltjes Identity

This module formalizes Eqs. `(2.1)`–`(2.3)` of Thorsten Prüstel and Martin Meier-Schellersheim,
*"Note on an integral expression for the average lifetime of the bound state in 2D"*,
`arXiv:1210.1265v1`, establishing the Tonelli/Fubini twofold Laplace-to-Stieltjes identity and
specializing `Real.besselK_div_sqrt_mul_besselK_add_one_eq_integral`,
`Real.representsLaplaceOnIoi_ismailStieltjes`, and `Real.integral_exp_neg_mul_ismail_laplace` to
the paper's prefactor conventions.

## Main declarations

* `Papers.arxiv_1210_1265.integrableOn_exp_neg_mul_of_integrableOn_div_add`,
  `Papers.arxiv_1210_1265.integral_exp_neg_mul_integral_exp_neg_mul`: Eq. `(2.1)`, proving that
  a twofold Laplace transform on `(0, ∞)` equals the Stieltjes transform
  `∫_0^∞ (g(ξ) / (x + ξ)) dξ`.
* `Papers.arxiv_1210_1265.integrableOn_ismail_stieltjes_kernel`,
  `Papers.arxiv_1210_1265.besselK_div_sqrt_mul_besselK_add_one_eq_paper_stieltjes`,
  `Papers.arxiv_1210_1265.ismail_laplace_inverse_identity`: Eqs. `(2.2)`–`(2.3)` for `ν ≥ -1`.

## Source correspondence

* `Integral_Pruestel.tex` (`arXiv:1210.1265v1`):
  * Eq. `(2.1)` (L148–150): `integrableOn_exp_neg_mul_of_integrableOn_div_add`,
    `integral_exp_neg_mul_integral_exp_neg_mul`.
  * Eqs. `(2.2)`–`(2.3)` (L154–159): `integrableOn_ismail_stieltjes_kernel`,
    `besselK_div_sqrt_mul_besselK_add_one_eq_paper_stieltjes`, `ismail_laplace_inverse_identity`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_1265

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real

/-! ### Eq. (2.1): Twofold Laplace transform equals Stieltjes transform -/

/-- If `g ξ / (x + ξ)` is integrable on `(0, ∞)` for some `x > 0`, then `exp (-(u * ξ)) * g ξ`
is integrable on `(0, ∞)` for every `u > 0`. -/
theorem integrableOn_exp_neg_mul_of_integrableOn_div_add {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hint : IntegrableOn (fun ξ : ℝ ↦ g ξ / (x + ξ)) (Ioi 0)) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun ξ : ℝ ↦ Real.exp (-(u * ξ)) * g ξ) (Ioi 0) := by
  have hg_aesm : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) := by
    have hmul : AEStronglyMeasurable (fun ξ : ℝ ↦ (x + ξ) * (g ξ / (x + ξ)))
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((continuous_const.add continuous_id).aestronglyMeasurable).mul hint.aestronglyMeasurable
    refine hmul.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
    have hpos : x + ξ ≠ 0 := (add_pos hx hξ).ne'
    field_simp [hpos]
  have hcexp : Continuous (fun ξ : ℝ ↦ Real.exp (-(u * ξ))) := by fun_prop
  have haesm : AEStronglyMeasurable (fun ξ : ℝ ↦ Real.exp (-(u * ξ)) * g ξ)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hcexp.aestronglyMeasurable.mul hg_aesm
  refine (hint.norm.const_mul (x + u⁻¹)).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
  have hsum_pos : 0 < x + ξ := add_pos hx hξ
  have hexp_le1 : Real.exp (-(u * ξ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu.le hξ.le))
  have hxi_exp : ξ * Real.exp (-(u * ξ)) ≤ u⁻¹ := by
    have hexp_ge : u * ξ ≤ Real.exp (u * ξ) := by linarith [Real.add_one_le_exp (u * ξ)]
    have hexp_inv : (Real.exp (u * ξ))⁻¹ ≤ (u * ξ)⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos _) (mul_pos hu hξ)).mpr hexp_ge
    rw [Real.exp_neg]
    calc ξ * (Real.exp (u * ξ))⁻¹ ≤ ξ * (u * ξ)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_inv hξ.le
      _ = u⁻¹ := by field_simp [hu.ne', hξ.ne']
  have hfactor : (x + ξ) * Real.exp (-(u * ξ)) ≤ x + u⁻¹ := by
    have hx_le : x * Real.exp (-(u * ξ)) ≤ x := mul_le_of_le_one_right hx.le hexp_le1
    linarith [show (x + ξ) * Real.exp (-(u * ξ)) =
      x * Real.exp (-(u * ξ)) + ξ * Real.exp (-(u * ξ)) by ring]
  have hnorm : |g ξ| / (x + ξ) = ‖g ξ / (x + ξ)‖ := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hsum_pos]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(u * ξ)) * |g ξ|
      = ((x + ξ) * Real.exp (-(u * ξ))) * (|g ξ| / (x + ξ)) := by
          field_simp [hsum_pos.ne']
    _ ≤ (x + u⁻¹) * (|g ξ| / (x + ξ)) := by gcongr
    _ = (x + u⁻¹) * ‖g ξ / (x + ξ)‖ := by rw [hnorm]

/-- **Eq. (2.1)**: a twofold Laplace transform on `(0, ∞)` equals the Stieltjes transform
`∫_0^∞ (g(ξ) / (x + ξ)) dξ` whenever `ξ ↦ g(ξ) / (x + ξ)` is integrable on `(0, ∞)` (`x > 0`). -/
theorem integral_exp_neg_mul_integral_exp_neg_mul {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hint : IntegrableOn (fun ξ : ℝ ↦ g ξ / (x + ξ)) (Ioi 0)) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) *
        ∫ ξ in Ioi (0 : ℝ), Real.exp (-(u * ξ)) * g ξ) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) *
        ∫ ξ in Ioi (0 : ℝ), Real.exp (-(u * ξ)) * g ξ) =
      ∫ ξ in Ioi (0 : ℝ), g ξ / (x + ξ) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(x * p.1)) * (Real.exp (-(p.1 * p.2)) * g p.2)
  have hg_aesm : AEStronglyMeasurable g μ₀ := by
    have hmul : AEStronglyMeasurable (fun ξ : ℝ ↦ (x + ξ) * (g ξ / (x + ξ))) μ₀ :=
      ((continuous_const.add continuous_id).aestronglyMeasurable).mul hint.aestronglyMeasurable
    refine hmul.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
    field_simp [(add_pos hx hξ).ne']
  have hF_aesm : AEStronglyMeasurable F (μ₀.prod μ₀) := by
    have hg_snd : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2) (μ₀.prod μ₀) :=
      hg_aesm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hc : Continuous (fun p : ℝ × ℝ ↦
        Real.exp (-(x * p.1)) * Real.exp (-(p.1 * p.2))) := by fun_prop
    refine (hc.aestronglyMeasurable.mul hg_snd).congr ?_
    filter_upwards with p
    dsimp [F]
    ring
  have hslice_int : ∀ᵐ ξ ∂μ₀, Integrable (fun u : ℝ ↦ F (u, ξ)) μ₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
    have hexp : Integrable (fun u : ℝ ↦ Real.exp (-((x + ξ) * u))) μ₀ := by
      have h0 := exp_neg_integrableOn_Ioi (0 : ℝ) (add_pos hx hξ)
      refine h0.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      ring
    refine (hexp.mul_const (g ξ)).congr (.of_forall fun u ↦ ?_)
    dsimp [F]
    calc Real.exp (-((x + ξ) * u)) * g ξ
        = Real.exp (-(x * u)) * Real.exp (-(u * ξ)) * g ξ := by
            rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (-(x * u)) * (Real.exp (-(u * ξ)) * g ξ) := by ring
  have hnorm_slice : ∀ᵐ ξ ∂μ₀, ∫ u, ‖F (u, ξ)‖ ∂μ₀ = ‖g ξ / (x + ξ)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
    have hsum : 0 < x + ξ := add_pos hx hξ
    have heq : (fun u : ℝ ↦ ‖F (u, ξ)‖) = fun u : ℝ ↦ |g ξ| * Real.exp (-((x + ξ) * u)) := by
      ext u
      dsimp [F]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-(x * u)) * (Real.exp (-(u * ξ)) * |g ξ|)
          = |g ξ| * (Real.exp (-(x * u)) * Real.exp (-(u * ξ))) := by ring
        _ = |g ξ| * Real.exp (-((x + ξ) * u)) := by
            rw [← Real.exp_add]; congr 2; ring
    rw [heq, integral_const_mul]
    have hI0 := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hsum
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at hI0
    rw [hI0, Real.norm_eq_abs, abs_div, abs_of_pos hsum]
    ring
  have hF_int : Integrable F (μ₀.prod μ₀) := by
    refine (integrable_prod_iff' hF_aesm).mpr ⟨hslice_int, ?_⟩
    exact hint.norm.congr (Filter.EventuallyEq.symm hnorm_slice)
  have hleft_eq : (fun u : ℝ ↦ Real.exp (-(x * u)) *
      ∫ ξ in Ioi (0 : ℝ), Real.exp (-(u * ξ)) * g ξ) = fun u : ℝ ↦ ∫ ξ, F (u, ξ) ∂μ₀ := by
    ext u
    dsimp [F]
    rw [← integral_const_mul]
  refine ⟨?_, ?_⟩
  · change Integrable (fun u : ℝ ↦ Real.exp (-(x * u)) *
      ∫ ξ in Ioi (0 : ℝ), Real.exp (-(u * ξ)) * g ξ) μ₀
    rw [hleft_eq]
    exact hF_int.integral_prod_left
  · calc (∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) *
            ∫ ξ in Ioi (0 : ℝ), Real.exp (-(u * ξ)) * g ξ)
        = ∫ u, ∫ ξ, F (u, ξ) ∂μ₀ ∂μ₀ := by rw [hleft_eq]
      _ = ∫ p, F p ∂(μ₀.prod μ₀) := (integral_prod F hF_int).symm
      _ = ∫ ξ, ∫ u, F (u, ξ) ∂μ₀ ∂μ₀ := integral_prod_symm F hF_int
      _ = ∫ ξ in Ioi (0 : ℝ), g ξ / (x + ξ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
          have hsum : 0 < x + ξ := add_pos hx hξ
          have heq : (fun u : ℝ ↦ F (u, ξ)) = fun u : ℝ ↦ g ξ * Real.exp (-((x + ξ) * u)) := by
            ext u
            dsimp [F]
            calc Real.exp (-(x * u)) * (Real.exp (-(u * ξ)) * g ξ)
                = g ξ * (Real.exp (-(x * u)) * Real.exp (-(u * ξ))) := by ring
              _ = g ξ * Real.exp (-((x + ξ) * u)) := by
                  rw [← Real.exp_add]; congr 2; ring
          rw [heq, integral_const_mul]
          have hI0 := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hsum
          simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at hI0
          rw [hI0]
          ring

/-! ### Eqs. (2.2)–(2.3): Ismail's Stieltjes and inverse Laplace identities -/

/-- Integrability of the Ismail Stieltjes integrand in Eq. `(2.2)` for `ν ≥ -1` and `x > 0`. -/
theorem integrableOn_ismail_stieltjes_kernel {ν : ℝ} (hν : -1 ≤ ν) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun ξ : ℝ ↦
      (ξ⁻¹ / (x + ξ)) *
        (Real.besselJ (ν + 1) (Real.sqrt ξ) ^ 2 + Real.besselY (ν + 1) (Real.sqrt ξ) ^ 2)⁻¹)
      (Ioi 0) := by
  have hi := (Real.integrableOn_ismailStieltjesDensity_div_add hν hx).const_mul (π ^ 2 / 2)
  refine hi.congr (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Real.ismailStieltjesDensity_def]
  field_simp [Real.pi_ne_zero]

/-- **Eq. (2.2)**: Ismail's Stieltjes representation for `ν ≥ -1` and `x > 0` with the explicit
prefactor `2 / π^2` from `Integral_Pruestel.tex`. -/
theorem besselK_div_sqrt_mul_besselK_add_one_eq_paper_stieltjes {ν : ℝ} (hν : -1 ≤ ν) {x : ℝ}
    (hx : 0 < x) :
    Real.besselK ν (Real.sqrt x) / (Real.sqrt x * Real.besselK (ν + 1) (Real.sqrt x)) =
      2 / π ^ 2 * ∫ ξ in Ioi (0 : ℝ),
        (ξ⁻¹ / (x + ξ)) *
          (Real.besselJ (ν + 1) (Real.sqrt ξ) ^ 2 +
            Real.besselY (ν + 1) (Real.sqrt ξ) ^ 2)⁻¹ := by
  rw [Real.besselK_div_sqrt_mul_besselK_add_one_eq_integral hν hx, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
  rw [Real.ismailStieltjesDensity_def]
  ring

/-- **Eq. (2.3)**: Ismail's Laplace / inverse-Laplace correspondence for `ν ≥ -1`, linking the
Laplace transform of `(2 / π^2) ξ⁻¹ (J_{ν+1}(√ξ)^2 + Y_{ν+1}(√ξ)^2)⁻¹` to
`K_ν(√x) / (√x K_{ν+1}(√x))`. -/
theorem ismail_laplace_inverse_identity {ν : ℝ} (hν : -1 ≤ ν) :
    let ψ : ℝ → ℝ := fun ξ ↦
      2 / π ^ 2 * ξ⁻¹ *
        (Real.besselJ (ν + 1) (Real.sqrt ξ) ^ 2 + Real.besselY (ν + 1) (Real.sqrt ξ) ^ 2)⁻¹
    let μ₀ : Measure ℝ≥0 :=
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ))).map
        Real.toNNReal
    let g : ℝ → ℝ := fun u ↦ ∫ ξ in Ioi (0 : ℝ), Real.exp (-(u * ξ)) * ψ ξ
    (∀ u : ℝ, 0 < u → IntegrableOn (fun ξ : ℝ ↦ Real.exp (-(u * ξ)) * ψ ξ) (Ioi 0)) ∧
      TauCeti.RepresentsLaplaceOnIoi μ₀ g ∧
      ∀ x : ℝ, 0 < x →
        IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) * g u) (Ioi 0) ∧
          Real.besselK ν (Real.sqrt x) / (Real.sqrt x * Real.besselK (ν + 1) (Real.sqrt x)) =
            ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * g u := by
  intro ψ μ₀ g
  have hψ_symm : Real.ismailStieltjesDensity ν = ψ := by
    ext ξ
    exact Real.ismailStieltjesDensity_def ν ξ
  have hlap := Real.representsLaplaceOnIoi_ismailStieltjes hν
  dsimp only at hlap
  rw [hψ_symm] at hlap
  refine ⟨hlap.1, hlap.2, fun x hx ↦ ?_⟩
  have h2 := Real.integral_exp_neg_mul_ismail_laplace hν hx
  dsimp only at h2
  rwa [hψ_symm] at h2

end Papers.arxiv_1210_1265
