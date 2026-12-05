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

public import Papers.arxiv_1206_3793.Model
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProductMeasure
public import PaperLib.Probability.Distributions.GaussianMixture.Basic

import TauCeti.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Gaussian Mixture Probability Law, Asymptotic Estimators, and Concentration Lemmas

Formalizes the probabilistic observation model `y_i = θ⋆ + ω_i⋆ η_i` and Appendix B
concentration lemmas (Lemmas B.1–B.3) of Fagnani, Fosson, and Ravazzi (`arXiv:1206.3793v1`),
proved under standard Lean axioms.
-/

public section
namespace Papers.arxiv_1206_3793
open Convexity Finset Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal Topology

private lemma twoCompVars_ne_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (i : Fin 2) :
    (![Real.toNNReal (α ^ 2), Real.toNNReal (β ^ 2)] : Fin 2 → ℝ≥0) i ≠ 0 := by
  fin_cases i
  · exact fun h0 ↦
      (pow_pos hα 2).ne' (by simpa [sq_nonneg α] using congrArg NNReal.toReal h0)
  · exact fun h0 ↦
      (pow_pos hβ 2).ne' (by simpa [sq_nonneg β] using congrArg NNReal.toReal h0)

/-- Marginal two-component Gaussian mixture measure `(1 - p) N(θ⋆, α^2) + p N(θ⋆, β^2)`
instantiated via `TauCeti.Probability.gaussianMixtureMeasure`. -/
noncomputable def gaussianMixtureMeasure (α β p θStar : ℝ) : Measure ℝ :=
  TauCeti.Probability.gaussianMixtureMeasure (twoCompSimplex p)
    (fun _ ↦ θStar) ![Real.toNNReal (α ^ 2), Real.toNNReal (β ^ 2)]

theorem gaussianMixtureMeasure_def (α β p θStar : ℝ) : gaussianMixtureMeasure α β p θStar =
    TauCeti.Probability.gaussianMixtureMeasure (twoCompSimplex p)
      (fun _ ↦ θStar) ![Real.toNNReal (α ^ 2), Real.toNNReal (β ^ 2)] := by rfl

theorem gaussianMixtureMeasure_eq_add {α β p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θStar : ℝ) :
    gaussianMixtureMeasure α β p θStar =
      (ENNReal.ofReal (1 - p)) • gaussianReal θStar (Real.toNNReal (α ^ 2)) +
        (ENNReal.ofReal p) • gaussianReal θStar (Real.toNNReal (β ^ 2)) := by
  rw [gaussianMixtureMeasure_def, TauCeti.Probability.gaussianMixtureMeasure_def, Fin.sum_univ_two]
  simp [← ENNReal.ofReal_coe_nnreal, twoCompSimplex_weights_zero hp0 hp1,
    twoCompSimplex_weights_one hp0 hp1]

theorem isProbabilityMeasure_gaussianMixtureMeasure (α β p θStar : ℝ) :
    IsProbabilityMeasure (gaussianMixtureMeasure α β p θStar) :=
  TauCeti.Probability.isProbabilityMeasure_gaussianMixtureMeasure (twoCompSimplex p)
    (fun _ ↦ θStar) ![Real.toNNReal (α ^ 2), Real.toNNReal (β ^ 2)]

theorem continuous_gaussianMixturePDF (α β p θStar : ℝ) :
    Continuous (gaussianMixturePDF α β p θStar) := by
  have hc (σ : ℝ) : Continuous (gaussianDensityAt θStar σ) := by
    rw [show gaussianDensityAt θStar σ = fun y ↦ (√(2 * π * (Real.toNNReal (σ ^ 2) : ℝ)))⁻¹ *
      Real.exp (-(y - θStar) ^ 2 / (2 * (Real.toNNReal (σ ^ 2) : ℝ))) from
        funext fun _ ↦ by rw [gaussianDensityAt_def, gaussianPDFReal_def]]; fun_prop
  have hpdf : gaussianMixturePDF α β p θStar = fun y ↦
      ((twoCompSimplex p).weights 0 : ℝ) * gaussianDensityAt θStar α y +
        ((twoCompSimplex p).weights 1 : ℝ) * gaussianDensityAt θStar β y := by
    ext y
    rw [gaussianMixturePDF_def, TauCeti.Probability.gaussianMixturePDFReal_def, Fin.sum_univ_two]
    simp [gaussianDensityAt_def]
  rw [hpdf]
  exact (continuous_const.mul (hc α)).add (continuous_const.mul (hc β))

theorem gaussianMixturePDF_nonneg (α β p θStar y : ℝ) :
    0 ≤ gaussianMixturePDF α β p θStar y := by
  rw [gaussianMixturePDF_def]
  exact TauCeti.Probability.gaussianMixturePDFReal_nonneg (twoCompSimplex p)
    (fun _ ↦ θStar) ![Real.toNNReal (α ^ 2), Real.toNNReal (β ^ 2)] y

theorem integrable_gaussianMixturePDF (α β p θStar : ℝ) :
    Integrable (gaussianMixturePDF α β p θStar) := by
  have hpdf : gaussianMixturePDF α β p θStar = fun y ↦
      ((twoCompSimplex p).weights 0 : ℝ) * gaussianPDFReal θStar (Real.toNNReal (α ^ 2)) y +
        ((twoCompSimplex p).weights 1 : ℝ) * gaussianPDFReal θStar (Real.toNNReal (β ^ 2)) y := by
    ext y
    rw [gaussianMixturePDF_def, TauCeti.Probability.gaussianMixturePDFReal_def, Fin.sum_univ_two]
    rfl
  rw [hpdf]
  exact ((integrable_gaussianPDFReal _ _).const_mul _).add
    ((integrable_gaussianPDFReal _ _).const_mul _)

theorem gaussianMixtureMeasure_eq_withDensity {α β p θStar : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    gaussianMixtureMeasure α β p θStar =
      volume.withDensity fun y ↦ ENNReal.ofReal (gaussianMixturePDF α β p θStar y) := by
  have hpdf : TauCeti.Probability.gaussianMixturePDF (twoCompSimplex p) (fun _ ↦ θStar)
      ![Real.toNNReal (α ^ 2), Real.toNNReal (β ^ 2)] =
      fun y ↦ ENNReal.ofReal (gaussianMixturePDF α β p θStar y) := by
    ext y
    rw [gaussianMixturePDF_def, TauCeti.Probability.gaussianMixturePDF_eq_ofReal]
  rw [gaussianMixtureMeasure_def, ← hpdf]
  exact TauCeti.Probability.gaussianMixtureMeasure_eq_withDensity
    (p := twoCompSimplex p) (m := fun _ ↦ θStar) fun i _ ↦ twoCompVars_ne_zero hα hβ i

theorem nullSingletonClass_gaussianMixtureMeasure {α β p θStar : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    NullSingletonClass (gaussianMixtureMeasure α β p θStar) :=
  TauCeti.Probability.nullSingletonClass_gaussianMixtureMeasure
    (p := twoCompSimplex p) (m := fun _ ↦ θStar) fun i _ ↦ twoCompVars_ne_zero hα hβ i

theorem gaussianMixtureMeasure_singleton {α β p θStar : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    gaussianMixtureMeasure α β p θStar {x} = 0 :=
  have := nullSingletonClass_gaussianMixtureMeasure (p := p) (θStar := θStar) hα hβ
  measure_singleton x

private lemma measure_add_smul_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c₁ c₂ : ℝ≥0∞) (μ₁ μ₂ : Measure α) {f : α → β} (hf : Measurable f) :
    (c₁ • μ₁ + c₂ • μ₂).map f = c₁ • μ₁.map f + c₂ • μ₂.map f := by
  ext s hs; simp only [Measure.map_apply hf hs, add_apply, smul_apply, smul_eq_mul]

theorem gaussianMixtureMeasure_map_sub_const (α β p θStar c : ℝ) :
    (gaussianMixtureMeasure α β p θStar).map (· - c) =
      gaussianMixtureMeasure α β p (θStar - c) := by
  rw [gaussianMixtureMeasure_def, TauCeti.Probability.gaussianMixtureMeasure_def,
    gaussianMixtureMeasure_def, TauCeti.Probability.gaussianMixtureMeasure_def,
    Fin.sum_univ_two, Fin.sum_univ_two, measure_add_smul_map _ _ _ _ (by fun_prop),
    gaussianReal_map_sub_const, gaussianReal_map_sub_const]

theorem gaussianMixtureMeasure_map_two_mul_sub (α β p θStar : ℝ) :
    (gaussianMixtureMeasure α β p θStar).map (2 * θStar - ·) =
      gaussianMixtureMeasure α β p θStar := by
  rw [gaussianMixtureMeasure_def, TauCeti.Probability.gaussianMixtureMeasure_def, Fin.sum_univ_two,
    measure_add_smul_map _ _ _ _ (by fun_prop), gaussianReal_map_const_sub,
    gaussianReal_map_const_sub, show 2 * θStar - θStar = θStar by ring]

theorem gaussianMixtureMeasure_zero_eq_gaussianScaleMixture {α β p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : gaussianMixtureMeasure α β p 0 = gaussianScaleMixture
      ((ENNReal.ofReal (1 - p)) • Measure.dirac α + (ENNReal.ofReal p) • Measure.dirac β) := by
  have hm : Measurable fun t : ℝ ↦ gaussianReal 0 (Real.toNNReal (t ^ 2)) :=
    measurable_gaussianReal.comp (measurable_const.prodMk (by fun_prop))
  ext s hs; simp only [gaussianScaleMixture_def, Measure.bind_apply hs hm.aemeasurable,
    lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    gaussianMixtureMeasure_eq_add hp0 hp1 0, add_apply, smul_apply, smul_eq_mul]

theorem isGaussianMixture_gaussianMixtureMeasure_zero {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsGaussianMixture (gaussianMixtureMeasure α β p 0) := by
  refine ⟨(ENNReal.ofReal (1 - p)) • Measure.dirac α + (ENNReal.ofReal p) • Measure.dirac β, ⟨?_⟩,
    by simp [not_le.mpr hα, not_le.mpr hβ],
    gaussianMixtureMeasure_zero_eq_gaussianScaleMixture hp0 hp1⟩
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

theorem gaussianMixtureMeasure_Ioo_ge_of_subset_Icc {α β p θStar A B : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hAB : A ≤ B) : ∃ m > 0, ∀ a b : ℝ, A ≤ a →
      b ≤ B → a ≤ b → m * (b - a) ≤ (gaussianMixtureMeasure α β p θStar (Set.Ioo a b)).toReal := by
  obtain ⟨y₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hAB)
    (continuous_gaussianMixturePDF α β p θStar).continuousOn
  refine ⟨gaussianMixturePDF α β p θStar y₀, gaussianMixturePDF_pos hα hβ hp0 hp1,
    fun a b ha hb hab ↦ ?_⟩
  rw [gaussianMixtureMeasure_eq_withDensity hα hβ, withDensity_apply _ isOpen_Ioo.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianMixturePDF α β p θStar).restrict
      (.of_forall fun _ ↦ gaussianMixturePDF_nonneg ..),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianMixturePDF_nonneg ..)]
  refine (?_ : _ = ∫ _y in Set.Ioo a b, gaussianMixturePDF α β p θStar y₀).trans_le
    (setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_gaussianMixturePDF α β p θStar).integrableOn isOpen_Ioo.measurableSet
      fun _ hy ↦ hmin ⟨ha.trans hy.1.le, hy.2.le.trans hb⟩)
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    smul_eq_mul, mul_comm]

theorem gaussianMixtureMeasure_Ioo_pos {α β p θStar : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a b : ℝ} (hab : a < b) :
    0 < (gaussianMixtureMeasure α β p θStar (Set.Ioo a b)).toReal := by
  obtain ⟨m, hm, hge⟩ := gaussianMixtureMeasure_Ioo_ge_of_subset_Icc (θStar := θStar)
    hα hβ hp0 hp1 hab.le
  exact (mul_pos hm (sub_pos.mpr hab)).trans_le (hge a b le_rfl le_rfl hab.le)

theorem integrable_gaussianMixtureMeasure_of {E : Type*} [NormedAddCommGroup E] {α β p θStar : ℝ}
    {f : ℝ → E} (hfα : Integrable f (gaussianReal θStar (Real.toNNReal (α ^ 2))))
    (hfβ : Integrable f (gaussianReal θStar (Real.toNNReal (β ^ 2)))) :
    Integrable f (gaussianMixtureMeasure α β p θStar) := by
  rw [gaussianMixtureMeasure_def]
  exact TauCeti.Probability.integrable_gaussianMixtureMeasure_iff.mpr fun i _ ↦ by
    fin_cases i <;> [exact hfα; exact hfβ]

theorem integral_gaussianMixtureMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β p θStar : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℝ → E}
    (hfα : Integrable f (gaussianReal θStar (Real.toNNReal (α ^ 2))))
    (hfβ : Integrable f (gaussianReal θStar (Real.toNNReal (β ^ 2)))) :
    ∫ x, f x ∂gaussianMixtureMeasure α β p θStar =
      (1 - p) • ∫ x, f x ∂gaussianReal θStar (Real.toNNReal (α ^ 2)) +
        p • ∫ x, f x ∂gaussianReal θStar (Real.toNNReal (β ^ 2)) := by
  rw [gaussianMixtureMeasure_def, TauCeti.Probability.integral_gaussianMixtureMeasure
    (TauCeti.Probability.integrable_gaussianMixtureMeasure_iff.mpr fun i _ ↦ by
      fin_cases i <;> [exact hfα; exact hfβ]), Fin.sum_univ_two]
  simp [twoCompSimplex_weights_zero hp0 hp1, twoCompSimplex_weights_one hp0 hp1]

theorem integrable_id_gaussianMixtureMeasure (α β p θStar : ℝ) :
    Integrable (fun y : ℝ ↦ y) (gaussianMixtureMeasure α β p θStar) := by
  rw [gaussianMixtureMeasure_def]
  simpa using TauCeti.Probability.integrable_pow_gaussianMixtureMeasure
    (twoCompSimplex p) (fun _ ↦ θStar) ![Real.toNNReal (α ^ 2), Real.toNNReal (β ^ 2)] 1

@[simp] theorem integral_id_gaussianMixtureMeasure (α β p θStar : ℝ) :
    ∫ y : ℝ, y ∂gaussianMixtureMeasure α β p θStar = θStar := by
  rw [gaussianMixtureMeasure_def, TauCeti.Probability.integral_id_gaussianMixtureMeasure,
    ← Finset.sum_mul]
  have htot : ∑ i : Fin 2, ((twoCompSimplex p).weights i : ℝ) = 1 := by
    exact_mod_cast (twoCompSimplex p).total_of_fintype
  rw [htot, one_mul]

theorem integrable_pow_gaussianMixtureMeasure (α β p θStar : ℝ) (k : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ k) (gaussianMixtureMeasure α β p θStar) := by
  rw [gaussianMixtureMeasure_def]
  exact TauCeti.Probability.integrable_pow_gaussianMixtureMeasure
    (twoCompSimplex p) (fun _ ↦ θStar) ![Real.toNNReal (α ^ 2), Real.toNNReal (β ^ 2)] k

theorem integrable_sq_gaussianMixtureMeasure (α β p θStar : ℝ) :
    Integrable (fun y : ℝ ↦ y ^ 2) (gaussianMixtureMeasure α β p θStar) :=
  integrable_pow_gaussianMixtureMeasure α β p θStar 2

theorem integrable_exp_mul_gaussianMixtureMeasure (α β p θStar t : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (t * y)) (gaussianMixtureMeasure α β p θStar) :=
  integrable_gaussianMixtureMeasure_of
    (integrable_exp_mul_gaussianReal t) (integrable_exp_mul_gaussianReal t)

theorem hasSubgaussianMGF_sub_thetaStar_gaussianMixtureMeasure {α β p θStar : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) : HasSubgaussianMGF (fun y ↦ y - θStar)
      (Real.toNNReal (β ^ 2)) (gaussianMixtureMeasure α β p θStar) where
  integrable_exp_mul t := (show (fun y ↦ Real.exp (t * (y - θStar))) =
    fun y ↦ Real.exp (-(t * θStar)) * Real.exp (t * y) from
      funext fun _ ↦ by rw [← Real.exp_add]; congr 1; ring) ▸
    (integrable_exp_mul_gaussianMixtureMeasure α β p θStar t).const_mul _
  mgf_le t := by
    rw [mgf]
    have hmap : ∫ y, Real.exp (t * (y - θStar)) ∂gaussianMixtureMeasure α β p θStar =
        ∫ z, Real.exp (t * z) ∂(gaussianMixtureMeasure α β p θStar).map (· - θStar) :=
      (integral_map (μ := gaussianMixtureMeasure α β p θStar) (f := fun z ↦ Real.exp (t * z))
        (φ := (· - θStar)) (by fun_prop) (by fun_prop)).symm
    rw [hmap, gaussianMixtureMeasure_map_sub_const, sub_self, gaussianMixtureMeasure_def,
      show ∫ z : ℝ, Real.exp (t * z) ∂_ = mgf id (TauCeti.Probability.gaussianMixtureMeasure
        (twoCompSimplex p) (fun _ ↦ (0 : ℝ))
        ![Real.toNNReal (α ^ 2), Real.toNNReal (β ^ 2)]) t from rfl,
      TauCeti.Probability.mgf_id_gaussianMixtureMeasure, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.coe_toNNReal _ (sq_nonneg α), Real.coe_toNNReal _ (sq_nonneg β), zero_mul, zero_add]
    have hw : ((twoCompSimplex p).weights 0 : ℝ) + ((twoCompSimplex p).weights 1 : ℝ) = 1 := by
      have htot : ∑ i : Fin 2, ((twoCompSimplex p).weights i : ℝ) = 1 := by
        exact_mod_cast (twoCompSimplex p).total_of_fintype
      simpa [Fin.sum_univ_two] using htot
    have h1 := NNReal.coe_nonneg ((twoCompSimplex p).weights 0)
    have h2 := NNReal.coe_nonneg ((twoCompSimplex p).weights 1)
    have hexp : Real.exp (α ^ 2 * t ^ 2 / 2) ≤ Real.exp (β ^ 2 * t ^ 2 / 2) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg t)) zero_le_two)
    calc ((twoCompSimplex p).weights 0 : ℝ) * Real.exp (α ^ 2 * t ^ 2 / 2) +
          ((twoCompSimplex p).weights 1 : ℝ) * Real.exp (β ^ 2 * t ^ 2 / 2)
      _ ≤ ((twoCompSimplex p).weights 0 : ℝ) * Real.exp (β ^ 2 * t ^ 2 / 2) +
            ((twoCompSimplex p).weights 1 : ℝ) * Real.exp (β ^ 2 * t ^ 2 / 2) := by gcongr
      _ = (((twoCompSimplex p).weights 0 : ℝ) + ((twoCompSimplex p).weights 1 : ℝ)) *
            Real.exp (β ^ 2 * t ^ 2 / 2) := by ring
      _ = Real.exp (β ^ 2 * t ^ 2 / 2) := by rw [hw, one_mul]

/-- Canonical countable i.i.d. product law `gaussianMixtureMeasure^{⊗ ℕ}` on `ℕ → ℝ`. -/
noncomputable def iidMixtureMeasure (α β p θStar : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ ↦ gaussianMixtureMeasure α β p θStar
theorem iidMixtureMeasure_def (α β p θStar : ℝ) : iidMixtureMeasure α β p θStar =
    Measure.infinitePi fun _ ↦ gaussianMixtureMeasure α β p θStar := by rfl
theorem isProbabilityMeasure_iidMixtureMeasure (α β p θStar : ℝ) :
    IsProbabilityMeasure (iidMixtureMeasure α β p θStar) := by
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  rw [iidMixtureMeasure_def]; infer_instance
theorem iIndepFun_eval_iidMixtureMeasure (α β p θStar : ℝ) :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) (iidMixtureMeasure α β p θStar) :=
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  TauCeti.Probability.iIndepFun_eval_infinitePi _
theorem identDistrib_eval_iidMixtureMeasure (α β p θStar : ℝ) (i j : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ ↦ ω i) (fun ω ↦ ω j)
      (iidMixtureMeasure α β p θStar) (iidMixtureMeasure α β p θStar) :=
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  MeasureTheory.Measure.identDistrib_eval_infinitePi _ i j
theorem hasLaw_eval_iidMixtureMeasure (α β p θStar : ℝ) (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω i) (gaussianMixtureMeasure α β p θStar)
      (iidMixtureMeasure α β p θStar) :=
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
/-- Finite-sample classification-weighted estimator `γ_N(x) = θ̂(ω̂(x))`. -/
noncomputable def gammaN (N : ℕ) (α β δ x : ℝ) (ω : ℕ → ℝ) : ℝ :=
  thetaHat (fun i : Fin N ↦ ω i.1) (omegaHat (fun i : Fin N ↦ ω i.1) α β δ x)
theorem gammaN_def (N : ℕ) (α β δ x : ℝ) (ω : ℕ → ℝ) : gammaN N α β δ x ω =
    thetaHat (fun i : Fin N ↦ ω i.1) (omegaHat (fun i : Fin N ↦ ω i.1) α β δ x) := by rfl
theorem gammaN_eq_div (N : ℕ) (hN : 1 ≤ N) (α β δ x : ℝ) (ω : ℕ → ℝ) : gammaN N α β δ x ω =
    ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ω i * (if |ω i - x| < δ then α⁻¹ ^ 2 else β⁻¹ ^ 2)) /
      ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, if |ω i - x| < δ then α⁻¹ ^ 2 else β⁻¹ ^ 2) := by
  have h1 : ∑ i : Fin N, ω i.1 / (omegaHat (fun j : Fin N ↦ ω j.1) α β δ x i) ^ 2 =
      ∑ i ∈ Finset.range N, ω i * (if |ω i - x| < δ then α⁻¹ ^ 2 else β⁻¹ ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [omegaHat_apply]; split_ifs <;> simp [div_eq_mul_inv, inv_pow]
  have h2 : ∑ i : Fin N, 1 / (omegaHat (fun j : Fin N ↦ ω j.1) α β δ x i) ^ 2 =
      ∑ i ∈ Finset.range N, (if |ω i - x| < δ then α⁻¹ ^ 2 else β⁻¹ ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [omegaHat_apply]; split_ifs <;> simp [one_div, inv_pow]
  rw [gammaN_def, thetaHat_def, h1, h2,
    mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]

/-- Population limit `γ_∞(x) = E[y_1 ω̂(x)_1^{-2}] / E[ω̂(x)_1^{-2}]`. -/
noncomputable def gammaInfty (α β p θStar δ x : ℝ) : ℝ :=
  (∫ t, t * (if |t - x| < δ then α⁻¹ ^ 2 else β⁻¹ ^ 2) ∂gaussianMixtureMeasure α β p θStar) /
    (∫ t, (if |t - x| < δ then α⁻¹ ^ 2 else β⁻¹ ^ 2) ∂gaussianMixtureMeasure α β p θStar)
theorem gammaInfty_def (α β p θStar δ x : ℝ) : gammaInfty α β p θStar δ x =
    (∫ t, t * (if |t - x| < δ then α⁻¹ ^ 2 else β⁻¹ ^ 2) ∂gaussianMixtureMeasure α β p θStar) /
      (∫ t, (if |t - x| < δ then α⁻¹ ^ 2 else β⁻¹ ^ 2)
        ∂gaussianMixtureMeasure α β p θStar) := by rfl
private noncomputable abbrev classWeight (α β δ x t : ℝ) : ℝ :=
  if |t - x| < δ then α⁻¹ ^ 2 else β⁻¹ ^ 2
private lemma measurable_weight (α β δ x : ℝ) : Measurable (classWeight α β δ x) :=
  Measurable.ite (isOpen_Iio.preimage (continuous_abs.comp
    (continuous_id.sub continuous_const))).measurableSet measurable_const measurable_const
private lemma weight_nonneg (α β δ x t : ℝ) : 0 ≤ classWeight α β δ x t := by
  dsimp [classWeight]; split_ifs <;> positivity
private lemma weight_bounds {α β δ x t : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    β⁻¹ ^ 2 ≤ classWeight α β δ x t ∧ classWeight α β δ x t ≤ α⁻¹ ^ 2 := by
  have hsq : β⁻¹ ^ 2 ≤ α⁻¹ ^ 2 := by nlinarith [inv_anti₀ hα hαβ, inv_pos.mpr (hα.trans_le hαβ)]
  dsimp [classWeight]; split_ifs <;> [exact ⟨hsq, le_rfl⟩; exact ⟨le_rfl, hsq⟩]
private lemma integrable_weight (α β p θStar δ x : ℝ) (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    Integrable (classWeight α β δ x) (gaussianMixtureMeasure α β p θStar) := by
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  refine (integrable_const (max (α⁻¹ ^ 2) (β⁻¹ ^ 2))).mono'
    (measurable_weight α β δ x).aestronglyMeasurable (.of_forall fun _ ↦ ?_)
  rw [Real.norm_of_nonneg (weight_nonneg _ _ _ _ _)]; dsimp [classWeight]
  split_ifs <;> first | exact le_max_left _ _ | exact le_max_right _ _
private lemma integrable_mul_weight (α β p θStar δ x : ℝ) :
    Integrable (fun t ↦ t * classWeight α β δ x t) (gaussianMixtureMeasure α β p θStar) := by
  refine ((integrable_id_gaussianMixtureMeasure α β p θStar).norm.const_mul
    (max (α⁻¹ ^ 2) (β⁻¹ ^ 2))).mono'
    (measurable_id.mul (measurable_weight α β δ x)).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (weight_nonneg _ _ _ _ _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg t); dsimp [classWeight]
  split_ifs <;> first | exact le_max_left _ _ | exact le_max_right _ _
private lemma integrable_sub_mul_weight (α β p θStar c δ x : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Integrable (fun t ↦ (t - c) * classWeight α β δ x t) (gaussianMixtureMeasure α β p θStar) :=
  (show (fun t ↦ (t - c) * classWeight α β δ x t) = fun t ↦ t * classWeight α β δ x t -
    c * classWeight α β δ x t from funext fun _ ↦ by ring) ▸
    (integrable_mul_weight α β p θStar δ x).sub
      ((integrable_weight α β p θStar δ x hp0 hp1).const_mul c)
private lemma integral_weight_bounds {α β p θStar δ x : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    β⁻¹ ^ 2 ≤ ∫ t, classWeight α β δ x t ∂gaussianMixtureMeasure α β p θStar ∧
      ∫ t, classWeight α β δ x t ∂gaussianMixtureMeasure α β p θStar ≤ α⁻¹ ^ 2 := by
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  have hint := integrable_weight α β p θStar δ x hp0 hp1
  exact ⟨by simpa using integral_mono (integrable_const _) hint fun _ ↦ (weight_bounds hα hαβ).1,
    by simpa using integral_mono hint (integrable_const _) fun _ ↦ (weight_bounds hα hαβ).2⟩
private lemma abs_integral_sub_thetaStar_mul_weight_le {α β p θStar δ x : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |∫ t, (t - θStar) * classWeight α β δ x t ∂gaussianMixtureMeasure α β p θStar| ≤
      α⁻¹ ^ 2 * ∫ t, |t - θStar| ∂gaussianMixtureMeasure α β p θStar := by
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  have h1 : |∫ t, (t - θStar) * classWeight α β δ x t ∂gaussianMixtureMeasure α β p θStar| ≤
      ∫ t, |(t - θStar) * classWeight α β δ x t| ∂gaussianMixtureMeasure α β p θStar := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun t ↦ (t - θStar) * classWeight α β δ x t)
  exact h1.trans ((integral_mono (integrable_sub_mul_weight α β p θStar θStar δ x hp0 hp1).abs
    (((integrable_id_gaussianMixtureMeasure α β p θStar).sub (integrable_const θStar)).abs.const_mul
      _) fun _ ↦ by
      rw [abs_mul, abs_of_nonneg (weight_nonneg _ _ _ _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (weight_bounds hα hαβ).2 (abs_nonneg _)).trans_eq
    (integral_const_mul _ _))
theorem gammaInfty_eq_thetaStar_add {α β p θStar δ x : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : gammaInfty α β p θStar δ x =
      θStar + (∫ t, (t - θStar) * (if |t - x| < δ then α⁻¹ ^ 2 else β⁻¹ ^ 2)
          ∂gaussianMixtureMeasure α β p θStar) /
        (∫ t, (if |t - x| < δ then α⁻¹ ^ 2 else β⁻¹ ^ 2) ∂gaussianMixtureMeasure α β p θStar) := by
  have hb_pos : 0 < ∫ t, classWeight α β δ x t ∂gaussianMixtureMeasure α β p θStar :=
    lt_of_lt_of_le (inv_pos.mpr (hα.trans_le hαβ) |> fun h ↦ pow_pos h 2)
      (integral_weight_bounds hα hαβ hp0 hp1).1
  rw [gammaInfty_def]; change _ = θStar +
    (∫ t, (t - θStar) * classWeight α β δ x t ∂gaussianMixtureMeasure α β p θStar) /
      (∫ t, classWeight α β δ x t ∂gaussianMixtureMeasure α β p θStar)
  rw [show (fun t ↦ (t - θStar) * classWeight α β δ x t) = fun t ↦
      t * classWeight α β δ x t - θStar * classWeight α β δ x t from funext fun _ ↦ by ring,
    integral_sub (integrable_mul_weight α β p θStar δ x)
      ((integrable_weight α β p θStar δ x hp0 hp1).const_mul θStar),
    integral_const_mul, sub_div, mul_div_cancel_right₀ _ hb_pos.ne']; ring
theorem abs_gammaInfty_sub_thetaStar_le {α β p θStar δ x : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : |gammaInfty α β p θStar δ x - θStar| ≤
      (β ^ 2 / α ^ 2) * ∫ t, |t - θStar| ∂gaussianMixtureMeasure α β p θStar := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hb := integral_weight_bounds (θStar := θStar) (δ := δ) (x := x) hα hαβ hp0 hp1
  rw [gammaInfty_eq_thetaStar_add hα hαβ hp0 hp1, add_sub_cancel_left, abs_div,
    abs_of_pos (lt_of_lt_of_le (by positivity) hb.1)]
  exact (div_le_div₀ (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _))
    (abs_integral_sub_thetaStar_mul_weight_le hα hαβ hp0 hp1) (by positivity) hb.1).trans_eq
    (by field_simp [hα.ne', hβ.ne'])
theorem continuous_gammaInfty {α β p θStar δ : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Continuous (gammaInfty α β p θStar δ) := by
  set μ := gaussianMixtureMeasure α β p θStar; have hβ : 0 < β := hα.trans_le hαβ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  have : NullSingletonClass μ := nullSingletonClass_gaussianMixtureMeasure hα hβ
  have hcont_int (g : ℝ → ℝ) (hg : Measurable g) (hg_int : Integrable (fun t ↦ |g t|) μ) :
      Continuous fun x ↦ ∫ t, g t * classWeight α β δ x t ∂μ := by
    refine continuous_iff_seqContinuous.mpr fun u x₀ hu ↦
      tendsto_integral_of_dominated_convergence (fun t ↦ α⁻¹ ^ 2 * |g t|)
        (fun n ↦ (hg.mul (measurable_weight α β δ (u n))).aestronglyMeasurable)
        (hg_int.const_mul _) (fun _ ↦ .of_forall fun _ ↦ ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (weight_nonneg _ _ _ _ _), mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (weight_bounds hα hαβ).2 (abs_nonneg _)
    · filter_upwards [show ∀ᵐ t ∂μ, t ≠ x₀ - δ by simp [ae_iff, measure_singleton],
        show ∀ᵐ t ∂μ, t ≠ x₀ + δ by simp [ae_iff, measure_singleton]] with t ht1 ht2
      have hne : |t - x₀| ≠ δ := fun heq ↦ by
        rcases le_or_gt 0 (t - x₀) with h0 | h0 <;>
          [rw [abs_of_nonneg h0] at heq; rw [abs_of_neg h0] at heq] <;>
          [exact ht2 (by linarith); exact ht1 (by linarith)]
      have hconv : Tendsto (fun n ↦ |t - u n|) atTop (𝓝 |t - x₀|) :=
        (continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hu
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> refine tendsto_const_nhds.congr' ?_
      · filter_upwards [hconv.eventually (isOpen_Iio.mem_nhds hlt)] with _ hn
        simp [classWeight, hn, hlt]
      · filter_upwards [hconv.eventually (isOpen_Ioi.mem_nhds hgt)] with _ hn
        simp [classWeight, hn.not_gt, hgt.not_gt]
  exact (hcont_int id measurable_id (integrable_id_gaussianMixtureMeasure α β p θStar).abs).div
    (by simpa using hcont_int (fun _ ↦ 1) measurable_const (by simp)) fun _ ↦
      (lt_of_lt_of_le (by positivity) (integral_weight_bounds hα hαβ hp0 hp1).1).ne'
theorem tendsto_gammaN_ae {α β p θStar δ x : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : ∀ᵐ ω ∂iidMixtureMeasure α β p θStar,
      Tendsto (fun N : ℕ ↦ gammaN N α β δ x ω) atTop (𝓝 (gammaInfty α β p θStar δ x)) := by
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  have hβ : 0 < β := hα.trans_le hαβ; set μ := gaussianMixtureMeasure α β p θStar
  have hden_ne : ∫ t, classWeight α β δ x t ∂μ ≠ 0 :=
    (lt_of_lt_of_le (by positivity) (integral_weight_bounds hα hαβ hp0 hp1).1).ne'
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi μ (integrable_mul_weight ..),
    TauCeti.Probability.strong_law_ae_infinitePi μ (integrable_weight α β p θStar δ x hp0 hp1)]
    with ω hω₁ hω₂
  have hdiv := hω₁.div hω₂ hden_ne; simp only [smul_eq_mul] at hdiv
  exact hdiv.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN; exact
    (gammaN_eq_div N hN α β δ x ω).symm)
private lemma hasSubgaussianMGF_of_abs_le_abs_add_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W Z : Ω → ℝ} {v : ℝ≥0} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hW_meas : Measurable W) (hW_zero : ∫ ω, W ω ∂μ = 0) (hZ : HasSubgaussianMGF Z v μ)
    (hdom : ∀ ω, |W ω| ≤ |Z ω| + c₀) : HasSubgaussianMGF W
      ⟨max (2 + 2 * c₀ + v) (8 * Real.exp (2 * c₀ + 2 * v)),
        le_max_of_le_right (by positivity)⟩ μ := by
  have hint_exp_abs (r : ℝ) (hr : 0 ≤ r) : Integrable (fun ω ↦ Real.exp (r * |W ω|)) μ ∧
      ∫ ω, Real.exp (r * |W ω|) ∂μ ≤ 2 * Real.exp (r * c₀ + (v : ℝ) * r ^ 2 / 2) := by
    have hZ_sum := (hZ.integrable_exp_mul r).add (hZ.integrable_exp_mul (-r))
    have hpt (ω : Ω) : Real.exp (r * |W ω|) ≤
        Real.exp (r * c₀) * (Real.exp (r * Z ω) + Real.exp ((-r) * Z ω)) := by
      have h2 : Real.exp (r * |Z ω|) ≤ Real.exp (r * Z ω) + Real.exp ((-r) * Z ω) := by
        rcases le_or_gt 0 (Z ω) with h | h <;> [rw [abs_of_nonneg h];
          rw [abs_of_neg h, mul_neg, ← neg_mul]] <;>
          [linarith [Real.exp_pos ((-r) * Z ω)]; linarith [Real.exp_pos (r * Z ω)]]
      exact (show Real.exp (r * |W ω|) ≤ Real.exp (r * c₀) * Real.exp (r * |Z ω|) by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hdom ω])).trans
        (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))
    have hint : Integrable (fun ω ↦ Real.exp (r * |W ω|)) μ :=
      (hZ_sum.const_mul (Real.exp (r * c₀))).mono' (by fun_prop)
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt ω)
    have hmono := integral_mono hint (hZ_sum.const_mul _) hpt; simp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add (hZ.integrable_exp_mul r) (hZ.integrable_exp_mul (-r))]
      at hmono; have h2 : ∫ ω, Real.exp ((-r) * Z ω) ∂μ ≤ Real.exp ((v : ℝ) * r ^ 2 / 2) := by
      simpa [mgf, neg_sq] using hZ.mgf_le (-r)
    exact ⟨hint, hmono.trans ((mul_le_mul_of_nonneg_left (add_le_add (hZ.mgf_le r) h2)
      (Real.exp_nonneg _)).trans_eq (by rw [Real.exp_add]; ring))⟩
  have hint_t (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * W ω)) μ :=
    (hint_exp_abs |t| (abs_nonneg t)).1.mono' (by fun_prop) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul t (W ω))))
  have hint_W : Integrable W μ := (hint_exp_abs 1 zero_le_one).1.mono' hW_meas.aestronglyMeasurable
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, one_mul]; linarith [Real.add_one_le_exp |W ω|])
  refine ⟨hint_t, fun t ↦ ?_⟩; rcases le_or_gt |t| 1 with ht | ht
  · set C₁ : ℝ := 4 * Real.exp (2 * c₀ + 2 * (v : ℝ))
    have hM2 : ∫ ω, Real.exp (2 * |W ω|) ∂μ ≤ 2 * Real.exp (2 * c₀ + 2 * (v : ℝ)) := by
      simpa only [show (v : ℝ) * 2 ^ 2 / 2 = 2 * (v : ℝ) by ring] using
        (hint_exp_abs 2 zero_le_two).2
    have hpt (ω : Ω) : Real.exp (t * W ω) ≤ 1 + t * W ω + 2 * t ^ 2 * Real.exp (2 * |W ω|) := by
      have hexp (u : ℝ) : Real.exp u ≤ 1 + u + u ^ 2 * Real.exp |u| := by
        rcases le_or_gt |u| 1 with h | h
        · linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2,
            le_mul_of_one_le_right (sq_nonneg u) (Real.one_le_exp (abs_nonneg u))]
        · rcases le_or_gt 0 u with hu | hu
          · rw [abs_of_nonneg hu]
            linarith [le_mul_of_one_le_left (exp_nonneg u) (by nlinarith [sq_abs u] : 1 ≤ u ^ 2)]
          · linarith [Real.exp_le_one_iff.mpr hu.le, show -u ≤ u ^ 2 * Real.exp |u| by
              rw [← abs_of_neg hu, ← sq_abs u]; nlinarith [abs_nonneg u, Real.add_one_le_exp |u|]]
      have h2 : (W ω) ^ 2 ≤ 2 * Real.exp |W ω| := by
        have hs := Real.sum_le_exp_of_nonneg (abs_nonneg (W ω)) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
          zero_add] at hs; rw [← sq_abs (W ω)]; linarith [abs_nonneg (W ω)]
      have h3 : Real.exp |t * W ω| ≤ Real.exp |W ω| := by
        rw [abs_mul]; exact Real.exp_le_exp.mpr (mul_le_of_le_one_left (abs_nonneg _) ht)
      have h4 : (t * W ω) ^ 2 * Real.exp |t * W ω| ≤ 2 * t ^ 2 * Real.exp (2 * |W ω|) := by
        rw [show (t * W ω) ^ 2 = t ^ 2 * W ω ^ 2 by ring, mul_assoc,
          show 2 * |W ω| = |W ω| + |W ω| by ring, Real.exp_add]
        nlinarith [mul_le_mul h2 h3 (Real.exp_nonneg _) (by positivity), sq_nonneg t]
      linarith [hexp (t * W ω)]
    have hint12 : Integrable (fun ω ↦ 1 + t * W ω) μ :=
      (integrable_const 1).add (hint_W.const_mul t)
    have hmono := integral_mono (hint_t t)
      (hint12.add ((hint_exp_abs 2 zero_le_two).1.const_mul (2 * t ^ 2))) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hint12 ((hint_exp_abs 2 zero_le_two).1.const_mul (2 * t ^ 2)),
      integral_add (integrable_const (1 : ℝ)) (hint_W.const_mul t), integral_const, probReal_univ,
      one_smul, integral_const_mul, hW_zero, mul_zero, add_zero, integral_const_mul] at hmono
    have hle1 : mgf W μ t ≤ Real.exp (C₁ * t ^ 2) :=
      (show ∫ ω, Real.exp (t * W ω) ∂μ ≤ 1 + C₁ * t ^ 2 by
        dsimp [C₁]; nlinarith [sq_nonneg t]).trans (by linarith [Real.add_one_le_exp (C₁ * t ^ 2)])
    have hC₁_le : 2 * C₁ ≤ max (2 + 2 * c₀ + (v : ℝ)) (8 * Real.exp (2 * c₀ + 2 * v)) :=
      (show 2 * C₁ = 8 * Real.exp (2 * c₀ + 2 * v) by dsimp [C₁]; ring).trans_le (le_max_right _ _)
    exact hle1.trans (Real.exp_le_exp.mpr ((show C₁ * t ^ 2 = (2 * C₁) * t ^ 2 / 2 by ring).trans_le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁_le (sq_nonneg t)) zero_le_two)))
  · have hle_mgf : mgf W μ t ≤ 2 * Real.exp (|t| * c₀ + (v : ℝ) * t ^ 2 / 2) := by
      have hmono := integral_mono (hint_t t) (hint_exp_abs |t| (abs_nonneg t)).1 fun ω ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul t (W ω)))
      simpa only [mgf, sq_abs] using hmono.trans (hint_exp_abs |t| (abs_nonneg t)).2
    have h2 : (2 : ℝ) ≤ Real.exp (t ^ 2) := by
      linarith [Real.add_one_le_exp (t ^ 2), show 1 ≤ t ^ 2 by nlinarith [ht, sq_abs t]]
    have htc₀ : |t| * c₀ ≤ c₀ * t ^ 2 := by nlinarith [show |t| ≤ t ^ 2 by nlinarith [ht, sq_abs t]]
    have hprod := hle_mgf.trans (mul_le_mul h2 (Real.exp_le_exp.mpr (add_le_add_left htc₀ _))
      (Real.exp_nonneg _) (by positivity))
    rw [← Real.exp_add, show t ^ 2 + (c₀ * t ^ 2 + (v : ℝ) * t ^ 2 / 2) =
      (2 + 2 * c₀ + (v : ℝ)) * t ^ 2 / 2 by ring] at hprod
    exact hprod.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t)) zero_le_two))
private lemma prob_abs_avg_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) {K : ℝ≥0} (hK : 0 < (K : ℝ))
    (hsubG : ∀ i : ℕ, HasSubgaussianMGF (X i) K P) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) :
    P.real {ω | ε ≤ |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω|} ≤
      2 * (Real.exp (-ε ^ 2 / (2 * (K : ℝ)))) ^ N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub : {ω : Ω | ε ≤ |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω|} ⊆
      {ω | (N : ℝ) * ε ≤ ∑ i ∈ Finset.range N, X i ω} ∪
        {ω | (N : ℝ) * ε ≤ ∑ i ∈ Finset.range N, (-X i ω)} := fun _ hω ↦ by
    dsimp only [Set.mem_ofPred_eq] at hω
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos), inv_mul_eq_div, le_div_iff₀' hN_pos] at hω
    exact (le_abs.mp hω).imp id fun h ↦ by simpa [Finset.sum_neg_distrib] using h
  have hind_neg : iIndepFun (fun i ω ↦ -X i ω) P :=
    hind.comp (fun _ ↦ (-·)) (fun _ ↦ measurable_neg)
  have hb1 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind (n := N)
    (fun i _ ↦ hsubG i) (mul_nonneg hN_pos.le hε.le)
  have hb2 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind_neg (n := N)
    (fun i _ ↦ (hsubG i).neg) (mul_nonneg hN_pos.le hε.le)
  have hexp : Real.exp (-((N : ℝ) * ε) ^ 2 / (2 * N * (K : ℝ))) =
      (Real.exp (-ε ^ 2 / (2 * (K : ℝ)))) ^ N := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hN_pos.ne', hK.ne']
  rw [hexp] at hb1 hb2
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
private lemma exists_prob_le_two_pow_of_le_four_pow {q₀ : ℝ} (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1) :
    ∃ q ∈ Set.Ico (0 : ℝ) 1, ∀ (N : ℕ) (p_N : ℝ), 1 ≤ N → p_N ≤ 1 → p_N ≤ 4 * q₀ ^ N →
      p_N ≤ 2 * q ^ N := by
  let r : ℝ := (1 + q₀) / 2; have hr_pos : 0 < r := by dsimp [r]; linarith
  have hqr_lt : q₀ / r < 1 := (div_lt_one hr_pos).mpr (by dsimp [r]; linarith)
  have hqr_nn : 0 ≤ q₀ / r := div_nonneg hq₀_pos.le hr_pos.le
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one hqr_nn
    hqr_lt).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let N₀ : ℕ := max M 1; have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (le_max_right M 1)
  let q : ℝ := max r ((2 : ℝ) ^ (-(N₀ : ℝ)⁻¹))
  refine ⟨q, ⟨le_max_of_le_left hr_pos.le, max_lt (by dsimp [r]; linarith)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (inv_pos.mpr hN₀_pos)))⟩,
    fun N p_N _ hp1 hp4 ↦ ?_⟩; by_cases hN : N < N₀
  · have h1 := pow_le_pow_left₀ (by positivity) (le_max_right r ((2 : ℝ) ^ (-(N₀ : ℝ)⁻¹))) N
    have h2 : ((2 : ℝ) ^ (-(N₀ : ℝ)⁻¹)) ^ N = (2 : ℝ) ^ (-(N : ℝ) / N₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h4 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(N : ℝ) / N₀) := (show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by
      norm_num).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by rw [neg_le, neg_div, neg_neg, div_le_one hN₀_pos]; exact_mod_cast hN.le))
    linarith [h4.trans (h2 ▸ h1)]
  · have hqr_pow : (q₀ / r) ^ N ≤ 1 / 2 :=
      (pow_le_pow_of_le_one hqr_nn hqr_lt.le (not_lt.mp hN)).trans (hM N₀ (le_max_left M 1)).le
    have h4' : p_N ≤ 4 * ((q₀ / r) ^ N * r ^ N) := by
      rwa [div_pow, div_mul_cancel₀ _ (pow_ne_zero N hr_pos.ne')]
    exact (show p_N ≤ 2 * r ^ N by nlinarith [pow_nonneg hr_pos.le N]).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le (le_max_left _ _) N) zero_le_two)
/-- **Lemma 1** (uniform concentration): for every `ε > 0`, there is `q ∈ [0, 1)`
independent of `x` and `N` such that `P(|γ_N(x) - γ_∞(x)| > ε) ≤ 2 q^N` for all `N ≥ 1`. -/
theorem lemma1_prob_bound {α β p θStar δ : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 < ε) : ∃ q ∈ Set.Ico (0 : ℝ) 1, ∀ (N : ℕ) (x : ℝ), 1 ≤ N →
      (iidMixtureMeasure α β p θStar).real
        {ω | ε < |gammaN N α β δ x ω - gammaInfty α β p θStar δ x|} ≤ 2 * q ^ N := by
  set μ := gaussianMixtureMeasure α β p θStar; set P := iidMixtureMeasure α β p θStar
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  have : IsProbabilityMeasure P := isProbabilityMeasure_iidMixtureMeasure α β p θStar
  have hβ : 0 < β := hα.trans_le hαβ; set M₁ : ℝ := ∫ t, |t - θStar| ∂μ
  have hM₁_nn : 0 ≤ M₁ := integral_nonneg fun _ ↦ abs_nonneg _
  set ε₁ : ℝ := ε / (2 * β ^ 4 * α⁻¹ ^ 2); set ε₂ : ℝ := ε / (2 * β ^ 4 * α⁻¹ ^ 2 * (M₁ + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₂_pos : 0 < ε₂ := by positivity
  set vZ : ℝ≥0 := ⟨(α⁻¹ ^ 2) ^ 2, sq_nonneg _⟩ * Real.toNNReal (β ^ 2); set c₀ : ℝ := α⁻¹ ^ 2 * M₁
  set K₁ : ℝ≥0 :=
    ⟨max (2 + 2 * c₀ + vZ) (8 * Real.exp (2 * c₀ + 2 * vZ)), le_max_of_le_right (by positivity)⟩
  have hK₁_pos : (0 : ℝ) < K₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set K₂ : ℝ≥0 := (‖α⁻¹ ^ 2 - β⁻¹ ^ 2‖₊ / 2) ^ 2 + 1
  have hK₂_pos : (0 : ℝ) < K₂ := by push_cast [K₂]; positivity
  set q₀ : ℝ := max (Real.exp (-ε₁ ^ 2 / (2 * (K₁ : ℝ)))) (Real.exp (-ε₂ ^ 2 / (2 * (K₂ : ℝ))))
  obtain ⟨q, hq, hq_trick⟩ := exists_prob_le_two_pow_of_le_four_pow
    (lt_max_of_lt_left (Real.exp_pos _)) (max_lt (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (sq_pos_of_pos hε₁_pos)) (mul_pos zero_lt_two hK₁_pos)))
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
        (neg_lt_zero.mpr (sq_pos_of_pos hε₂_pos)) (mul_pos zero_lt_two hK₂_pos))))
  refine ⟨q, hq, fun N x hN ↦ ?_⟩; set w : ℝ → ℝ := classWeight α β δ x
  set b : ℝ := ∫ t, w t ∂μ; set a : ℝ := ∫ t, (t - θStar) * w t ∂μ
  have hb_bounds := integral_weight_bounds (θStar := θStar) (δ := δ) (x := x) hα hαβ hp0 hp1
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_bounds.1
  have ha_le : |a| ≤ c₀ := abs_integral_sub_thetaStar_mul_weight_le hα hαβ hp0 hp1
  let W : ℝ → ℝ := fun t ↦ (t - θStar) * w t - a; let V : ℝ → ℝ := fun t ↦ w t - b
  have hW_meas : Measurable W :=
    ((measurable_id.sub measurable_const).mul (measurable_weight α β δ x)).sub measurable_const
  have hV_meas : Measurable V := (measurable_weight α β δ x).sub measurable_const
  have hW_subG_μ : HasSubgaussianMGF W K₁ μ := by
    refine hasSubgaussianMGF_of_abs_le_abs_add_const (by positivity) hW_meas ?_
      ((hasSubgaussianMGF_sub_thetaStar_gaussianMixtureMeasure hα.le hαβ).const_mul
        (α⁻¹ ^ 2)) fun t ↦ ?_
    · rw [integral_sub (integrable_sub_mul_weight α β p θStar θStar δ x hp0 hp1)
        (integrable_const a), integral_const, probReal_univ, one_smul, sub_self]
    · refine (abs_sub _ _).trans ((?_ : _ ≤ α⁻¹ ^ 2 * |t - θStar| + c₀).trans_eq
        (by rw [abs_mul, abs_of_nonneg (sq_nonneg α⁻¹)]))
      gcongr; rw [abs_mul, abs_of_nonneg (weight_nonneg _ _ _ _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (weight_bounds hα hαβ).2 (abs_nonneg _)
  have hV_subG_μ : HasSubgaussianMGF V K₂ μ := by
    have hV0 := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := w)
      (measurable_weight α β δ x).aemeasurable (.of_forall fun _ ↦ weight_bounds hα hαβ)
    exact ⟨hV0.integrable_exp_mul, fun t ↦ (hV0.mgf_le t).trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (by simp [K₂])) (sq_nonneg t)) zero_le_two))⟩
  have hsub_map {f : ℝ → ℝ} {K : ℝ≥0} (hf : HasSubgaussianMGF f K μ) (i : ℕ) :
      HasSubgaussianMGF (fun ω : ℕ → ℝ ↦ f (ω i)) K P := by
    change HasSubgaussianMGF (f ∘ fun ω : ℕ → ℝ ↦ ω i) K P
    exact HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable
      ((hasLaw_eval_iidMixtureMeasure α β p θStar i).map_eq.symm ▸ hf)
  have hP_W := prob_abs_avg_ge_le ((iIndepFun_eval_iidMixtureMeasure α β p θStar).comp
    (fun _ ↦ W) (fun _ ↦ hW_meas)) hK₁_pos (hsub_map hW_subG_μ) hε₁_pos hN
  have hP_V := prob_abs_avg_ge_le ((iIndepFun_eval_iidMixtureMeasure α β p θStar).comp
    (fun _ ↦ V) (fun _ ↦ hV_meas)) hK₂_pos (hsub_map hV_subG_μ) hε₂_pos hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hset_sub : {ω : ℕ → ℝ | ε < |gammaN N α β δ x ω - gammaInfty α β p θStar δ x|} ⊆
      {ω | ε₁ ≤ |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, W (ω i)|} ∪
        {ω | ε₂ ≤ |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, V (ω i)|} := fun ω hω ↦ by
    by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, Set.mem_ofPred_eq, not_le] at hnot
    set A := (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (ω i - θStar) * w (ω i)
    set B := (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, w (ω i)
    have hB_ge : β⁻¹ ^ 2 ≤ B := (show β⁻¹ ^ 2 = (N : ℝ)⁻¹ * ∑ _i ∈ Finset.range N, β⁻¹ ^ 2 by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hN_pos.ne', one_mul]).trans_le
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ (weight_bounds hα hαβ).1)
        (inv_nonneg.mpr hN_pos.le))
    have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_ge
    have hW_eq : (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, W (ω i) = A - a := by
      simp only [W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul, A]
    have hV_eq : (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, V (ω i) = B - b := by
      simp only [V, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul, B]
    have hgN_sub : gammaN N α β δ x ω - θStar = A / B := by
      rw [gammaN_eq_div N hN α β δ x ω]
      have hnum : (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ω i * w (ω i) = θStar * B + A := by
        simp only [A, B, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      change ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ω i * w (ω i)) / B - θStar = A / B
      rw [hnum, add_div, mul_div_cancel_right₀ _ hB_pos.ne', add_sub_cancel_left]
    have hdiff : gammaN N α β δ x ω - gammaInfty α β p θStar δ x =
        (b * (A - a) + a * (b - B)) / (b * B) := by
      rw [show gammaN N α β δ x ω - gammaInfty α β p θStar δ x =
          (gammaN N α β δ x ω - θStar) - (gammaInfty α β p θStar δ x - θStar) by ring,
        hgN_sub, gammaInfty_eq_thetaStar_add hα hαβ hp0 hp1, add_sub_cancel_left]
      change A / B - a / b = (b * (A - a) + a * (b - B)) / (b * B)
      field_simp [hb_pos.ne', hB_pos.ne']; ring
    have hbB_inv : (b * B)⁻¹ ≤ β ^ 4 := (inv_anti₀ (by positivity)
      ((show β⁻¹ ^ 4 = β⁻¹ ^ 2 * β⁻¹ ^ 2 by ring) ▸ mul_le_mul hb_bounds.1 hB_ge
        (by positivity) (by positivity))).trans_eq (by field_simp [hβ.ne'])
    have hbound : |gammaN N α β δ x ω - gammaInfty α β p θStar δ x| ≤
        β ^ 4 * (α⁻¹ ^ 2 * |A - a| + c₀ * |B - b|) := by
      rw [hdiff, abs_div, abs_of_pos (mul_pos hb_pos hB_pos), div_eq_inv_mul]
      refine (mul_le_mul hbB_inv (abs_add_le _ _) (abs_nonneg _) (by positivity)).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hb_pos, abs_sub_comm b B]; gcongr; exact hb_bounds.2
    have hpart1 : β ^ 4 * (α⁻¹ ^ 2 * |A - a|) < ε / 2 := (by gcongr; exact hW_eq ▸ hnot.1 :
      _ < β ^ 4 * (α⁻¹ ^ 2 * ε₁)).trans_eq (by dsimp [ε₁]; field_simp [hα.ne', hβ.ne'])
    have hpart2 : β ^ 4 * (c₀ * |B - b|) ≤ ε / 2 := by
      refine (?_ : _ ≤ β ^ 4 * (α⁻¹ ^ 2 * (M₁ + 1) * ε₂)).trans_eq
        (by dsimp [ε₂]; field_simp [hα.ne', hβ.ne'])
      gcongr; · dsimp [c₀]; nlinarith [inv_pos.mpr hα]
      · exact (hV_eq ▸ hnot.2).le
    linarith [show ε < |gammaN N α β δ x ω - gammaInfty α β p θStar δ x| from hω]
  refine hq_trick N _ hN ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) ?_
  exact (((measureReal_mono hset_sub).trans (measureReal_union_le _ _)).trans
    (add_le_add hP_W hP_V)).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg _) (le_max_left _ _) N)
        zero_le_two)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg _) (le_max_right _ _) N)
        zero_le_two)).trans_eq (by ring))
theorem gammaInfty_two_mul_thetaStar_sub (α β p θStar δ x : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gammaInfty α β p θStar δ (2 * θStar - x) = 2 * θStar - gammaInfty α β p θStar δ x := by
  set μ := gaussianMixtureMeasure α β p θStar
  set w : ℝ → ℝ := classWeight α β δ x; set w' : ℝ → ℝ := classWeight α β δ (2 * θStar - x)
  have hw_sym (t : ℝ) : w' (2 * θStar - t) = w t := by
    simp only [w', w, classWeight, show |(2 * θStar - t) - (2 * θStar - x)| = |t - x| by
      rw [show (2 * θStar - t) - (2 * θStar - x) = -(t - x) by ring, abs_neg]]
  have hden : ∫ t, w' t ∂μ = ∫ t, w t ∂μ := by
    rw [show ∫ t, w' t ∂μ = ∫ t, w' t ∂(μ.map (2 * θStar - ·)) by
      rw [gaussianMixtureMeasure_map_two_mul_sub],
      integral_map (by fun_prop) (measurable_weight α β δ (2 * θStar - x)).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall hw_sym)
  have hnum : ∫ t, t * w' t ∂μ = 2 * θStar * ∫ t, w t ∂μ - ∫ t, t * w t ∂μ := calc
    ∫ t, t * w' t ∂μ = ∫ t, t * w' t ∂(μ.map (2 * θStar - ·)) := by
        rw [gaussianMixtureMeasure_map_two_mul_sub]
    _ = ∫ t, (2 * θStar - t) * w' (2 * θStar - t) ∂μ := integral_map (by fun_prop)
        (measurable_id.mul (measurable_weight α β δ (2 * θStar - x))).aestronglyMeasurable
    _ = ∫ t, (2 * θStar * w t - t * w t) ∂μ :=
        integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [hw_sym]; ring)
    _ = 2 * θStar * ∫ t, w t ∂μ - ∫ t, t * w t ∂μ := by
        rw [integral_sub ((integrable_weight α β p θStar δ x hp0 hp1).const_mul _)
          (integrable_mul_weight α β p θStar δ x), integral_const_mul]
  have hβ : 0 < β := hα.trans_le hαβ
  have hb_pos : 0 < ∫ t, w t ∂μ :=
    lt_of_lt_of_le (by positivity) (integral_weight_bounds hα hαβ hp0 hp1).1
  rw [gammaInfty_def]; change (∫ t, t * w' t ∂μ) / (∫ t, w' t ∂μ) = _
  rw [hnum, hden, sub_div, mul_div_cancel_right₀ _ hb_pos.ne']; rfl
@[simp] theorem gammaInfty_thetaStar {α β p θStar δ : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : gammaInfty α β p θStar δ θStar = θStar := by
  have h := gammaInfty_two_mul_thetaStar_sub α β p θStar δ θStar hα hαβ hp0 hp1
  rw [show 2 * θStar - θStar = θStar by ring] at h; linarith
theorem gammaInfty_sub_right {α β p θStar δ x : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hx : θStar < x) :
    (α ^ 2 / β ^ 2) * (x - θStar) ≤ x - gammaInfty α β p θStar δ x := by
  set μ := gaussianMixtureMeasure α β p θStar
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  set w : ℝ → ℝ := classWeight α β δ x; have hβ : 0 < β := hα.trans_le hαβ
  have hb := integral_weight_bounds (θStar := θStar) (δ := δ) (x := x) hα hαβ hp0 hp1
  have hb_pos : 0 < ∫ t, w t ∂μ := lt_of_lt_of_le (by positivity) hb.1
  have hint_id : Integrable (fun t ↦ x - t) μ :=
    (integrable_const x).sub (integrable_id_gaussianMixtureMeasure α β p θStar)
  have hx_eq : x - gammaInfty α β p θStar δ x = (∫ t, (x - t) * w t ∂μ) / (∫ t, w t ∂μ) := by
    rw [gammaInfty_def, show (fun t ↦ (x - t) * w t) = fun t ↦ x * w t - t * w t from
        funext fun _ ↦ by ring,
      integral_sub ((integrable_weight α β p θStar δ x hp0 hp1).const_mul x)
        (integrable_mul_weight α β p θStar δ x),
      integral_const_mul, sub_div, mul_div_cancel_right₀ _ hb_pos.ne']
  have hIoo_nonneg : 0 ≤ ∫ t in Set.Ioo (x - δ) (x + δ), (x - t) ∂μ := by
    rcases le_or_gt δ 0 with hδ | hδ
    · rw [Set.Ioo_eq_empty (by linarith), setIntegral_empty]
    · set f := gaussianMixturePDF α β p θStar
      have hdens : ∫ t in Set.Ioo (x - δ) (x + δ), (x - t) ∂μ =
          ∫ t in (x - δ)..(x + δ), f t * (x - t) := by
        dsimp only [μ]; rw [gaussianMixtureMeasure_eq_withDensity hα hβ,
          setIntegral_withDensity_eq_setIntegral_toReal_smul
            (continuous_gaussianMixturePDF α β p θStar).measurable.ennreal_ofReal
            (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ isOpen_Ioo.measurableSet,
          show ∫ t in Set.Ioo (x - δ) (x + δ), (ENNReal.ofReal (f t)).toReal • (x - t) =
            ∫ t in Set.Ioo (x - δ) (x + δ), f t * (x - t) from
              setIntegral_congr_fun isOpen_Ioo.measurableSet fun t _ ↦ by
                rw [ENNReal.toReal_ofReal (gaussianMixturePDF_nonneg ..), smul_eq_mul],
          intervalIntegral.integral_of_le (by linarith), ← integral_Ioc_eq_integral_Ioo]
      have hint_tf : Integrable (fun t ↦ f t * t) := by
        have h := integrable_id_gaussianMixtureMeasure α β p θStar
        rw [gaussianMixtureMeasure_eq_withDensity hα hβ, integrable_withDensity_iff
            (continuous_gaussianMixturePDF α β p θStar).measurable.ennreal_ofReal
            (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h
        exact h.congr (.of_forall fun t ↦ by
          simp [ENNReal.toReal_ofReal (gaussianMixturePDF_nonneg ..), f, mul_comm])
      have hint_f : Integrable (fun t ↦ f t * (x - t)) :=
        (((integrable_gaussianMixturePDF α β p θStar).const_mul x).sub hint_tf).congr
          (.of_forall fun _ ↦ by simp only [Pi.sub_apply, f]; ring)
      rw [hdens, (intervalIntegral.integral_add_adjacent_intervals
            hint_f.intervalIntegrable hint_f.intervalIntegrable).symm,
          show ∫ t in (x - δ)..x, f t * (x - t) = ∫ u in (0 : ℝ)..δ, f (x - u) * u by
            simpa [sub_zero] using (intervalIntegral.integral_comp_sub_left
              (fun t ↦ f t * (x - t)) x (a := 0) (b := δ)).symm,
          show ∫ t in x..(x + δ), f t * (x - t) = ∫ u in (0 : ℝ)..δ, -(f (x + u) * u) by
            simpa [add_zero] using (intervalIntegral.integral_comp_add_left
              (fun t ↦ f t * (x - t)) x (a := 0) (b := δ)).symm, ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_nonneg hδ.le fun u hu ↦ ?_
        have hcmp (σ : ℝ) (hσ : 0 < σ) :
            gaussianDensityAt θStar σ (x + u) ≤ gaussianDensityAt θStar σ (x - u) := by
          rw [gaussianDensityAt_eq hσ, gaussianDensityAt_eq hσ]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (by nlinarith [hu.1]) (by positivity))) (by positivity)
        have hf_ge : f (x + u) ≤ f (x - u) := by
          simp only [f, gaussianMixturePDF_eq hp0 hp1]
          exact add_le_add (mul_le_mul_of_nonneg_left (hcmp α hα) (sub_nonneg.mpr hp1))
            (mul_le_mul_of_nonneg_left (hcmp β hβ) hp0)
        nlinarith [hu.1, hf_ge]
      · exact ((continuous_gaussianMixturePDF α β p θStar).comp
          (continuous_const.sub continuous_id)).mul continuous_id |>.intervalIntegrable 0 δ
      · exact (((continuous_gaussianMixturePDF α β p θStar).comp
          (continuous_const.add continuous_id)).mul continuous_id).neg.intervalIntegrable 0 δ
  have hw_decomp : (fun t ↦ (x - t) * w t) = fun t ↦ β⁻¹ ^ 2 * (x - t) +
      (α⁻¹ ^ 2 - β⁻¹ ^ 2) * (Set.Ioo (x - δ) (x + δ)).indicator (fun t ↦ x - t) t := by
    ext t; have hmem : |t - x| < δ ↔ t ∈ Set.Ioo (x - δ) (x + δ) := by
      rw [abs_sub_lt_iff, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases h : |t - x| < δ <;> [simp only [w, classWeight, h, ↓reduceIte, hmem.mp h,
      Set.indicator_of_mem]; simp only [w, classWeight, h, ↓reduceIte,
      Set.indicator_of_notMem (mt hmem.mpr h), mul_zero, add_zero]] <;> ring
  have hnum_ge : β⁻¹ ^ 2 * (x - θStar) ≤ ∫ t, (x - t) * w t ∂μ := by
    rw [hw_decomp, integral_add (hint_id.const_mul _)
      ((hint_id.indicator isOpen_Ioo.measurableSet).const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator isOpen_Ioo.measurableSet,
      integral_sub (integrable_const x) (integrable_id_gaussianMixtureMeasure α β p θStar),
      integral_const, probReal_univ, one_smul, integral_id_gaussianMixtureMeasure]
    nlinarith [inv_anti₀ hα hαβ, inv_pos.mpr hβ]
  rw [hx_eq]; exact ((show (α ^ 2 / β ^ 2) * (x - θStar) = (β⁻¹ ^ 2 * (x - θStar)) / α⁻¹ ^ 2 by
    field_simp [hα.ne', hβ.ne']).trans_le (div_le_div₀
      (le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hx.le)) hnum_ge) hnum_ge hb_pos hb.2))
theorem gammaInfty_sub_left {α β p θStar δ x : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hx : x < θStar) :
    (α ^ 2 / β ^ 2) * (θStar - x) ≤ gammaInfty α β p θStar δ x - x := by
  have hy := gammaInfty_sub_right (α := α) (β := β) (p := p) (θStar := θStar) (δ := δ)
    hα hαβ hp0 hp1 (show θStar < 2 * θStar - x by linarith)
  rw [gammaInfty_two_mul_thetaStar_sub α β p θStar δ x hα hαβ hp0 hp1] at hy; linarith
/-- **Lemma 1bis**: there exists `C > 0` (`C = α^2 / β^2`) such that `γ_∞` contracts strictly
toward `θ⋆` on both sides and fixes `θ⋆`. -/
theorem lemma1bis {α β p θStar δ : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ C > 0, (∀ x, θStar < x → C * (x - θStar) ≤ x - gammaInfty α β p θStar δ x) ∧
      (∀ x, x < θStar → C * (θStar - x) ≤ gammaInfty α β p θStar δ x - x) ∧
      gammaInfty α β p θStar δ θStar = θStar :=
  have hβ : 0 < β := hα.trans_le hαβ
  ⟨α ^ 2 / β ^ 2, by positivity, fun _ hx ↦ gammaInfty_sub_right hα hαβ hp0 hp1 hx,
    fun _ hx ↦ gammaInfty_sub_left hα hαβ hp0 hp1 hx, gammaInfty_thetaStar hα hαβ hp0 hp1⟩
/-- Membership condition `γ_N(x) ∈ Θ_{ω̂(x)}` from the Gaussian mixture region analysis. -/
def inGammaRegion (N : ℕ) (α β δ x : ℝ) (ω : ℕ → ℝ) : Prop :=
  ∀ i : Fin N, |ω i.1 - gammaN N α β δ x ω| < δ ↔ |ω i.1 - x| < δ
theorem inGammaRegion_def (N : ℕ) (α β δ x : ℝ) (ω : ℕ → ℝ) : inGammaRegion N α β δ x ω =
    ∀ i : Fin N, |ω i.1 - gammaN N α β δ x ω| < δ ↔ |ω i.1 - x| < δ := by rfl
@[simp] theorem inGammaRegion_iff (N : ℕ) (α β δ x : ℝ) (ω : ℕ → ℝ) : inGammaRegion N α β δ x ω ↔
    ∀ i : Fin N, |ω i.1 - gammaN N α β δ x ω| < δ ↔ |ω i.1 - x| < δ := by rfl
private lemma iidMixtureMeasure_forall_fin_mem (α β p θStar : ℝ) (N : ℕ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (iidMixtureMeasure α β p θStar).real {ω : ℕ → ℝ | ∀ i : Fin N, ω i.1 ∈ s} =
      ((gaussianMixtureMeasure α β p θStar).real s) ^ N := by
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  have hpre : {ω : ℕ → ℝ | ∀ i : Fin N, ω i.1 ∈ s} =
      (Finset.range N).restrict ⁻¹' (Set.univ.pi fun _ ↦ s) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      Finset.mem_range, true_implies, Finset.restrict, Subtype.forall]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩
  rw [Measure.real, hpre, ← Measure.map_apply (Finset.measurable_restrict _)
      (MeasurableSet.univ_pi fun _ ↦ hs), iidMixtureMeasure_def, Measure.infinitePi_map_restrict,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_range,
    ENNReal.toReal_pow]; rfl
/-- **Lemma 2**: for every `ε > 0`, there exist `q ∈ [0, 1)` and `χ > 0` such that
`P(γ_N(x) ∈ Θ_{ω̂(x)}) ≤ χ q^N` for all `N ≥ 1` and all `x` with `|x - θ⋆| > ε`. -/
theorem prob_gammaN_mem_thetaRegion_le {α β p θStar δ : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℝ) (χ : ℝ), q ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < χ ∧ ∀ (N : ℕ) (x : ℝ), 1 ≤ N →
      ε < |x - θStar| →
      (iidMixtureMeasure α β p θStar).real {ω | inGammaRegion N α β δ x ω} ≤ χ * q ^ N := by
  set μ := gaussianMixtureMeasure α β p θStar; set P := iidMixtureMeasure α β p θStar
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  have : IsProbabilityMeasure P := isProbabilityMeasure_iidMixtureMeasure α β p θStar
  have hβ : 0 < β := hα.trans_le hαβ; set C : ℝ := α ^ 2 / β ^ 2
  have hC : 0 < C := by positivity
  set ε' : ℝ := min (δ / 4) (C * ε / 4)
  have hε'_pos : 0 < ε' := lt_min (by positivity) (by positivity)
  have hε'_δ : 4 * ε' ≤ δ := by linarith [min_le_left (δ / 4) (C * ε / 4)]
  have hε'_C : 4 * ε' ≤ C * ε := by linarith [min_le_right (δ / 4) (C * ε / 4)]
  obtain ⟨q₂, hq₂, hlem1⟩ := lemma1_prob_bound (θStar := θStar) (δ := δ) hα hαβ hp0 hp1 hε'_pos
  set M : ℝ := (β ^ 2 / α ^ 2) * ∫ t, |t - θStar| ∂μ
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
  obtain ⟨m, hm, hIoo_ge⟩ := gaussianMixtureMeasure_Ioo_ge_of_subset_Icc
    (θStar := θStar) hα hβ hp0 hp1 (show θStar - M - δ ≤ θStar + M + δ by linarith)
  set c₀ : ℝ := m * (3 * ε'); have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le : c₀ ≤ 1 := by
    have hsub := hIoo_ge (θStar - δ) (θStar - δ + 3 * ε') (by linarith) (by linarith) (by linarith)
    rw [show θStar - δ + 3 * ε' - (θStar - δ) = 3 * ε' by ring] at hsub
    exact hsub.trans ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  set q : ℝ := max (1 - c₀) q₂
  refine ⟨q, 3, ⟨le_max_of_le_left (sub_nonneg.mpr hc₀_le),
    max_lt (sub_lt_self 1 hc₀_pos) hq₂.2⟩, by norm_num, fun N x hN hx ↦ ?_⟩
  set g : ℝ := gammaInfty α β p θStar δ x
  have hg_bound := abs_le.mp
    (abs_gammaInfty_sub_thetaStar_le (θStar := θStar) (δ := δ) (x := x) hα hαβ hp0 hp1)
  let a : ℝ := if θStar < x then g - δ + ε' else max (x + δ) (g - δ + ε')
  let b : ℝ := if θStar < x then min (x - δ) (g + δ - ε') else g + δ - ε'
  have ha_ge : θStar - M - δ ≤ a := by
    dsimp [a]; split_ifs <;> linarith [hg_bound.1, le_max_right (x + δ) (g - δ + ε')]
  have hb_le : b ≤ θStar + M + δ := by
    dsimp [b]; split_ifs <;> linarith [hg_bound.2, min_le_right (x - δ) (g + δ - ε')]
  have hne : x ≠ θStar := fun heq ↦ by simp [heq] at hx; linarith
  have hwidth : 3 * ε' ≤ b - a := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcon := gammaInfty_sub_left (δ := δ) hα hαβ hp0 hp1 hlt
      have hx' : ε < θStar - x := by rw [abs_of_neg (sub_neg.mpr hlt)] at hx; linarith
      simp only [a, b, hlt.not_gt, ↓reduceIte]
      linarith [show 4 * ε' < g - x by nlinarith, max_le_iff.mpr
        ⟨show x + δ ≤ g + δ - ε' - 3 * ε' by nlinarith,
          show g - δ + ε' ≤ g + δ - ε' - 3 * ε' by linarith⟩]
    · have hcon := gammaInfty_sub_right (δ := δ) hα hαβ hp0 hp1 hgt
      have hx' : ε < x - θStar := by rw [abs_of_pos (sub_pos.mpr hgt)] at hx; linarith
      simp only [a, b, hgt, ↓reduceIte]
      linarith [show 4 * ε' < x - g by nlinarith, le_sub_iff_add_le.mpr (le_min
        (show 3 * ε' + (g - δ + ε') ≤ x - δ by nlinarith)
        (show 3 * ε' + (g - δ + ε') ≤ g + δ - ε' by linarith))]
  have hIoo_c₀ : c₀ ≤ μ.real (Set.Ioo a b) :=
    (mul_le_mul_of_nonneg_left hwidth hm.le).trans (hIoo_ge a b ha_ge hb_le (by linarith))
  have hsub : {ω : ℕ → ℝ | inGammaRegion N α β δ x ω} ⊆
      {ω | ε' < |gammaN N α β δ x ω - g|} ∪ {ω | ∀ i : Fin N, ω i.1 ∈ (Set.Ioo a b)ᶜ} := by
    intro ω hω; by_cases hfar : ε' < |gammaN N α β δ x ω - g|
    · exact Or.inl hfar
    · refine Or.inr fun i hi ↦ ?_
      obtain ⟨hg1, hg2⟩ := abs_le.mp (not_lt.mp hfar)
      have hlo : g - δ + ε' ≤ a := by
        dsimp [a]; split_ifs <;> first | exact le_rfl | exact le_max_right _ _
      have hhi : b ≤ g + δ - ε' := by
        dsimp [b]; split_ifs <;> first | exact min_le_right _ _ | exact le_rfl
      have h2 := abs_sub_lt_iff.mp ((hω i).mp (abs_sub_lt_iff.mpr
        ⟨by linarith [hi.1, hi.2], by linarith [hi.1, hi.2]⟩))
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> [simp only [a, hlt.not_gt, ↓reduceIte] at hi;
        simp only [b, hgt, ↓reduceIte] at hi] <;>
        [linarith [lt_of_le_of_lt (le_max_left _ _) hi.1, h2.1];
          linarith [lt_of_lt_of_le hi.2 (min_le_left _ _), h2.2]]
  have hP_avoid : P.real {ω | ∀ i : Fin N, ω i.1 ∈ (Set.Ioo a b)ᶜ} ≤ (1 - c₀) ^ N := by
    rw [iidMixtureMeasure_forall_fin_mem α β p θStar N isOpen_Ioo.measurableSet.compl]
    exact pow_le_pow_left₀ measureReal_nonneg
      (by rw [probReal_compl_eq_one_sub isOpen_Ioo.measurableSet]; linarith [hIoo_c₀]) N
  exact (((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (add_le_add (hlem1 N x hN) hP_avoid)).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₂.1 (le_max_right _ _) N) zero_le_two)
      (pow_le_pow_left₀ (sub_nonneg.mpr hc₀_le) (le_max_left _ _) N)).trans_eq (by ring))

end Papers.arxiv_1206_3793
